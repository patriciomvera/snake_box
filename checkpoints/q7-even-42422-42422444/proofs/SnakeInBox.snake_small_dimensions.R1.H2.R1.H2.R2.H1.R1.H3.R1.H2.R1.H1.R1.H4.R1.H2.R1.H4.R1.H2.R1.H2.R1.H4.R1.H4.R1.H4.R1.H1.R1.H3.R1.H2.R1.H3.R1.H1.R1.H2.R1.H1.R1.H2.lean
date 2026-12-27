import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870016523) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 1053959967663112232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 1026940570264436826) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 7969849198544423469064) (lf 16040943819) (lf 16040943819))) (node (node (lf 221195) (lf 13690830888) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 7084369478396991160372) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1103486371706159116) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 8191183112428646236180) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 125358016593996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 963870384271835190) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1103492970386636836) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 8191327237512327004198) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 954848891365916700) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299327646) (lf 8043744296414825070664) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708973774) (lf 1130534361507938372) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391835))) (node (node (node (lf 1335431) (lf 98964502642699) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 126452293746728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1053967665586847844) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 6789068428839538032652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 918820095555379332) (lf 125355869110316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751783085) (lf 900818889976905780) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 1130504671472320532) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 7969822184643240591382) (lf 3252619) (lf 3252619))) (node (node (lf 954862087049461892) (lf 14362280022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 8043645209526441345082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1103489671985922086) (lf 123159866687688) (lf 123159866687688)) (node (lf 3506485) (lf 7453367412465659838520) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 94566456066088) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 954875279242330188) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 138003608223824) (lf 1859683) (lf 1859683)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 1026943869403299936) (lf 4630814725) (lf 4630814725)) (node (lf 12550774947) (lf 7896071249239915102252) (lf 12550774947) (lf 12550774947)) (node (lf 1053962173263995074) (lf 1103473177297993736) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023651) (lf 7453223273088327909388) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 1026919679543509044) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103489670912180246) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 8191102056431446442020) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 15436021862) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 1008908579568877626) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675210) (lf 1103489672657010736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 972881979022819390) (lf 3178821) (lf 3178821))) (node (node (lf 123158188507280) (lf 900822184887795752) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926090784102505085681668) (lf 8412679184486756958292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 6493929528659879837704) (lf 195719848542276) (lf 195719848542276)) (lf 3482023))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (node (lf 164929764360204) (lf 8043744281021662281772) (lf 164929764360204) (lf 164929764360204)) (node (lf 112713499443340) (lf 1103500665089097736) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 6789140490831622602772) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 12483280954) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 8043645207327418089526) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1130511268944838682) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162395) (lf 7969786164642314584102) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759250) (lf 7084369465202851627036) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823350956087) (lf 981890279936835648) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1103489673596534846) (lf 1826911) (lf 1826911)) (lf 3539277)) (node (node (lf 29140078370853) (lf 109959216431144) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 981902374564741206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 747672310303211528) (lf 15504007335) (lf 15504007335)) (lf 9060024331)))) (node (node (node (node (lf 155659) (lf 954857688062918700) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 119854821228584) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852101) (lf 119855224127578) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 8191237149027105013768) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 15033172008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958063) (lf 819754096684089396) (lf 1958063) (lf 1958063)) (node (lf 101553310987325458780586000) (lf 1103492968776024076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523604031) (lf 882786896194338836) (lf 8523604031) (lf 8523604031))) (node (node (lf 10182836931262867980292) (lf 117661971955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 8486511180285328752694) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 1103500666968145956) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 882802289357127728) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 1008892086491807772) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 134704670638150) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539291))) (node (node (node (lf 1597603) (lf 1053944574500093963) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 6715425585324827770924) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813212455107) (lf 126452293894246) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 918833288083767348) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 134700107169812) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 882787995705966614) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 128657491050586) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 864793391492759610) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 1103492970520854566) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 101160439038008) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 1008905279020367912) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 8412724216084984234060) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 5460866824533992112136) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3539303))) (node (node (node (lf 13221568645) (lf 123154363039840) (lf 13221568645) (lf 13221568645)) (node (lf 15772115119) (lf 864785694508711980) (lf 15772115119) (lf 15772115119)) (node (lf 44535388921869) (lf 1103483072902791176) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7231952416195958210572) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1053941277307781172) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 134700241387542) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 8191147092427720228900) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1032312) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1053944575842664506) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1130514568956166192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211591) (lf 999906875724578884) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 981901275053113428) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 7969669054559328321544) (lf 15369789637) (lf 15369789637)) (lf 3473779))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 981879285223211052) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7453223277486374420500) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 8633941017687197483062) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 1130525562596212762) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326235) (lf 7453313359374526644262) (lf 3326235) (lf 3326235))) (node (node (lf 981886983952621714) (lf 819740902544556060) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 96114251527134608856825886) (lf 1008911878103760960) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690001951) (lf 1130514569895690302) (lf 53332690001951) (lf 53332690001951)) (lf 3293521)) (node (node (lf 55528894341157) (lf 1008918473160097832) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 1008923972731666518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 792708305905909768) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15033171979)))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 123153356161064) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460473106039095364) (lf 8634112177562782056544) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503584176538181550126) (lf 972852292208951304) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95117487743109) (lf 1032232) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 8043645206227906461748) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 1040449) (lf 972858889278636052) (lf 1040449) (lf 1040449))) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1026920779055136822) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 1103512761596231716) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211569) (lf 972874282441506864) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1035913684658733084) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 1008916276150272072) (lf 12953575609) (lf 12953575609)) (node (lf 6510338137) (lf 134706147213382) (lf 6510338137) (lf 6510338137)) (lf 3342687))) (node (node (node (lf 1409359877) (lf 105561572507659) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 810742499382820908) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1103463281693196296) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 385031) (lf 119858847760436) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 954862085505450036) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1103473178237517846) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 972859988790345750) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 128657893703776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 8486421110491804434490) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610379350219) (lf 1130522264866586662) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506491) (lf 972878680488017976) (lf 3506491) (lf 3506491))) (node (node (lf 12953297041) (lf 864791188308672552) (lf 12953297041) (lf 12953297041)) (node (lf 1613893) (lf 1026932873280389196) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 630578719991365640) (lf 15369789603) (lf 15369789603)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 125352782102535) (lf 11074183301) (lf 11074183301)) (node (lf 128655344124076) (lf 8043699245025388494892) (lf 128655344124076) (lf 128655344124076)) (node (lf 1495239061920104460) (lf 1103489669972656136) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 882782497476739084) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 12214845494) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869924) (lf 8043618185729653817398) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002017000365523092) (lf 1103512760656707606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 7969822192339821985828) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 6715389547731715719196) (lf 87421711769747) (lf 87421711769747)) (node (lf 172627285393434) (lf 8043699256020504772672) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832853149) (lf 1130525564072607792) (lf 14832853149) (lf 14832853149)) (node (lf 3342663) (lf 999910174259494982) (lf 3342663) (lf 3342663))) (node (node (lf 1368227) (lf 1053947873035026472) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1026937271326900308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 738665110377365512) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249))) (node (node (node (lf 9740205152083120300038) (lf 128653330300956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1008900882987483180) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 8781388850795878055956) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 900819989488533558) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068054) (lf 1103478676735262756) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490077) (lf 8781478932684030279718) (lf 3490077) (lf 3490077))) (node (node (lf 156132597514252) (lf 864776898818342940) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691405487) (lf 1035933475868033088) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658223678075989245982) (lf 1130534361105285182) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424597)) (node (node (lf 99517413499043) (lf 112158642372648) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1035945570495938646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15436906696) (lf 7010591485112017682440) (lf 15436906696) (lf 15436906696)) (lf 1032203)))) (node (node (node (node (lf 1204357) (lf 1053941277911760948) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 125352379449384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270217) (lf 1053965466563592288) (lf 14564270217) (lf 14564270217)) (node (lf 16040943791) (lf 5682263784414951669772) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 116559775957036) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 864790092957876276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 1103473178103300116) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 119861129461846) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 1053942376819408950) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 1103483074916057126) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3375413) (lf 7969849224932702535736) (lf 3375413) (lf 3375413))) (node (node (lf 1302679) (lf 819749693805658152) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 1053952272424058952) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 1103512764146368586) (lf 15101321437) (lf 15101321437)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 116556286296075) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 837764097147093036) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129207314768067) (lf 1103466580228128776) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 12080578612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 981883683269722164) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 1103483073842315286) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 6494001601647080685604) (lf 3178765) (lf 3178765))) (node (node (lf 963857191810515078) (lf 128658162139236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279119913) (lf 954865384040333370) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066955) (lf 1103483075587145776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277119) (lf 882809985267433534) (lf 3277119) (lf 3277119))) (node (node (lf 105563720745104) (lf 1026920777309929512) (lf 105563720745104) (lf 105563720745104)) (node (lf 55530505183301) (lf 1053954471044661324) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7231790284410349322248) (lf 15772442819) (lf 15772442819)) (lf 3244399))) (node (node (node (lf 1105927) (lf 128651921129578) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 6051225691885624573972) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112755220) (lf 837769594705231926) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775720983) (lf 1130500273828397082) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 972867685371740196) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 7527082315773431414812) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998078618) (lf 954868682172563520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 134702523007032) (lf 14832804045) (lf 14832804045)) (node (lf 3342667) (lf 999910174259544138) (lf 3342667) (lf 3342667))) (node (node (lf 1859747) (lf 954873077803057192) (lf 1859747) (lf 1859747)) (node (lf 125908377247941) (lf 1053958869091172436) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 6494001586253917896712) (lf 65427854647335) (lf 65427854647335)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 12080021544) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 1035922480751755308) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1103473177566429196) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264353848) (lf 7231952420594004721684) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10403111059) (lf 13422755912) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 954863184614424630) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 1103486373316771876) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 7969876236634862157862) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 918820094346887196) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 918844283602698312) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 1130522266879852612) (lf 123710025162959) (lf 123710025162959)) (lf 3178841)) (node (node (lf 125906229502117) (lf 1053958868151468072) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 8412724223781565628506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 199018987479114) (lf 7969822176946659196936) (lf 199018987479114) (lf 199018987479114)) (lf 1053928081825431563))))) (node (node (node (node (node (lf 155653) (lf 126450682626059) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 117655797940264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 1035947769116541018) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442827) (lf 882780298453483528) (lf 15772442827) (lf 15772442827))) (node (node (lf 614411) (lf 14227767336) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 7527091336166825705524) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130507969470382092) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 8781478922788425629716) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 128656551526476) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8265123229802647207990) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1130514568150859812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 7010591507102250238000) (lf 3408169) (lf 3408169))) (node (node (lf 14832345237) (lf 963856090218020892) (lf 14832345237) (lf 14832345237)) (node (lf 864796144299262110) (lf 8265105225299742343240) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8265145767599913156766) (lf 138002265882694) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440987))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 128650914381864) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 125352782266468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958065) (lf 7010429357724455305228) (lf 1958065) (lf 1958065))) (node (node (lf 918828891648401540) (lf 128654404042796) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 7822338320538517733428) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 1103486372243030036) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 7969849206241004863510) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 14362329174) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 8412580091001303466042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 1130511269750145062) (lf 123159866671304) (lf 123159866671304)) (node (lf 3522869) (lf 882806687403638840) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 918833285130780712) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 954875279644983372) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 138004682096720) (lf 6913040483) (lf 6913040483)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 1026943867054456843) (lf 9463472261) (lf 9463472261)) (node (lf 15772000419) (lf 8043645201829859950636) (lf 15772000419) (lf 15772000419)) (node (lf 1053962173398212802) (lf 1130494775062216712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023635) (lf 6789149493632830849036) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 112162400469046) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1035926878395613236) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 134700241305622) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211535) (lf 6789194542823244169252) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 15436071014) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416630964) (lf 1026922977675739194) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956933029675162) (lf 134701986136112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195205) (lf 972881979022901310) (lf 3195205) (lf 3195205))) (node (node (lf 123158188490896) (lf 918836583665713192) (lf 123158188490896) (lf 123158188490896)) (node (lf 97926681079912863791333380) (lf 963886876543598676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 7231799291609604079624) (lf 195719848542244) (lf 195719848542244)) (lf 3359091))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (node (lf 1351106279510409228) (lf 8265105209906579554348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120960038027404) (lf 1130522262853320712) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147447) (lf 7010501419716539875348) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 109964048269376) (lf 1187977) (lf 1187977)) (node (lf 1098979476296319140) (lf 8265006136212335362102) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610110881943) (lf 137999044624410) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 7010591501604692099110) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615122) (lf 7379517370382741323804) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576148527) (lf 981890280339488832) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1130511271360757822) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 55528357437477) (lf 109959619084328) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 981902374967394390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 7969741112153366380552) (lf 16577847527) (lf 16577847527)) (lf 123154362793995)))) (node (node (node (node (lf 286731) (lf 94567060668460) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 119855223881768) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 8634103170363527299168) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 74772159971336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 15301640232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 837768495193604148) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 134699570298892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 7969876226739257507860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981046450943836164) (lf 119860995244116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 1008906380142968886) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1130522264732368932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506477) (lf 7969876242132420296752) (lf 3506477) (lf 3506477))) (node (node (lf 2080595991) (lf 1008892086894460956) (lf 2080595991) (lf 2080595991)) (node (lf 35738356228145) (lf 981894677983346760) (lf 35738356228145) (lf 35738356228145)) (node (lf 1004422578034032798) (lf 138003205521478) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277151))) (node (node (node (lf 873787397950718084) (lf 102262634921995) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 7527082324569524437036) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 128651317149802) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 666609716033650700) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 105565196386356) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 918833288486420532) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 1103503964429336596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 7969876227838769135638) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 14630715482) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 900822188109135930) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224275482) (lf 1130514568285077542) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 972878680487936056) (lf 3391803) (lf 3391803))) (node (node (lf 12953313437) (lf 98964099989544) (lf 12953313437) (lf 12953313437)) (node (lf 14161633475) (lf 8634085144969901506636) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 6051162634893771505672) (lf 15504023779) (lf 15504023779)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 123153758814219) (lf 10000375941) (lf 10000375941)) (node (lf 15772115107) (lf 864785694911365164) (lf 15772115107) (lf 15772115107)) (node (lf 42336231399437) (lf 1130504670667014152) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 7453313345080875483148) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 98964503199796) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 137998776270870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 7010591500505180471332) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 819740897712603164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627486793778) (lf 102263038083130) (lf 172627486793778) (lf 172627486793778)) (node (lf 15101305051) (lf 134701986218032) (lf 15101305051) (lf 15101305051)) (node (lf 3227975) (lf 972885277557784644) (lf 3227975) (lf 3227975))) (node (node (lf 1351843) (lf 1053944574500093992) (lf 1351843) (lf 1351843)) (node (lf 125907840311491) (lf 1008922872817385556) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789605) (lf 6125057697579801018376) (lf 15369789605) (lf 15369789605)) (lf 3506547))) (node (node (node (lf 9740061023700435124228) (lf 117658213859356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 738671708118220820) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 12885884992) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 864791192066850870) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108007568621101266) (lf 1130534358689366042) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3375389) (lf 828753596270444582) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 837755301054070812) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 1026926276210622528) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 134702925742142) (lf 69825498701855) (lf 69825498701855)) (lf 3342673)) (node (node (lf 55528894275589) (lf 1026932871938015272) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172896167501956) (lf 1026938370838528086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 792708306576998408) (lf 1892581) (lf 1892581)) (lf 15435874315)))) (node (node (node (node (lf 548899) (lf 963869285364187188) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 123153758814248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 1035951067651424352) (lf 14564270277) (lf 14564270277)) (node (lf 110621361574202983892762670) (lf 999873890375827464) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 95118293082253) (lf 98967589650476) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 8265006135112823734324) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 991329) (lf 909808493958610964) (lf 991329) (lf 991329))) (node (node (lf 99516339626117) (lf 128657088397396) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 1035927977907241014) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1130534359360454692) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244337) (lf 8191327243009885143088) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 1053928082765594652) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1026930674257133640) (lf 12953575601) (lf 12953575601)) (node (lf 6510338129) (lf 138004682096710) (lf 6510338129) (lf 6510338129)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1026937272333533268) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 7084369473998944649260) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314784459) (lf 1130484879457419272) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 7231799293808627335180) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 963869284357554228) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 1130494776001740822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 6789140494130157486106) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 15033368672) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136297) (lf 8633995063081749282874) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350171) (lf 1103503965637296166) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 1071957873766563896) (lf 3522875) (lf 3522875))) (node (node (lf 15100780689) (lf 918834384642424872) (lf 15100780689) (lf 15100780689)) (node (lf 46734412128323) (lf 1026932873683042380) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 7969624018563054534664) (lf 15772475619) (lf 15772475619)) (lf 3506539))) (node (node (node (lf 13221666949) (lf 125353386295396) (lf 13221666949) (lf 13221666949)) (node (lf 128655344107682) (lf 8265060173910305767468) (lf 128655344107682) (lf 128655344107682)) (node (lf 1495237412451287052) (lf 1130511267736879112) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056518695862450) (lf 972854491232124940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 105565599039546) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 8412553067204515938358) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002018649834291348) (lf 1130534358420930582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277077) (lf 7231979450987862016036) (lf 3277077) (lf 3277077))) (node (node (lf 102815008792731) (lf 7895981168451274506268) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325107) (lf 918839885153534016) (lf 12819325107) (lf 12819325107)) (node (lf 15101305045) (lf 1130534360165761072) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 118753162035270) (lf 3457353) (lf 3457353))) (node (node (lf 12013854883) (lf 105561169854504) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 1026937271729553492) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 738665111048454152) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 10469965852) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 1026915281094344748) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 6789149498030877360148) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 8265060179407863906358) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101206) (lf 1130500274499485732) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3522845) (lf 7969849215037097885734) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 900805695434719260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 1053947873974894656) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195735) (lf 134703328313412) (lf 123710025195735) (lf 123710025195735)) (lf 3473749)) (node (node (lf 125905692565667) (lf 963886874261880872) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1053959968602800214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7231952413996934955016) (lf 1925227) (lf 1925227)) (lf 810733698323546123)))) (node (node (node (node (lf 1335429) (lf 1053941275965161483) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 125352782102568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746287240) (lf 123153759010912) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 117659287601196) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 7822320306140008218676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 1130494775867523092) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 100064014827574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638600) (lf 1130504672680280102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3391797) (lf 8191210153817619808312) (lf 3391797) (lf 3391797))) (node (node (lf 1564831) (lf 864785690750451752) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 109959619477576) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 1130534361910591562) (lf 15101321433) (lf 15101321433)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 116557293273172) (lf 4630618117) (lf 4630618117)) (node (lf 11745468579) (lf 7379562415175108132908) (lf 11745468579) (lf 11745468579)) (node (lf 981897982156300482) (lf 1130488177992351752) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007251) (lf 6125057699778824273932) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 12080627764) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 1008905280631341108) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 1130504671606538262) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 15301804132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023593) (lf 963872583295090746) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610245066907) (lf 1130504673351368752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 882809985938522174) (lf 3309887) (lf 3309887))) (node (node (lf 123155906789520) (lf 100063611633704) (lf 123155906789520) (lf 123155906789520)) (node (lf 55531042054213) (lf 1053954471447314508) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7969660047360073564168) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 73735) (lf 128650914381835) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 8043735273822407524396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 1130514566271811592) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 7969687075554907602964) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 7527136373262611120182) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1103483074110750746) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 8191327236412815376420) (lf 3277079) (lf 3277079))) (node (node (lf 120409073885339) (lf 8412526031313100505116) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 954868682575216704) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 134702523088952) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 8781650096957661364312) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 981894675969933352) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1053958869493825620) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 6789149491433807593480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847))) (node (node (node (lf 109960827576454) (lf 12214255656) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 1053936878858616876) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 1130494775330652172) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 828743699994705940) (lf 2056427) (lf 2056427))) (node (node (lf 12013723795) (lf 13422805064) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 954863185017077814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 91264834388006) (lf 3227943) (lf 3227943))) (node (node (lf 14832345243) (lf 8265096193911231774748) (lf 14832345243) (lf 14832345243)) (node (lf 105015911309471) (lf 8265096218100487585864) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 1103503967650562116) (lf 123710025162911) (lf 123710025162911)) (lf 3227993)) (node (node (lf 125905692565637) (lf 116556286296104) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1008926171352268890) (lf 1646665) (lf 1646665)) (node (lf 199018786078794) (lf 7231979435594699227144) (lf 199018786078794) (lf 199018786078794)) (lf 85769960259595))))) (node (node (node (node (node (lf 286725) (lf 8053391371) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 117656200593448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 1035947769519194202) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764498763978) (lf 882780299124572168) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1155085) (lf 14362001448) (lf 1155085) (lf 1155085)) (node (lf 1433767) (lf 7896026217641687826484) (lf 1433767) (lf 1433767)) (node (lf 130856783569098) (lf 134699570216972) (lf 130856783569098) (lf 130856783569098)) (node (lf 16779215068) (lf 7231979442191768993812) (lf 16779215068) (lf 16779215068))) (node (node (lf 46732801122323) (lf 13691191372) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 981884782378696758) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 134701180911652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 7969822198936891752496) (lf 3457321) (lf 3457321))) (node (node (lf 14832345229) (lf 963856090620674076) (lf 14832345229) (lf 14832345229)) (node (lf 864796144030826654) (lf 963880279473832008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 16442327110) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473755))) (node (node (node (lf 1335443) (lf 100063611633675) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 128651317035048) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 1053968764695822438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1949872) (lf 7231790286609372577804) (lf 1949872) (lf 1949872))) (node (node (lf 918828892453732493) (lf 11543707692) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953460911) (lf 7896125296833490157620) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1130507970007253012) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 882787995034877974) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248516) (lf 123159932829786) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 8486367067296275890234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 134701315047462) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 7969876246530466807864) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 954862082686615592) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 963882478899740748) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1103512765488545886) (lf 7181475939) (lf 7181475939)) (lf 3408231))) (node (node (node (lf 10000343173) (lf 1053965465221333003) (lf 10000343173) (lf 10000343173)) (node (lf 15772115117) (lf 8265006130714777223212) (lf 15772115117) (lf 15772115117)) (node (lf 1679437) (lf 1103478674856214536) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7231871351402665394188) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 116560447045686) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 137998776188950) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244303) (lf 792723699068698660) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 15704457322) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886417590) (lf 1026922978078392378) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 138000521019440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342661) (lf 107757508804676) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 963872580610506792) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 963886876946251860) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603336999258325028) (lf 675614715594063880) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859))) (node (node (node (lf 1237127) (lf 109961632350236) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 8634040091381441675308) (lf 11879686309) (lf 11879686309)) (node (lf 990904631520952460) (lf 1103503963624030216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 112163071557696) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319124) (lf 8412580088802280210486) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 1130514567479771162) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244315) (lf 7231952430489609371686) (lf 3244315) (lf 3244315))) (node (node (lf 981886983952629915) (lf 7527091322972686172188) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 69823216705591) (lf 8634085138372831739968) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 134702925660222) (lf 69825498701915) (lf 69825498701915)) (lf 3211601)) (node (node (lf 29139809902597) (lf 954875276826345512) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 8412724221582542372950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6789194527430081380360) (lf 16040911015) (lf 16040911015)) (lf 9060728843)))) (node (node (node (node (lf 548875) (lf 94566053412875) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1026943867054456872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 1026943868396666976) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 972852292208869384) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000834017446539126980612) (lf 15704342568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 7527136372163099492404) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 137998105182220) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1040505) (lf 8191237155624174780436) (lf 1040505) (lf 1040505))) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 1008906380545622070) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565960) (lf 1103503965503078436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522861) (lf 96762392526896) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 1026906485001322524) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 981894678385999944) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 134705073340486) (lf 1843297) (lf 1843297)) (lf 3293535))) (node (node (node (lf 1089541) (lf 102263037575179) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 8412526040109193527340) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 1103458883646619656) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 7969660049559096819724) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 109963242962996) (lf 253963) (lf 253963)) (node (lf 12953460881) (lf 8265096207105371308084) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 82468741365782) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 14630764634) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 900822188511789114) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 134701315129382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440955) (lf 909828285167910968) (lf 3440955) (lf 3440955))) (node (node (lf 15100797085) (lf 98964502642728) (lf 15100797085) (lf 15100797085)) (node (lf 15235375299) (lf 1008918474770874444) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 7231754255613330292744) (lf 15772459235) (lf 15772459235)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 125353386246244) (lf 11074117765) (lf 11074117765)) (node (lf 102266259734690) (lf 900814491527741484) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535388872717) (lf 1103486371437723656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 828739302619283468) (lf 1859795) (lf 1859795))) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 29140480991253) (lf 7822257256844736544822) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1103503964563554326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 7231952429390097743908) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 85769960357916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 900825486644019264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 138000521101360) (lf 14832853205) (lf 14832853205)) (node (lf 3260743) (lf 999906875724660804) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 102262634922024) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1008922873220038740) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 6493992579054663139336) (lf 125909316706469) (lf 125909316706469)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 119857237147676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768634421388) (lf 8634085127377715462188) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 1130484879725854732) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7969732111551181389844) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 12885934144) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 864791192469504054) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 1103473179177041956) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3440925) (lf 7969822193439333613606) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 1026926276613275712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 138001460625470) (lf 69825364451415) (lf 69825364451415)) (lf 3375445)) (node (node (lf 88253503491431971867082756) (lf 1053954470104891432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1026938371241181270) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892553) (lf 7969786148149640167432) (lf 1892553) (lf 1892553)) (lf 1106040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680147488820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 1035951068054077536) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943847) (lf 8191327221019652587528) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 8633941016587685855284) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 991297) (lf 972858889278717972) (lf 991297) (lf 991297))) (node (node (lf 117108525670533) (lf 14228062292) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1035927978309894198) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1103478676869480486) (lf 123709622509769) (lf 123709622509769)) (node (lf 3309873) (lf 7231979461982978293816) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 1053928083168247836) (lf 6375858207) (lf 6375858207)) (node (lf 12953526449) (lf 1035937873511891016) (lf 12953526449) (lf 12953526449)) (node (lf 6510288977) (lf 138002265931850) (lf 6510288977) (lf 6510288977)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 1053958868151468043) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 819749698637578284) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410416439491) (lf 1103464381204840456) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 963869284760207412) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1103478675795738646) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 6789149501329412243482) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 15033417824) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 918836587021303866) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 1130525563401519142) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162431) (lf 8191327247407931654200) (lf 3162431) (lf 3162431))) (node (node (lf 15101075613) (lf 963870381587218472) (lf 15101075613) (lf 15101075613)) (node (lf 55530505150531) (lf 1035940072535146572) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 6051198663690790535176) (lf 15504007363) (lf 15504007363)) (lf 3539307))) (node (node (node (lf 13221798021) (lf 125352782102539) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124066) (lf 918828890037256236) (lf 128655344124066) (lf 128655344124066)) (node (lf 1495239061920055308) (lf 134699301781512) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007269) (lf 972854491232206860) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 112162668904506) (lf 5435957261) (lf 5435957261)) (node (lf 11363446580124630417428) (lf 8486340043499488362550) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 90165322760228) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 774704905868115996) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 918839885556187200) (lf 12819325083) (lf 12819325083)) (node (lf 15101305037) (lf 1103486374658949176) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 122052099571782) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 105561572507688) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 1035944470581657684) (lf 125908377215173) (lf 125908377215173)) (node (lf 56631493189671) (lf 7969732104954111623176) (lf 56631493189671) (lf 56631493189671)) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 10470015004) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 1026915281496997932) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 792714903646765076) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 119860189937736) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 918834387595395126) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951382) (lf 1103483074781839396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178789) (lf 882796791127900198) (lf 3178789) (lf 3178789))) (node (node (lf 156132597465100) (lf 900805695837372444) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691372719) (lf 105561572966464) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 134703328395332) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 125906229436579) (lf 1008922871206674472) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1053959969005453398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 828737102924939272) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819740903148535836)))) (node (node (node (node (lf 1597573) (lf 98964099989515) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1053968763756265512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1035953266674679908) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 119858310889516) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681310224) (lf 8265042163909842763828) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 6789149499130388987926) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 125358687682646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 7822284280641524072506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687700) (lf 1103486373450989606) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424565) (lf 8781505964177399201848) (lf 3424565) (lf 3424565))) (node (node (lf 1826975) (lf 1008900880973791272) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 8412670172889455689804) (lf 5033730115) (lf 5033730115)) (node (lf 15101305049) (lf 134704670638160) (lf 15101305049) (lf 15101305049)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 119854821228555) (lf 2483200005) (lf 2483200005)) (node (lf 12550791341) (lf 7527136367765052981292) (lf 12550791341) (lf 12550791341)) (node (lf 1053955576194228418) (lf 1103472077786349576) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007219) (lf 6789140486433576091660) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 1008905281033994292) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785989) (lf 1103486372377247766) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244301) (lf 747687702794911780) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851398) (lf 15301853284) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 981886981804605498) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 1103486374122078256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 7969876249829001691198) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507292) (lf 100064014286888) (lf 123158188507292) (lf 123158188507292)) (node (lf 55531042086981) (lf 112158642733132) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 6051207670890045292552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935))) (node (node (node (lf 188423) (lf 128651317035019) (lf 188423) (lf 188423)) (node (lf 164929965760548) (lf 954857687056285740) (lf 164929965760548) (lf 164929965760548)) (node (lf 121509793800333) (lf 134699301863432) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 6125057704176870785044) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 125356808634426) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 7822284278442500816950) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1130504671874973722) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 6789194543922755797030) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 810733702887145500) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 963875881427320896) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 1103500668310323256) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 29139809902627) (lf 1008916274136809512) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840311429) (lf 116556689244244) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 7231871349203642138632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479))) (node (node (node (lf 109960827576452) (lf 12885426216) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450159) (lf 1053936879261270060) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 1130500272888872972) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 828743700665794580) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 119860458373196) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8486466144289054965814) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 134701180829732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 972868784883286054) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 954873080219074632) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 1130525565414785092) (lf 122610245099727) (lf 122610245099727)) (lf 3277145)) (node (node (lf 125906229436549) (lf 116556688949288) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1008926171754922074) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 855758700689211400) (lf 131407411962059) (lf 131407411962059)) (lf 85770967695388))))) (node (node (node (node (node (lf 548869) (lf 8456044555) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1008926169741606952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 1053962167626055770) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 14630469672) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564847) (lf 8264961099116549947444) (lf 1564847) (lf 1564847)) (node (lf 53331750395977) (lf 137998105100300) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735135) (lf 7453367392674450538516) (lf 8523735135) (lf 8523735135))) (node (node (lf 46732801187861) (lf 13691240524) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 981884782781349942) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 137999715794980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 882802288686039088) (lf 3391789) (lf 3391789))) (node (node (lf 990878240020267148) (lf 8412724189696705167388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860289795624386718) (lf 963880279876485192) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 16844980294) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139))) (node (node (node (lf 1597587) (lf 1008908577555300363) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8456699944) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1053968765098475622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 666609715362562060) (lf 974947) (lf 974947))) (node (node (lf 918828892453707908) (lf 11543756844) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751766673) (lf 8486421107193269551156) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1103489670777962516) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 7453367393773962166294) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 125358956118106) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 864793391090106426) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 137999849930790) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522871) (lf 8191237175415384080440) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 963869282075574312) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 981896877006602316) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (lf 3424615))) (node (node (node (lf 11074084997) (lf 123154362990688) (lf 11074084997) (lf 11074084997)) (node (lf 12550791331) (lf 8633941012189639344172) (lf 12550791331) (lf 12550791331)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 7010591487311040937996) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1053941276905127988) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1130514567211335702) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))) (node (node (lf 50029859659795) (lf 15704506474) (lf 50029859659795) (lf 50029859659795)) (node (lf 12886417588) (lf 1035930177333149754) (lf 12886417588) (lf 12886417588)) (node (lf 9224362949183415074970) (lf 1103492971191943216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 972885277557702724) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 1008908577555300392) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 8412697198885266473044) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848296484) (lf 675614716265152520) (lf 195719848296484) (lf 195719848296484)) (lf 3424627))) (node (node (node (lf 1368199) (lf 112160655638556) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 963864886713696300) (lf 11879686285) (lf 11879686285)) (node (lf 120960037978252) (lf 1130525561388253192) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523800663) (lf 738671707447132180) (lf 8523800663) (lf 8523800663))) (node (node (lf 1450129) (lf 125357211287616) (lf 1450129) (lf 1450129)) (node (lf 9002839869819446395028) (lf 8486367065097252634678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 137999044706330) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277083) (lf 828753595599355942) (lf 3277083) (lf 3277083))) (node (node (lf 981886983818403986) (lf 8486322014807327686684) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 96111964126363120197550110) (lf 1008911877701107776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 138001460543550) (lf 69825498701911) (lf 69825498701911)) (lf 3244369)) (node (node (lf 55528894308389) (lf 981896874993221672) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1008923972329013334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927)) (lf 327691)))) (node (node (node (node (lf 286739) (lf 94567060717612) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1053965465221333032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 1026943868799320160) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538449985582) (lf 999873890375745544) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000834017453136196747268) (lf 983080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 7822284277342989189172) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 1103503963892465676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040481) (lf 8781532965983954173972) (lf 1040481) (lf 1040481))) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 1026920778652483638) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987498056) (lf 1130525563267301412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178801) (lf 972874282441424944) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1026906485403975708) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1008916275747618888) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 138003608223814) (lf 53332690018385) (lf 53332690018385)) (lf 3318163))) (node (node (node (lf 872488965) (lf 105561169854475) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 810742498980167724) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410282221763) (lf 1130480481410842632) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 8191020978444014092300) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 112162266251316) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 954862085102796852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369477) (lf 1130493676490096662) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211529) (lf 909809593470238742) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 125359358771296) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 7822338323837052616762) (lf 35737953558569) (lf 35737953558569)) (node (lf 1558295504352788506) (lf 137999850012710) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473723) (lf 8191264197013148352568) (lf 3473723) (lf 3473723))) (node (node (lf 15101075615) (lf 837769590141796392) (lf 15101075615) (lf 15101075615)) (node (lf 1017928978064244931) (lf 1008918475173527628) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789635) (lf 630578719320277000) (lf 15369789635) (lf 15369789635)) (lf 3441003))) (node (node (node (lf 13221601413) (lf 125352379449355) (lf 13221601413) (lf 13221601413)) (node (lf 128654538801314) (lf 900814491930394668) (lf 128654538801314) (lf 128654538801314)) (node (lf 1495239061920104516) (lf 1130507969201946632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 8191183108030599725068) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 12214796342) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 7896044233139708969014) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1130525562327777302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 828752496758816804) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 85770363011100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627486793754) (lf 900825487046672448) (lf 172627486793754) (lf 172627486793754)) (node (lf 14832853197) (lf 1103503966308384816) (lf 14832853197) (lf 14832853197)) (node (lf 3293511) (lf 111056043720774) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 102263037575208) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 8634103163766457532500) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 125354795368476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1008900882584829996) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103464381473275916) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 8191093040436098662420) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 112163608428616) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 900819989085880374) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473693) (lf 8191183122324250886182) (lf 3473693) (lf 3473693))) (node (node (lf 156132597514260) (lf 864776898415689756) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691405495) (lf 1035933475465379904) (lf 106115691405495) (lf 106115691405495)) (node (lf 105785658228184424395685918) (lf 1130525565012131902) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391829)) (node (node (lf 88255274378863047984037892) (lf 112158239719464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 1035945570093285462) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876169) (lf 8191147077034557440008) (lf 1876169) (lf 1876169)) (lf 1106046)))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1053967664244621352) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1053965466160939104) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 5534689831825006821388) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 864790092555223092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 794689) (lf 6125057705276382412822) (lf 794689) (lf 794689))) (node (node (lf 117110136348821) (lf 14228111444) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 1053942376416755766) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493385) (lf 1130500274633703462) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326257) (lf 855785088968278072) (lf 3326257) (lf 3326257))) (node (node (lf 1302683) (lf 85770363666460) (lf 1302683) (lf 1302683)) (node (lf 106115624272048) (lf 1035937873914544200) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212121) (lf 1130525565817438282) (lf 123710025212121) (lf 123710025212121)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 116557293224020) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 7896044227642150830124) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314800843) (lf 1130485978969063432) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 675616915288408076) (lf 2056437) (lf 2056437))) (node (node (lf 647215) (lf 128654940913716) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 981883682867068980) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 8191183115727181119514) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 126459138850916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023605) (lf 8412670162993851039802) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 1130534359494672422) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244351) (lf 8781623057767711047736) (lf 3244351) (lf 3244351))) (node (node (lf 15101075601) (lf 1008906378532012072) (lf 15101075601) (lf 15101075601)) (node (lf 46734412161093) (lf 1035940072937799756) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 6789068426640514777096) (lf 15504007331) (lf 15504007331)) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 126452293746699) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 918828890439909420) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 137997836664840) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 8191327223218675843084) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 837769594302578742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1130494776270176282) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 972867685371658276) (lf 3211543) (lf 3211543))) (node (node (lf 102814874558611) (lf 774704906270769180) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 8412670166292385923136) (lf 12550824091) (lf 12550824091)) (node (lf 15101304989) (lf 1103489673193881656) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 999917870841004102) (lf 3195211) (lf 3195211))) (node (node (lf 1466531) (lf 918844280247222312) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1035944470984310868) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 8191093033839028895752) (lf 61029808136231) (lf 61029808136231)) (lf 3539321))) (node (node (node (lf 900799099506311300) (lf 11543085096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 8634112148975479734316) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 135805122822326) (lf 7010591491709087449108) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161191059) (lf 123158724870216) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 918834387998048310) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1130504672546062372) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 882796791798988838) (lf 3195173) (lf 3195173))) (node (node (lf 10537361557) (lf 918820093944234012) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372703) (lf 918844283200045128) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 138001863278660) (lf 123710025195679) (lf 123710025195679)) (lf 3539285)) (node (node (lf 99517413499013) (lf 1026937269984591912) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 117656200872022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 199018987479138) (lf 828737103596027912) (lf 199018987479138) (lf 199018987479138)) (lf 1026906486007955484)))) (node (node (node (node (lf 1204359) (lf 98965107228724) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 126451891093544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 1053967665184194660) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 6493920523659648335884) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907479523460) (lf 123156845821996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11215908654132547092496) (lf 900818889574252596) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14295916691) (lf 1103483073708097556) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248530) (lf 126458199326806) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 7896071256936496496698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374647496) (lf 1130507971215212582) (lf 119311374647496) (lf 119311374647496)) (node (lf 3473717) (lf 882806686732550200) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 94566053412904) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095064) (lf 134705073340496) (lf 123709958095064) (lf 123709958095064)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 119855828156506) (lf 4630683653) (lf 4630683653)) (node (lf 15772016813) (lf 7822284272944942678060) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173398221003) (lf 1130493675550572552) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2056439) (lf 7010501415318493364236) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 1026919679140855860) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 1130507970141470742) (lf 121510330785941) (lf 121510330785941)) (node (lf 3326221) (lf 7969741127546529169444) (lf 3326221) (lf 3326221))) (node (node (lf 7896026205551422750854) (lf 128658296356966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 8412724206189379584058) (lf 105565532897460) (lf 105565532897460)) (node (lf 120410684874907) (lf 1130507971886301232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 104458973921342) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880251736208) (lf 864793387331960872) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 55531042021381) (lf 8265105231896812109908) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (lf 3342703))) (node (node (node (lf 319495) (lf 8456699915) (lf 319495) (lf 319495)) (node (lf 164929965760524) (lf 954857687458938924) (lf 164929965760524) (lf 164929965760524)) (node (lf 120960038027460) (lf 137997836746760) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 12483231802) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 7896071254737473241142) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1130507970409906202) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326231) (lf 792724798580326438) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 810733703289798684) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 963875881829974080) (lf 69823350956091) (lf 69823350956091)) (node (lf 8265136760400524181660) (lf 1130522266074546232) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490125)) (node (node (lf 29140078338083) (lf 1026930672914726952) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 8412697199984778100822) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 747672309632122888) (lf 16040911075) (lf 16040911075)) (lf 3383707))) (node (node (node (lf 106507) (lf 13422362664) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 94566456688684) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1103483073171226636) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 7969822183543728963604) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 123158993305676) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 963870383869182006) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 137999715713060) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 972868784883367974) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 954848890963263516) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299327662) (lf 954873080621727816) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245099679) (lf 1103512763743715396) (lf 122610245099679) (lf 122610245099679)) (lf 3359067)) (node (node (lf 810742502000967812) (lf 1026938369496236072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1026940569861783642) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943843) (lf 855758701360300040) (lf 16040943843) (lf 16040943843)) (lf 100059182333963))))))
set_option maxRecDepth 524288 in
private def p35127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc7f850b7a18a19ec85b47818fba1e02862c67b128d430e3488946a1831b2405c4cbb9976402466e476f8fba1dba85fc2b505a542f602f867b0cfe42ee839820ca1730ad416850b38cf619fc85950b78d1a251285ac1a1070d42ce1298251004a031c1c050b18d263062804c19f201142b633e867f215942be33e867f005e00c46418ca5215b03cc0be8166a1570adc1b2834ca07f037c81f46cf8d9e1f6c3574f719ee230ea854c4830b0d429e23c8d26a1070374841500d80ca069480650658cf641943105097856a425a852c2910c4901e60238078a09f0a1c33f867b04a2095412b81c5209d428e3e686faa143035c0698c2ea13f088c1158c3ea13b1f34358504580be08ac822509b80ba02e482d8130a133036c05c509785a23f641a647298fbe1ca284ac0c9070d424e33f864b0c7e066c8108321070d424669585d71b05423e3ed86baa11b400c14c508b99ae175c67150898b86404631990110f2d421e026809ea0b3416437d50858d821f6435c50838086027a840c681008601140c3469b805e1a94037820f0d5a004c34d874707e5414e23b847b1b051aa63a880b90d521b2a352c6f90dfe1a6c35286ad0e9e414a83fc6c501711a8605c86c10d8a1a6c35086ad0e96414e829806ea0fb1f343a5507b84d2094283cc6ff0f1e1d3a83bc05f00c2349a83ac47f0b1541ce0e28254a0e306040dc506f873e13741fc506d804a0952835c05f0cfe19ec10681c520d30a1c12a505780ba415a809c0e320251b6602e80d7046a02e436086c50d361a8435686d920cf01ac0018128a0cb11a482a5063808a01ca830c05d0251417e0228074a0af415c05c505d8f9a1b6282dc6d920b31f3436250578d8e3e64094505581721b2414d87158d4a1c52829c00707e5411e06d80d718bd40fe0c08ffc8dab1f6436a503980d6400605c90010d594096145806706020862373c7bb0dcd34ee8128c47046634ea812c231045e312a80ec67f0cf6407414581d104a940768238d13207e40e469b901d044e409280ed0471a2634dc0e3805f0412095c33f901d015202cc0c490291aa60a1c1c3838320a30bb41c49042a03b40748148d52a04b31a40218f80a03b411c6898d37038e082412b867f0cf60a1c12a8025203a33ac0409051204a413a828c67f050e19ec12a8021207211a47fd80cd0352369a827c27100be19fc05c90050d8a0e24350837f0df60bb41065017a02e1be27ffcfff1b4541360c58128a0970a2c190504982f2408a823d03f04d20822822c03100d5410e14b8fa3041941063ec86f8a07f082481ed02920751b8e3ed86e2a07719fc33d826d050e40da81cc2090cfe19ec05e80bf07060a9c06f826d206f072c12a50359b3640ce2358da2a0631a6c3b1848a9eef111433e84591b2636046d1806108da0e6c1fe902d1b4e11fc2c3858b0b1a13547bb502f8fb21d1a816c46d00c2063c05c86c10d8a1a6c35087630e9612242b183f0a0571f6c3615029833619fc140902787260e0a812c0db1b45408e33f867d02c9408633f819b07220e0a80fc0dd00e540760d083808dfb03c409b46db8db61eec37e501b825201ac80cc6d5202f1f6435650158fb61b3a809c04700e540463ef87c2841319fc33d8208a01f1a9437f47ad8fba1eb2806c303026d402e37f80b90d4a1b22804c67f0cfa401a104c28704a10806100801b0411401e07c8168a00b0a5c801c0b90e1e40063ec86c09fff036c14b870f0d361b0405c846d1b253ff6025809e9ff711e46c94ff9933e1a344d04ff78cfe02f47fac0bf070d3fce033828b1fe3072410c4fef898e04827f6c0670516072410d4a4f8d1a293a7f5c01d005207fa7f4c0e300e50e0633f867d02d10dfe1c080c706fd3f9e33f867b051e18847f2c0c907051c9e32b83cf0ab2132a355c6ab0e4d3f667ec87289fc7074c0ea86529fc305140b74fdf8fa21c6e3ee871a9fbb196415c82e49fb7073c0154fd98fbe1c627ebc49509693f562a786848f8f1f1c3194fd38dda1dc63e987708eff1dfc3ef86ea9fa31e1c3c987309f9f1db47e6c7df0efd3f2e07382ae8f0714ac31987830fa61f1a7e4c67f06b20b1c127471d8fa61c727e3c2ad054a03327e2c4970a553f0e01280270b793f060ec8289049d3efe32386391ed53ef6143824c9f770a141274fb98ab20f6422f4fb78a9e10cc22f4fb589f63ece24984b29f63006401383e29f5f0d640e58fad850e093a7d5c06301ca01ca03cc063083201e27d4c0f102353e9e08d802504093e9614c8fa38df21f643874fa1817a03042c347358fb21cd27cfc0c11f3b03240dd407580c6038c03a4f9b8e9a3e663dd86da9f2f0aec1714f95833a161a7c9c0c50055073e0e681cf0ca53e4633d8c671f1f11fc2214f8d890603327c5c0f709553e262aa84628b0706742c14f8781c63e160cc81ba9f07038c7c0c06300e53dfe0718063082a01d27bec0f10239070e2aa8466837b070c05e81bc9ef7018c07280769ef3018c20b80769eef0fc47bac4891ee71d1c3ec876289e713cc32184ec9ee3316c2938c668b0b06740dd85990d0916062c280c90b013dbe0fe81f500553db6324863b1ed715743424f6983a209327b3c4210bf11e663ee87989ecb192431d8f638aaa1a127b0c4210a5d3d7e07f81629ebb127424f802a844307441428220882313fc24383ed0821) (ReplayFast.packedGroup 6 0x3dce23680d90cf618842e9848b1ee642ea0a3cfff1b2e020402d8da101b211ac0a3826f05060a341478d511a6a35bc115818d222d1a66235805b073e1a6285dc05b0d3310141f941479ffe365c6d08d8f073e10148828d6f0cfe368406c808100b619ec86c82551a6a07140e58d0f044e00cc03786ad0fb21a6400a8147217544167ff8d8f080a11ac06c8081031a33de02d867b0cfe436412a8d35039609dc67b8d0e98fb035c0688c7c9fff444c147826f0196149c33e867b220a359c6b48d6d087e110c22283991ffd332e66580b8a2371004350511984561ce288bc0b90d821f643879115871a0a72889d1050a4e063c040902d0d9219ec33f8d691b2a0e0c06c846f21b2094469582a91a9208ac82751058a4e063c040902d1b2a11bc7d18d82a207008c06651018042030c12a50bb9b4211ac040904f214f40a46a8507381be033281acd83205b19fc33d828904aa00a433e84810885402e14480cc9f47016c33d867f1b2a436414480d91f453ffe04080d9080a40b27d1c255080a34ac0e582771a0633de05c82270066332e362909d00dd32fe6d384dd19a532b62388d868d971b2c05c46c9a1b21b221b6c68b06d93246263852298e311142444b2188f611b46d14b03a13a1d9a350c05b0d412b8e829903493cf1b0405c46c983321b224b0c96104f209ec68f49619a6e09dc6b8473784ae0a62364c19d0d92065c0c480c700b619ec33f8cad1966333c0409073220609540e58caf044e1cdc669827912c21ce406b80d118e232da4b0c5d719891cde3648197195a067466780c90cf619fc06382551966072c6578227220641cc040818900b618842e987370e7209dc8498cbe8e73402c107473781b2332a364c64b0c7e049c85389e70d920d6c17b832512c22b8c39c8cf701a2067406387371aa243d4648473781de0bdc13b80c700b619ec33f90bb031219f437f86fb0f1e1f3436e873702620dac2b3856d164206bc5814cf785ee258413b818920351ce685389e70d920bdc093864b0c7e0d6c192896115c609dc02d80d719ee1ce40ce8da7010209dc0c480c9018e19f433d867f04aa094401482570886401423b8d968e73016c13b82f712c2035c67b8ae3010206240638fa30d1611f439c4fa38cf619fc8928ffe99ef0324063867b0c42174c576cfa304212b8e13b81970312031c88b90bd0df21bec3ec87cd0e1e1cdc1b5868b19d6188c66c80d7053925860cb822b044e258466c90eb19a92586113822b045a0bdc0ce9119018e444c6798cf7072a2c8457681450aca25840d68ae299ef43ac67b46c9a14e447c364822b044e448a364c197223e337c8539073024e192c31f8325018e067488d89e700b644743648d710c46440406b91148d93065c66f808120e6049c0c480c700b609e423e91052202448410786ff0f1e1b2405c80d121ea320a882c27900b6035c882512584ae094288ac2710192031c33d86210ba6083c7d1cfa30539279e0938197018e44540ce89e72126337a4f3d115214e049c06389e70456089c84991239a7e43ac67d49e7818e049c88a911b214e0324340867d0c9618fc33d867f223e0c9488e912304e2440412a90f50052320c2218d6d08c635a4224852713cd448e839808103120324063805b0cf635b406c846f01721b143e686fb041e174c3108d712243175c6b347c58fba1f14319511da0e6062402d9121223a0832890c0c9018e1a0433e867b0cfe09c469f825521ea00a464184431ada118c6b484491365447e09380c72125447637f878f0dba04a288dd0931add445685381270c9618fc1ad8325222926be1af89aea23308ac1138d5121d6343a88bc19d19d1445617b911306be2342889c67f1179429e09381970192031c33e864b0c7e19ec33f8cd7212606741928d1f1a6a429c56885271a564446221802904a92b4633e867f15a20d741b08b3ca14f067469a90a7018e049c8498d1f0c9618fc192819719ae02040c480c900b619f433d867f04aa09440148257088634ac2938b210552345c06b827320a92c8633e867f15c22d8c1b28b20a21f016c113803300d5443684e8712a00340040385073818e19ec33f9072a21713542c68580a213174c3105107a1d6344a833c5e50c41406e02d90670f1e1bfc106800f000a406a833c05b0d6a1b748334ffb88fa3fea82cd05904212b4633e867f160e0d7c568473981720dac36387bb0e71441605c86c10fb21c3c14e4c71a1ea31c2881c4791989440669f82f7196d43fe33f8281216940ae00a80b920561a72679c67b0cfe40dc67950eb839643aa87ec7d90ec6123a87dc065034e138c09c50f981e2403287bc73d0ea143d633d867f04ce09424bac68d12e93f7e7ef90b8a10b421405c50f3809a09a4878c1cb03fd43be36180b8a1db038415750eb8cf619fc1328252a04b072481250e980b60344044806d21cf427435e412981de04a2872c563181d438e33f90e29fe3019c7f850e3834243861408382a1bf19ec33f90dd84da436e13e8254a1b319ec33f90caa1af1a344a3472b8fba1caa86ac063008a3fa2869c76b0e7a1afa868c0e104d60aba843c0e104d6421a867d02919b143363468ac891d3251c34888e8a12f0d7c84b50cb83a20a1412a50c99226041c43850c78c6e192c19e82e48d471e3c35150c584fe0862382c7c10e0942c68588c2a9fe3)) (q (ReplayFast.packedGroup 6 0x5240a3867d0d92050c2c584d503da016c33d867f1ada0a3c1c186210712174c69b8d2f1a9a0fe411587518ea20a7439e87169a6f0e641cf8d531b2934c61478d6c9a47052433e81470d92050c2c3858d0b1613540f6862519271014236805b1a620a3c59983f107320e7c6a98d68829307b488d8d370d9219f40a381430b0e324c0f6814900b6050c0a3867d0d92162c26a85870b1a10142368d229a6311b433d86210ba634c269bc1ed1a6e446a6a9c67d0cf6110a69bc1ed0c4635c4882805b0286051c33e86c90b1613542c3858d03da188c6b8840508f634c659983f69a470e7c1f88b33a1fa1d1a0a1c147090618940f68ffb028e120c31281ed0286446a0a4d0291ad1050e0a384830c4a43640f68147090635c423f80cb0d92191c31f85e902862ccc0a490a703da40a464141498d020214224846302912cce33d867f1ad209441548382829319ec33f8b33166a18245984143828e11a40408149028a34c469190a703da051c2418d7108fe11a40a18c7a9a6307b40a384831ae211fc2348d2b028709e40a14d23805e0e7c224808b0d7a1aec3e687db0e961d941c641ed83da323606880d901ae32346a64cc780ce09fc0664c8da14e3232656c407080235e264dc40b0911324e33e867b08860e94011843f04fe033407081c2964319ec83346f5831a02046b1441f880a36521c6c05b0cfa10141f8910b091107b60c68147010207b41c6902d164232b46c9438d8cfa1b2423f858b09aa19ec22183a50732008c014835b00b619fc86c902d04aa258413e80b90d821b143ec87cd0d5a1d2c6c0838d083e349a1c6c05b07e20fe420085d71a4507b6649905321b2324c13d818d028e050c0f6818d0102349c13d805b01720e34061841f8d8a1f3437d86c10fb21c3c13d86c900b619ec33f8d450456107c12b8253004a071410682ed05ee04dc662441f84f60a621c6c67b0cfe094412b86c10fb21c3c13d8d4504560e3414b41ed84f602040c6805b01721b143e686fb0e961b2433d867f03da34ac8488d490456083c10881c500260bb417b825507f2331c0618ffe83db020402d80b90d8a1f343a586c90cfa0e7c20f8d1703da032c2c584d507e2101469741ed8d861f6c34e86c10fb21bd4356808100b619ec33f825104aa095c00d8025038a072c6778033046200540f6806f01da0b2c2038401193634c47f78d22883f0e7c02d80b90d8a1f343a586c90cfa19ec33f85d70d320fe426a858b019609546a681c52231050e040805b017219ec33f827d21d6429c128825504ae07140a1841f1b0531de07380cc883f1b0c3ed869d0d821f6435c808100b633fc6438033083d050e040805b01721b0c3ed869d0d821f6435c8c770066344c6958c7b073e050a689c05b0bae089c39c4c778d861f6c34e86c10fb21ae4040805b1a0631dc1cf802f0287050c0444c93828e43d46cd903321b234dc1ad8961031a020402d80b90d821b143ec87cd0d5a1d2c6698d530456364c1cf8c93080a368a649c6c900b619f433d867f07e201bc26a802f0066162c6498d13019641ea669c6c50f9a1bec86c8d3706b62584364805b0cf619fc883827d044e071c12a820d0042009417682f7026e334a87ac67b090643d4833c28d20cd43d6311911d223e43d2891c22b22430bdc80d511fa23e360c2358d86a23f11cc2368d94a23b09cc13b8d16a1eb188c241818d0102016c33d80b90d8a1f343a586fb21ea369e6d3805b0cf619fc6938d450512095411581c5041d43d633e86c90906162c26a805b0cf63e8c1cf83f91b4f174c6d0c2890c41358e0778d0f85ee426a0a3c1471ac6369c6c7847b0102436469a82790bae43d46878d6f031a368287acd6321e9368686c8d351b42363c88e86a1045635426d0cda11b1d44766c7827d19ee36862028da0a1eb03646d050a784fa43d2687c6c900b619ec33f90d9050e082469a8255070e0e0c12b8279038a072c17683891a1e089c10686f90fb21c3c14b90a6883f444c044841f0287050c00a511ba05235b2638cc710881445606b80d91ada40a46a651058bae40a468f4ffba052359a7bbd1030885358e86c8d629afb40a43124d63828e3ddc6b88d7d1ff6063c040867d0cf64414065826f050e09f42218d671a3e34fc1d285d701ae08ac88d8d62a20b051c7bb8d711afa4454882896104ea09e48148d16a20b19f433d867f04aa00a422084450396094412b8ffb031e020402d80b90d821f6435c91049ae340746b84f779eee09f40a386249b03016c69b8d931aa636041158035080201ba7bbd11521b23dda88bc4450915445606b80d101b2353487a8c8c9eef051c1ad89610cf619f46be8ffb031e020402d867f01721b043ec86b91eee094412a82570052072c2208445220b189487a9105222700bc0465105991a31ec6438c77080a175c11386a09eef0204364867d0cf619fc128825504ae00a40e584411a2611147bb8033011a324a7ffc4d5027935f60a385271afa3fec040818f1b2a036402d826f01721b043ec870f050e436413e8d691a56352411591149afb149c6ca80d9028e366c7fd818f0102016c33d867f21b2095469581c5039609e4681822721221ce20a3c67d0cf63ffc0a38481087e110c6c7844507320e946be803508023684040805b01b211b47b9826f05060a341478d511a6a35bc115818d1995) (q (ReplayFast.packedGroup 6 0x19f436486a88d3743640a18ceb04f6101406c846919ae175c0a1805b21d6429c66a8c73044e1a6a602c169003e31da576c3f115a340bc356483f82861b2433e867b0cfe1aa466f46fb82861b2433e867b0cfe338c354d06d02d112160c88195199e4024674429f8106101402d81ed817240c4360414980b6020c35486988287323414f8143028f40b488f414383da18940a1828f0292051c364867f070e0bb41c1838900b619ec86c820904aa34bc12b81c5045609c48214143a1b2050c14fc1ed0c49050e0a481470cf619fc6978d6d04ee0a2412a8251031a071412b81428293051c0f68d4c828f051c238846d08d640d46c9414783da051c31241438102016c05c86c50f9a1bec0a1822b200a08341768ad0828f051c14f90d903da35142428aed0291121604084831a4e363c115818f209d0a7e86c8147090a051c14f8d668e8f1f143d2429f83da020402d8147053e09cc05c86c50f9a1bec3a3867b1b4d1d1e040805b0cf619fc065848307de349c6b3827704564494846429f83da35120a3c1ed0c4a0a7c20281430cfa19ec0a3828f0c4217b45c6868d1715051e14f8b210d9219f40a3818d07de162c2c384d50b1a324a0a3c1ed0e8e051c88e82711a3d051e14f808100b619ec05c902d051244240a3474783da34fc81690f5107e354214fd0d903da189406581ed0d92016c33f8483053e02cc0c783ef1a6a35441c1838704560e2417680cb0cf619fc12a8251038a095c821429f890607b40408c05053e34d46a8827118e10a7e33f80cb0d9230141c18389090210140f6808100b619ec12a8251004a072c12b8c710e8e09c46778033046201bc35887cd0e260a7a3a3c0cb018a07b4364805b1a2e3524679839f0066089c03786ad0fb21d1c1f884d509ba04e465b4c718cf6032c33f86c907060e2412882570902016c05c86c50f9a1d2c37d8c7120ca40142e9822b0d3234aa638c6c9019619fc1c382ed1a2e33cc113906a980b120c06584050102301467b8d6e980b032c20281ed0102016c33d867f04aa072c41f8d1f1a7e33ec138822b0066332a41fc40503da020402d911d01721b043ec87630b26123a350c0b90ea21b0a242c18d1acd07b686c81ec87df06340c78d6e828f1b143e6874b0d3242ec0a38d6883db40a40f6438da0b202e20f6c1ed1ada07b41c686231b0e11ec6d1438d831a07b4040805b0c46258405c86c10fb21ab469790eb221e341a0f6c6a1071a347c0f686c90cfa12142c585870c4613542c68d67080a2ccc1f7448582860204241847f1ace35c46b485d7073e1a6424287578e921d463ed8756871b0e34350c46d08e2188c6c9438d83da0e3431189610cfa1b242c584d50c4602040c6805b01721b143e6874b07de1b043ec87630b0e163433d8d270dea33142718d8b081e12242228c05087e360a1f7c05b080a1d421c6c18d03da020402d848308fe258405c86c10d8a1f643e687630e960fbc6938d2b073e31c41c643ef8102063402d80b90d861f6c3ab86c10fb21ae423f80cb028619ec33f83ef080a321c6c143ef8102063402d80b90d861f6c3ab86c10fb21ab4241847f02861a846c18c0507de108a350c081031a016c05c86c50f9a1d2c66985d721d61a8434c82271a0507b60f68d67195e07b40a186c90c4619f46c78d930d1620fc13e8cfe9a27016c05c86c10fb21ab403780050e7133fe33d867f04a232fe15580cc9967039c0dd4caf83da32bc6b34485884611242424caf83da050c02d8caf196515c634585709967050c33e8d8f1a4e364c34590eb19fe089c5054caf831a11a406580810cf619fc2408d831a4e09dc05c86c10d861f643ed86b90eae321e6028423000e429c1288c8704ae0232602c449214e321a1f7c05b000e01bc11390eb19fd07b60a1808100b619f4323863f08da10140f6862312c217a41f78d6f1a3e35c40c785d70172301436086c50fb21f343b1874b091e159c3a843ef83da188c4b0840508da0204364805b0cfa19ec0c680b90d8a1f343a5875101ce0fbc221802318f709f406643ef8d8a1f343a586c30fb61d5c31f86470bd211b40a1808107de42ec66990910bae108c638c449214e31ea1f7c67d073e0fbc6cb8d9b0d1630123a8c3f107ee0e641cf8d532122366a0f6c40508da050c040805b0cfa191c31f81ed1ade347c0c786231ae225842f485d70172301436086c50fb21f343b1874b091e159c1fb4485a14e320a0f6c40508da0204364805b031a188c4b0848501721b043ec87630ea2135465780c50cfa19ec09c81ed004e16346384caf81020634065867b0cfe32fc67b90eb04aa137465781c51a2632ca3a8c6c50f9a1d2c36087d90d5a101423683f580b60fd20f6c0c1018a192c31f813d03820e5418e4147831a02041cf8fa2828707b488a81430ea22c840a347518ea2051e6be814703da359a691c0b920b604aa3a8c1470c461d446a28aed84e2349a3a8c1ed0286188c0a38d6702931b2402d867b0cfe0a3c1c183870c420e2417685d31a8a349c1158aec828f050c0a48147083f2c8431243f580da001c1f841478292189469181490cfa050c33d8d791ac611cc0a38401083e110c1d28d76828f050c0a48d23028e19f4364858b09aa07b46988d790d92016c33d867f0c42174c6b68d2f1a9a34dc1c1822b07ea0e243a84d799a5e09c46a64d639a46) (ReplayFast.packedGroup 6 0x19f42a345418cfa150209bc065026d04f6032813c827f019409f407b80c601ea09dc065027504e603281388ba319542e844d38cae134a267c657099d132e32b84ca89a3195c26846058cf6181203bc06300ed0b9632c82e485d7196417542e38cb20b8a2a4c67d0a91323620e86ba890b06342424c878cb23e5a641c0471ef531f60248f7e8443019c1104c69828631a2633c14318cd318e0a18c6298bf050c62f4c5b8286316a62bc14318ad314e0a18c529897050c6254c478286311a621c143188530fe0a18c3e986f050c61b4c33828630ca617c143185d30ee0a18c3a989f050c6274c7783321bf603286fc98e716e401546b18d621f34389829c98e31c7c384c7c10e1130160328199026d2c860218065203d0a7e0328199053d04a60c6805f05ee04a2576c19d0b3606ea401c59b03791d660ce858a8e77161c2c484a10a8d1bfe3c7873a8dc30bcc80d46c38e7a1d6235dd02900e51a8e3ec86e0828f005435186fe80e701cc0a381430cfa19fc0cb8169003e00647f48c5b189e020c0cb902302ee05ac82490090286311c61b90a1185e30cc139805d032200dc57680890d761f6c361880318bd2bb612b90b280e7436403948c9804e0fa2039c67d0cfe051c0cb81690032007c07390090c9618fc1928143119201cc62748c98cfa19fc0cb81690032007c0739049216e402403981430d0219f46218c5b186e0bdc464842108c6230a0a3d0d9028d2b8e0ce859e93b7019c0cc8307026d1a6e03380e300e6006c146869a90af0724146883f80ce1a6a363c067202509460e48202828f051c0a182511875051e0a3814304a2313a23bc063008e01da128c0e300c619ec33f86d300e6006c02190df04a5051e23b862508ee19ec144867f04a209540e5826d0042006c88e818d0102051c83b86c7203e19fc144867b04aa072c12882570286310c823909f21191b1e0a1901f188d02e636380b8900711ac84c46f98086018c80f46d3808e3e0a362c0471f5511de23b81430d8a30ea23bc47702861b1462744778102188c33f867b04fa094412b90a721d60634362814308ee316a362c67f0cf609f4364825488ef050c63484771886017c36246c981ca008400d80728d8b050c6218c5f187e30bc13b803908920354360d08501190a7e14f81368d53019409c829f80323fa203ec04900f9050e86c829f0d9219f433d867f10ae050a1c0c7bb0da5050e1c086a9015202cc14f81430d92016c33d867f19ae33641158209050e095412b8383070e071482846a98d52323436283810d811b1635486c90cfa19ec33f86c502d2009c22180cb107d1b1635486c5053e050c323863f19ae338c66c822b205a40742f4847b0bae200c82746c5853e050c364805b0c9618fc33f828107060e1c1c782ed0642049c8048cbb19ae338c673822d080a01c435687d90df242f413c902d19d51aa686c829f0c9618fc35489db20121b1487190ff071e0c824edc0d7053e050c86746a9853e1b2433e867b0cfe1aa442bc169004a41a241fd00921260a7a354c381028633646728cd70d5211ac67346a98456050c6728083209e0a7a1c0d029053f050c364867d0cf619fc14f8cdf02d2009c1c08d690886032c41f4381853e0e0486c8d1e8703020c0a1829f19be19f433f86c902d203cc652902302d60e0436290af1a7e411435787db0d7635b48248c830892022a14fc381053e1aa4360c6c10c491bee202848a8d83120459046a98cfa0a7c1c081430d92016c35480a9016a121423f858b1aa6215c26a8399074a40242718ce119b2338c66b8cad006a08ac576806e8d530e0488e81430d5235146718d2701ae402436046a987020a7c33d867d0d9219fc3548169004e31c422146a9a23a40b40a1805b19d6336466b908b08f6035c11586a91aa60e9467084011a261a94005820e8d53050c675847b21161aa466b429f853e0e0431246a980b619ec33f80cb04aa071410786a5080a1bea14fc29f16420e0414f86a918ee4024362911d1a8a349c42b86c1a2463312354c6a905121b0242bc1430d9219f431f8649090a162c3a585868d8b1b248248c7c8d8319f433f86c902d2009433d82548d530a7c0a18ce516420e040a18cd90286335c1158289073e050c85b867d0cf618842f68ce7080a3dcc21089da853f0e04364867d0cf619fc06586a9053d1a6e2f2821a853f050c2418485191a11a406080cb0d92016c66c8ce519ce338c1398083053e052420280b9088a111c22485d30d82338463987d9009e028c3b18257091e41942c6838903810e061c0827d107d0e0686c83810d361b246028c7687031a6c33e867b0cfe0e04221802921b50e0634d867d0d920e042c584d50b0e188c4b0863f0c921b14804874b8b3613c2362cae30286016c6758cd719ca175c1cf90eb07f233543a781c7044e1e3c37f820e870318fc31186470bd2258434d81430d92016c33e867b090a321c221802707320e941c08ce119d633a4845840108f61a2c1f988570e961f343628c8d0171321e34d86c9192630146434c938c46050c24289610d361b246498c0584fa3012649c0d915c6050c6758cd719ca175c0a44c058cfa19fc6024c878286339a34dc69b0df7032c0a186c90cfa19ec33f86a919cd1a6e34d80cb0df531de0a18ce28d37032c31186c90cfa19ec33f86a90d3531c633f80cb0cf6)))) (q (q (ReplayFast.packedGroup 6 0x86a8b6d01920c145ae4fb81c90bd6080a4fbc27f22c9279602780a293b327dc4f283b913b145a60eb916783b2194a8b2c1c90435458e2cd8588a2c3039c1ca82aea2bf175c1fb515d81de348a8adc08308ea1e4a8acc277032a41fa8abc58f0add455607082670145454e0d0835502c14546073914f833603328a6c0e7229706740664f259e4a102c79851499cfa102c73c514784fa1814127514584fa09948a1c1cb04994506013911f1eba047289fc68d0d2a2dc289ecbdd0d222d6289dc4a120d544e62d285c4a26f015468b51358892111c71251338ee21eba898c0df1c5544be23684051fd20fda896c527084544ae207840b1d5544a602881209c73108471c4cdf807e337a893c28701991b3e20684b10d9e01b2892c0eb01de3862367c6cf0215348e02e8d22a2470154015511f8b6a19cc3294fbd833e03e409f437d83420d54143837c9d3f0d547de42f19dda0bc474f511d8b46170a88dc73d0f2d44663cc85c2a113168c84451158aa61a12889c5530995443e2508542824b03cc0b0411f824a006408f472789361c9a885c2870709442624d84caa20f1704882c79b0f5d43fe33e86848eb70b5c31785c487d71d6c22943e187c200741f550fd809e11641d283e2a1eb1c8c16850eb8c9e1742874c75d08a5438e2a6849b0999433e3b787990b8218b425950c58936134285ec1f905d142ee15d82e8a16b056c0c350af8cea13d2853c675063d428624c84cea1331dc4259509189321332845c2b905cd42161ec85d0a0f713dc2cf50798b5a1812837c54f08661502836c55120d51d6e3d1875aa0d7056c2a15067850e0e0a832c11509a1418e2d885af0055416e24d8540997f0a8c65f5059836606b40665053822e0ba2828c6f102e7041c0b9504f8e1a0982375c7290dd541361548624a0930ad41a850458396093a821c083206b16942fd50338cf61a12818c4950a5d408e143835521691146228875d0ddd407e02f874f20fa403c83f800b041d407600c81fea02f153c2a347478e8e1772809c04f0141402621f8443074a070a7ffc2e100a208127fdd08f0e913fbe1f98fe995a201ba3e6c05d09ba1f347cd81309f5f196432a82049f4f16cc3024fa3806a10041f98ad100d93e5e02180a09f2303e46024f8d8afa12842a04f7f833e03e40b04f7b8a763d7a7bcc0e51ee701247bc4f718b9e0f941f484130a9a13327acc4a10a9615cc2a04f5181e6065c0bb81609e9f080410182bd05c9369e06a803b089a02326d1c16102ca03fc2a04d9b808e106403b4d8f81ce363c8384d97806601ba639c5bb18e536566ca846f08f23d3a6cacf5908da3d426c9c5bd0ca5363e1ca80e7207e0604025826b014234d46c5c5591b0f195c3424d838ab61a126c0d0f707e135f62aa845e82530bdc09486db041935e60cd90709aef0a041574d71838e443c80b820c9adf0ae41714d6d98e209726b4c02f081611340368d67a1ce022a6b1c40f00da354635b876b091d35360c186849a93069c09b4d4580323e0269fc0c7037134de1b980cc9a0f06a46834d35823a049407a82e29a63144c24c87269a5f0e6c1f84d2b8c2e0332693c4d50271347e38087bb0c19345e65b83e69a270c5c18786529a0f0a3c7c64d038d46053267fc44d011533ee014820499ef02fc05e838299e700a41f24ce78f261b2c35690f719cd33be2e5820299d3073c1014ce780de001c1f84ce189ba04c266fc4b10215183e3c7860e99b3138c09e4cd5a13a01ba656c0d7081e32b2669c39b07e5333e1478384998b173c1f347dd8fba1ad265dc1850d0932de1d483a70ca532be0c78792995b11c42454c9b808a3e02191c3230271279e358806a8fbf011c7c047dd8e2a0a62191c67506390c6e18d864506451f6e10887d9a0f20fca360c07f0d811ce602f8738871b017c1c646fb81b61bea0a4c47302911a9603086a48fa7036464d457188fa15c237ac2770de91f3623a906e8f9701fc87447c980a23e9a3e3c67f1f5d1f0e23690ba8f8301fc88947bf82863dc23dec67d1f2101be02d806e80d7016c035406d80b601b2038c05b00e1052e040814a841b017c106408d80fe0232047c07f011d0536040814c829f02040a743f380c20fca044c07f01111096041842487e301841f843f980c20fe21fbc06107ed084e02f8212841f017c107421180be0842098c05d026104ae02e812a825b0174096412f80ba04ba211c0830845022e03f808a884f020c21347b780ca418a3d8c7d30f8d1e9e3e987a68f371f4c3cd47078fba1c1a34fc7cd0d3d1dee3e6877a8da31f3436847938fb2279a3aac7d90f6d1cfe3ec87548e671cfc39947238e7e1c8a386c73f0e191bce39f86f28f0f1e4c3c347758f261dd23afc7930ebd1bc63c986f08f571f043d8475d8f821d723a9c7c10ea51e763e0879c8d4f1f7c35347a38fbe1eaa39ec7df0f4516a639e85a88f771cf43df47918e7a1e423b5c73d0ed51d1639e87448f1f1e3c3de478b8f761e2a3bec7bb0ef91a763ed869c8e871f6c3a146f78fb61bda319c7cb0c651e563e486328d4f1f0c31945a98f2a16a200ac6a700291a7e34f80148d3b1a7400a4ca581de01748264c9380ce4312173c65905cd0ba632c82e88433019c10c421d80ce087210dc0670435087e033821e86b319fc1ac44cd8cae13322a1c67d0a85151633e85448a8f) (ReplayFast.packedGroup 6 0x4b4e1448624a5a3065c0b052cf8cba198c54452cd8a0e13e455952bf8a0a141c54f52858d1a2a6293ac1970375335606c8cd4a3ab19fc8ea4f7180aa3dc21fac0d907e949ae071807a8dc308b437051d980fe476292dc0db0539456602f9158a2af11bc8ab512f81b244ba3e6c1930f9904a613b81288df711c437d414981b205228c5c1972315491e0769246a47f00e491f4ec3845a3b0a8e9c18f23a546b62a791aca36b195c8da515f88f6457a67fc0d519fd45461409150a2c706748b14d7981be35e26b4c0d51ad115c60ca85708f9700bc3e551998aa6466290fc551257d484e02a9284a27711ac93a502d8346487a675c1a324b5338e2ae921299af066409c4ccf8352333a3e0c55122751ef606887c08287050c3de47eb8102020c6728ce321b2335c8168ceb0c8e18fc3f550938cfa19fc0b380270cf605940648443034201ca7e0c67b01860194011867d018a110c033909300e514ee0d1853a9ef717849354f6983463dea422c5ff1f81210e1428f68904f210c4138845257a1cbc82152cba5764b1405152c9887e10f424d92c7874a1342835c43f087a00a41d5906b04a54b1600d801d2587093c065843ca583175c8f852bf82b6151295ec08120914aee05f80c1049e00a421e500b8906402a95cc0df01451fae2eb85e90fd54ade13084530ec31c343b052b583d20982959c5170b3d4ac60e48218a09f413c3da52af85820c72956c79b0b854aae8d48c76a553144c26552a783c608e488e87990e054a96012801904094a8e0e4821ca543035c8f8529f87220d1294ec39524dd4a6e15d8358a3e33fbc8f85299838e0894106529789064a560d48586a52701440915291877a44e2947c107077a329a946c553099930a633586610cce30a2945c2650f8d4a2647183371159275e1de83bb13ad2ed65ea83bd176914ee07f853aa50f071c13b820c9f2f03747cb528584ca4a0e2e792818396080a93fc49b0a8549f60d18124a4f7035423886c0a4f316dc015527791a222ec1968948a4eb0e742238422a4e741642bc81389f7707447dd524d84ee0bbc1c64ebd9d7a08ac92651f581c647d2838c19901be41c290fc47f243d49c62dc84310c09462e0bd918b02c549be07381b924960702936c0f105fe04da935c6410c72191c3268fe304fe086a934c04f013d40ae04080ef031640aa933c0e523e9479e2eb91e6a4cb156426852638c7618d427a526187fa384a92fc1790141497624a84b2a3e7071c8f9525b8a7a058a92cc1ff0ba1495e176837ca4ab190c3288324a4a7312c342525183261374095524f8a9e118a926c2271d89492e2ab8684a493156c8485247806e05b408552458c9a1342921c5230a42156424c84d09b8f0ff46e352419bbe37741fe8de0a47f0964046523d8b3a1a1291dc5cf05d148e661986849cf71ddc39182d88f2336dc73d84051cf915be36f87910add48de328864509e948d606b822b04e21e4c69186ad000601aa919c4051e6148c62078f28a45f102c6b9522d83d248ae16c9229a32a171a6b8c2271ae147ce11191f2a44f008c00b86570caa0f9a646cc8d18b5212632a8f6a908f211c3468848a44b19e435387cea447193432084f0a44319647b5521f8a7a161a890c27722411fbe3f6868d0fdd487638d82d8a4371564848521988023c8a90bc6550d0948562198604a42702742335211873e108a8aec18b22b9483e2a68684a41b130c342520b9e3e37d27f7c013000a3fba1e1c03500da0f0c3a186aea413168c2e04f1f880a102c78f52078a9e45d2902c6ad205e0fc27d1c76b09153a5e26d8e969dbf0e6c7d14ebd9d7a08c476f52038446089c6f65201a1ea447236dc2b303ce168c88e866d202104c610986db026147fe2628684a3fb099415751fb8aa21a128fcd181217d3b0e11582271d8547de87582e2a3eb106403d43f58d661d3420283f4a3e709c439c51f18d4a083a8f7c25523db0b041ac51eb87360ffc1f851e9838e479e13c820ea3cb156c2654cd5891233543b351c5808647128f1c0c9018207028f0c0c1017e18828efc45923bb0e9421d51db81da05b40a651d984ea034c83f453b8a7605a28ebcfe30431475604f8f6b0145474e293814e86db065413d836ca3a3062c0778130a39f037c0bc809ea39b128c8e5c3ad0ca5472607a801b057a046a8e3c1910261471606e80769a3f347c10751c387be01442e851c18a2a167a3c2c7ab0f0946fe3d18718a37b1c8c3eb8678a37722d44378107121d1e0e15b81450f0546e60438fd2a36f19fc34251b5893246ce33a8652a30b16942e046298c5218ac8c251b1877217028d7c19b224d46b62198464a3571d7c3cf51a98cea13aa883c5a5220e17d28d3c2bf02220ba27e9c1751fa612da464c0191191469602780a6a347376c77284011dcd46862d285c321eb43d43d0519f805e1b0271bc1e30b8d1d1e10587469c67467c71b84471c65467e224844b1d5146761de86338c661dd4259519b8aba118a8ccc5170995465e2e191958f3a1c7a8c9c2b305a5464633884f0a31f154c2889090a31b429412e518b8a9606ea8c4c71b2171461e2d284210bf5461625a918385a646063918776a2ff125c7b0517d8bbe194a397c7ab0e5d45ee3ce85c0a2f3078c88e51778b4a170a392c72b0e4945d632c8684a2e700bc03690e70f8145c6142916f83a2)) (q (ReplayFast.packedGroup 6 0x1fcc47482a925ca10f4013801d074a048c4ad8c1f18562b1c5dc8993077a1a3c0838ca70fca305a4adc6930d1a30646108ac91776265494787e48fe708f402c8171083a1fcc2a587e50c76150c0a0815d10362a5c409882712b626264cb869112dd256e083895b16d640d41de87af0ee241ec25c495b820e1a446118835a06a1ed4414c6f302dd209e5a986911779206e15492e5036e440c21e48138d1a1a545aa85f916d91fce120823d00b205c43b682a925ca10f4013801d074a048c3f987f91026041c40bc9970d1e2622409c43d074a1db420e8813181a2eb460d85a5206a0ef43d78e8d0d121a1c7428e8f06a636841aa83ab0cfe150c899868316160acc33487b109262f9c33891cc90271a3c6118bbd206a0ef43d78e8d0ee2164425c47f995961a3c55d47f3848208f420e86930d1a2af45d7898b181e0ef40839035194e1ebc8db871d0a6e3a048998b0c8fcb152c8db47e383ce4472375c3bd1f651a5e4ac895b0bf30ef4977453f8cfe0b0488f41718aa2030e0ad90c880b317e406185f90a9e19f490b80590fc61bac2fc81710fca1a5c29f88268d2f1a5c34788308fcb1f8c2fc854f085619f434282a90c76150c8cf92e282e3020403f87f3102e05c482147e38bf2153c215842f00b208f412092270a7e057c0ae8813019a1f9434787e28dd7020403f881b0ff220d441481730dd64af23bfc77f206114fe29f9226a5574aac27952c78056046c963532d8ace2f7a995c019003a058c0648442a0cb15641ed9064a2231ebc3cd9184a1b703cc08d405980b217e62fc855d013a4cac888932902d2436c0c3532ba63e20545b1c55d0cfe1a1432a809d083a4c7c3b6900919c6167c21483b1082613dc1f38053030e05047e78b6196c61a443468b6096c72d8c34a8c089cf73f441a845f98bf2444498b8e7b0c4a0aac0dc4e7ba62e41322fcc5f925f2205673d8691102939ee5ad869517b92da606481368bf319fc20e92f9152e1db42aa86850b3e195427b88e90bf21a4434a8c0918462da44cb45f99cf61a344b78b61020e17e273dc97116c62db45b4c107092a39ec81a476d8eda2d9e34986950d1a2da23b6c76d0d221a5c60d476d96ea1a3c5b345f9892a12d43b9876d0f563f342fc86870a512a5e54b92858d2a4a1254bcacb0d222a5a86dd129024209b400d90daa653009401382550196110a888c0c701924442993c01d04094c9608182d2818b0f44671402380460312991c4a300554c7e98f904ca6430504818531f8902110c1d28ce2a63b19fc90b40c5818a110a98dc3ad08854c663ba879ea62f12041449110a62b115c3425313863e4c460cf80f902c54c3e3e8871b0ede0b4c31884b4a2670dbc8f74e7ba26612d23d3ce7b0969176e3d787710f4e12dc25a83ff0bb545268a48db6a61b1c7416c530b866a0ca44de53099f02106a360c0d50d814c1e08388749f173e2c329530580560b24981c4a50ca53f3e24a90311f9e12ca977c5a525de1702980c68d12e14bfe2528133215d4bf606d81eca5f73c946fc477f8efe05ca97cc23d05524b942218023004e007497492f904da0aa41208c8504094be615492e50cfe025422d80cd0d0a0dcc31e8358a5d3065c0b152e58902189202cc0c300b14b36143905882ab0a9c13640c38186153c96640c3885e10ac972809d02b205549748255018609f4136805519c53f668248fd921714bbe88285faa5d300840e58cbf04d94b962a7815b259b3db42a14a93a59a2af43488a92a5bb18ec342405980b2489a061c255018600aa396c72d056e1ec2913c54f2193150c31d90fe9d0701542334e81865a464a637c3dd16cb07ec2e840598a7e01623face771d061a2c740453f88561fd429f854f02ba09040af842f0372204e05d8095102514fe33e854f0d0a18d429f842b036e4b9403284f50552167c637851e9033065c0dc47f5a33e065c0b08025003e095463d92d280b30164977854f0cfa1fd490b842b233e4b742a7867d083a4ba423383b1244e4264865919f0282111412b86851f02206486491bb0b4a17ec3d787b50f361ccc89c81e7059a0d444e348478d2a2d923fac24102be0164977854f085610bc233884725ca1fd4015481998d6326402f8818a5ef44142e152f5865a2ba2979c32d067221ea978ce7b097120563468b5880b301648cf8814a5c31a345b652cd8d2e1a3c54c52278036006412a80c702c1467e05f80bd04aa00940b0509981e6048a647c50509f223ca642c625051217ac31048158856016440a4c818a02242263cc197037d31be31285ed1b412056970827d25c50166977853f0a9e10ac217867d04ae057c1ab835504821a1402c92e5102700ac23387f580aa0aac13640598c6a107400b806500ce048c19284f500ce01940318059088a119c1d8922707f6204c40a88190fea041c34988368feb019c03280630f961fd46268c4105ee30d240cccab1952328c64c8c3108de03540ca8277233d20566408c2d18d632146458c8f18de31e40ca80d908f203ac26e82771a45204e32a8811102a4b3440c88130b4a17ec24990990f5d4bbe04a9274a5db2f2c3468bcca5d71a344c552e995764b9e3468abca5cb08f40ae80cca5c7189414492e184aa008496fc19701994b7614391530342007c06641718f6a1bcc0b852db8c620b4a96cc8b925af1a3445d52d584aa) (q (ReplayFast.packedGroup 6 0x14243d34a6f8d261a34538841d181e16940f490f5181e29c40f4881107762e44083816b1d0217b49479171182a4cac84c82011cba39c42eb8e6692df041c5b0876d092a15542cf84f7096a1ddc3798175010a1c74804496d887e11040658029049d204e0b8841d00b210fc220848125ca0eb41d2904d04ca1744409485990b2032c06492e507263f240b18025049d213606f809e906f05c496b883700b2213454b816b09021fe442cc443003a40240db809e909b21342df820115961fe451789ab0aaa078c8db8d0d0d0e3442426c7f9157e155498e483782d605c421f84410196032424092e5004e058c41b883b8e3a0e4c7e44837a09a2a5a419c5550b3d206e8c184b89023041c5649138901f206c3cf4809877a46123f2c1e713411dc61de85c08beb16940f490e882e305c42a7931d0ee205c421587e5132e20541c4883b10222024419868d03d22f6420e85a522ee1e5c3d185f50c0e18943468837101e2d62419c833209e2d5a404c809209e28fa408c811209e2a3a41dc41d15622f6c41d8a5f17a62d6c40781e90b4a43d4312483585660b423fec67306411dc60b8854f263a1dc23fbc4a123511dc60b8854f085610bc3f287710186205c2cf884d0fee1ff44aa883512b91ff640b8bbd0d1a06dc0d787fd15e521360b8854f0ee2030c3488874902f17e440b483583d2264c20e85a522ee1e5c3d087a30e1a17d430386250522098c042846708260f9c00b880f12dd20a60738d3f055d207e3cb87a30b291fde4b687f7209d203e0d78fc68ee305c421587e5103e041c3b890d7109a29ec0f4880f0a9e2c5c8db82b30c762b1c16b480fa18621646158b730d1e4a3c5378c1690173eec95747af823e325a3b8c7e502e2207c083854f0856203c42687af106a202c0f488290b3e13dc82884b9096a0ec4248863108ce150c16b80850ee120a62d2810722061a3c4148b0aa20716944148b1a90172104405904f149120d63488a7f03d220d42cf84f72616440a41ac3890ed91ebe083841d20f620d40f487af2265467e2d29196a2671db42cf84f720a212e425a83bb09262d3428a8b5ca0a31dcc3bb879d0de6414489c5103820e0b64978872107621bc4233808502e91ebe8db836f0c6a3eec81a92af0f5e0c9c9864835820e29249478141106941ee348894890a70cd4513484d8856214c6068b6b109a413a429c6911279203e083842b0d2a1a343498853101e41ec0f48e80a1eb181c874d2f70be93a062d28107232e3a0416c8339137941ee2a78a35236e3a0431d8ac78e42150c3789226901f1694349868d0d2a10ac40781e9255a10743d79034901f292c4078ac714e1214e5b68853209e303a828c17507620214233481f885622e43468693152e207c55e904f836e06bc579c0cd1f8e4b4a563d28f14df06dc0ae8c7b25a60332536c2b3065207a41684a6b88a646ac2e24a578f3a4612529c291145b181c3124a2b809a029a4cec32d21ea4a424bfc3ab2395210653f868f14dd20a6159919705ad1dc60a090510e411d7e014801d20f51c7606580c1226516562d386090be9113e34992e683b31a345604171889e07642ca817112fd165634681711301076622787e52206076420e85950e3a2f6420e8bd1206a1ed43868a5d174207a404382608e3b10743f2910303b2113c557859588a2165434bc68d17b516563468ba314be413c5e944518d1a2ac2227c7e52206076420e844f02e211444c9817112ba25dc4c691cd12a911460b8844f0fca440c0ec84510d1a2652228c41d08a216542a585510bf31a4c9754595a36e18ec2a1815b0d1a255c4bc91cd131d114622885510d2d11468db863b0a86056c34b444fa33e1f9488181d9258a4b2c95d841d02d6048c2fc8a2b020e113c38e854b0a6e1144947875f077a16543478a6d03d2021c95b459594fa165404390e90e3d1d7e5d5868f17751c768db8a7b145a2ee22caca7d10822c62227c107083a20a42a58537251e114481a87af0f661c743cd87710ebe294c1de9291089e12e40f381e90b2a2672529ca570d1e2bcc4208a5294af295c57b884183d20acc16b4451883a2b1c228868f108229ac0438e2f0d121a1c7118e3106e20dcc866c481019911468668a75010e38bc2c9845102e93036611868f18192b1e5d4868f176520a68db8ac70c7640d42a187b5028220a2563d1b714e62ec4516c08718d528ae563841d145e2afc5158aa88bf34b2c20e85f9020e4964349868d14fa2eec5168c18a51f0b041b78358a4b3041c349868d219a40d43d787b50f361bcc92c854b14e22ebc0f49290a4b346dc31d8543244f05040b750cd94ea303c5d98a2d8a96021c63591b68bf343342fc868d15562b04515c087077a0fae1f590348bf328b42fc8a2aa39b16941de903503d244142e2519f8fca467a827c1e9010e413c81a519fa576467c21e8029049e09f4969519f819644ce15792e4a207009401392c283b34b140ec802920f70eb41d2925883b310f47c981d903963a3e2e88e858bde0f8a653c04d014126264c48bbd8d2a4c02564c79f0f421c8c3ba8ac905ad2eb619b92f4959318c425b481b8eea12e23f2c0590fca08f440a82a925ca10f41d589970a96150c0ae881a932f4bb4347869317b91fce3478c168fcb1fcc32a87e50eda0aa49728c8492b70cac4e948478d26211a3f9c05902e2) (ReplayFast.packedGroup 6 0x2922061d33b02b6030c0108a58a69b0c9c17146678cce19a457f534b9f12008c23f90088187155c0ad80c306b206cc2ba8577224d4d26060858aa68f4cec0ad8a5903660084066842b0aea487a2edc4930bb54d161dd8b76a6870ee471b4993892a264a7b0c495092e2f0a3c2c7851ec126e64dc88b4a683140448e4fc98c623f225b4d28916d14cfe1a18396a4f319c432985b58b6a49e299ec68d126948963319224a6774cb4997c68d265d4ce6682802a94c715b4531532fa65e24d299bc3c909a14cd624c909109a2144c999c05507ca3f36014820290a7214c5ba452da27210843cb8fcd0a594cc62899090a65f1a4c996c93326571a3c4a453198946447a948c3bd25224c6492e5111a2224be2912c2b3065a4892992c4fd12354c86497868f12794c7e8c084b68fcb07a43f2530da6324a42985d3192271055e01281568fcb1f9451853018aca159c48c52f98b4a17da97bc1e904c24bdc8bb51678cfe459c52c52f78e1a1e8297ac1e310f14bbe0f491a08bbb082c2ee52eb890225fc22152e7805212aa971cc9b08354b4e25b931923094b360f48834a59710841de925d0ee61eac81a52c3996e0f9253bc5a314ed4afe1de925d25774c642e34d3f97fa1a3469f51cf803600948e752b9868a0b9295bc04b02414ab62518f6ea51311fc21f52598946194a3a4d0150e91489e08981fd05d1475621e801d239f048485845f5856607842fa51cd8336442e8858358a39711fc21e4fb5876e3ed28c1c1cb213142c695c8186991f006c01483e2979b02141304bcb879617425dfc55d01320f742334abb979a142c5bf4aad8ce2161c54ec4830bd12a6e54d8a9f157614145574a9b953a4afc2858a9a953b2a742848aac971f4a2447c48ab926623e42828914866b0cd44474329865222a4455833111712dee5bd8c8f219e24525bdcb7b21622e3a5bdcbbf1796140c5bd50b189fa14245c1495b91f61a3447c4329a1620ca44ad4b8f971e13ec5f351338cba198c32f8b14a20704e418d50f595320cec4d650e9858e0d62867c5010a1623ca0abc15714b1430e47b850312350b1e16382c900552da621f8b6909e90ca619b8329119d256e4ad8aeaa1630cb419b88bea13309f41275051865a232a797c6550cfe0b1c2d886529e4f156c98e4e4f9e5e3c9c2258e4ea09f1244318932509a13f260f082d09f5b031c0d48fc89eab0504297480b86de202a7a6c3a50881384e7a68f550802384a740c565265934fe5fd868f18113446013801d0235341633985b70ca530ae2b6856517cd2a3e3268643185529667d6835880472a3c0118d0518262962686c663237a0b424dcc32d067226e2682c0230cae19fc88a876c985708542f44c178192058a579c0c915e5304e32b8559236d30362b68be4977b0ec42684b638d1a257a5accb55010e292a5abc6710ca52bce06081b8958f465c16c4a8f8046153432b91b692db153424d883b80aa01442684171887e1104240904d0ebd008e4b6802302e22a3c563883b132d2b1e98f92f8951f25b40b88a59887e110406584810052295e826824e9327125c52c496d8046205242cc3bd102120de2498be0903f08642f445918d26303a011c5910046207c41b88e90d1a06d44c94837932a06d4474481f804616522fac32b05a1016633f8f6a804716440b880230caa01643af844308821c748db883b0aba205a02cc171103e0164154876c804716440b888370bea008c06580c125ca0abc41dc1b510b117d640b896d0aba17d2343cb9b0d1e2e3a2fac67f0d0a1fe43b6841d0bea181c31282011076210460681e91a1a1a1c682483b854a19fc342841d0d1a1a4c6078bfd142629c40f4833922ee33d43cb838f1f9a4c847e445f5907621042fa8c0c90771a343498c0f0bea29c2343c5930d0e306a3fcc44f0ff120de2c8817100b20aa45b0876d092a26242ab859f09ee2d8c41b88270bb6308c3488b6a906f1a3434a8b6d0bb62d5202cc17125ca016421f481f8caa46dc2aa843f08824b941d683a5102709942e840238046110c804801d01be47548e7809f0c7a4b341ac47f380aa0f9a3d3c3bd219d176e1de8a570ee612ca2cad0b10d1a1fca2c8c1710b22176c2ca816b0f4e1a343478859182d1e9e2c881710bb616540b58c2b0d26216460c45db82e2016421f8481209a1656474859182d605c420e8837020e1e9c409883b10b216443af844325ca17ac14885ef1082207c3478c1317f62e3c2d386090cca165424a85da903f302460d8a27173612540f08505096a1dcc384825c8b2305c40b58813107621643d388370b2210743478841181a07a440883bb171e16942f68c13103e170a2c8c17102d6204c41d88590f4e20dc083841d181221046068c1b03d216942e184950f2e1e7c7e687750a52164425a483b902605c441d875f0e3a110a41dc83b10261e9c41b8a8f0d221db42aa810716d629240f49132951f20ec40987a7106e05c40838b610eda308c53f84950aaa07a42cf84f720a212d241dc81302d605c421f844101960324972802702c620ea537c0c101960aba4b7c08702e9204e3d3883702e2016421f844109024b941d683a5209a09942e8896f0d22209c4e9881316d525be4138a271846204e1de81e710211e9e41b810702d605c43468693102625b44b7885914e22ff424a8a6f0bde284c5c881e10672))))) (q (q (q (ReplayFast.packedGroup 6 0x19540d5855b0d0a19f433d8647153642140b88073238a30fc1c883930302312c69d8c33059e26b434689aa953719540d5855b0d0a19240c085cf09a106ae0c281aa91071a4c49a44ed867222420d5c1ab26ea27948e286550d0a30fc0da91c50a46318c54d82cf030230ca0d5c18513ca06d44f286550d0a19f433d804d26ea47140d5817100e6037c05182a926da311c0c085eb0b9e148c619916518a6318c62184b10452220a0d5c9e50caa1a140269375064e471404e81ff004a00a40e4852318c62dec0d583930cfa18fc3249370835719f4325863f0cf6192418e8073035604dc7c784eca6eb2794879818526dd4dce070934ea6e3189494b84ea9157141434688aaa6df471432a86850c8e312c2e890fd26d54db6147904ca6d70e4403953699aa601ca956c3ab08754606190831d034a04e279bc65526be19549ab92ac93cb46044f24f059bf23c141158eec93cb279432a8f370eda4da4925867b0c8e17440fa8252a6d30cd49b45349817a4d229b4c76d238a1954925834718954d9e145821aa6cb0a3c310415182a20664080515d89ba45729b1cb4b06ba2c6a9b0d07903964d529afc2b923653d8619d889086470c8c18d4f0d9bd63c242008f0c9e6f27942f58655013a4d7c3b68557249619ec323867d0ba21104135934b0c4905662a8815897933c6479a868b1e6d05662548159179234de8e585469793154469b8543087a05647c948379ec220dc5e4535f93ca16bc13485d0a6bb4b9421f49dd8d1e27724f2c9e5230319548c0535b8bae287a8c0c67f230127962f589e495d719cc985865295af2b5c57550cf806201b24dfca9921722ca24d8c9bd139e0d744ea49af937e26bc4d84de584a64d5483c4dcf9bca373c7618ebaa187433c861535983c242e2686c32101fa194a26fc4df09c2073a4f2d1c51a1a013c4f280e1014611646468848a6af19d498153558c3209328eac10d00552796686865523aa43f41d2845913ca03046a98d82a6a70d141715351857a0afc0155301879a4c02985c2c3261547568ea8624a69f478431251d59a1a4754027865523c2028c2ae934ba43e1a129a2c4a11a6d475668686550cf641e430c8f6b23a90cd6429868d066948963488a48a3ab0934014804f23a9299e5388a690ac6299a6f2d2251bc94c2e162802a937f0d841b289bea46b0a3410d521f9fce01ca87fc05f2469343604e86551a1a487c87e83a50ab643fc2205301822e49ca965c20b1dc52bae593836515d5487e027809d243e471432a91670c4a32343424be18ace2f82948c2eb05d20ae41a25273a34e0ba415e802aa44b08c41118ddaa43f343432a82891b42095406484810052419c03991d59b060f8a89ec675094a0b143294abb8ab63d74015810f09991416282913d1575460634291678aae1db287acb3921722ac25eec09d2335214e4768bdd10a62b2a5eec33721e92b3e1af8361159d14165cd8bdd0a0a306a89ec5090a0e2e42885c35d11c1440e98089250ada246a83ac92d0ac6248a6f2cedd1d863792836c6770ca540d602983e302420ae465b433591720cd44754b1d91d6233c197888e86630cc419d887a95bb2c741b28adc95af0d841af8ad69f5b04d48574ea981ea03dc32946678cba199a752c19b0705370e2ae84649a6f15442a04d0d96e61db2603c34722052eb632f8bf096e7195448c437186e234da48cc67b2495055e48584fd1231030e99d81b50aee13dc99d855716e60b040ab80c300b2167c31a81b3035a2d840bc8a5906b23eec12380211a0e49cc31291610641030e16080c289f713ec48a4b5196a23e225b9c57709ee4cec2ab80590b3e18f40d680c3221605e45b0c46316a340242148f8e921314244844ae9913213f444d44fb91f213ec4904ae1a4520b4256dc68d11a12a567548dc3080a3a92548c8cf0656223a546c4f11a9213aa540c5a52361056e0ad8546948f435420d45fb883a17ea521c0bf017a0e12519c68d133b1a5447645778aee1f0632b933b0bb719fc9254577a67606d42bb85db05760b0452385db05820aec31e82b10aee169440a869500b21f04540899d092a2dcc5198adb03d24a424ceca4315c22d440f4899c95032a445408a8d092a198c8ce47c18c7a016483645db91d215dc34a85770bb61a3452545db8aee20542ed80c32676155c3468b61152e1f040f480592696459c1d883bb08be2d3c01190351f5a41d22edc6950cb201642ed87c18d1a2d849658b548bb74cec3e0868d16be176c5aa4a478d2a2a545238ae903d22eb41598d0c96e716949124a6d8fa219e22bbc57725ee29b253dc3bd268929b631e805905820aec836913d152e29b45b0921f03d2459c1de882694db29ec5dc8c07162e2dcc1de8a6ca0db0aec16486512676155c0ad906d0a8e15d48ea4a6d94da460492e47c18ae61f0297bc1b52675487e524869114fd473e5cd86911699459e985925ca06b4cec28a8d0902f21f1a2bbd33b25ee06d440a857716c223a496588268aef23a40ad85772216459c81a8814a2cf4cec2ab815b239e296281ac15b06b20a1c52c802100361f1c32c82e3060a459c248933b0aae056c8588103096a1dcc3d59035083a487c2ba9058a0d7078c5134577a676155c064857720d6487a97bd33b036a4bda7d6c1531f594bde474933b0cfe252491080c32696021454b869125ee) (ReplayFast.packedGroup 6 0x1caa03d18f0aa61444a02c0530995500e1b282b706953e9612c80d31f4950062ad84d0a55312649544b258c2a3e9a573cb71164a0d9457352c188f64b029ffc28904a94e06336820b27014ff62ac84d28fb3389470e8e2708f6071c1cd83ff0fb14fae01993eaa7f700cc03653f9a03a046a6c3c5531b0d4fde346893c825703bc09553f5a2d209329f9c47f23b94fc63468874a7df074441f510d8d1a281214bd10d052d4fb62f08652a7d708c403553e9a12630ea9f3c2770f254f9626d850ca7c700bc03653e1810e22929efc16127b700649ed434d856e0d329eec1a70279400e13a900324b54f6e01383e48e8b1d1435f53d983a24f5e1428218a06b03e481a53d5808a3ea29e9c04502414f4600c8076a79f080412893cd85720cf402882e4a79700340098738a7933dec4fb85d0a78f0e948e553c588fa184a9e1c433202d4f06078813aa77f0a3410f53bd834a04f29ddc5750b3d4ee608391928fbb035c3ee806ea76f11ac245420780aa081a959c55325654ed608b8fdc875b19342a18547075a472a9d9c47f08752ba657488a4964f196459353b186ea0e5a9d7c55908cd4eb67ae84caa7574b9430b8604a753129427853a7867a3f729d2c33d1add4e8e3d592f8a74332fc671809d07a609b40e5802aa40f19f4903539f9f1e13aa9cec05526993f467e8852aa737019487480f900554a8613892a0a04f036c2454ccb8336409a0bec17d02c51c5e02d8cca8533036c14c848b0ed61c5a9ccc47923d54e5e23684db23d54e5614280cca72711cc1cf83f0a72303e467546cf80621b3a670c19319c14e3e1cd83ff09620f0293fc54d24fd4e3617b8f18a717035c03753898c0210f23c6c6ff0f194e1e15a86a6a7030adc1ae82faa6af1eb497c534ba48a17420a3c1c7028e4a1a1fac46d07e9496e13a925a859f15841674dc3813a370a0adc55102b54c5e3009316a47f034c91f4d79872235e238ec54b0e3944262a69108a60303c466b5141805245023ecc5d70fb2479a153c40b006a01b2150c2a705420332913c0531f620472912c04500ed466e3cc85c6a2cf125c0a2852aa203041c85f4fc180a60f8a7c4c2bf05c92eb6141914c82ab09b415082548127024c0aa4a4b908617a24b0c13309e122f698593569093190c322810081bb037405146c1892a12da14ac35f117906ae0d4838282ff06ac97b8295109207e42f5826d22e20aac0bf855d244a0f7403b8f8903f209b42ae937b088a095c86e919b004a292c31180c908d210ac23f922102d2419c6338c3f12c241dc6178c5f1876063c01c86c082ff06ac14a884903f205fc5d6916726f63f0488083df260105fe14a884903f24bdc32a82bb190e090491382e9021a46dc1a2817f0b5e49663f7802a909306ac424855b24b20f642335259a5ee0cd492c829525ee06ac32a934b175a07ec1a3938124964d8e03a8c4aa6970a5442481ab0ab60f3432a85cf04da1a149bd8f790cfa110464652599e4e2122585c5651615212697b83351091494e30a861d04a9212614a92f703560d1c92c855d24a607ec03a8c4b1091494e32a826d055601ec9295259a5ee0d1c14a81ab0caa459c7c48fc103f601d49294c2b832e05a25fdc05302412f866158be117f5489632a91b717592dd69b18b74a39b3b8c1138df0a37f10fc0394fc1975a19542e48d3b21be1a127c4d167263935b62d88d3a9853128c1d74bad84da174415185b10b5a09525b9c67524b12dbe6148bac969722443478888852b06ac97b8295064e2d2c9c08655249619ec325867d1f82489c17282e3021a07d41048073270e4d340e1487d90fa0ccc45f4b61a39a4a6a5a5d2f7066a0a52593c2b9223d0a5614a84f722ce4bdc0d58655164e1db4925867b0cfa2d842cf4b27a5ee19543b6924b0cf619f49c38acb841201ca54bd2f7146526fe30c827d0c491c762b9910e852b17ac32a93810bb64bdc0d58b73137e070c7c483cb0e3a354c9108a97052926fe5b986552702459c97b924b0cfa4e1c9a54295937e2dd453f8a2715962d2c14a81e11ada4d6254bc68d244a23a454b869116de2c9c4e985a70c124d648df85f6a70f10fc537935ca7074d74039534b8caa176c9a593830c4926fe34a8b71137e197c8de41e583ca42e25b9cb7327014e161e6849d09a14e0e6bb80730d094e0697b876ca60719c4981537f8b0e40b4789c1a906b13b6e33e937e9caf3b6c72b82591e254dfe98591b294971954342867d1aa610fc1e58466937f2a644ea8a4b03c226fa8d9c4a123654df63af843ca6f719ec90b537984fa09329bbc04900e940d60cf8138860b3c0c72382591d9505fe160855d0ab61a0432a85d105d23ec481a817f060a0d626bbccf71aed459e97b916699ff00ec67f53758396094a276c68d09d94dc615d82e4a6df4a3c1c8929b06854db62c391a8a03b009480e534d874a00aa91dc68f1265431e1d292e5087513b627688baa0a341444594f6d888216bc1d285d09a77006c0148e8e953703ac09549e5855209b20d5c9e5035634ec0da8a9a9b2b0a3c1c34d3b8caa156c08b86850c92192c91d84d0953706ac4f291c50caa2a6c02681f9036206040c2852301461a146318f6d0cf618fc325867d218e2dec17284f107220e546028073004e4b942214a9b835627940c286550d0a4dbc325934c859f11d46ca41ab93ca)) (q (ReplayFast.packedGroup 6 0x62c7118e17062604da3ddcc6d18d60e648e58fd51f1d164e13a846d27e6472c29e85390be638647b8818d0316386c7118e170b2638742eb82231a3d164e18993d883db003413a80db08da018436581ed0ed61eec24785930c1a174c2eb91711c39164e222839f1c520e642f991cb0b2638ba66dc5ff26c9334660280f91c32063494f8e2296db175c1cd847b07f11d2e3a584f4968f178c8be4b239646381c2028f4a96470ff42008e10962b0b8c7ee8b1180a20472573cae7168e0d7458a4ae596222db41ae8b4495a72b4c572836516452b4e1b0835f15a52b56573836106be2b525bac295221623b214ac29511a12b5e56b8b74998729fc538850714bd33063468c1d8d2629c2472d307122d22be98590a6913304d4277c67509dd218644c8861020e224a19bc905115e0cdc4724801a26a3a22155c2ab1d26112c71542ab889a111c71441d58052075469d83e881130aa415594750cb20aa41a38801011247d46ae4089983a200464f80890fda135466b8cb909b6356260ec08919812ed65da8c1c9983195c32c93d299170aa41a342ab84ce0aaa40fd43b1b39200632c82a906691bde1de849325a50aae154881f0dee0aac15482570f9605ac32b8659068e0cd408f880128f520663498a0c900305b440c8cda8def1bdc01986550cae1964154825707f6330464580d11b0a10046ba83e1088a1ef435e909d00d608cc4004cc18dee0aa406c8405103e3304019865900d608cc1a38d589983101420583fb0caa195c12b86af211e1ef422283e11ae532c602a83e88def099437b4c7f81a245ca40fc659068e0cd463f4801868e356a37bc2a90d7f19641a3833519e9048e0258122876b0ed42454151809e195432b8150876b1d943a8842483df014c0914151874a50d2094c447276d022632c82a9068e1964154833528f2022406c8d5a8113007c0948cbf02a251e432c8655254a33d401982ab0552095c013801908d2195431b86570cb2047c6c781c102d631fc2c680891ab61afc3b5848f07f6102c1f38d56825303240a880f101e6336c32c8655254a33d4a3c801f004a0a8c8a88cb90c6a18f418f8d550432346411381c70251054600f80250c6a18f432c863b05560a8c1548347066a51ec37b8101197207bc066815103420c7c6aa821928820bdc68c41ef8dee51e41548659066a0d1c32a92a519ea356c06c80e9004e00640128657054607bc1f383b48def03e40cc82a90d060aac0dc8267030d0ed623486550c4617c41da86f70d5a4fec15384051ae51bde32a85f108d21b543aa86f70ba618e431a881f05da418405986110d1a2004202922e9003195432c8b9313c2079c54f46f78ba635fc76f8d90876b174c66041efa8f200cc23480e9004e006401286550cae0a8c12b83fb00da1ab435786b70daa41043b5848b088a0fa431185ed043607bc6688cc31962175c66041ef83de34946909251088e34cc23f8d2883df1bdc019805b0cae089c0e381ef1b3235cc1de83b510021a726ccd25123ce35fc6d2844708fe3662a3dc659068e0cd464f4d6381b2358aa3cc01905560aa47c09474a8ef434c24554758cb20d1c19a8c48a8e700441f85471834614cc0b24295852a22fa983d307117551be25883ff11e151b657d8b3906ba2d6a59dcb3b16020d745af48e38d22238aa35c0e500f551a622b853127e5519e24c8b56a8cb124c27e84b4a8c70f5495454618a2e4a3222ac08708a9517e2c4945d8a96151aa2dc4990a2213c2a2cc4c707cd515e2508548a48b15641ec92452109515612094538056057c8744b6587be2d92a28c5b103e64212a27cc8726e20144a14544d8d1a2fb2a25c68d154151260da9447a0f623aaa22c0e308ed510e28a85730b3d510632b8659115223140838862a87f0ce44454a878d262a1aa1ec693111150ee2028d88998333246618cc101b23b7aa17c53d0b05504606c80d71a954fc6075812ca7431a344fe4cfb80aa33ec1f351ab88aa46ac2e347a98c5e0b42355c6ab0f511fb632b865927e2245445c8921020e21cc3f6833526574cac0da89328fdb13dc32b89150962196445c810710e64cec32c88b90caa24ec44781e70fda06b43418637285e4e840da9410a743195432b86591aae33d410092a500aa081401483e927420f9a9f8c65925ae4fc432b868d122d50de34688faa7e3141c99e810727e21a340da899c95a32b449c952878d2223aa7d2c2771f4a4a1aa16d42d036650daa1cd0110b8150de34191c101991d0681787409eeb11b47ba9392a86b11641f4543383222a6aa18c0d9054d50be34185790b3d50b631a863b033a066427751c18af247029c7c8b903d224ea881c69117ed00fe01f938ea0eb440c83a8934a007036c801542b8ce60c92a14c2450496080a2eec66d0bb9360e32b8d82a84f079c19582b3234150962f49423061a194a0e9c28b1fe608640e982e2a8470a2c8eb5421875614e4221541f8cae0c7419081a51a1a46d409c4ed586b60d2a6e9cdd3080e3b52679c01b19e5507602580a6a837038c0dd4f0b88163c2aa0cc55907b2132a45ec8bd00552eb62418baca82f120c23f8fa69e27068c789541589424ab217dc20b056e0beaa09d291068d50463428659068d503e0e48ffe852f4fac1188296a81b195c33e920ea817152c2ab8162a75b156c9d640dd80860372a04d369074a) (q (ReplayFast.packedGroup 6 0x3f407d802518da31ac32985b3107f0d6412a46e581fa03ec6368c6b107e0c6432980af0b661b948654ccba60e38aa34fc427069244d205bcc6b18da04bc09e867127d902ae055869f1c6102be012821a815702bc1378025043209d470f827b1c46389c05780b7016602ac13780e9004a0bb41898e170436174c8f58edf20c238947cc92130d6638ac70d840527f520fe01282188dd3474c71446e5858a03e418983588d3f02bc1378025107d02c68ab84a90b1502be70e82771c4609c470f80af003e4542057ce1d04e2387c13b8e2304de332c13c8e31090238a4713839f090638bc00f8e2b04e2387c13b8e23016e02c405780e9004e00641a482c706aa386429391d30dca1ba43618427227617cc712928b1c36071c34f80331ef236a2a20c58f08de358aa1dc12f027150d609c8e16951f0b0c5478d04a82f0644a0b94350d5a40bc36a90610022389c19f87c2a86b4c1ca10c06d080a389aa0bc191000e000c01990611c361b7c4fb90f70ba61f0c713538b84564e2a0e0c47f0c4638c4713846d07f64c1c097812d01ce36a420d8cc70b3638742eb827923e208b40e093ef872a38829dbc12f272b0e3c1c24f718c024782097ce2b025e11bc7b845318ed61222097ce2b260e04bc70e81890332065c0cd85311c2d4c1e06c91eaa5d701b400383f2a24b0ff469745319c463864892827705ee14c294fd16904a947d606b91eb825a36a214bc0d7071609cc14b836704ae0d24421412f825a04bc0cc8e16825f36a49ec812f1ee30674717412f9c4e13740c482ed025e3e641fa8e2a8d37154c268458389ba0fda298c08120ad0036006833f07f10e760738e1e853f11ac1ce8424825b389c2988e3125d647d47168d1f01c63dcc712869b1c3a14c47188f710b0647ac096874f1c2e403c14f82ed253e071c106822325d7188c70f529f8da6386a007c19100ba0bdc098907f2136428c0078212826300240058130a4df385c1898e22a45f11b47134ccf871e333a354c4d509ba1aa28f4c6d522fa0bb4189812f1c2d45f62f28220a2e711c4715515783521804a2f858aa26b17cc12a512380c60394066510b880a38aa2b4c28d03a2180497591ef0ad24ffa815ccb72245409e0338c6d18d64fac0358e1b005a072401a802b196e38927dec38b032238841838e169f23069c09c4f7184de09c413a8e1d27de38c27a5c223038e09c406d8483090238bc714808308da01842c98f4b0e9e41f4807907f041a064c0c782ed1c2e3e4470c4e938b26018470f80db046200cc03786ad205e41047498e1d04e2071c6bf820d1c620bb424184811c5e38a48ad93930326063c26a8e171f7a3862749c5931c3e036c118803300de1adc3b586ad205e0cfc23480db0d3238a42408e3103db07b424747d981c644c46d48593046200cc3aa46a9827e385a096c69b1c3a09c4071806123ea3dcc7168e25073604b471086d31f06386c01681c7044638ac23680db272e40ac3a78e19201e083417682f71c460e441be412d84e208a41798e2b272e1d343a78f99201e04b4007820c8d3714c434d8e308a63181c2988e170fb21aa470f47d99ef2389423d8e9323ea38b48f5874f201e038c362807b1f02386c00d87d904fe17b410d47d998da31ac70e87d904f2175c0e382250426388417b83951c461e2e0cd926e8d53038c7c080e31ee63894749847b00c6011c70d86a91c3a47d403d8e2d07f647ac715907d01b61d9c245848f0556163c717819d08fe4e52354c22316da175c3a7900f23d114c67158e3101c63dcc712839b0d520664749847b18da31ac2c983f10e9a1d3c3c5900f0a62387c93386c5053e38b470d82ed0cea49bc1c983951c46388413d92991c3a0c447bd865309ce38bc0ca868b22ad14c6718847b1d26038c7b98e250736164c1f8907d0ece06648fa80db204e38b424782ab0b1a163c0dd8e2f08fe161c8168531030d3d2e9c98e9389aa47d471684db1e95160e26a8e930b063d2e70b86a983321aa22c1c4d501c6136c26e8e2d1c5e31f420c859b15da160c28d855b21893a4e26a80c9090638bc26b84dd1c5a385c20c81390f73006403a475581b201ba364c0491f05164e202840307fa36a47168c7d1c4915a629b91b68a6b364470e80db0eaa1d8c3dc907d08f6101424781ed067f174c8b841ed880a11ec3e1869907ee07b471485690b2638ba157c6c90c0238c4717847d04fa0abc328826505d23a4c29a8e1b1c3a071c2f982790c1a1ee485191e904260894176833f1c411b2613e82af0ca209941748e930a6a387470d864d0c8609547a580c9090211fc7188e270bd238bc2eb83831c461a2c51082270d9236a27a5c3ab18da31ac21e8fd508853a4e122802308fe508229ace2b22e207449298e3108e2432c2f985d3075631b46358e270d0a14d474980c90876111422b8e2507360ff41f9874f20fa1e3c3b3860d0156122a749c27d22e2432c0e892531c62019c32882af04ca0ba463d9067282e388c717868b10a6504c7104da58446366670d8e2b1b2335fc3698da89b1f175c23d907d21460fcc00991e69aff036c13c822b1a7710149604d1f88da38aa3ddcc6d18d61a122c9c46d0f761ee43aa907d0ec60fcc813839900260e6c22285931c491eee0c4827501b611b430685f30f760fcc83e8767204e123c222858d239640b40138e19031a) (ReplayFast.packedGroup 6 0xe1c1a482c7029e040429286128dc302040578e1d016e385c0c581c11c3e47d405885d323e6386c71380ab01d2426c1c684db045638b4361c0791b510c2e0e08e1f015e387405b8e1705ee0c2a0e0c1c11c6202bc70e80b71c2e062c0408e27015603a40978283199617fc8918da91c561b842368e2122ba415c71782ed05ee333c71145ff838238c405b8e1703160204713805d015611a424084830d9638a47178e2b21ee17fa058c1c11c6202dc70b818b0102389c02e80ab1c3e47d436186cb21ee02c424084831c5238bc71585ff873e13742c983f0816302dc70b8c6b18da04bc0a08849038238c470f82810bfe0bb40578e1d05ee388c0588e2f003e03348fa818b0156020402e86c321de1b8c074812f23c20e1c30083490dd102c600f80cd004e006401291e119b60e1c98280b08d870a040e08e311c4e007c097846908e6033434fcf711c5117fe7138d1f1c3e47d42ff45439c5e38b41b3c48322c50c2e14091f5038238c40578e1d016e385c0c580811c4e0174055801f004a04bc17c90ef0dea0d9c371875109aa13741a48e2f0616095406685f30c0238a41cf8427884e14949a44281874207060578e1d016e385c0c580811c4e11ec2a181c1015e387405b8e170502388c17b8ccb0d3d07066658e2708f602bc70e80b71c2e062c04081c10a87150c70f41c1816e385c0578e1d0d3e0bcc71082f71c4607049db469f9c4e11ec2ff41c19c4e11ec05b8e170316020405580e905da332c82b40af850a07040574613894a4d220e0c1411c4e02dc00f8025025e07041458ccb04320bb41628101095212942ff846908f203349a48e2e8bff02dc70b818b010202ac07490568383332c2e985e10bca17fc7138e3108f602dc70b818b0102017405580e9004e006400f802518da31ac365909b21ee135426e84db1c5e38b43098e1f1926499c7158aeb1b523d7434c851f1c52104c0e04613816e385c2e98e230bca38c42ff805d1c4e11ec0c580ab01024304142878f004a0d9c1a4824d2196095c2f986131c4e11ec05b8e170316020402e80ab06be41521b3ce27016e385c040818b01d202ac84d84db1c5a1374717805d21821bfc87786e306ce052c0b58389100517fe17693d888fb4e5470f40b9817201ba1d1c22b271602e6002820c816f02e405b83a1851238c205bc0b9016e09f470f40b79c4e03e470c80b9074638741458e230742020423e8da900b611ec01280fb01fa17fc05b8e210716400c71540b781f603f40128307016e08722ffcc6d18d608d47108307043a179c9f6447d817202fc6a243a38746369471343a3874203e470c8081074638bc23e8e270a8747d42eb91f31b310e8e8b991f523d60e8402f80f91c320204055907f025e389c2eb8d8f071a101c1768cd91c590e8605c80cb017e03e470c801f031e06347178e231a0e04b48a8828b1c6236a470f8e1d1c4e0bd66bf8e2a8173389c17a8e310742007c09780b9019a1b9470e80ab019e04b489883858b264b046d442f581fa03ec6368c6b0a860e8c05c812f01f20bd471185430c0238a41d0801f019a033c70c80ab01d20c5c1c3838506920e247e38e1f053a1c4437191d31c5e13a4058454381720bd471180fd01f631b46358b4726c90e86713801f025e02e406682f51c461b9470e83a11c62369470f91231b5208b47108303071e290a1d0c6e51c3a188c70f822b23d502e6665846905ea388c3728e1d01f2386405580b9031e38bc241812d1c62389c7158da90bae164c8f8822d1c420c0c66840b988d21b9470e805f01f2386404080ab003231b463580b9218241fc36586e70f1e41f4361830b1c62150c7138e2b0bae0e841cd8e250bfe17cc30645ff81d2009c01282550692053c292931508810e8623480c107e61f0c1d0454381f2386404080ab08d21b9470e805f01721b9c36586c3061638c483f907d018200647148e271c56175c1cf869907e60e866d483fb00ed0c2e23480e9004a120c2408e271c5e38a429391d3073e1a7a17ac6e51c3a017c07c8e19010203ec055802506b6063417a8ccb061611a424184810d96389c7178e290d86149c1cf8c83084d0c2e17a80fd01f631b46358b4705ea03e41ad80fb004a0c2c7148601107d0c2e17a830b1c4e332c07c8e19010202ac0c686e51c3a017c07d80fd05f21b2c361839f0c4204bc6368c6b0be6109c29283a1074717fc32943a189d2162a185c2f5199603e470c8081015606343728e1d00be009c07d80fd05f21b2c361835b004a38bc1858e290a4e20fc2f98427073e389a185c601088610f42a7854285f348bc71542f5999638c407c8e19031a1b9470e805f010202ac89a9173218241fc807907d0616135471385d716da457c1fc8e2507f6004c1d183a104260bbc17c82f526ee1a9c6d487cf080e19e44a0430b81f2386404080ab031a1b9470e805f22e643043c7830b1c5e44ec8abc5d71c4d44ee345835b01f603e40558025278a320e2f9883e86171b9470e805f01f2386404080ab031a45cc83f907d2182403c71385d706163884177924d04264a646d2822d0026386c70f8da907e60fec641430ba7ba1b9470e85d700be03e470c808101560634860900f06b603f407d8019004a31b463582ed0616084c1c68653038e36948f78e1b1c3e16b4a149144a26b04bc89a86710ce604f289ac0f906b6)))) (q (q (ReplayFast.packedGroup 6 0x1c02010ce1f04fe005c067812d1b52003409781370cea0c1c1888e21046a008435690268043389c70f812f001a04dc188827f0cea13546368c6b0042174c2f0802d0ca6139c71740218e6a04b46d4812f001a04dc1838e210626388c1c58273062209fc33a82ed002e033c05f805b18da31ac8b28e1b004238b487d8e2f0422456c1b58e290d1615a47184021825a36a4019823504e60bb400b80ff052e38c40568021226100b623c902f002e04b46d483f7080a44c200bc0171c4d007e01a840b0ea9005e7158017003e3874138812d1b5208ac8fa812f1afe02e4202846d1c620a2406680651c2e04a43f0802c825300340978c6d18d6062c0c98e191c5e1a140bd853302c500b602d9000803f005c00f828d214900860968da9080a11c48fa833f0e2e1ad47de871524b5007e7158017025a36a40978c6d18d6389c236916f0ba617942f385e11c6209d400f8021046208d470d8e210a6a409495883070c22183471182fd1c2e17cc3458653032238bc0a48e2908fe14e47bb4021a3ea04b46d4833f005a001c01a80330f86389470d874f0b9e072438a87370405007e236812d1b5210148fa86ad0d6e40bc3b581ec802f387c00f812f198e38747158e2705ea04b46d486231c6209e41d08227045a386c710812905523f1c1c78021002e0194711820303fe385c17b85eb067a208a094c6231c6238ac0968da904f20e841138e1b04fa47f200fce2705ea31b463584690f76007c1c686231c6238ac1428e1d1ef645c49ec85e70bda17ac0948e2908fe38bc15794250ca6388c17e82b90d16214c7104129825a36a42029307025e1a6483e8767091e04a4245858d1c4a11141f0855b037d0a160968da904f20a141d0c12d1b524c1c69d438d8552007e17a8469025a36a43118a6f1c6238ac9838405071a1a947f791e71c3a0e1470d8033225e0cfc356902f0d3238a423f801f1c5d0e360968da914de0e3470e83851c3608cc9f7438d825a36a411693ee870b27dc7f885eb279d0d9e2f589f6803f137400f8e16867f10143aa430b881e163c6a8875485eb0cfc70e862322ae38c2141cfe3043509fe006943a842711b41fe8cd28173389c70e80b91c36084c7188d7f23d502e61388061260e11a4060800d025e36447188481090638a47178083073e164c13f90c10f2641fc80786ad20fa0fc435484d705da38b405c8d9b1b5109fe006812f0326385c096801f1b524e4c3a790f7201e1adc05780b884270a447a58e931b5108460c9819524dd057e17683070602385ca0b8e2281ff101c05f91651c36057c356902f01fe101c9c9869e82bf00cc067806f027f08c41ce40ff801a04bc26a84db286902de006812f09aa136c70b8313027d02be1768136815716b42e8401f801a04bc693400f84fe389c10d85d30bca38c48b98ccb1dbd00367138d1f1c56007c6658e27025a164c6d4800d21ee1adc038400d9c4e164c0078e31001a38bc0af8483015e3864013939307e238a41cd853d0876389422b87ba803f003c71880ff1c3a0034717801f025a2eb46d4822b1c3d003e1418211001a38bc00f82131c3e057c05b8e1701fe387466580ab1c4e175c0078e23025a45341c98da914de0a1611382651c350a0e7158e2701fe387466580ab025a0e12109ce2701fe387409682f51b5108460af80ff1c3a389c05b8e170156332c1448e310bae003c1438e2282bf332c71380b71c2e136c71684d501fe38740068e2f003e057c0c88e23025a166c1b38da91c6208447158d7f1c3e45341c991e28423032c8b1415f8422388c14384d5050602dc70b80ff1c3a057c1798e2105da08447118e2709b638b402e80ab025e41fc84e8213061611f48f9822b05090c2e07f8e1d015e386405b8e1700ba02ac0128739038e0d5474f837d1c36451412b8389200a387a109c20b07da01c48f5415f816e385c26a80ab01d2057a108c0b71c2e135407f8e1d015603a417b815f8422084c718815f20ad0a163618e1a8427084407f8e1d1c4e02dc70b805d0156175c141907f071a41f48518da50426387c00981c707e6386c71584050d8a36a2141c00d1c5e02bc70c801f025e020c714847f0a7a4d240664211801a38bc0578e19025e032c10880831c5214f42c5421184fa387c07f8e1d016e385c02e80ab20fe428c1d08e270156175c6d2821081ff0a140578e1901fe009c00c801f004a31b4635821904361784575428188fe50ba0e0c58d091104c62e9821a801b389c07480b71c2e070467086df21ee04c470e819309ba02ac665800d213507060988e1d05da00949eb4131816e385c09882f70502388a098ce27038238c42eb80b71c2e064c26e80ab01d2332c098909a85030a0470f827d016e385c09782ed05e64e5471041c18502387c14181c102bf02bc70c8027004a020c0af8e288383332c0e04281a3d647d405b8e170326389c26e80af1c3202ac0138025045602c42eb8e310382020c714828902bf1204300825502be110a0e0c0b71c2e02ac0c98e2709ba03a469140b1a03e4f2c1fc40af9c4e02dc70b805d015602040c580af1c3a070470f80b123ea174c1408e2f09ba11e436590f70b060fe41fd801307361ce4712822b26ee36a2140ce271a3e0c2c71181c11c3e0a0400f812f23ea17fc06680b71c2e062c040814100ba02ac0748027003243bc37186e105da) (ReplayFast.packedGroup 6 0xf92380c53d1f1d1bd61448601208911ee13c847a816f02dc591840708060ffc70240b7816e1bd420684091c151bd67a2840f1c0502de05b8f468dd7482c79446cf8b4613f436746e983964ffa372c58913c91b8e2ad92a88d9f1b3c7d9410b833a042a370c671093213aa36cc5a30bb91b461de86eb0d9f45ec3b940b7816e3d4a25cc1070971175e2e19195051511ee23d85d70fb51b2ea0a86528d8707e494846b58bde05fa358c6b10a062422358c8f109fa23ca355c55909951aa602994588d4b126c8c785110ae64aaa34fc5ab16ad1a6627880f115190a2e15a82d685070c7c190828b05051a2e2d187708c27126484884cb00a60f9401383a9074a13ac27881a7201a04dc93680732369184615c8f368c1b0adc3e2448b88da122a2ffc03b07821d1404545f783d2179e3cc871b0b271ea42e14589839608122c1cd110b7a3f0c00d811a8ad30ad45704017815646b40e5804d04d2005a0afc47f02bd150e0b081670346150227cce331d4d115e22b84f913d514d600d8025023913e64ec8457076e277a23ec0531a2d11d6170912888af275c4ec43f781be02921f9c10725e10f6e07191ae874703b436743a188ea44b21cec33f08da48121c7c051009a061a1c6cfe927250e2e1de92d286fb03dc99142fb85f61aac2ee434b8bee1cbc1a5436b85722c9c99c431581e6058a188c0f325d10c3606f83098096028217cc1e7158d0bd63498bae855f0ce450940af815e43ac17442a78cb24d449b48652852f2b3c56f429597c2306a146c6350c7e1a12142c029049a094c144927084ff009400c820284b7294c11b4213a51e0dbc07c91710649084630c8d2a841f4464381420da6a20ba20f6c3db24c907469e693a482fb0ae417190a703ee04cc015416985724e9419e93a7072e0c74028916a82bf0e9422141498a2a13ca033c067051a433209fc47f229504c60cb941a825f04b4499891509f22482096c12d264a2432096c5071901042e7cf858881ff190c328831e8177031c10d40b985520e5a05bcb2308163832032c06700c902ce15a81e920924ad40b682d6815f0f341ef84c924e502b612d8c7105a101c61e793fc80d71b44085402d82824122010c3b10b8d007e0fb811905d1005e04f80bf1f6e093a009c64f0c820c72007c46f032a1e4a006c28f229d002e22c8f4c801303cc0be4005852a2dd41b0836511a5000e027934c8003000400b812d1b52039c70f827104e638747118005001208c40018e1a800b000400b80e71c3e09cc71182751c6209c470e80b30026385c713802d0d5a47a426a80b709ba150a000c2f90001000e00b80bf0392086c33980bb025a36a40068c6d18d60c041868e21205608d4712800f1c3d000600b80bb025a36a40068c6d18d600040028e1d00060024180830d062a388411a82331c3e386c0e48065001e3892004c017025a36a47f9813f1c35000e001802d0d5a40bc0098e170316386400080051c3a0084004830d062a389c00581d104da3a7a005c017226202fc05d800d18da31ac0e480651c4a04c41094009802e000c0098e1703163864000800d22a606c41be40038002001470e80090026385c00b80cf025a36a402d9039000600cc82b8e1b05da002a004c00d025e31b46358083010238a470c835502d214dc34240058012005c06780211c3e00141c486b1001200b2002c0090002004c70b8017017e04bc00f8005031638641aa8382805b005c89880cf025a36a403885931c4d00160108e1f0012004c70b8017019e04b46d4805b0f2641fc81c90ff0d5a428c0028071041e0fb4713401f8026385c00b80cf025a36a404080ad1c32495c80d4009802e04b46d4822b0739000600080211c3d0006004812d1b520004118822b00d6386c0e48e1c8003005c067812d1b52004c70b8e23032200048908e1c800300240968da9000200cc70d800b8392005c05f82188003004c70b8e23032204b46d4805b002e033c81c80091c46004c70b8017017e0004005801f1c36072c035802d0d5a410405792b11c3902be17b820c80d7005c05f812d1b5208ac10c8e1c805b005c067812d00d636a200fc0090026385c711812d1b5208c400f8e1d05ee1ffa00fd3d90013388c0168e1d003e02bc7128e2b001a07440418e29002e02ec9ce8e1b00120bb40098e170322033c0968da9017203fc70f41298b360a0207fd06120324faa05cc12d1b52057c71082330fcd02be00f800900020bb40098e170322005c067812d1b5238ac205916d00d9007e0098e170322005c06780bf025a36a402d879320fe1ab483e8e2b004202bc70f8e25003e08c470d91651c4e174c10940af8026385c0c8812d1b52016c00b80cf0f261ab417680bb001a31b463580211c3e1b6471082fd0612019470d87d91c4d01960e4902a805b0bb40098e171c46064400b80cf025a36a402d91211ae208ac70d8e1f1c5600b43c990570d5a000ca10402d802e38ac0098e17019e04b46d4800920c2484c7cc8e250d660a9a010c0e7002d004e00b80e71c4e09fc26a802d0d5a40bc0328e1f00423874138812d1b5208ac820800d025e38ac23683f1002602bc1064065825a442c6d4402d801a04bc09b812d1b52387c0108e1d045609fc26a8017019e0bb40168e2f09c638b42038070805b09c40968da90456005c23c91310b260cfc1d180071b02)) (q (ReplayFast.packedGroup 6 0x194a1bcc37906f603327a3c01d1e8d43be172904b16292756346869513a943ae15c8303027203c417250e98a062212830c11920c138d61608e3506b1434e32684f4a19b50142664a118f8614441f28a10a18b248c27e8916a183248c2808934a0af0c7482b8320a14b06dc06650a381e6059a848c2c106de4c4c9475073867a4ed2570c67b15c1418e58a8535026632ba3fbc5730fed41860889258a0b713f44875059a06a0c9282bc3770271412e07883208eab1d548c0504186ee033281cc4a31fa140ae079811ca04f125498f90be9feb066c7fa81baa03f154c80f50258a22284280fc5110b3d2e0e2b385650ada2e0a456c117115a4a3280dc68d20331a545a74b2d8d1a2cb2715c55d1c552c8e59191caa0230adc297500fa6220c92059c5a50165402e1568624816702cc2e150078d2623da801c5532003195c8194785828a125c3c24e7b85664802297c421092e051473d852e9ff7015474d48bd917a1f1a3c2c785230d2306460833310fd3fbe3cb87a325f13cb624c8fd09e4704040f692589e430b6c7e3449f89a2354424f849d03ee07c492c4e4b8bca177ca0f4e49856a4bba225c44b1c9611242238e489c973c842268e4a9c9b073c102444b9c9a3cb42258f229fd330ac0c348ad822e194495c4865915a21927f1c53505d122f60b1831504fe42ea2eec6070bb91fbe3f788bc9fbf1fbc8054fdb8fde4b7a657c7ef195d129e3f784a680571fbc01544a98fde12a2570c7ef15c11c563f7871492171fbc485420d8fde083209fc7ef027d05f63f7817c86fb1fbc1be45b58fde16d27e8c7ef24f102be3f780ae854f1fbc153436b8fde0daa108c7ef0421000e3f780029f8f1fbc8154fc38fde4e72006c7ef001922be3f788ae9f7b1fbca2a4aeb8fde2baa7dbc7ef28a53ece3f790629f371fbca164f7b8fde4eb2150c7ef05412eb63f78bac9eef1fbc9a64edb8fde3b6a308c7ef0c210dc63f7837095771fbc55d4f718fde4d427b7c7ef24e53d763f7930a858f1fbc1634f558fde43a27a9c7ef258d3d2e3f791ae98f71fbc63d4f478fde45027a2c7ef22993cde3f79126997f1fbc65f4edf8fde41ca760c7ef20b1341e3f78d069d5f1fbc7e34ea78fde3dba066c7ef01993a6e3f78f5c9d271e942ee48ad820e22b271ad035063d38ce15b901081c3029407086249c6319648194e2f86064ef26d1cda30a8929b62d2860c8f4f1e9c536432f828a0cba716c32d118138ae04e8dc3030e10747aa4e29964a17c2525c5b31495389e31280891ec509768bb825d0f411ec615b86630f61389621091069c4700949734e21820e07bc0004e1f87be470c2684b93814e469402680aa94f72df453d8b929c3b31cc3294e1b8a9a0eb4639c7ef18e538661e486aa8f170e4c3c54e178fde044c8ea4e0d81e204e2705c4011ded0f061cd83c09c0b154c28f4e0383f209b26e6c55522e935466a882e89b53045c82986512801369e08b90530ca213326d2c223188136466c882e89b3704741744d999b920bdc7004263810e098a3cdc79b0dd93646328928c9b1f045ca004d818a9640ca6bfc54d218935c61138e9a9aa319442684d45813a09b269dc117280234ae32882e49a4f08a46e64d23877a1b3a68fc5530b3d34367648dd704563b02682c2311bc502ce3cb87a10e521c3439180b299c3126c7af43578ca60d5c9fa4cdb850e234a66cc61b2811334e22487bc99a31a342c84ccf9afa3e5a665c54b0aa612aa12ec70d04b9331e04380008a7314e423f92ac995f19d427892230c921944254465d8cc21972046c46b08921224869808c9907145c593c55309a522f67ae84d089532dcc45e44a78cfa194c015c4a9094e00aa1d5c3ab164d13e671984f91c6a11347574c8188e2123a0f7d29303de1742638c45d202531b67af865298d712049c44c1b8ffe3fec6d34c0f810232ba606c405254130266068c0e97cf15942b18b86971b3f7c33c47d980461f625c4c74f135a2e060f181e714612dd602483e8918f1a3449148c5918a233c27e88c696df11c497e4b6d9f3604aa407d0c311f11d5e401875727251dc61de880f0ee114ee29d927d28e213325abc46324d2117a591cd1125912c062d685f095cb12048ee49d98b4646c2392c4331f4d0cbe4ec8725065d2b86985802b0b7646d244cc57b11312b7e147838295a7047c3e1811a958f04cc0804aad828a12541a6cfd106990a8e151862492174c2c4854a43951625ac0838b38944f3ec40f7490b8cea412c45748b19216041c4584a118932444a4f5d1f91fad277e48a8873020e22e24ecc35d0699275e513868f142124262718f7f221d23ce5698ae491a7191431e864b0ca24a7a2a1c5430a8d1976331865d1601214e5f3868f17ed21265f08c0884270b14109483f8cae519a197c32f2701208e2a593ba82b300940ac480388e6484214fc447053d0f6e2aa828c80c7018c1ed47ff88da44923f3c559266d1f9681d82088fc303449f147db89ae4e623ecc54d20b50c360c0830c862305dc18847c38932501a3ddc19f200d1ea62508aac8f1f11fc9bf4755858a34320acc01902b11d3e16587e48e8b19649af47398cfa46ca358c65d16dd13ee35884fa8e6f0b0c682456797022e342b38b888e6b037c809472f81be497a38ac0511fb51c4608d811f00a64422095c18b02551c0e02783a508b2) (q (ReplayFast.packedGroup 6 0x172c9fa8c6c93cf0004785827113cd3c2e7858f109fe702dc343d0070d0d3c1602881cf0ca61c542d782029dff278c34689e09df7173c7e64ef39de637842018dde9de7101c2078efa93bb2774751cf051d4608a41168dec9d47378c11a8ee09d43501c6f142f185e23a8c9c68ea09d470bcc1778ea285e30bc47794efd9bc63bf42028efe9b5f003482649e781ae08ac4f349299b5e4902489c913127224a495f89029f9b3f341f34ff19fe23fcc1cb5421804e007408e5417857642ec52c80532055501e77c84011df9501605f80c703754fd632c82bb094d4fbe3468b78a30704ec15c93caa24709948c14eb9857219cc18e8377057219cc8914be79f860e940fa83e6970708d4119822d1d71159e5c1856717ce2e429f6cea916293bd63f286849c1708b46d7cdaf0816101477a4daf9c163bea000c031005e00026d6cdad1b620ff46d753eb9bce0ff46f44ead8816100475653e38fca0e5a9efc05300aa0baa918cff5072d486682f944526ee354278fcc5f18a60ff462b46eb8dd63c7c90c8df689ff24cc27f89209beb48c46fb84031be948c62039230a7bb417ca2282eaa393417ca22937705d219442674c939fe2324c17191c905d54f3683082e49e3f3c7c1fe8df2a12b032c84a53cb85c60b940288f7ca3f719f48fd53c59f663d748da516b87b245aa9e0c68d13e14eee57984429f7349141ec8559270a119c02687ef28a2027c06084431f712d465a888329c57126c43583a50a8d31be88f85b515d50c2e237830a982344746084bcb9fae49740818e2a841b07e4174820d0c9e2f2a106c1f905d208343278c6ea76f4e8c38f51fb8caa47ea9d6c67d23f513f65e984fd17d94e769c28d5107be3dba9ccd1c51ef209b29cac1f104194e262d294389a6f0f646bf486b893634dc93f486990d213f443544af895e46129c0c1e710690316062817ea6ff0b443158678a6bf1914936c52324d94d461e68f70a69b3e3c0115345822a043c7d94e8184563a029a0c67d0a9645d2781c22b1e054ce66718f7717b94cde30492f88c1b125430653258d1a2d52991c64524d947f633884990a2247f298fc65924954c5628b8a47948e320a8b7d08522de4912869c64121a54c4e33e8fd49903036c64041d5839207521c2c2a907094b0633d8dcca16b154485a4da78ab6369a0acc02702b1336e1a98cda8fcf12743f35081a102006484986810cfe19f402180451fd1339e0308ce685f719b417d414780be051a17cc33905f10dae32c836a962b0ae458a430b81b20c2a5b7c27516dd1ea632687a8873b10141ce41d5803607527cdc5151f35244648889409b8709e496045fb8bf6370a09dd3c11f1204ea46cc1172491235e46b84fd11b14c2e04d805308cd2e7e1dc8b9ea58f194416e92c6a25f2da40394125a24a10f40648125225d4c1e65b930580a60fa2894c0c922514b0e32c801f25854bce33892f2a5fb15648ba52f38932144c54652f18ca632dc2608fc0a5d34ae48cc52e78a12245a970c68d21892cbe1dd83b9165d49ce32c8499231e1f0c0888fd0918f140c4634da99b5249cc82952df85764dc40888f2ca5b719f42508fd0977b076c1708bbd0b8d4b4e039815f82be13d2963c7e7057a41840f68f70a5730f5c1e390611d365182954c4cb09a612748304e2b876238aa5efcfd717bd24be9a0892ea4fb156c93e52a183ea3f8a917c1171b5250040fe922e915b145c0da88ac934b145c8848727104648441e3843c8dc3144c37045079352141c4d2529f8566206a94cc51321414a2e6258d829d0309c43ee4c0987ae01442694be39fae51945f14ae79d0230222a2c15d15ce15143288f1295cf05742a34ad595aa2b9a71cc1451c712bf632f8afca2d719348b58fb2a4fb045c998527997ae141c60a48bd990e0aec45e4d9b8052009c00e82031b3534ee08b8d3b05ca49ce1eb83c71ee149be979887886bb2bdc5aa835d166949b632882bf151949a6586850715f5497e17182eb02263dc292dce171ee20b9292bc33311a12c4617182e504fe2c427f1c2bd1fc52bf6330866315f949363498c109037041c40d522f83ea3a6a909c3df079a4962908d12521c5482e0818174a40b15ec80f4f2d8cae3cb28fec699231d47e608f8000a3eb041c00049dd93ba278a8f8c0c7208947ae2a58542a3d31a343498b0ca3cf1a4c50951e38d1a26f27c8c0f11f21475626787ef23a7154c2904a458d2a1a4c52251c39d5204728d9c09508c546c639192daa35f12944b050fb879a43ea8d6ce9b099545ee060809ea2e71a34448516f8b5e16c483050fb8b560f7c87d48998932144444c516da1fe01ca8b5c10f28012b7e32a867b0b5a44f24b0c67512c106860d08adea2bf472c011515da74a4e9c0888ea6a2b719d424c910aa2af0f7c7d95151868e0c8282dd05b1239247e34a92e0920321bc48080871141244648f8910a29f19fc6e6491f89fa247a8a6c92f0a0e243a55dc3c71575452e2a58684a28300a400e8202a2771a3489ac693182944c624c84f4981330245fc512fa4fe11fc892512da6020c6a894cd7f27be49fa893c2b9067a4e949e7831ca24b126c2a6854301e6151a891d0eb064144864c78a75010e2eca7bfd3451efe515a88cd43f1169442e32b86530d021332883c6570cfa126c32950ff991a1f9287dc6571d362baa1bdc5410d06) (ReplayFast.packedGroup 6 0x134e269813b0f0605fc66c81171b4e324c2664cd989f608323c1c4d30276156c2ae817f07c1134e8c184bd827606d4290420d98c645d209dc20d027647248e99218875f501410c413b827608341d782e10f0612f427b84ff0aa64a342698c938c92127402a87c79b160f923c1c1f50b9e07f464944bd82760ebc16d82e1067a083432c85f10f06015425e90330f8e07c4a0682a922ea3a6c8498ce107923c8c3128e2f19b133867a6807320763fdc65347c7875e1e0c02a9280897b17c43408559097a3afc999478392b6083409d83af05c235fc16d833d064e1964707903309a2127c3248d8b0f8e40cc2488ce11276203c4a28949119e237c49588730b4a199c3c14ce18cba19e43e887991c221a3449e88a72686241a3e3c7c723e23382707c20d0aa63ae2703c1c927ad3546188929a875f0ebc4ad48c79d52383a1d7c20d02760cf432c8d51075e13fc6ee8553118e0aa48ba8c4727b236ae84f8c42918f13fc2a990331bba13dc6d59217118d36ae33e8acb074a3d347c78832918f0ec46c591a5118e229449d8873120a078c0438dab081e46aa1d7cd51041a0ebc26382e90c963a9a296c1450a590ebe6a8820d18c6362c70383af1d5b1cd44f24e079b16006c0148cf31ede132490b43af9aa208348d3921318c645d409d85f1041a354419e84c905d242ec322864f27ae0ebc1294a4b8c2a292a6a8c20d0276354400d80291ede0cf432c80b70a42131475690331c0e50344f2917508820c247fb80729c0f19641068d51003600a47b780b7098a40cc2908ead1c0e19f42208aca9c0f3544014820d00363dbc70380b69d7f2d1c8264ea98b6217426a8c20d0cb23aa44f280b70a42154c756830d1aa13aa67548eb98a4202da754c20d0cb23aa2756cf1f1ec53aa62a99033236e094a708c6790fa21e647084e0f8ba2193c2d78e0e9d4f083470ac4c322e938463468a1b144a2a044f84e0fa0c20ba2703c20d1bc313148ba4cc59bfa0ff46ff4c939d36475209dd3dd027531b69ef83a519b52a5681a831a93bb37d475f422d881e1014729413b827619ec1068659045a4e9417182eb0ca219143279033152a132405585f1075f18542f4422d8276083432c9033045a015426482e5057e0af47b88fc3079a38a2116c20d027619ec6c38659206614844ee811902220b7c25f8c6d045a3c1494085eb0ced08b632c90330cf6361c29089dd097e046427f940d05da324c2d685eb22ba371c1cc83af0dea08b2649c2511c2131b633d8d8703f231b41b585f098db02e4a02819b08f709141c3413b841a11ec09d82e30aa6192c8ba4a958cb2324ca118396870b383c6ed413b870a083423d85530276015454a8e0700aa4ccc7a7903f1d4d2a562638cc505ca192c90b413b88f60e14106855318da385409d8a9512b5230646088f8952b3fc481f8ea912521bac6f08eb905e61aae54a8ead0d553ae68f189ba9d53154c75491411e3e485a754c1c31d5250342204ea9991a361a753d40d16a1385610693a702220ae423d85531c2a485c2f5863f1b8e415a70ac385279e384675c85f09b8f3fb44fb8396901f2484495856d129111ee106847b05c60bac325880f1b8b13248ba46ab9b8e371223dc20d0a4238442e789dd02223a9c106852109fe318c70892170b9e277425f85cb0d560eba116c581016e159c79a8f571c2a3d6c780822d08f53846106852109fe318c6c583852282203c705c05507c9203e290918289ff13fc4074e0783ea0f3466d4de1925208a47058de91e1a0ff46f34cc580aa131c7a74385870a07e466285f09bbb43a44474d2b855202e40cd934f03751aae88486ab1f3e10fa66dcf71279933160fb81f1041a196415480b91d3633142a991b720d133160cd94051f3e3b7c81e862519b62d1a636cd2b09a113fe86184fe93bb34ac26746199c0e36cc2268e1085e30bc46f0840d1ded0bc620784091bb9083693582f10cb219ec4ee93a51fc631b431286190c2a17c433b85ad01563b6410690bb049931b64ee8fe305520e54643937893bb0bc433d89dd067a0b6c1ca86250c3218542f881f903fa450c9b7819718d9277617889dd274e4dc46628397033626fc1c34cc593ba4dc48a249dd85e214d4028811d004e3aa41cb819b0c4a185491a8211036e146c4ee8cc5016d3aa6154867b0cb214d40288203023a17ac2e580f31d52451494786769d8f1854312420d841a1cd47014ebf9e5648cc6fc4e0f9dce10147754e09a78227ba4eecb7b13b9375670492611c1d178e144824c85e349ac1788fe30bc63afca0b8dd51f76147c27d8d05016e3bfa75fc5e305e23f8c1294dd5854a093a682cd05240637541158ec69a0b3b846828ebe9db3014c8e14ed79baa3b642028ed6a71b45cc44752a180a60f9a2f1c2f11fc6279406f83850722147c27d8c6322ea41349ff90bb253603cc8c543858172336c17142f1a88a0bc428f85f10b9e460a178c2f10c4a178c16d851f070a13ec63186590bd62d1c13f8d9b0956481c920c95b07c202da2f1c51f070a0bc41cb819b0c4a0a3c2f193a726e20e1a2f1c4fb00a214d477d8203016e17ac7f68ea31dfd0e1628f82f10cb207e40f881f709f617c4631904d0bc6177c8e1838505b6345c8c1c0b712b50e161cb937120d10bc61ca8393070a460c18d851f09f60bc456d88ce98db19642f886772542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c28586aa8f074a5c31242df85e602bc09d82df0d55115e2e785f085bf02bc179878305be04ec15686590b0a115a3c1c13b26be0b8a355d35f05c90bce97e81d3815e04ec32c81d305520bcc9d293a703a20ae433a86ab0a464f2c91191c28d970ae432c852320c51aae33a82b90cb212648da81cf19dd0bce0e982ad1f3a0bca285cc770a4613ca22bc523279613ca179c1d305e604ec15282ad019a06642918f4509e50bce7cf81d3015e04ec24c82ad054a033417982e50c8a06647a284f485e7074c15282ad019a066409d8659023204441798f45093213d42798645098a485c22b42f38726074a178c2f11d41074e0e9852305e637849d342f3815e0e5c1798ff489f3369c47f42f3815e04ec0e9852326e2321c02884c525be485c2f841d3815e0e5c0cd8f9f027619640e993a5274e074415c867506de3d441798f7d02660c4c24c941f1c364db2179c6750642072465741d3815e0e5c0cd940503a60e1a114cc771f1204da0e9c0af072e066c7cf94051dbe4dc464386fd0d96485c70181d30b9e189437a82f3115615342c384f9045223bc46086ab1c9d08a62ef82f1045208ac6fb84091be513e6285887e85e73a8c704887f10f613e475082f325f51b2e05782a6845b08b472a46ab91ea23ec2b288f68bbf177c355840d081e3c22355cdeb0812379a2efcf0b1bd90a9e643937100a204ec32c86250be2177c33892df238502be05781b50d561b2c057813b0f06148c08b864928020f2483286470c7e0e441ca807325ca0a9a3c1c8d91156318a365c6ab244202ba355c0af02fe02bc35583e102761e0c288933a8d5702bc8c1813b0d5606d429146ab8932363a057c395015d18665468027273d12f65b4802708810ebe2bd85791d5d0b3e7a1840b1e79057e02a8fcc815f057c05782e1067a04ec16781fd03f2173c1d786490c7e1a041c884bd004e4da48bd8466897b3014546874b24850ebe09d80af059e0b840af85cf03f219646e692430c4a0ebc7c2858509e50ebe06f86f508c10b3e167895b072201cc97294091e3d0b3e0af85f1015e0b6c19e813b0cb23d8c6c586850a46381c25e84a5180a13cc0ce87a882bf02bc16781f902be19fc33d937482bf02bc16785cf02be45d42ce9182859f0e4405782db0276196416783af0cfa4e0a1d7c5f1015e0b6c09d8659075e02bc0af833d04fe301430c46998d323314200840b1e7d1a6679d8dfb080a3ce230cc13b036e19648ba858509cb167427942f78cf616cc16e415f82be02bc16d813b0cb250147cf84e50a4622ac63182f703fa07d42e582dd0c250bde63180af09ca0b8416d833d027619642f882f7075f07c40fb904d0bbe0b7217bc3e125620e441c4827f07ee30141d7895b1d420bdc1158f0a89cb0b8416d813b09ca07f40fa85cb0b9e1fbc340883f0c27188431244e58276126417082db067a19642f88671097a4cd426892c3281a338225ec681168e18920afc0af02be148c16d813b0cb20b3c2e78ff2875f378c30c8d9911850bde75089e70c3236644d942dda60640e492c42cf8cf617c43388b250b664eac365415f8cb219ec09d8499015e0b6c0af85ad0ca607e40fe80a7067a051c17084d50b9e4eac8508d7f09c21394167940522850b3e9518391280a18949b78fdb032e058c37a80cf01d21a1c355892916960b3c1158f0d0816101478342cf9baa36b4167819300fe0b749f5827121360bdc6628dfa85bb3c346ff82731a1d0afe15588011d0d057e057813b05b617c40a3c67b0b6620fa057c13b0cb2051c15f80af0aaa4b046e6916f240e46dc324863f0c8e192c7f185d105d20f7408e80f102be41a403940af857e051c057813b075e0ba432582dc875f144491385d10c8e0b762ce9216815f0afc0a3833d0276184c2e880af244e12f2057d205015e361c37e863f28b50afe0a383af1fc60afc8a7862524a617c215fc14705ba0ba43288645057e0cf409d8c050e950b7616e8699075e051c09d85f1118e3b1c1c8859b061a16747a8910f13ca366c220807322e9231e338833d072231dc6a884a10e951a661d7924087d7021c21083ea875f051c09d833d23fa17c20a3c3af028e45bc7f1920722de148c19e813b0c2617441e583dd1ee2496431282e901e2231c27946138c9a193c320869905d1051e19e813b028e0ba432283af258e49b20a3c14700a6184c08e8cd9804e0f9a309c147075e0e447cf94091b15051e0a382198a46460a0a3c2dd075e0cf409d91a702320e44a028f9f18ee08646098d8b1ea230ec6299369187e311c61b8c4f18861fac07783990082088c17b8146875f0cf409d83af05d2192c32282bf0c26148c6028e1519b1369e349890499b335fc3129131118f067485440af815e4e72309c33d02760ebc25ed32305d10ebe19e813b05ba0e441d785231922131408c88c7234e196422b42198432087c01493691e59115e24c85f10ce23cb496d9033225d0ebe186833d18ee50141c884bd11563f8c91383af08ae380c055824e88af341422b8f3d1d563be417b89b70d2626ea25ecf9f072212f48d381191f661744a048dc4897b04648d3813b05ba12f42f8450b911e142c44444bd8ce23cb43408612827712f409d81b100f5324e758912b1b911e0e3c183e119e6045c6d38ffb0999134e6f68f11080a3c3a25ec4bd09a51e0e2ad855d07c1) (ReplayFast.packedGroup 6 0x1a341de835c852f23cc56a82970d9e0d7a106c2e90b420dcc2af851d025e0474022820c86e727a42d082e90cee196408c82e3064e12fc40c88810a020dca40cc8850cba20fc40c44bfa06612fc376c67b1c391686174941d020619dc32c89e926a61bb408e9421008a014c2d08a7b088245b22d0c0af05c60c9c33b86590cf626dc20d84f70b4224923d8d17914bd168632e86790fa21dbc3cc85a10d1a1ec45f185c313fa078c52f46eda6a602bc4f482e9020619642a985172066291c1d883730cba1bb24f4c93126a526de32984ab1c4625fc27248e791160cec47348ff996e23fa1b5c02b06d5267e7d984a6933717848e149938bc246d22ddc5bb20c1261e2f788aa92fb172c8da496f8cb233a24a9c2b905d124e628b85f090fb266c34a899e884324ac210890486630cc443e48819102223a49bd405049d24be4a689ef010e267a493cebd1bbe088c6f4491d97622ffc2108c1e9227078c5b5490f9fde45da480c3b707da394247fc1cf1b2523f61c790b091bb4e5492c48d5a28232c2444c27f234d206644088890fa21eb440c48ad915a02ba465d11d1147446c36c4747856e1d1a44ed30519620ba244dd10911ee438a44bc5ed015d22264448678912b16942d38a14910f27e450b89ed143a348c500486f8b4a4d5c749466f8d2626da336c01f05c607c466d466b8cda2bfc3358b128cdb19b43378bee907f19e43e88781110e21ba297c6790fa21f3c3cc852f112a20fc4c986a70b4a29da44ac1e322ee244a297c52f124e125435389390b4e24da297cbc7173a25f45e08b370a5e2f3a446cd371f71222634988890666232a443ccc10cf21f443cc81e322f245dc9264885914a2da45a381e315f9140647f892f03c6227c280889a91032224280888490df1a4c4c3481990321a4c50789e9230e281a10fd405043d219e0f18a0d169520fe52887a714b51ec6556890e8ddb20fc37688a10f6222744518897112a125c15b93888f63254c5328a61146e3f843cd91848ddb1bb471b87970f3e1e8c37887b110de21c48c3886690df3f840ba808711a91ec6436896f11f91bb646e891d120224dc4668927127221bc0ba85a7092e1ec4376483f91162204443888d107e44148c34a0da2f22ed24fac693141a27a43d389f4968f2824511894d140626ec4e6901113dd2cfe0648160926317bc0574925968e24ea47fc92f0d2624c48bb87970f4623fc8c3892495fb0dcc57e86790fa21a4c3cc8781130e45dc608498797522f946058bf9167e261c0a2917e97c304647964acda34e4bca53dd4210a6a2b323f7c7ef27b647aa413c8270772473a25ec4bd14f52f7e064816496d32ec460f8b43131a2c3c5ff901117d52d4e092897f22492d1e46788df056e2d1a5a5c5c52272168c6124b47919e24144a08921122a19b42d1849323392cee6798cb70b792c7e233804b013e117c060931a867f00cc19f4add879a4182567d373013d2b362de8f8a952b2a541ac4aada8ca2f7a546c1ab214d279e241859e9313126470c9061243521fe2a9887e928f0f3c9d7493f818e093a47bc3c720c12366241858a918f24ec1dd891491871564819422d845a36ca460d421254121fe57181b890f704643654849823246b241fd185241224fa400c3df26a11fbe7a693c722524b223d4d2bf12550a5e14b8b3a8f0718041294297852e0d945678b1e897b12f43c18bd08f0b26243488a49010e2d4a1afd46d15ba0d7c1b08acc8f070edc1dd8bb0897b0ee41dd8ba0886b1f9c2a684bd0a8610d4964474b8b3a45d2365ce9b25d11aae33e914a8b9b3d0c70084051e810b3e1678e008b5719ec6c5452da0322e6a272d3550c0912f6013854d0872150a1b9c94510e6248449588df12761e144824367a1ca3002179c873101e24ac4678915155a237a16fc4371f190a9e86982dc852b0dcc94d422997c20a54424856317ed074e34690c082d3192ca22905f05d102be93592f7015d04ee92f81f103ee496a057c0af03a605a432582e3027608a40fc82a9017240ec0d783750be23b7c30d8624845304ec057836702d104ee05781690c960b9431f864903a604ec63b874a82d3074c057813b04524e940b48675057237340fc82a7162a4f2c252874a854f4b0c812416983a602bc0b48397027608a433a82b903a24e9c9d28659054e0c840e482df26ce16ac41f91c285bf08a49d2813b0cea02bc15c81d3054e4f3c19042a782764e9433a82b903a219649e58499204a46d40e785cd040505a609d82290cea0ae49d281d3015e0e4c0d782a702d240946e681f925850a9e33a82b903a24e9c9d2865923864f2c19089f70b56434c1798579054108a60e980af027613941cb81b7035e08a425e82df1b5e0a9c84a44bda42e16742cc84f285bf074c05786591ec612f40d7822902764ccc81282de8a1724f448388e1125a21d4296894689cb074c057813b055206bc75782290af2407c28584e5242d142e11482df85be2c4225ec1d3027606bc057822905c60b7e32886450e95074e16f80af03a60d9c15480b92076037c1bb81ba86cf192c172903f27c640a432582e30c7e0c741b3912685bf02bc0e9864b05c619fc918908705ca04ec340867d0c7e19ec324916d097a186429184c708cd074e0e980af02760b7c9d381d11b161b2a179c2b916210b7e17981d3015e04ec90382df072e)) (q (ReplayFast.packedGroup 6 0xf341ef8f5d236a430c2f5821d0b5a14dc33d80ab079a0f7c7ae91b507aa1394290835f09ca0874055853707aa16b433d83cd07be3d748da86b1055e1f543a987d10e5617d435a855f1ef245c4382839507621d742278339082241243468a0b028a253a157c68d055d1d762c08f351e563cc46fc84050acd1c1605583cd07be0dbc125939b072a0c6a2afd171043a16b429b867b01560f341ef8f5d236a0f5427293770a42157a2fac8270a6d0abe33c8693055e1fe229bc53709ca261a29bc5ef0a6e1ad42fa45378bd602ac9bb84e50a46323c32a91710e0a14dc8db4705a6f2157e682943c8a6f139435a855f17260874055917126ee148c176836f251e14dc83c86231a0a3bfc77e84d31dae17347d2822c8cdf224445d935911c1139680184e48c671cd413644e58cf6195492584e50beb3ab405544b9897246da272cd6d0bde08740558fb10caa16b481986ab09724de486384e489734a3c0cb940a88a319f490b4411938a271c4e189c10822272211cc55b0ba24d149a5421d8d6a08741af926f047208741af88a884730874196835f066621e210ec239097208743468afa843b12e411c93a1146611444f28f97055217ac11c8d6d043a0d7c33744518e0a12e411c84510bd635b410e868d0c6617d2382c451097217ac11c8d6d043a28cc0558ead234a1a342fac9fd1746260452f85f517ad199e043820b1c7511461af823908a212e625c85090cce1a342f78af089731c1411c86670bd635b410e8a3306be12e415489e51f2e18a4337894a8c53041c31444b98e0a199c2f584b90bde18a40838965076e258a314c629261e19e225cc4b90fa219e4315865f1036259a25cc71b0ede12e4259894b1f922542382c35f0cce1a34544466786be199c5b1823906be199c2f58d6d043a28cc3ae80ab1d5a4694346870513591d761af866710f20d7c5198667047235b42f5821d0eba0aa44f28f970cdd1d76319868d0e0b2aac5188ac5010e082c1a18e428ccf08e42f786670d1a198c33c87d10e364ee443a45f5841607840438e3a847317bc1af88950bea08e2072c0e504d908e61af8a33047227948e293d905522494337c3431b9d17d6349905088ab198c8de85f48473225411c845506720cb4337445586be244c1998a86881b0ccc5414239912a1a4c44f8895200e22543468693175e26a44b58925112a1a3434991e903c217d438f87050eba205c2f5840d0472082c60a440d881a103c22a49a9912a33042f58925112a25ac34989a90cf21f4438d85f523d126a632f8663161125ae44a835f089d249644a943c92271a4c4d448958bde22541af8911a4de0ccc454c339115123160438c2f0d0922562a9835f068649ac443cc4b242d22163128ae310fb06dc10848679a22049241fcabd065a2c3213cc27924f5209e2a6937a903319ec7b148018caa36023d8c6750ca613c418180728f3702bc51947858bde489a3b8c309017e0952352d00f06b1199e34684928c6702948f080e08a173f2c9a74493a5ce23ea1f5c27d21d90dce7b088ec85e7142492e420d8d1a1684106835f0d1a0bcc4838a3322e64fdc057868d11a2220c28a8fe30d1a17b41aec21d128621d4453820b03c6021c9538e3b00d2469420d42f3841a0d7c346890714661a348d391730d2619641798935015e2b3432c85530d4a407c8c790252066158408183b106ba0dcc53c895714d248243cd8fe086e7078c285435d92d628e459e83eb16910bce9909121168a263c2a986a5203e4b4481983f718024a2471c8c20841b08341588645057a0dcc3b8880106ba1a3c46f8493126619641798d8104a5124e333836512762bfc57a8af9118a124c1de86330b4a168c58b8a4b16250d763b88373041a0af4328835d015e4ba491d435d90021dc41b9820d057a19441ae87850d221db43d88b6b25d2209a400c373100224c41bf8345163a2b5c2f7851f09f63c62400c20d0c9e20042e847b186fe2b5c71f91a51da51dc61b989488a5f4734765437386be28cc1b988970a5e1b3e34685a1a4ae2242297c65d27ee1a3486284a78cf21f443cc866b0f4e241a1b9c20d146602bc32882bd25d24cba1afc9311465083610685a106be00641b980af126223247c185ed083613dc4924373963a0d141bf8ad71292006405387851c8d0d7e9a980af0bda16841068019004e0ba49a982e31262040c0128677064e197432c86cf06be0dcc2de8631094e1a34862852e8d9f0c9c32e86590d1a431433c86930fa21e643b7866b17c651946c08be88cd72f5c5e987b113f916868d3820c8a03225c519420d841a140444b837f068a28cc56b8b1d114a24ec76581e3111d14062f5820c86bb0d7434889d3122629221aecc2320d629fa14bd079049a032c8ee420d8cb219dc106867d05d2040c1ae89e9052e0b8c7f19421064e16f4329849106e6223c492893b0cd6244457488c50b46237c719886686e71a3432e90c50cf21f443b784b516722f4c5ed8a6d15f50d7e443868d112a43144fe8a1b0ee227c214bc65905d219dc106835d0cfa27a49838297023a011405786591b02147420d429785d219dc106835d13d20dfca0e811d0a6a0d14022821d052e2b5c58e83059d963b8c6f88227111d0a5e198821d068a0dfc14b8ecb1dc637c4113887d26f20c121aec67d0cb204648838c7316a50a5e479835f052e) (q (ReplayFast.packedGroup 6 0x33843e4869a840f33cc10345dd841a076c100866f15f627f4a138bdb048a199a284c68d0d262af410681db0bba08042849003116e45dc3ce87d52006083415492cf281a19e46c384f70c9233848894509a59e2ac456287a70bda14222eec20d03b6168c88e87970e7a08041548625151217744d645099542142455847718ee243721b9c68d06e525961de84b692c71a549924961828a4fa24abc1e304c1252e2d98aea841b083451942eb85d60ce419689b29273113c19c943c8ad30ee42b449138d262af241fc693102e265c41f8628881b3e5c809841a841b083410f93a509d90bae20689a2841b083410f832713ca0c341758910841b087c1938911190e083243cc67b10f11fde28887f690f71534715486b8a9a21aa315c32b270106960d2862a8f1740a43c544a78456129a411c49d1c3120263f38f228fdf11fc59147c18ce6392a1abd0b306ad18ae87593bc86f719f41bd44a788da303217cc68d11c90bd62848628843f4cbc0da868d043e0be441382f5139e253c4f28d87281a3e5c9f4814514150bd610f82f50c560be643d82f50d1a129c17c89f1129e27f4512810710120e2c8d887a085f31f044bc8ba31776041c2d282f88f83079c165866f17b6169447282f88cdf0b2c1de85c70f421c8c489462b8cae154c8db866e85eb1a34253821f0cf621ec31587c1048a360c17a91e70fde208a3e0c62b0d1a21ec253821f048a1f04a06882323ce219e0f38fd90d2617e40a28d3e90471a4c5a047c185ea1f048f387ef83ce15a41de89968c5706d4253868d0c56400c43d866713e225e459a8ba303ce44048ca88228ccf1f0433381e71121199e15a85692402199c1de85ed17ad1f0616589cf14862ce40f383bd245518ae122821e8abf154c24d89a510ce1fbc2af44a7a65e4b5c10f80af13ca129c28b830d1b21129e154862b094d1d3e8268607274519be15489e51b0e432c7cb8dab188d19ae3498baa8c57196448c867b015e09b47cb874b0e6a106a253c9e5055202bc0da85ed209a3f8c9a784a68a0719ec88a44a7a7fe0c2485d421f8d1a241c346887b1272184c10f93a50cd6195c2538c1d0d26140c2ad87c120662d047248c188a0724e443d868d094e307434991e71316021c28187a10e1a4ad2281c6930e9e44749a18c150bda401a253c1b50c26087c9d2887b0d1a19ac2a989390e9e229c2fb87d1094e1e8439182d105b218ac081867909ee133428192b31ed24a3c3374503a31e1d72253c55322ee44742e385c307620ee431390250cf213dc2658643148e140c2538b9692731a3410f93a51175208e88e85c7176e0eec2f68b788cd7220c0da88bb120e1d3c41189130e3e1e742e3866b077a27f2489c8e505b119ae71b8667077a17b4335482394be255c1de81072455129e32b8553236e292a10fd32f22e6208c25388230d1a087c43d88a70bda47f432e875d0cf21f442fb8aab0f3217dc9a18aa090f71a34309893c904706d410f88970d1a184c1a1811f127a2e044a54667877a0ee45bf44558a2a46421aec3bd0b8d087e22a943d08aa0d74309868d104602bc6d4820d217650746688c1d226a078c34991e90bf2087c3338bae9047334429dc69323d21fe42838c1488ab0d74309868d08aa286c51089bd0a0e129c4d645078e9e39ea22ac35d094e184c346835d068606d449e8b8108aa17c427b92b307ee38f4413853b1d9e3acc283882310f6040c17c922d0b4611345db487b9cc251840b6849112d21b6c4c8482392be021c555450792ae05b453c8a310b460be2253c0af115a145c6c8887b041a321c2a98ae326de091c18888232149115649c8ed086bb1a344419173036a129c3468455015e3f8c309893d09ee23441ae8906894f1a343099133094e24f222ac9610c26141c4b091330c2627d44b0868d0d2647a43fc845514e1141e4898cd112c6141c34692790e9e44724b1c68d24f22e0488e4961836a0d0c309868d127a2e2408f894b91ca398249bc43700450dc67578371072d24962a5944292271e84391868d24d2330c3fc92cd264122a60998282913f0b0482c8358811b0354046489587da394a43cc0ab15be0f32281c68d17ea140c5cc46138d1a184c4ce48278cfe361a40dc68d0ebb248c28188fa8ea7125c9c3470581963f9235dc64d268a5002319d28f22e218ca309c5ef04250f361ef83cd2789049690890e322120e94092441182e21aea157c2c106de3eec54a4213a65e184c10982af07261042319d3110635184e10982a904260abc84c85f5991e3aa2109c5eb0425157e4338d7e85bb0b7432884f484271ad410982af0abe17d41368655222a191c272455f855e157c2fad4051f3e184a2afc35f0426154c32a82af0abe2b2c342455fa5ca4df2208cd87281a3db40394253a31e1f0c24c851112c2046a109c17f08220abc10e8253042609b229bc36f20d1084e29b82130c82139639a85d084a7104427282af043a094c160836f251e45c481a83250c821744647893689cb1044157821d09ca14de6b6940504a9094e1578d6d04a5139633a84e504da084e120821306de0b0432a91710d4a0c944cf80911f09139633a928f06de0b047dd832526221284797893688231044157821d0caa174432085b125aa084c25c44118d6a18cc7d88c8f055e087432a84b904a50abe10e867b015616b4272853707aa) (ReplayFast.packedGroup 6 0x49615c8675064204cc18e8619274a1b4c9d380af03a219649e584bf0a26126469887a50bba04944b7941d0052219a405d3a503a216fc94046ef86de18ce31986732121175e52e810712a90a2e1458373117112e66598396851722ec19a83730b7e0c9c25c82a9017206d40d781b706de0dd4066904d0a12181c30d8483129e17c404292b313be175c0f388df128a4edc14545d7929a288c9d186ef02e912e645d833506e616fc193820112a2079c405895f036a047c4ef8c970bae237c8db928f06de12e42a581971ebe006401388710c65175e48a85bf0516175c390862d0b461dd425b8941118e17b447c480b836a202a4afd0031175202e45282af101525461b9888e91770dcc996480b9016237a173c2b905ce3f7405d81f11add0b9e15c88930a6a0b9c13f80c7a3023fb48b2831f018e04e2449c2b91ade3f74089810d04a2460229ac535017702ec9b3904b230102ee18f831d0176383211acec9046a375a1bbc377026a0c6a112c2251706349c6e54225845e08941198dd890ef22ec43b81e71125202e4a280b310e50abe4058675055d1f9e68887e6929f09b40e585369297144c3068943822a0f5ca004253836a094a48bc64d0ca21d52489c3bb1545241e9868964816707a405948f7a2062d72468c9731716051459548cb8ab2117a433d39f21fd0dce2df886706e613b4461d3a503a24a0245dc1e925e9229e2b6916691471ff4078918091370b046374891815e0dca43ec741078121c633d894a86d719f41b5486f894a2b1a1c1c90b070606ac7d6486789da0c9c997886106e5218e3398327057219649e587fd063e17943c5862490c335bc0f882a9017218941b7850927fd20fe6b781f11fba196444c8511204a154c6c38989061a31b48db807321c240ea3e4c6751ade07c40fb82b90cb217c43e48321063a04cc09a90670d96176c58a43ab8cf60eac7d34835851a46023e4d23513ee1892150c0cd05424ec20bec67505720b8c0f88fdd28424f2c0be8fed06411e96289889b09320ae4171805111ee46a43cacfa126111cf608693388e3341a4865831c8db704cc54692fe8cc7192c31e924a88cb031c0648620886315641e4843104d2119230cc36f255d183655d8f7a8bef0f6c51945ab81ce3f6a2d0c3db16cd02662ae80991d05141e25787148a0b104c67144af80524c9a001ccf327b6000a1edd32f036a083a12dc201043d083e34685a1041d08de33d86151c4d083e519868d041e198c468420f84b6083c25780af0d1a08dc34991e9240e284c5fe904d0c0e17b460a85a310de1b642ca87a50b5609144cb860d168108de12d820f095e02bc32c868d0aaa141c333865925821aac7b280af1b9a0f6c2aa874f209a1f542f691e10cf213dc862883313ce186468394091af9083e28284af015e1a3434991e90bda29c45098c1503c6168c8bc820b041e1e5c11b873d052228b436c4505895e096c96080af0cb2481c7b185050386104c5a845058c9617b4567804b009a0ba2257c68d0a0a12bc2fb869323d2509c50945f78d1a244c257c25b095e156432b85050d1a17dc88a91b70d561c6436d82b30cc615642d282a90e9e189438f87950c0e413c1d891108db7195c88a90930d5615648db8ad912d21b6c5834719a126257c5458ab90db705141a18cdc8bef1b6c25785050d1a096c60985f7146a392456c46db8a0a1a3451889ad17020974529890e895f12bc96b85050d1a2beca1389fc895f4b5c282868d095e1b6c4b444af8d1a234415986630b4a4ee4314871f0e321e7425786a68db7509c4a745f78566509c97789a08a0b096c28285590cae141e85b86848a0b141c2fb90d70d1a096c29d865d0f921a4c4cb883f1a7e141424a85ed14261b6c93c47c992d249a43148afa8cbb153c21993130c7618e42a09017242a068c8d982108bef141c45b87f90a770bac82645078a0e1f242fb859504b6304c346825b0a761a4c2d986151682479c90a88668bef141c12d87c90ab21a342fb883315c606dc5ab847f027e3abc4428625163229f430e82b303d2480461345f789ee144432e86790fa217dc45347c98a0e22dc32b88c304b5141e28387c90d1a47a460e86630bee1f4433c853b0bda14123e4c44f0a0f1f2434688bb122e0bd4a1b85ed1286141c46847c990e2096c2aa868d12be1f243e888630cc619e427b859f110a0a94156813f16ad1f2638d85f710c2464c4a8466f835e368a333c3cf2629096e2df825a8bbb17b4695425b84b64cba179c3bb05e5096e12d868d120d0bae0d7887c84b728cc34685a105d602bc106825b0aa6145c60485dd03e21b2a2eec25b05d608342a980af0a2e3024940425b8d1a2b6c175820d03b6096c057904d0bda181c2ee89fd11962f5a2eec3bd0b8e250c451889084b70bac057820d228232c43468adb03b617b44a185a3223a083c3cb873d0bba27f4105825b0db117761de820d254628ac4538891128621d4043820b1c89142682680b90c2e06dc00642eb8a12258c28482eb0cde1774284820d03b6199c159868d23422eea337c20d0cde185482682008cdf142417585dd0a1208340ed8667056648043468bb68ccf1a3457b45dd8a121a34555450994661a3493b868d041a14242ee81db0d2647a4159883524021c7c60a879d0bda171c1dc8b908bbb08342ee820120060aa4a068d870c92)))) (q (q (ReplayFast.packedGroup 6 0x2bc25f8377024902ee05d85eb021a0a8403393a7015e4e9405d82b9064e12fc2ee40bb8176069435a82e6834b019c05d810d015e17bc0da9320817702ec2f781a481770c9c03381a507160f241468a2b015e02ec1be85cf0d1a1a541d5437d834a019c1e4832707160a3405d8a2b09f6147c45283ed120902ee03381a507920df419381f5057202ec31f8d87083d0a360d285ef00ce22441938067034a0df41e481f5051a104220fc0af0ed9104615c8659064e14d431f8f6326590a3615c8559051a02ea1f6c8f91242250443983ed010e394a1fbc9e1143e280c4978ddd11290f769d2876c8793019c1938d6e87572d6c5b88b5f12e22d3c5ac890116a90e2e0fc8d6e86fb219c033432194361a3450c41a5834a0b9e08682a191ce24ea119c2e71fba04440638d6e834b019c15c8327046621841938067274a08cc6e382b9274e44b40d283210c7e154c8ba4233821a4c820eac11f0465019e0ea8066846724144ef82be83ab04342f781d480cf019c08685eb03a9019e1198067064e0e2c1d583350caa1aac0bf80b905521bbc0db81af00f60a840b284690af24b94284894f06fa0aa41c4865504ae31c4342917127d21fac83b8c43188e319c0c7904704e241521d5c067071608cc193833502fe02e415481b7035e0a849728509209a253c24183ab06fb0df46be8ca6875717242e790131066421428f438b821a07521c1c4a3185213d423f858686fb086c0558536823304642e8425384a6384a1b9cf5d24b212a484980fe86d7195432686470b5e0a9a17bc01b03f60f7404d80ab02a90a9e33a8f5d11524962129cdd5080a102c7a4421b8b6207cc2e841d5a23224ea033c4ed066a019c35a82a680cf019c2f582a682274f240ea821a80cf019c1198253023e277c15381b7051606dc32a85550bde01ec91c40ff858a21ba033c2a70466019c0db811f13be17bc27d851f00f63a547488dbb080a23e2033c2330aa60a9c32a82f707ee03fc77a806681ff1954342867b0cfa1042033c2a70caa08cc2a981af036e17bc03d82f707ee0dac19380671c1a45c418d406784660a9c0db85ef00f606bc2a9862500ce438c4f3858b1a3d019e0db81af064e154c98e859b00ce40742e78cd701fe1a6a033c113044a203c033866e86d722944a688c513dd0bde0db865507b2070c40c8ffd11190a9e086893a85172294482811f13be02946638872846b278c19c8aa0846724e4996422f8f0637920fbd1570d7505f600c8027026612941c188ae8233015c7d94113846a08cc1178dee821b0a2c15c86590b7e0c9c0be8673021a04646b78fdd022607dc09d81f105ee128c29f871883ef3f7408992811add0466086817d11760a2c15c832702323f746b781f703e20df41b593cb2842429c4858455015e0a9c33f8ea4854f35bc0fb8fdd03e20df415c93cb08aa02bca10890b162a196415386db2322165c8db436b9ade07c40fb86cb015e20fa08cc10d02fa22ec14582b90b7e0c9c58886730572463c93984990f86051c28887f721aa35bc8a08251273e0c7481f90fe821b05f4339828b06e616fc193838b02324ed46b78fdd021a044c44981db03e2040c1b58837128a1cf430f8914823305f4339828b05720dcc19383ab02323f742ee8d6f042e1b1c1e493cb063e107c33f867d0356203c633441f864e0a2c15c86731fba35bc0fb85030bb90f261458119064e35bc0fb82b902fa3f742ee86c7042a085c1d583731176196433681110d963a6c7a3853f06d64fa41e48905083e314c1dc88d0883f131c9808c6318ae23dc26d8c3687930f246be81c30852434420f411985160ae42df832702322c4230fc9071209140e32c899a823305f414582b90b7e0c9c7ee8d6f0bba046412843ab82fa22ec14582b9064e074405793a70bba08543658862871705f433988bb05160ae432c83270cf616cc3aa8217042a0e2c7ee8e170756187c760438b82fa19ec193828b0cb20ae433985b30eaa085410b85bf07164fb47ee438b8cb219ec2d98653064e3a6c00f944f049905f645d828b0b7e0c9c37b837702fa4ed46b78fdd0226040c28187c90cea0a2c15c865906e616fc1938251063a251448a838b0cfe3f9c6bb8624871716fc6748f6309220e2c4824503851620d40bec32705161bdc15c85bf0a0605f45884503864e0a2c45d86f706ee20fc45d85030dee1fdc44c85110f8612648c7832705160ddc33a82b90b7e35bc45e914112de09449cf831d21aa33dc7fe90fe86ef19d415c93a5015e371c1bb8321063a06d49e583750aa6470485246f791760a2c32c83730b7e0c9c3d287a9276a3f7417381030c7e228c7b18945120a205437b88f691470a2c3d488359176155c71847a98f4a22ec451850306e60a2c08182b90cb20c9c3d48d6f03e202ec31f93411ec6361c41b8945120a0e2c40a47a985160ae42df83271ade2c44028827f0aa6094441a45038cf6228c3d288bb05160ae432c83730b7e0c9c2818d6f03b607dc8b88f631b0e4d049e59421289e0c6c9828cf71f0224142f8841b09ee1ea448a450391760a2c15c86590b7e0c9c2818b1091470a2c433c2b9064e0b923d2c8bb05161e940da832705160ae42df886190c22c423d2d3a5015e07440e586ca8c3304445f045dd8ce6228a25fc5ed1b8d049633a93a70572196418e8125118606040c1903d0d09) (ReplayFast.packedGroup 6 0x574301836f275610dc1ca863282a7057412285dd03fe0804124928f00ce054c109842d043e4caa109c1b101990576947815d02a6084c0d882108427057433d82450bba07fc10080670c0a18e47df924b043e4cb20aec2c1164a45c412285dd03fe0804947836f069219ec03382ed02ba18e432088450d0a0c941b0931109aa1494a0693130a66047c10f81a513be398c7388e6f06da1e342b8415d964a45c412285dd03fe0804124928f00ce181430b821302ba503475780cd05d63b7c071811f249e087c0d289df1cba36d472f822b13ad084e1608b2522e209142ee81ff04924a3c1b7806726220c9433a82130c2e09247ed928e84274c4430b8b25040219ec05e82ad26920bac76f80e30426118410f8229111e069468642138be20804209822d1a0a084ca1e8228845b04bc4408d8b05ce083442942139a0a395c7fc41ff8bba092412582c1048a4a3c33d86550b5a485c35a8371164a18148b886170bde188c0cb8fdb05d63b7c07181ff0426161c0b1913d09fe14bc6828ff91cae159c12f822d04b2134a109c6550a9e153439c82131156148c68283f683ff07fc80e805100aa058c6bf821886e318041b883950c490dc633d92170b5a1774124824b048a4a3c1b78397055a065c0bd821106e2451c09f89370c651776057833d0bde513a297c5ef0a4114b60338e2d11f1140e057852d015e238a1b2c61b01710ca61948b8686970d941a544cf8fa2076c8c44361a2e2227a194c68d17090c6e202800084bf3b5c6e9840f0806374211ac5ef046a184c47c4235846a17bc34385ef02fe17ac32a91710d561b1c8f680ac846b17bc11a8b2d165508d612f85cf03b617bc2f582350bde23e211ac68d046a2e5c32f8b8d0d0e0bbe3ae90250925097e2f7944b153d094e0658253087e02b42f7817f0d8e173c29791ed03b6019c12f9445068e1bac158cb4d17162e6c54f89731656051484b425f80ce51141a3850284a702b406585ef0b9e1774060847704be406c033825284bf019c8e78253868e1baa065c0ad0bde05fc3af843b0196094c34d91ed2285094e3af843b088202ac05682530196458486342538192032c2f7817f06364c448f6824d004a0b0c19140ad8bde05fc35d825f03b6173c19483611fd64ecc21d80cb018211dc8a183590562186c0568a4f0dd624a434c82ef13320ce451440ad84a6133c4ba80ad05224b92056d3ef010e1a340568aa0899f1a3411a42538dd61a64129868924ed0d862f7861b065202e4519432984be17bc1b080c108761d7c30d80b90652173c2f794450db50d8612f85cf03b61aec2f7817f0bd6195423b83611fd64ecc21d80cb0902450c1ac82b1099e458431244cf8dde0e5c8db82910dee1c644948699016e094c26782ef0b3a2c2c58d471995de27841958a9e8def1bac5268a9f16ee25cc04380ac8ddf0ca436dc6eb239d0d8612f85ef08ee173c2f585dd06820ca43758aef173627845a68b9506c24b2a2eec1710a5f0aa4229c6010c49097e2f7817f0bd6184c7b680ab23ba03042408f732026097c12289e506820ca456b85dd1e3a3b8c78b8df11c8e14bc06a84051b85097e7b680ab0bde05fc8ee80c11ee60ec433d8613083a195436d822f1ada186c44785350d0a0a442618553102e2104377808708a61d8412f46ef95522ddc57a832b13b91b6e7b680ab0bde05fc8ee80c1074a184c35d8f5507be0a2a35dc5ef02fe17ac32a909326221b1c7b685ad015647749f983a50196032435d81631ebe3ec41ab8677241a13ca365c535111d1b1e34d86bb004e059c1228ceb00451aee220843b048a2f7a34dcfeb203a305c21d44ff8bde13fa337c1fb03e64962000c00100d9188609c8edb026d187e4a4836511bd186e1a280af068517767678df71dd63ca4799822726b515de06f8ca68663019c1988b1c8a6b08946e745038dd6406a276c67f113513a630d85e889cf19ec6c1422f845e0a5a04cc0992675133e6018b05041628221c7c659236d0d9e1b38ae717d9026604c82010cb2155c81993750cb2176a04cc5ef013106ce8a28624835b29bc9d54099a67606b404c817f250106b60bf85572502014426781b3035a0e3c14482112089133e0e58e9f11f90e3e9408047071e166c2678c6309d1133e940805500a20e3c2cd8b27035a06cc27d857918f618921c7c55709ce4a040268051036a01542ab8fbb26ea4b1485a838f0282133c27b85770a061a6c3e18643113e28cc58e84ec8a0713dc48f84bd123a2ffc7e78bd089db28cc1a2844b176113a698f820089cf38c410044cf8aae167a254c3d5245d129632a8f628947139c27481ce891711ac22387d288ab0ff424544298daa40bc26e847928e649421b3cae706cd104632c8cb711390b9e17384110852088c49384db1b7d10a66e884db1b79104675e823104563a5a173c2e709b63a646b88dc087db26bc4d843c99bfa100c6ff43ab815e06f21c5c01919b10df637c80e500f50dde49f816314b10dae74d84ce85cf249c76242a18cb23c82146d2450c2506969c788a482fb190c48b410d9dce11e477740bb8c021882033c0bb0bd6043415080bb112e019a05dc1a50bde0694193806701763f74146867f126235bc0fa868102fa05fc58a8add109214440de428d80ce0c9c0d280bb1ade3f7402881f506d618420d2c0bb00ce043419382a1274a)) (q (ReplayFast.packedGroup 6 0x3bac76f8e4301c6376c23783c9019e51dc3de41379dd6039c76e80bd017e030476f8e4301c6376c23783c9073e112409b8cd30d7a1ae483e873f2726158c21141379dd611241e480cf017e095c12c8ebb208a17cc1da408d9dd63bbc23783c91dce037c72180e301ce376c76e802f026e3ba422483f7011a0a4c66a413781c6376c01780e7026e3bac23783c9019e0c5c2448cd50eca14d484787bd04ae1bd218bceeb088a113463583a51dc904de77883d100fe0184775846f0792033c06080bd1a32346c148827519021d9c3b28763213a423c3c9800f181e038c19f81931dc63ad46ed83f71d3a00bc77480f906da11142268137206a3b9418b9415039e3f0a19fcddb0a6a0cfc75d43f79bb600bc02d807f1dd611bc1e480cf017e1124046848919aa095c3b18535181e003c8a18eb506aa3b8a1e8c0e71db90f2e06f8e4287930fec77583851dce0ff49bb8ee4874333ac75a437198fe48fc12b86f51d750db6045816b22a50c9e2718e9c84f311b406c84890ece41f484e92ea84bb019c1ed89b883d30ad40f4917704ba46843cb8291064e1ca476a83968287253c1cb402d805a061a062cf83189500e60338c4a80171a0400585cf04d2119a005c67f0cf6432c06290930fd619f4323844504ae17441e883cb27324fa461f8c4300be002c1368c2f191a00e498b814318be31a40c78278801719fc33d90cb1886017c33e844500160254133807318b6317c623846b01b609c45168c691a0e315c633839f0742063c35041178ab6045c24f4337a06646fc342417b82f646da16bd3a7067a45c489642bf992e1a1215ec067119d052615f814904be05d405791ce8293052415f9446829305d40d781b70422052415e82bb27fd05262cf8833035e05d419b85ef067a17b416b86811a3e106c20888c90cee04dc0a4433785ae05d42cf85571a3e20cc2f7833705c60b94028811d1192106a19bc62302ea0aec15c8337035e36541cb433782ea167c15f854b05720aec56b837f163a4c8c4078f1a85af1b4c2cf817521aa20cc2ab8f9705d242ec15e929113ca178a12fcd1f10660fec12f83fb057e05d42cf85571a3e20cc16b926b07f602dc124922705d109261fd80af05760ae41bf8ad70b9a09241e442d782ea0fec68f944503f207f477d80b6857f20cc2cf8557041a15dc0ba8d1f0c4628cc05785ef057e083c9fb42bf815e17bc19e82b9072e2c44284894e856711949a781b8855702bc80d417582ea0aac1758a3285570cdc31182d705660aac419859f0aae05d4106857706da152c9ae82bf11dd0cde2cf85571a3e047a185c3471cfd0b5e419859f0aae05d4106836d1a3e07aa159c59f06da155c4198175041a347c0f588330b3e155c0ba836d041a511405b42ab9a3e167c2ab836d0427219447841eb8b9e0f820bac1eb03b60db42cf854b0aae347c41981750b7e12f410982ab12ee2e9c5d08495020e12dc408877717721c8c175833705b10aae1098d1f10660db40ba85bf097a07ac0ed859f0aae277c15582b312ca18b456485c485672df418587a10e460b6416b806705662be2185d13913b22f6430a8bd485571dcc3bb879d0e461d6a109c17503d6076c1b6859f0a96347c4198ab715522abc54f8213092a25944838773116e1e7430a89d9158505d60f5836d02ea2afc54f94450b9e02da109cd1f0b3e155c4ef41759a3e07ac0ed836d0b3e152c2ab88330426277c68f89151066347c2cf836d061607ac0ed855706e22ddc4b9811f0a5a0b6439086f102ea021422682ab1cfa08d41dbc391068d0dc6419830b076e2412185c59f0a9624ac68f81eb0b3e155c4ef830b0eee1b0448a430b83b61c8c111c2d905ae019c15988ce842712f44c68bff17a2125408384b70eee1c8c16c82d700ce0acc58741eb86da167c2a585571a3e20cc3038223097a07ac4c68bb1157e2ffc5e88495020e12dc8dc87730eee29cc3d586f31fc23d9c5a18245183d07ae4198d1f0b3e155c1b68223097a152c30381eb156e2aa471288b705d60cd41a3821283d720cc68f859f0aae0db411184bd07c2152c30381eb066a0c2c0f383471d990c2e4f789fb129a28240839027092a3f4c4b289cd125e1dcc12287ab25f2288a0f5c59f0aae347c0db811f13be01ec7328e8d1d123a2c6dc81e703d60c2a12fc3e106e1088e4198d1f1ada17ac91a836d0b3e155c31188f907ee1cd451386c904da097c2068223135625745178d05124e021c20184071b61088e11189fb129a24bc8fa422384be341449381e11de6100c2eb82231ce910364f78aa903c229521fbc36d11f20dc693580b686db20cc68f859f0aae0db41b8854b081a17bc08f820d0836277c0718f971f02188c00c801d04da462c21d81a51cb20afc73783f71cd110362f7811f041a181c06084810c2e2bcc20689e513be0afc0d28bb1121e2ee21fbc527174d0dc6419859f0a962b942ab87351a3e047c1b6820d07f6163431185ef04da1b244ef81a51cce397c7358e6d1cde36d4734847901ae135c599939286db347c41985ef095e32c40e58205008e106a19cc33915090d86195833315650cb6501832d134d0b9e29e93b2855b131c5fd424b89760f9a124c40f080e3cfa116c523115639fa109c11f07c2083425e89df1cf1057608f8bc911ca39fa0a9d28f0492057430081530c4a0ab47ed415382a6) (q (ReplayFast.packedGroup 6 0x53c776840f0fc21adc3b586af211e0344003858d091211c42358ef11dd20dc41268edc81e71044775808d0612053c77680070b1a036420780f2829f02340038c9b1bb61634773814f1dd60e1423680d902423b942638177088a09e424485d30ece42749fd84571d7505de0908ee501b21044003858d011a404c7e08e43074a1f8477486b7089214c20a7cee71dd6023464d8ddb08da0a54090c411000e16341b1943116061f4a079c44508b20f44244403b8fc203446b340078076346468d80f31dca014c1258eef033a001c0788f7d18ee4c040bb8183024219d415c8d6f094632dc7e18f930e75001e74e8eeb029e3bb41258eef01e63b9400383fb1dce136c20b8ddb093e0fd42928f9902563ad429e8ee90eae0fdc222842c89a7120c06644bd89aa12ea125c24b0823346468d8d4c84973bac0a78eed0b1e15840798ee500a600ec7be8e9d09b213cc48d40f3811a10441258eef029e3bb477580f31d3a13641e08ee681e702340cc87b701e5092e86a808d033a3bac079cddb01e606ea022c04504950f065b687fe86c70234222844d0612390a0a7ceeb000e053c14ac4131dc9053e0a790d51bb5053e01d808d00b60364a1886ad0daa1a8c0798aed023e06f40dd8eef031206640cb819b08de3a7475a82951dc604ac0778ca5181e0d8c46d8563029d03ce0b581810781001e01d808d000e3b9407992251bb6146c26a8eeb28621ab4211d02f0ffe3b9a208ceb502ee49d21e0cd691c8503ce776803b1155001e079803b000e2dec77640f3800e00ec28d40078076148c26a80f31dce00ec0468eed0846376c2038411088a12f47cc8eeb08da0364003907d21ee1d9c35b84890fc2163c7218eef03024adc0ce80af037d001e22280f31dce014c01d808d27260fc47748399000e43f47bb92a100da390c2d886af0782423c75a808b025605ac7be8e9c88233b9c01d8fc1074a3ba4208842c8847014c046807681e73b9c07880f31d3a3ad421184d502563e6425e905f1bb512f61fa8eea884700ec0788e9d1dce014c211851b1dd9108e04684db0652101c21143c181e605dc63c80af03dd00ee77383c11dda3bac201803b0d0d127e1fa8f9902560c4475a403b87823bb477584ad07f6127c25e8ee51dce12ec01d8e431dce12f477283fb07823bb477584ad0ffe106c3a6877d0a1a163c777819d0302506a25ec49f07f60f047768eeb095a0f3c1e384171bb63b9c216840d89761f84359877d0d5a1b54208850d1dd2163c777930105ce103474e449f87f60f047768eeb095a023468c84d51a623b9c25e8115021e1b8c7b983c71bb60fd47cc877d0a1a163c777830d033a05dc7218eb5082204ac7748e9d093e386c31044bd87823b9c69884d507f63bb477584ad011a0c24721803b1dca105c6ed83f50efa14342c78eef033a06ea01dc7ff0076113443e44bb89ae136c7778f911d39127e21d84412766032457086fd09e50f0677584ad011a131c772849f088a0f0425bcc9b1bb50f0625b803528621abc3a183c11dcd12de1fe8ee6893f3bac27c84c71dca113421644378b0241d4777442d861a390a211c0771bb5104620383f6881b04ac75a43f795a21f821e5c1b9015e2b4a1e1c04304950db6025818120e202bc7d443579ee6376a18bc0d528ee022a163ccd71d390936238846f1de22eb4777424b811a3e020ebc44d0bfd07360468f731dca40d426a841900f2499c77391c51d763b747218259183503d63278645098e3b62046c08d062e3b9406080bf1e8a3b7405e8edf1c86038c6ed824b07923bac1b6844508923ba41d282e71d6a07343e5816d1ce603d402981d724b1073612580bf04ae096475d81cd00aa0b1c1264317818202fc7a28edd017a3b7c72180e31bb6092c322865107923bac0678d191a36113418b8eb51ad231fc0b6825704b239cc75d80f500a21c5467483990b7e0f0a18bc0bd017e030476f8e431dd611340718ddb079231fc125864f0c8a194405f8d1904ae0d5a14fcc7d1dd9092e1e583f71dca0c5c060808d017e3d1476e80e31bb6092c77683c91dd61f8463f86ad0d6e095c12c873f0ed63aec65690451de217cc300829f1dd10fde18b80c1011a02fc7a28edd01c6376c1b6c3c906da31fa1e8c46b1dd10c5e0468eeb08923ba42268ee528d20a4e68c8d1b0d09092e07180df1c863bac773808d0792030405e80bf1a32346c2cd8f4505260c5c1e88ee504963ba48b1858709aa14943ab43d181823bac06784550ece41f48b184d50ffd0cfe7d186b6862f3b7475d833f21ce48fa125c3a50826166c02a85cf0fe61aa412583e522c640b427184df10110a4e060808d017e3b9c06f8f451c863bac2228449089a3ba477283a5052642741fb833e8527111404680df1c863bac2248ee9089a3b941d282e71d6a4f1c29c80c1017e3b9c7a28edd08da01848b18d191a36138427186531d3a17f40c591d91de104de26a9392811b023477380bd017e03047758eef1dbe390c0718ddb005e039c76e858f1dda0f2409b8ee90526111422683171dca3bc41d2827507a21f7429a83f78b9e104c70543d19dd611347728edd06db095c12c8ebb00aa4a0a149c1371dd202f405f80c11dd63b7c721807f01c6376c02d80e71dba11bc1e4829304ae096475d86f5208a3bc42f9827516de1bec2b5860f0ed10a4e05e80bf0182) (ReplayFast.packedGroup 6 0xc2118ee4807f00041e18e428003000c77280071ce600fc26a80011dce3bac00880d5089a1ffc23683fd02d605b483e8eb50ece07040984001807e02146ed80d11bb613540018ee50076001c7398ee723460004356902f0daa34bc05a810d15360c9a01fc0071ce604e401d90351d3a04a477780071ce603ac0018ee51dd63b9c1fe846d24a2137436f90f71a5d000e01d80071ce6000c72181371dce3bac00880d502da3ad463e8ddb070a000435690351d3a10a40948eee8007000c01dc1211c8601f402180a31dde3bb40038e73011a3b9c26b803b0142111422c8eeb1dca1ffc3a0803e8077028c7778eed1dce135c03e80071ce6027c75a80ed0242390c0b580451dca052c775803b049501f6051807d1ddd028e05181211c86116c14940a388fe001c739809f1d6a03b40908e431dda02340a78ee5029a029405180dd02d600746ed8cdf074610ec36680a90a4a340a0a6c08d029a00748e5823f027d05360a78ee50a7211fc0038e73013e3ad407681211c863bb40468d191a3602840b58cdf0d9a1a8c0c28165087e05641d68525029a062c0c68e9d1dc6344c60241659a3240ca0a7cd1928d240cc9e3409f8242390c046814f1dde14f40d1817702d633ac0b28019004e027c122870082ef3bac77681211c86053c777847f0a7a477c77280071ce605dc74e80eb19be1b3481793971dcd05de0a78eef034614f423f808d01f21eec6a482c106f20c8a0a7c1211c8605e40a781211c863bac03e8eed0b1e15840038e731f2e116422d8ee527fa12c42cf897a829f04847218eeb00fa3bb42c7846f02d63e5c22284591dca10240a784890ece41f43ed8ee6829f3bac0908e4302d601f484180db04ce3b72090c0071ce6048409cceb502da0042090c12100fa3bbc29e8ddb1dda3b9c203847f1dd600440b593911f2a053c74e41219dda3b9c77584030241048e77680071ce602340cc80770032012409c8ee5214251ba090cee71dda001c7398eeb002205ac0b68eb502423a740a7902d1dde163c091414f800e39cc68c858d02463bbc29e8ceb0b32009c8198f8e8247136c2368193085203dc3bc868d0a1d04860cb93911f0e03e4a05859e80fb3bb40038e731bb600c4a208eea80d72b44036403b88063b9a008ceeb01aa001c739803700763bb403e8ee5081212c467f81d70d7a0044035407d80763bb477580d5000e39cc01b80851dce100c2368317088a112477483a500fa51a4173853927e63ad426685250242376c091831a82430e940248e8516e901f67758ee708da3bb40468eef0b1e358c1ab403b9dce3bac0038e73006e11b401d8ee5089a0ff418b403b8076023420a807c80773bac06a80071ce600dc6ed8d691dca0e143f0803b0d5a1adc22284490ed63ba409b8ee708da123c2c681211dde0a049f98eb50a4a048a090c0d508da123c2148e9d19ae03e4090414b800611640469013000e4924046800702ee013c22c83a50bde0fa2001c08d08b2404c209817f000504de2098eeb026e053c6ed413781aa04dc773846d000e39cc01b83a509aa0fd403683810dce1ab435786b7205e423c3b583f10022060c74e84e31dde093475a818f02da491c8ed808b0f96052c2568525088a095c1a48f4d191e0f845728296849b13541d28ee7026e03540038e73006e01b435b876b08da1ab481783f10022060c74e819f09c63bbc030807f011a093424080cd001a09bc0078ee2849b3b9c23680071ce600dc06a806d0d5a018403f8ef1049a3b8c13d800e849b001c739803701aa01b435b876b213a34643c58edd190247642b588fa83070fd47cc846d0256494475a8eef222e0b9a0bbc4592026492487e414f811a01f209bcee708060a7c1c24123800e39cc0b680ed0d5a1a8c0a6808d031e06347778ee308fe3d2a090c44d1dca11140038e731d6a05b4046858d090e3dcc6ed87cb04ae0664003808d027206ec00c90b10aa210da07bc0eb09ba15bc92840458fb61d2466f4009a8622c0c24540079dce0114772814f1dda1044003858d07fe00242568553099603dc0908e9d09b64f943bc902f0daa10a49c9812b1dde0e847744121800e002402290252601002620880071a3604dc0908e4300123a740788dcd02450026046814f1dda011477283ff09b6002497183288013053c77684db024e048472180451dca001c27985730af6002475a83c11dd504de04684110612390c090ceeb029e3bb40228ee507fe1044003858d011a11b41b180d5024212246ed87670f6e41f49cb8e9c81e73bb42018eea808b3bac773814f1dda10440468403008a1d9c84e81771dd203cc72187e1096d03ce22c8308808b3b9c09b8183029e3bb4201846d00a61044003858d008a376c06c80f30912390c22287e107d21acc3be85cf041a12f42874183882250820bbc14f1dda100c83e84bd272504de773814f1dda100c2368411000e16340468183074a208c77490131c86035422481770912376c3b3824d20fa04da0c1c4ad1dce053c77684030822001c0468d191a36060c1268ddb04f21d9c84e87e11c863d8c184427981b2053c776840308da001c2c680f30912390c222840c849b3b9c0a78eed080612ec125c4170651060e26084ad1dce053c776840308da001c2c684d50a1a1de43bd902f0ece4e4c77492ab0ae611fc9d991df088a390c06a848882ef))))) (q (q (q (ReplayFast.packedGroup 6 0x44c6c080d50192419c60380ac816b17bc057827d016a03461228fca816b17bc05791450c26511a002c0b5000a01a63119078800b02d413e80050a961c7416f85aa800b02d40688069000a035412285eb0442032c1c98a6e81ab16b421d91dd10261d7a05ac4530caa41e400280b481a70064013901d1d1d034632a8069000a16b433d8153058219d43298245035a505405a907880d316b403485d10366001432a80b5a06602a62ce859902e901a633d8d870b5a173c40089bf0c2617bc1d8817f000a19ec32a8d6d045e4e6481980a90af6165c2bc93f3197e41e4136804f1d1e02d41c3836515ae0d0419a80691be102d60338b73195e0bfc4ee88f8815320042e78d6d045e17bc9cc800502fe289c30980a90c460aa483c833523ba0324833823513be0d1c3c840a98caa20042e78d6d045e40cc2d685ef273200140bf8a27137e184c33d826d18e2013c74783a713be02a40338b73215e0bfc3c888f8815302f41c3836506860cd456b8e76800b17bc05480b503f217ac2d691710cf618440fa81fd015e173c9bc837f066201d41a2800101a200147818df081a30dfc1f68df11e2a3c5c2008efe816b02a42d686130ba217bc05780d106fe2b5c9ec80b5066231f41a28304816b02d4068c5ad0bde02bc2e880a90cf6195415c86750e7246d49788d6d0d8608ba05ac5ad015217ac2e885ef015e184c4a0867b263e19546c08d8713d235b4117939904922e2c5a68b2b12e62bbc19789e0815319ec98f85ad22ea154c49880a921761e142e840a9857619ec2d6861116c219ec2d6861103fa45d42a9931f20560d149b840a587b20f3c2f840858cea0212051c04b009a42ea04fc6550d3d023e2e785eb08ce0134567406d8a9e1144036406980d245f431180011d8626ec4f0894d135627ec6fa929e81172e2450d8a7503c22b02008c877002102161a3831c80db19f46c5854f010a10cc036808b0d0a18f452c824721923c4c9a3842b06b23cdc217809f036e18f452c801b011e0f9c2f6850a813f18f478983591e6e027c805876c813f18f452c801b1b4217b41f3808f909a119a045c67d0a7a1a1432c8022810b153c33e8685249e18ec0ad806d0a9e037c5ab406d8a9e19f4042806d0a8a1a14044808b04da0254046cfdf0c49022e0368269249d01b6042854f0cfa14f4215808b0d0a18f40448f1306b23cdc04a806c81170214217842b004a00641648fb71e263cdc65f809504da153c33e9217240e4a92042c0850a9e19f496e8540810b0914903802280db09b423382411f8501ae4ef91f88087019c367403f80ce244454888b8807b12545e5402d8aba0274016403b8f8e1fca01bd44506f9001e2d38609000d004645088b503c2222a004c5550aae0832003c2b70695000e57591d680030f24004816b0022390c77580030002036401d400180023ba401b8ee7272643dc35b800902d600447218003000e39cc867803b9642376a004c03700063b9c0008ee9000e39cc77580091f0e376c1c2803101b201aa004ceeb006e000c77380011dd2001c7398d191a361634004803b1c86004406a84491eea05b41fd8eb5039a048a01dcf970d0a117466740099dd600047748ee708e6376c1c28008806f000c0cc808d006e06ec01d803709aa000c0cc8d191a3604f40be803c8013000477480071ce600c406c800900da3b9435b876b0912111422487351c8500f6003928d1dda06640008e73011a06e409e9035251e4e9c75a945d13be21a40ab814511ad00ee01b84d5000606640008ee9000e39cc0468cd7206a006407e80fb15da06ec75a82e51dde15247c18527070a23d44368517116100de0b58d191a36004405140039dce023474e803b0006137426d8eef1dda2bb40b586f90022390a001c03b0006001c7398e9d01d600047748ee7073e11cc030808300864e4c01f86d70ea2423c40184250a4a17cc01e8eef0a4e3ad4042816b02f2390c01b808b01a6023c34e8edd04ae071484c4085832e0fec3dc8162807b02340ce8fdf007901f62419364807b3b9c0008ee9073e11cc74e800300860fe401f86d70ea210942f986dd0dfe4054847939307f600ec0038e7301d60184041808d1a32346c778860b0c1211dc75d803d0d3a071403e8eb50316027c042816b0212077c04780a39976390a04fc09f050e295a04fc3891dc60da41a4825504fa0e5a042c19d011a027a03ec06100023ba404180071ce603ac1cf803d0d3a07140ce84730ea210942f988030a4a0fec04680451dc6064403e8085013f06fc2cd80f2810b001c739803d202a423c0b581790212390c0ef808e80fb0e241b4834927a230aa022c35520d100fe74e8007007e39ca021c0071ce61d347cc803fa7e204aca1982ed1d6a408c771403b9bb6000c1c280071ce600c40008ee91dce11cc77580d9067e01b2001ceeb088a00047748449088e390c7728735030a0a4a000ceeb1dce000c772803f1bb650c435b876b213a036402d80430002390c01d80451d3a335c81a819900323ad4040807d031e3bbc23f916280fb11b40018ee5011a41fc13780cd09023bc413a84551dba11148aa404588da00ec021804500063b9401f8ddb28621ab436a909d01b2016c04692511dde166c140813f1d6a09bc040818b20fd01160038e7301d203ac163404380063b9402186ad286200fc6ed404389aa) (ReplayFast.packedGroup 6 0x15c302867500ce1bac17f817909e9015e03393b3246e0bfc37540498226051c136900100924a64a358056809319d4033849907ae0124261895b09e20bfc4ee4113828e0b0c162811324b2048c7bb819910f238a2072d1c501ca01da091c14705860b140899259033221e48c7864f0cf6126432b8d7f06d650040b081bd030e048c2f84187826a0c3c17f84b882c30b1416192590c9e138c33a819d0705044e0a382c30c9e195c0b0818706e6044c0ccc3c72531044e0a3864f05860b140b08187231e0b040c6806724b210c40cc8113037230a423f81bf288a4a540e082fd04a50706375895a837f0b0c10241b9828e0b0c162818d0cf60f3410241878ab609a40c3419982c2051c16282c124fe06642ad82691fd106660a381b305fe0c3c0cc918f09721db20d9c6752261066624c8fac83230b444594161893205840d18fac82c3051c16282c10cf6360c0b041478322066485084990cea195c0a3818b07ae1bb20ccc513028f051c33d8b01236906460cc86750322126432b86ed0f8604540de4199832219d40c6867b236a16b433d84990cae141c376804b13c9064633d91b50266488c32b84c5206506360c6867b09321d142dc85ba831b463c9d3876c80071784001418b882646ba0c2c1330cea4ea42098133004e19d40c286a9275106160998675275200146484183a172236a0becc9f19421a120bcc19d09a505de7b490cd21b613320bac1e9027905c602f93e682df173c02a86e50401055e2e7913681bb055c31880dc82db1be43ef826c82d74a9423a416584160cac0004163887a150a0abc3bd257625920a1c68f1219050603382a9028643541868c4b1b15031e0e9800527ee074c34692e10d2a1d7495988ed033a1d7497085530bee16fc0a092b3262a199c2c588d907ae0f1c0da820d209a3d74063863f22ea0802063c20111120cf49e78157018d0506970881b09ee44241ea93f709ee44240b1887b02820ec486b91850f3e1bc434690c10d1a13dc87181030d2a23b40b781b510e9058e27b92e10e4e206a0aed0bf11b5056e16988b682b31be40718f730385055e2da8a9c829f45dc45b414d80ce0ce457f414b8192183209fc55325724aa209ec8df0d1a2382065c7e707b2032c4654139a0d20c9209bc43f0f7d04c60058d8a818b019c910833d03a20312065c0cb22bd04ae83988ac8227126c089412984ba0cd2091c67105b9048614782a28227009c21a410d80aa2f9a074c2b9063a0c7c0e480e9273504262e78c7113c903f617a890c81f712644a540f582a60dbc05c82ae81e70dbc3b640ed86de00e2074c2bb0cfe19648b8831306324c6471a40e78cfe4f6c15040e1a38a4ddc23340dd83ce171c8ca82d481ab0ee40f392290c55032606485172659034e842861281a3019c1ed833081931a4c06440cb80da4d32064c517267902d60a983da81531b6488d9208811f17ac42b8d6d2469021e057944680f710844a2406980a24fe201cc2c10d49004e46c8624800b001432a80130bde00e42aa868502fe002c047403980d2004c01c859d0b320524312855700f6021c1a3407b80d2004c01c859d0b320524312855700f6021e0fc882880f701a400985cf007200142ab85770a960cd4579843f089628cc4824069807216742cc81490c4a004c2ab85770aa617bca2285cf0b9602bc8268393072a047c01f815d00f601a44ef914880f71a341774039802617bca228005007206d40db80af194e485c33e817122d900e60438013000a448a009c03900260e541a3803900260e54073865525221e2c35586b506222bcc0dc88292536067403d859d0e96002c19b407b800a20cc68f8d6d0ee1004e01c80e70caa004c03d929105c647dc9ef86b51a6a192c07a887e80f700e432a80a90f16039c00986b50372067419885ef00f6312c3428d870012047c4ef87f5129102a63118038802717bc057803f0bde02bc00985c90072039c7b982a9036a19546258685094a361c2ce800918e2289c4ef80691cfe39f42078db6802700e41c986550d560aa40da85eb000a17448fb93c90c8e16bc3118013094a361c22080e1043a075201cc5eb000a19542f78087036e02a403d80b5001246dc31280c926ca425401c86848193021c1cb80a98bde02bc002865507221aac31280a9242e191c03985d11e9a11649729008816b18942f580870bde06dc03d80b5277e1b2a05ac0870bde02bc05481b700f6019c44340878c4a17ac2f7800502fe0aca002c65510320012034cb77149a25cc0438b7d01a6388454f4005800a17bc05a8502800b032403486b50c4a02d42d693ab0bde001480180d303de032c28f81488197458c1758213171e13ec18540c9816a01a431282eb100203240fc81db0caa19ec92585ef171e091480d82b08193195433d924b0bde00141948613048a25cc5958b9b22962e2c0a2856d092e14ac3c488e30e6602bc8248a9e816b17bc00280b51c0a4dea05ac06926f6166412f8624815b24149f0887280d317bc05a8069000a16b433d8655015a0aa43af85eb22e2032400d801926f2054c8db8d811996032c1a9906c819301a405a82a90ebe16b433d86550192445474740ad80d202d42d6867b015a03242e883a51b0e0f8a064c26521e102b6056827d01a102b600d80ad0b5a17441329378815b17ac00c80b500d209f4002865507be)) (q (ReplayFast.packedGroup 6 0x1fc34286ab0aa620f43bf8838822b01fc32c86570caa207441c884f01f61c2c95a411381d2400c41c80fb0e6203fc122882a81ff020495e834f06a220741ad82b7104a0cf46b78265072d03ee07687fb01d20204041807f0de21e1c0b99031103a4d0441e40f3800a03a2077c005109d03b60da80e98fd21a3c3f840a592820294057913e814b029498a913b1281029607480a50c7e3712074c0a50c8625049d385f128c22d9a052c2b90465024e013866d04fd02469d281d1067a0dbc16b867501d10236033867926fe189c8cb40798552023202bc6570a4622ac6ae404d86ea4102020c15d116500e60e5826c8033126402480410032144c02680390cea015c2784075836a0d1a02bc0550cea019c0998f83022d00e602086570092015c01c8019009a19d424c85ed11fd013628986750932409488484eb1f421f7c20d401980ea010402486750932195c03c81cf0122024c00c87c300aa01444b6804d28021db407681670552253ca0291ee812701e46c5865700f2015c24c911f0072284420f84990cae01e401c86751c9a0102048c057132601e60208039009219d403384990c8e1a04a228c4b00f213a4049940f09a101e6033804109321a0401c9445189601e4a0783012812134203cc0410092015c01c80790052191c33f867527fe17a203cc4990d0220ec32380670cae02440498d5300f214440a340938cfa191c33a8067018211dc62584e906020c1c96940918d02191c33a806709324094268807901824894625940f09d101e633e867500ce4da46a9929525fe44c4a228078808303bc8b884990082144c8d48041014a49f404880570cea454402480411a62029437193c70932250c1e38093021e496404885130cea019c32b91690cfe045c0398cf70f6d03be2f68040814b010404980910a2634c402b8049093203bc26590cd078e048c6b780fb014a03ca07dc6750cfe19f43b88f4d047601cc0d5830309e903ce024803900ae19d424c8657022646d2077c0410126144c698803900ae012433a84990cae1a042a9854d099246d408a824101de16f400e879509d503be2898499232218649ea841a8127144c01c8057009219d424c86572662066494c915b0d020f5c0c58f2d02250246020803900ae012433a84990cae024404991b501de066408940ef8cae012404986750082015c24c8091007246d49d2858322d203ea049d3a50082144c02b80490cea019c24c86470d02442c26590cd0246043c04984f10f6e045a048c0410a2634c402b80490cea019c24c91910dc204cc04886470cfa442c944807901c61eda048c0410a2612648c88133274a34c402b80490cea195c88f8737012203ec3889311251e0452048d29907ae4962020c0410072019c24c80910d02134407780ff04da3de407940ff80ce03bc8e280f3a826312a077c2a904da4714381936b1895024603a8057236a178424c86570e6e01048c7804901de3cb4048826721ba03cc33a8325063a04d494e409180ae01048c780490cea09b404b809101fe3e1419240ff8a6e1db2077c675026603fc022832480eb00e42f8404b8cea195c59d91b48083010400d804b21be01d433a80ee808301d433a804101df126432b91ff09e1010603a80e50232409402482ed09aa19fc61f8c53186e010402e811b00520e6486e90ad0fd630ec8e880ef0dae1a740e390d91885046e33e8499023606cc7c7807300fa04e664686248237019c625867509ea19f432386751f1e01cc18092970bd1046633a8499098e13c2052c4990cae061463740758072015c024867500ce126432b813300ea131c02980e5022e32dc63780a507c9045e33e8079074a4e7a08ad1690ee101e6625900d00e501d603a811501ca045c03c8c8b06da09b203cc067251501d68128135009201d418a80790036012c86e80f323d9027e2ac930a80f3409409983ab023501d609980570cea126432b867d0a9a442427189090a8225fc03a811b1f7a0c0c6b7407580ae012400f87d88073015c02486750cae01d48da85b10b5e01e40a0809f02660c1c80693c503ee046402590dd241e00e208cc05700ea46d40a0809f02660f342d793c50f8607dc03c900d060e04d42d880490cea35fc01c816121b9027e02b8075236a488c04f84c3242d027e02b849900ea027c8da8141023242f403c85b1009219d411c8d7f068e45c407681388233015c03a91b50232488a0a0c05700ea25f208cc4c5242d01e62f7804900f2154c2ad8119028206f208cc05700ea46d42d88499013e16bc32b8675050604cc03c8553054e00dc33783cd0ab604d408c8161812206ea03cd21700eb019c323868116ca518c9b1868128c6191c5b2805700f2002c03a8179061a45b203cc1610d02002c33e80490cea12642208f6d1e9a4a249c281f900f23c7c27a90f9046905e60338c4b00e642f41db41618d02518c3238b65001619f402b804900ce126432b84cb1e9a051e3d893628247061408d4113a2d216f202bc1130f86015a089c2c505860ae4325865724b2015c8c7924b1a21015e32582c10092360ca0288d28093015c0a382c5031a012433d8d830235015e0248051022a012c3e189e5037901260a381130c9e2d9424c81ed003a5034024826500aa4a6471493ab087501260a3864f0226007424c81ed281a08fc273804901223e5c027929912b6) (q (ReplayFast.packedGroup 6 0x1941709377057202bc32c82ed0ba6173c001838b07ce057c68b810d074e14fc62b8c37186601cc8b68c5b19ee03ac13586251a0e1f3463340038b9e019402a82e10572196405381f1003e00347e183a5020221c4022942b042e436400140a780aa0ae432c825104064ccc19285b70ab217a414790210d09003603285cf00aa0b8415c80af0cb207c405380e727b63f1c2da8073060233dc382800d0bd1029e15c801f015e202405383011b1619fc32381a10bd1029e0398d8a80cb0ae405387fd05c60854339806726ee312c15c865900ca055c15c90fb0125029e15c845705c5028e2f8835f000d021e1de81e701ba021c1998006813f0ee44894099800a1db2043c2bd010e019c00291e8810f0af419d8067117e019c15e83db1199020e05f80c11d81007e00f8e9a8103184c5df916b01a501ee3f68c9e80d718046d040279fd640740b1401d803a0d84196401d80ce05344da4007a65a0204003809f2892009c056801d051601ac05f80a70036093a00ec005000e020404f94490146154c00e8027015a01ec4828087128a24ec0d285a514d63904a0e8098804f020404f80a300f624aca248873010e41ec47580b3010500762208029004e007424e8f528167154c32b8d87236e424c09e8145187633947cb844100520552041c0c5122a5124003809f120a21cc040894525b2020c42c40a3800e4b64002893b0106001449d854b000e4b64a248873013e2414040894510b2245424d855f0fb21fbc2b9857528ba458c0bb409f810e41ec4758081128a001c96c809f01462294002893b018605d2051c2a91a89027e2aa8087000e4b64051809f027a19fc252893b236e362c08f80c8813f027c452887301660316002893a816702044a2800701664b6204fc0a30aaa021c00392d9013e047c062867d0d56485c06a40c590e6021c00392d91256051406292170d0a035649d80c98106325a062d0931929027e0518873010e199c6c5940d212624ac0a28c951876027c07240a390e6021c0408945000e4b6408189df111a01c449d80a3027a02cc4528f651b1650340f6892b01ca2582051c0071826277a043c1db000e4b6406287a10e46021c05180070cfe51246c389de818b001449d81db010245dc4a240a381022514002893b03b6001c96c919f044502661d883b9190623e2043c13d007e42e2040d32d20f623ac00392d9000a24ec0408555010e4e3401f809902a604f485c871f0f3a1c2405188a520060aa432e8237122a221449585f109ee14144ef89ea814745e44a0861523190266003803f010e41ec47580810aaa001433d853b0686080467a8684810f001449d800725b2020e0f3888e8103001449d890520f623ac00392d90102019c0a9938d027a079c85c871f0f3a1f8c4a085ed0ad2256a040c00725b2233c040894104424e341a181648103233c48280051276001c96c85ed271a03544ad402d820600b2003c949250e001c44b8940800f028c49d8081027a4e342e985a3010e4e94467861f000e279415482210df2089417d86072099001e051893b0102021c9d288cf12924e3409e82b70cca020c32c88a50132078c00389152112251424a868f206624ac2a58932810f028c49d8083120a25240ed911d0f2e1e843d1870d010e2294995933710e61a3c4a2826312660a441758624810f028c49d8083120a4e340ed911d010e24541de879f0eea168c4a48665010204f43478933268224ac82684950d82181c3a38103274e233a043c083014602bc4a48099019207c409f923a810702bc040813d12921964903892b0bde24ec04380830aba24548198495128a03142d288cf0cd21cb4a014087815e481c4958873010e34c407488cf01524e92074cd31122a1254040813d028a252430f868f069a24cc2b08515106502a605782b9067a19d425f90ee810f481c4958081027a21cc0a289490cb224844078fc50f121ccc85582bd119e0cf49d293a70da6428c9f48eb71ec61602040c9490102453c91d4081814624ec9c68087114a078c0748915120a0ef415d89490d2223ac057932b010202b4588833d119e17b44a08221041638ec46a8e44810f03a448a8905014624ec1de8949271a021c34888eb055218942f686071282024405488ce81d30e3c2a9932c81472524002923a813303a405140839292020c0579286810736a4041809880e3032403840839b5234ec16d808281d32524801923a814724ec9c688a503c6252448289450b4a4cb40518873015a1a4447580af01924c541d8913914d61e7c03d86f12416438a051c94902564a1a041c01f20a607c40a540818146029a03fc07f0d2a01fc07980fb00fe020407f80e90d1a2172040c0ff010603cc03f8081022e0f6c05a80670d1a20b47ec8821274a074419e80ef022503fe079807f010603fc0ed808300fe1a349d28117022a208208bc07f0d1a03cc42a411583ce01fc3468806822701fc349884a81ff0f6c07dc68d10a903be284928081db001432a928f03fe05ec1548f9f190903a68bb91052085020e03f868d106101fe03f882f0d22217a03fc0e901de020c42d80e920861ed43d9873300fe203407f80fb1056209c41c407fa0861ed4386880500fe255a041c113101a03a4041881d100a19ec03f91750aa620e407d870b04c2078c07740838226203408a867b01da1fec07480810106) (ReplayFast.packedGroup 6 0x175405f86d113f5033632a86570cb204a433086790fa21e6434689fd0d16286a062c05d03261374049c03f1b0a350c62a8d25017611bc138822b0125030601f8625271a02842f29170817f195419040bda21a280a05dc03f2822036c62240ab8d0613dc2cf86350cae18ec275812e814302840558c3d045633b2055c2311b49028601f8c4519e2089c68a401184da004204ac51f18c1023e32c865504ae0042044c6590caa04a4003407995ae16844794077834a325a01fc03f0112195432c820100221afa01fc0070112196401f865504020a9403b916119e901de04486550cb202a2036cd5b080a3562035c6550be101a638d80638d260642026c88d00d2034c2ac828d07b22c7a01dc12904b500de0c188b28057040c01540278a9a126c7f5901d004e2cfc435402b8d260102011c06d0f1e008a00dc0990017001432a802b00c617bc35a801b001600ec0268337021200da01dc0630bde00140358037806e00ea035c0bd017e006c2e78edf13c9002e154862500c603b4015800b012a4c5c4f285cf08c1002e32a800b0d0a018c2f780ed05ee04c435a800500ee042410c401b8552189403185ef01da1ad400286550182185c00d800b05ee1a1403b8109007700ec8c1401ba7fe006c050803880c741342f7861b0bd60a2435a80050172066c1c382451f3e3682022c28925ca02ea015c5ef0cfa19547ea91fb209a17ac022802b00f2279432684e4808b413404786550cfa24c48fd940d00d604847ea800501da031430b80630a46047c022408f9262035496c80ab000d00ae82681fb03e600ac2f5807980d6408c09082a900f21524972860126c901e603e81a908f501ae0358289209901ae03582a90bd6189403c84650afe065c300945680f30aa4002940d23f619f432a80b900d617bc31285eb22e2148c26a868512620e2412b808f0afa14cc03c8da11dbe033c1b280e30b5a27940b782ed1156047c39c82ff12b60bc416785df192609dc14d871320ba471c8e880eb1cb5023e1548005281a47ec03585ef0c4a148c2f584a1011e47841b282450c023dfc277408f9f0a13ca035c5ef0cfa19547ea91fb126250341548005019a146401b8f9f280a042c31285eb011e01ac06c80df13ca05bc8c140d99f0a3f6c92a854881ab24c41a140cd8bde0d92062d069206e17d2055c0ed000a05fc05581db00ce00343e8871b21720312055c2a90caa08344f2800b0d0a117410d80ab25a9023603685eb001a1f443b7879901aa0232054c68d0115023634a868d13aa406c48f808d26862d52046ca3d147e29047da8a3a80971a3459c400d9466012c34a80670d1a023499780a90032036405c81b5035e0dd40db80cd0af241340a485150b3a003497f83cb11ca05f206cc0d900ce087c82682eb0dd1036619e82a90032095c2aa8625036a047c47281b7035e0e440ac8c330d0a30c46548ca3193a016c06c827305361c3c0078fdf195502a69978005011a019c34680a90a221454006825b011608040da855501c230fc08f88e5057d02a6033868d011a4cbc06e80050cea039c0da8d5f01ca083406a81d1015212644b740e7800a019c19e825b011608046858d091ec5037600284d500ce13dc06e833d04b6022c1008833036a05640db8c3f0b0a362c3f687ae81bb037427b80e5000a06d410680e901ce08340028067075e4acc054825a81d3003410382ee81cf13dc33a86250292215c18e81b71a0d039641983af036e1894683839681bb192c31e8f630572001406ac06704b50236349868d126a1a3406e806701aa1a3433c86610d62225c55a808d03ce281206ec0c72006431206ac00527ed012e51982c1251e0dbc0a9867f0d1a039406386751106001406e80d5064a0bbc24980f90cae12643e18c131fa2012a072c0670cf2196c99782c1251e0dbc0a980dd064a039481a40dd81ba45c2072c0f5067a0014947806701ca096c03681b5262103960cf82a9047a06d40db9311019a4b947ac40dd9f76179482640d5836a24949888325019317b48b840c58d26236a03fc07f02e1030e03f8ce6801f01fc00740b780fe1c5a059c07f23e502b603f9158802b01fc00a40a780fe1e4a051c07f20fd024e03f908c80f701fc82a406580fe4012029c07b1ab9011603388ab045a37e44ef8213041a07ac792403b8a420064291400d800602bc8e782ab0007196401d8003247a107a001c00d015e000ca22905f2825000e00180b6807705a40018f1e801b000c03386eb288a35ba001c03b014619cc9bb800305721964033800d008a312c845805301e211f42608c6e808b000c051800d057219cc32c8303060e019465b80450572000c051800d0ce60c0c18380651b8a0ba2022d2a105d10036339804506060c1c00680658c8e13a4a04400d8ce60ae432c8cb70019011602a867326ee0ae432c8067189632dc0ab87c101262a3c92c403b800a05fc1d5400d80aa00ea001c0a30006019415c80af0ce60034a0980a7285608542f5804521be1c0c03940458cb232dc02240a7815e504c33982b9060217ac05385e90c4635e413640a78cb2191c2db83a9008b418423e400d801a000c02282b920a619cc32c80a70bd611f2053c2b90cfe0824421942a808b01142f588c0808b014c33982b90cb2044426084ed10860c941048c6e801b254c001c0030ce6115a001c45700aa)))) (q (q (ReplayFast.packedGroup 6 0xf6000865280770f3c2ac803b128e1be420d851708be1db4000940d209a46dc98b403b928e40fc038403599361f7c10f941280671a4c3fc80fd0bf100be0178005265d00be0178a328063247c017c68d07b624f2012c00100b100769d2833d015e12fc092401395be16b424c85591c3e2b82008c0070d1a24b2007c8970121000601a8001001e011c0e58fae801f00740008419002200943f684d50026003c32b865913be04bc32c8074804b004c000803f0caa196468481a50df209b2008c00121aa00fc008826d0026195432c8076803b49ac00040138002003c0718001007e1a0c32a865902da1be47b9834708ce00ea008c6f90001003e044800f0022000431a86570cb218ec20c8d5d025e1354278805301e24f4a008c057001f3564000800f0832256c6ad83fd18fa355a007c0010d062b8c2cf80e31fbd000601f86570cb20004007802f09aa00440d480130a2a15e4312828f1f36429408f8335068e014a009c03f0c4a000400881a90026003c2f686830c6e18ec241807d252e1cec21c93c318d50046012802f003a18f432c8031010a0cd40084031807e009469e801d1a3a09c462680d70126003c1fd86550cae19641c48397053a1c4c84e938b1b2e00c467c816b19450096007802f0caa196401285150836030402a8588804b003c0098635003a17b4000803f0d0618f431b8025064a069c3128483008a1cea012c63d00260d6401f8659267e0092017c6830c76004c0198547005d00ce01f8625001e17b4022402f800200fc31284830eb1004e000803f034600bc29e8013005e00f40a88001001e00cc20d403d807a0004017853d034600fc009403d800200bc29e847f001e18d431d803d09e24e448168f9b137e402201ec001005e003c019c515205900be060802f0002068c32a8659254a080400e800f000200fc341863d0c76189420d84831fbe166c01e824522c63e842a181b10112419c0428347004a3552017c6830caa195c32c805b001e17b4000803f0c4a120c6d0803f001e013c00e80a107f600bc6a18d2519fa09c4019808f0fb900be01f85f30002068c3128fdf0512120c02794111dbe0074050800f07f6000402e802f073e01aa017c02f006631d2035c47300de0e3435684d50e7e109a02ec01d0142003c1fd803f1a8e34a46808c8904e200cc12c87dc809f00040d1800f07f618e462a8c5908e60e7c01e85f30c0a08440678c5d076a11142248447185a3144027872e807b003c2f68001007e00f4312405b895e43cc2318cb0807b120c6d04035807e1892012c65500f10076064800e80230d046aa400f801e256c0088407081e3612008c00f12b631742018c54801f003c62a895b002231441fe8c5c802301ac32a8657001e196400e8cfb007e195432c8011187900762e986550cae00fc62280010cb2013c0a8862518ba0f9c62c84830c3a179405d846b095e310461e80b303123b7a007c00f1b12195c291859b0001003e4ad8001080a36742cd865712b610142918d9c8003000400780891891003e0008025003a30d462a806118ba319423780bb09aa19640078c510ffe41f41a18303060e021c626400f81560004630801d186a3174632846f0176195432b84130a460f841c5858d088a403424689db189a1d8c620819500fd000601280ab007e189432a86350cae18ec02d941124c6022402e800107f61014205803d07c20e2c22284eb00da36346a18523201a11bc2c68d65001e1232000c95b0112135401f86350c7613ac20980951ab2355c69c839b006a0e74118822b19ea215c0004095807e19641a18303060e02546b98d411af63584690846d04e6065411580c2812b00fc01a80951b1a350c6b28d2508de0654139822b016d025601a805b007e11b43ff839b20fa0e7404980871a9e08ac6994093807e34741158d3c810f00fc0ca80ad014609cc68a405d811200fca0884d50cb236746cf8d5b1b0a11e402e895b08260d0c6ba8303060e34bc6b58d2d20fa02b202ecd9f08f202246ad803f1a96504432a865707f610046ba838b13b640346968d6b045609c40ca80b10ba617c2012c683004a167c99d4025811200fc043941100b601741fd801d0cae196428e858d004a32e465a8cc9199a0d1c2378391091e32f4007c76304e6003a012c03f0bda189432a865919ae0094952923501424e32043c03f00ba0fec00e80ab0cae311462e8c65186a318405d846f18aa0184044851d206a31242c68c391c5e123c0c78c4d0ec609cc053405d8156195c04a895b0cae147c40f403d9ae635d42028c50803b049c931805d015600fc31286070caa196406081db04024a9442b8257017e00740628193012602f401e80870c2a17c41fd80cd0caa2fac32c8ab30cae2f0c0ed803f2526260c08383f31862327464c83bf1d01033601f86250c2e185431c89bf0c6a18f431d8ec1045201141bd40878caa2fac4878bf2807b196400e8655289a181c01e868d0cae11e40c98659178a2ad434980f7010d00f632b86590d1a2ad45d285f7001a2f1431489850c761f443ea876f0f024e8c5fa906f007a24b2062c659003a02ac01f86550cae367c6328d4f1b1a34cc138840508da08ac253829913fe280c4f985d90f4d02fe01f86250cb21954060820104ae215c0558657018a367c6328d4f1b1a34cc138840508da08ac2538299019a) (q (ReplayFast.packedGroup 6 0x400c900300c500662fb800d0fa21e640078023041a076c00c4023804219246c18000804317dc0108001001a1f443cc879b004a008c007820d03b6171c1d8919916cd00962ad8da9177a4ed2010c00d0fa21c6c3cc8001001e00b410680350072040c01291e50762461401085c0804b00d40118029004a000401a800f005a083401c8023021e0ab400687d10f32000c45b8a8112b646645494039806a00a4000800f005a0834011800d0fa21e64a0083b1230a22dc0f3869513a100d6000800f005a139c106402d801a1f443cc80030002076c2e383b10772256c8cc933a8053000c00687d10f32171c1d880010772256c8cc9177108e008e00687d10f32003c10f8001001200740078001043e000c00687d10f32076c2e383b10772256c8cc85c30c5e01a2010c62f02b5006638d80608007003c34a93250002000c33f800f0032083c10681db001a1f443cc91771b0e02d433540198002002434a800f0031000e34a8001001e00240018019a64a00e46c14003841e003c106800d0fa21e6400080090d2a4c94a06801d00061a3459a40038022083c00687d10f0200040048019001e000c5558aa5114e256200ec1db003216fc19e8897223a0292001c00f041e0834267800c800317dc0018815001a1f443cc800103b6000c1ae8695001e4c92000c003001a1f443b7800112b600740298010803b003c02c820c800300240078003003a0ae41748d6f0eda083498f9341004217b4000921f0271000600084410052060486f4021810600d200ec009001e0834001801d00ae0d1c62586f921023eac136401d96ce000e007821f001a1f4438d8799001e076c8bb8003003a1a345ed80b521e9007600482a9274e0cf418680b9207600fc035804a8007076c00482a9001a1f443b78799001e16fc00193a7067a225c081830d017240ec01f806b28ca1a3400e911d17e1000e007800d0fa2466c1de879922ee240c007800d0fa2000c4ad919b077a1c6c3cc80b50bda447459890b9154d000e00687d10e36003c1fd8003043e076c01080b52336027c85c8b2e804300343e8800f23360eec3cc9177173e466a007c0090bee003c165802112b60114016867f0582010402a802317ba00ca025c69325d90106609802d805a153c33e803e805b011400785f7001a1f44395871b0f9e00240088041005a012c03685a50d1a26540a290488097012c34685f700120064491404b8bee00343e8871b001e010485c81e70ede00844ad801105e64e82020c041020617dc007800d0fa248740f3868d139d01062fb800d0fa2003c022879900ce079c02e800f00ce079c025804524ca272c2d2800f03ce17dc0048019138a124400782cb0bee00343e8871b0f9e198435382cd0d263d9402040678bee00343e880450f3245dc3468b4880bb0ec48c289ca809717dc00687d10ede00844ad801105e6012a022c5f7001a1f44007804503b6179a029c2f3102901160228021001216fc5b382370be1011633d8021001216fc4f2803f08b638a2012c1e713a900860048021001e17dc00687d10e561c6c016868d0d2a009402980391651008601d800f0bee00343e88021243a079c8b9402185960be2007c5f7001a1f443d687990012019c3cd82b90076011400783c500420174a1093a711d101761e28ce2804316948bb81db05d217eca10400f80ce17dc004800d0fa21e64007917703b61eb42d29185076217ec02293a50042481c9dd40219afa1db2007c021008a019c2fb800f11d10086033805d2682019c3cd805d0aaa002401d85f7008a01bc010809b00e2117c221848100e6421c3124073a74a2bca038c0110f3600343e8876f00120ec403880c724ba1a5a02ec0450b290086022806700121e6c01d85f700de017486e802103861652010c1db001a1f443cc802080df04ec19e88e8808b01cc03780670f36002433d805500761474022867b00aa0f742fb40458bda01d41348461008a189203ac6c5083501ce033867b00aa17dc2df801d0ed901be033879b001217dc03783c507a600ec038855d1c6101c60c5811d11b901be033879b0cf6015401d812d240e17dc1d8800d0fa21dbc008925d00ce1e6c01d867b00aa265a033c0670cf6015422740678bee00343ea8009116e1d3c94240098d1a01bc51983db001a1f4438d80670b7e002453e80b5147201c404590b9146101c6519880b07b5002651983db0b7e230c99d8a3307b6019c00687d10e0e1e642df82010116096c00485c707622f34233406f94660f6c00687d10f3216fc8bb81db274a02a2036c6610ea501960088a670aca298a030c593029d017e019895a807300e4154826d0df200e415490d904da025c6a28257188e0184621805f04e2427c33e867b07120e443978073187610fc944904707de11a403240398da600e415480619896019c33e80110cf619fc0da83970fca425404b809d0e5e4a5409b40398712002c1c88c4f00e60e54030895b00721c0c78f4039872a01cc340867d0cf619fc01c93291ffe3fa2030cc5700c219f433d8257188e09cc823806d087e4a24234848500f501b6340867d0cf619fc01d809d265211d47f4406b8b3216740a4904c80bb07c47f1402d805a42fa02dc4a90f350006000891880b300049d640578002492a02ac0011ec5014e0008f6a809f00042ed404780021ce201fc0010d09) (ReplayFast.packedGroup 5 0xec00185f0801f00140099173001e07840128043005e00540064013813200240ff802e801f0014009820d03b6003c0128009008600bc0068153002b1f4438d801c8027003c00485ad00860014017800d02a61f44142871b0f020054069855907b2004c9b08017209e019420e85290021005601285ef12b600140218032801f001452240038bd600040188003001e0ae42f58019002a0804331820c802b006400180090cf6185402b801504190066004800f05820b0c00182370c2a4de4312401584ca1892007c021002a003c33985eb001200642f6879b14960804027820c803319cc2d9867b007a2c9420e8491001a1f443c08001003e441c00c401f8ce616cc33d803d0922003400f85ed0f36023452540218bda008400780090b6619cc33d803d092200343e887810bd6000430a8b250e4a107400cc01900210086004867b001e19cc00a85b3007a17ac01085550ce61854525872524e218940a984ab07d60e2c2334021801219cc00a8c13149500560048003046e005400785eb0002008482d40158a02002412280150043000c8018008802b002400785b30ce619ec01e8491001a1f4434685eb00021dbc38d85d3001217cc8b9804310a22f4c5d98b4517da2b0425a84b3056a0794330810521720ecc3e281dd0b52005200fc7d10f0200040088b25083a00661b38528801f003c001c5eb0005003e004800f0b6619cc33d8f650079003e2f58001264200242d980470cf619cc01e800f048a015c004820d228a2c9497292ac801f002433d85b3008e19cc01e85010bd600242d9804304b62c940d692ac801300242f58043005e002400f800f00b602040ed8019001a1f4438d801d0012007c793800f805e007c51980090042003c04880230196184a011c96d001643c2007ca330012002c012801f004200bc00687d10e3600640048043001e00ac146400f803e19f40178019001240747f5896d004e4f1400740218046009400c802f001a1f4438d80090086008430981db00390086010801f009a0022011ca330012002c011402586be0022011c02f003e28cc004809105824a3c1b78fbb26220c9432080d3203a072c1bb40219466002c004401f80120d7c004801900861ad42f7805e803b1a4c01b4019800a0022007c03b09361484a0c400980024fda001d32100030344004800f0002000c01086510bee00343e887990e36008c10681db0b8e170c1d883b90c5e256c00c801d0486007c74d805105a2320c549401d803217dc00687d10f32003c011820d03b645dc47440198bee00343e88799001e008c1068001001200742fb800d0fa21e640078023041a076c2e1862f0e36))) (q (ReplayFast.packedGroup 2 0x48dd800d0fa21dbc024867b0002197402a80110b2245347eb8142800b009400081d90d1a0094001869500162a62001c025000a000c00081d8800b009400180050ff1000e0129173001e0804001801303c200940218001023e46ec16c8e610e460d0c3eb800c8027003c00088a0800700940078201041a) (q (ReplayFast.packedGroup 1 0x10c000868d19a2263c6c38bd309fa18a2005c0010062009400180050012010c000800d00921f4438d800b041a076c8dd82d8801700240018049004a) (ReplayFast.packedGroup 0 0x7152e000400d80028003002c00280090cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35127 : (runProg 6 (evenMask 217) (s35127,get4 s35127 0) p35127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h85 h94 h99 h104 h116 h118 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u21 := (R u85 Z1023 85)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s35127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4151 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u84 84),(R Z5161 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1822,(R Z5827 u127 127),Z1822,Z1822⟩,⟨(R u85 Z2761 85),Z6852,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5314,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6066,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z7134,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R (R Z4853 u12 12) u76 76),Z436,Z436⟩,⟨Z1372,(R Z5480 u127 127),Z1372,Z1372⟩,⟨Z2248,Z6378,Z2248,Z2248⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z689 80),(R Z5020 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1602 u127 127),Z5672,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2448 u127 127),Z6628,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4311 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5186 u84 84) u127 127),Z969,Z969⟩,⟨Z1879,(R Z5859 u127 127),Z1879,Z1879⟩,⟨(R Z2877 u127 127),Z6891,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4778 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1210,(R Z5362 u127 127),Z1210,Z1210⟩,⟨(R u121 Z2121 121),Z6132,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,Z7253,Z3322,Z3322⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4874 u12 12) u76 76) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,Z5513,Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u124 124),Z6418,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3569,Z7742,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5072 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5715 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R Z6680 u104 104),Z2507,Z2507⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4650,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1054 85),Z5238,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1922 u69 69),Z5978,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2955 121),Z6953,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4801 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5407 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6202,Z2171,Z2171⟩,⟨Z3382,Z7498,Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4896 u12 12) u76 76) u124 124),Z599,Z599⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5571 u127 127),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2342,Z6502,Z2342,Z2342⟩,⟨Z3632,(R Z7778 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5103 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4734 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5277,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6014,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3021 57),Z7085,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1328,Z5435,Z1328,Z1328⟩,⟨Z2221,Z6264,Z2221,Z2221⟩,⟨Z3441,Z7584,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u69 69),Z4953,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1560,(R Z5630 u124 124),Z1560,Z1560⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,Z3679⟩,⟨⟨Z875,(R (R Z5136 u84 84) u124 124),Z875,Z875⟩,⟨Z1759,(R Z5794 u124 124),Z1759,Z1759⟩,⟨(R u116 Z2643 116),(R Z6813 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4214,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),(R (R Z5170 u84 84) u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1829,(R (R Z5837 u124 124) u127 127),Z1829,Z1829⟩,⟨Z2836,Z6860,Z2836,Z2836⟩⟩,⟨⟨Z268,(R (R (R Z4761 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5326 u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2052,Z6078,Z2052,Z2052⟩,⟨(R u64 Z3221 64),(R Z7147 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4859 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1376,Z5489,Z1376,Z1376⟩,⟨Z2256,Z6386,Z2256,Z2256⟩,⟨Z3531,(R Z7707 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z5040 u124 124),Z705,Z705⟩,⟨Z1606,Z5680,Z1606,Z1606⟩,⟨(R Z2452 u127 127),(R Z6638 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4407,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z5193,Z975,Z975⟩,⟨Z1898,(R (R Z5868 u124 124) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4784 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),(R Z5371 u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),(R Z6150 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7267 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4879 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1395,(R Z5520 u127 127),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z6426,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,(R (R Z7749 u99 99) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R Z5081 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5732,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,Z6713,Z2530,Z2530⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4670 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1064 85),(R Z5245 u124 124),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1928,Z5990,Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6993,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4805 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5414 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z6214 u104 104),Z2180,Z2180⟩,⟨Z3388,Z7519,Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127),Z615,Z615⟩,⟨Z1447,(R Z5583 u127 127),Z1447,Z1447⟩,⟨Z2347,Z6512,Z2347,Z2347⟩,⟨Z3644,(R Z7800 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5766 u124 124),Z1743,Z1743⟩,⟨(R u116 Z2589 116),Z6760,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3839⟩⟩,⟨⟨⟨Z141,(R (R Z4741 u12 12) u76 76),Z141,Z141⟩,⟨(R u85 Z1108 85),(R Z5291 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z7089,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4834 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1339 u94 94),Z5439,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z6284,Z2234,Z2234⟩,⟨Z3449,Z7591,Z3449,Z3449⟩⟩,⟨⟨(R Z651 u69 69),(R Z4965 u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1577,(R Z5637 u127 127),Z1577,Z1577⟩,⟨Z2408,Z6580,Z2408,Z2408⟩,Z3694⟩,⟨⟨Z882,(R Z5141 u84 84),Z882,Z882⟩,⟨Z1763,(R Z5801 u127 127),Z1763,Z1763⟩,⟨(R Z2665 u99 99),(R Z6832 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R (R Z5176 u84 84) u124 124),Z942,Z942⟩,⟨(R Z1839 u52 52),Z5843,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2850 u56 56),(R Z6874 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z285,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z285,Z285⟩,⟨Z1182,Z5344,Z1182,Z1182⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7154 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z476,(R (R Z4863 u12 12) u76 76),Z476,Z476⟩,⟨Z1381,(R Z5498 u127 127),Z1381,Z1381⟩,⟨Z2269,Z6398,Z2269,Z2269⟩,⟨Z3546,(R Z7723 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z5050 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),(R Z5692 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u64 Z2460 64),(R Z6650 u99 99),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5207 u127 127),Z982,Z982⟩,⟨Z1903,Z5958,Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4791 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,(R Z5381 u127 127),Z1235,Z1235⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨Z3353,(R Z7283 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z519,(R (R Z4885 u12 12) u76 76),Z519,Z519⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨Z2323,Z6436,Z2323,Z2323⟩,⟨Z3595,(R Z7759 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z798 80),(R Z5089 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1712,(R Z5741 u124 124),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6726 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4689 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5260,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5998,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7009 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5423,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2187,Z6230,Z2187,Z2187⟩,⟨Z3415,Z7527,Z3415,Z3415⟩⟩,⟨⟨Z626,Z4922,Z626,Z626⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5600,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6524,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3651,(R Z7820 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5123 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1750,(R Z5777 u124 124),Z1750,Z1750⟩,⟨(R Z2611 u118 118),(R Z6799 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4747 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5297 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z7094,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4839 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5453 u127 127),Z1347,Z1347⟩,⟨(R Z2239 u99 99),Z6358,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3456,Z7596,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4990 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1581,(R Z5646 u127 127),Z1581,Z1581⟩,⟨Z2427,Z6600,Z2427,Z2427⟩,Z3710⟩,⟨⟨Z895,(R (R Z5147 u84 84) u127 127),Z895,Z895⟩,⟨Z1787,(R Z5810 u127 127),Z1787,Z1787⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z6839,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z5181 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1864 116),(R Z5849 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2855 120),Z6885,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z291,(R (R Z4774 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1205 u56 56),(R Z5351 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),Z6118,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨Z486,(R (R Z4868 u12 12) u76 76),Z486,Z486⟩,⟨Z1387,(R Z5505 u127 127),Z1387,Z1387⟩,⟨(R Z2289 u124 124),Z6410,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3563,Z7737,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5058 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5704 u127 127),Z1659,Z1659⟩,⟨(R u80 Z2484 80),Z6670,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4583 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z994 u52 52),(R Z5234 u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1914,Z5966,Z1914,Z1914⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4797 u12 12) u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),(R Z5396 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6194,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4890 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1409,(R Z5550 u127 127),Z1409,Z1409⟩,⟨Z2332,Z6494,Z2332,Z2332⟩,⟨Z3610,(R Z7769 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5096 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1724,(R Z5748 u124 124),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6740,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3821⟩⟩,⟨⟨⟨Z88,(R Z4714 u124 124),Z88,Z88⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7054,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4817 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5430 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2196,Z6252,Z2196,Z2196⟩,⟨Z3425,(R Z7557 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z632,Z4941,Z632,Z632⟩,⟨(R Z1496 u94 94),(R Z5615 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6542 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3670,(R Z7834 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5128 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1755,(R Z5784 u124 124),Z1755,Z1755⟩,⟨Z2633,Z6807,Z2633,Z2633⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5306 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7129,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4847 u12 12) u76 76) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R Z5471 u124 124),Z1359,Z1359⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨Z3498,Z7608,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z680 80),(R Z5011 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1590,(R Z5662 u127 127),Z1590,Z1590⟩,⟨Z2432,Z6616,Z2432,Z2432⟩,Z3725⟩,⟨⟨Z908,(R Z5153 u84 84),Z908,Z908⟩,⟨Z1791,Z5817,Z1791,Z1791⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6844,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4171 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5163 u84 84) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,(R Z5830 u124 124),Z1823,Z1823⟩,⟨(R u85 Z2764 85),(R Z6856 u99 99),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z5316,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6068,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z7136,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R (R Z4855 u12 12) u76 76),Z440,Z440⟩,⟨Z1373,Z5481,Z1373,Z1373⟩,⟨Z2250,Z6380,Z2250,Z2250⟩,⟨Z3509,Z7688,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z691 80),(R Z5027 u124 124),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1603 u127 127),Z5673,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2449,(R Z6632 u99 99),Z2449,Z2449⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R Z5188 u84 84) u124 124),Z971,Z971⟩,⟨Z1893,(R (R Z5862 u124 124) u127 127),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6892,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4780 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u120 Z1212 120),Z5363,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),Z6134,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,Z7261,Z3325,Z3325⟩⟩,⟨⟨Z491,(R (R (R Z4875 u12 12) u76 76) u127 127),Z491,Z491⟩,⟨Z1392,Z5515,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u124 124),Z6420,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3570,(R Z7743 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R Z5077 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),(R Z5716 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),(R Z6688 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1056 85),Z5239,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1923 u69 69),Z5980,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2956 121),Z6961,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4802 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5410 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R Z6206 u99 99),Z2173,Z2173⟩,⟨Z3384,Z7512,Z3384,Z3384⟩⟩,⟨⟨Z606,(R (R (R Z4897 u12 12) u76 76) u127 127),Z606,Z606⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5575 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2344,(R Z6506 u99 99),Z2344,Z2344⟩,⟨Z3633,(R Z7787 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5104 u84 84),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1735,(R Z5759 u124 124),Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4736 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5278,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6016,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),Z7086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4826 u12 12) u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1336 u94 94),Z5436,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2222,(R Z6268 u99 99),Z2222,Z2222⟩,⟨Z3443,Z7588,Z3443,Z3443⟩⟩,⟨⟨(R Z647 u69 69),Z4954,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1564,(R Z5631 u127 127),Z1564,Z1564⟩,⟨Z2402,Z6572,Z2402,Z2402⟩,Z3689⟩,⟨⟨Z877,(R (R Z5137 u84 84) u127 127),Z877,Z877⟩,⟨Z1760,(R Z5795 u127 127),Z1760,Z1760⟩,⟨(R u116 Z2644 116),Z6814,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4246 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R (R Z5171 u84 84) u127 127),Z926,Z926⟩,⟨Z1831,Z5839,Z1831,Z1831⟩,⟨Z2838,(R (R Z6864 u99 99) u104 104),Z2838,Z2838⟩⟩,⟨⟨Z269,(R (R (R Z4762 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5339 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z6082 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3231,Z7148,Z3231,Z3231⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4860 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1377,(R Z5492 u124 124),Z1377,Z1377⟩,⟨Z2259,Z6388,Z2259,Z2259⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z716 7),(R Z5041 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1611,(R Z5685 u124 124),Z1611,Z1611⟩,⟨(R Z2453 u127 127),(R Z6640 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4415 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z5197,Z976,Z976⟩,⟨Z1899,(R (R Z5871 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z6896 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4786 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),(R Z5372 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2131,Z6158,Z2131,Z2131⟩,⟨Z3339,Z7268,Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4881 u12 12) u76 76) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1396,(R Z5530 u124 124),Z1396,Z1396⟩,⟨(R (R Z2318 u46 46) u61 61),Z6428,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,(R Z7750 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5086 u84 84) u124 124),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1703 65),Z5734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6717,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4671 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1067 85),(R Z5246 u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6995,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4806 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R (R Z5417 u124 124) u127 127),Z1288,Z1288⟩,⟨Z2183,(R Z6216 u104 104),Z2183,Z2183⟩,⟨Z3390,Z7522,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z4906 u84 84),Z620,Z620⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5586 u124 124) u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6514 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3645,(R Z7808 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5111 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1744,(R Z5772 u124 124),Z1744,Z1744⟩,⟨(R u116 Z2590 116),Z6793,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3840⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4742 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7090 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4836 u12 12) u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5441 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2236 u99 99),Z6292,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3451,(R Z7592 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z4978 u127 127),Z652,Z652⟩,⟨Z1578,(R Z5641 u124 124),Z1578,Z1578⟩,⟨Z2411,(R Z6582 u104 104),Z2411,Z2411⟩,Z3696⟩,⟨⟨Z884,(R Z5142 u84 84),Z884,Z884⟩,⟨Z1764,(R Z5805 u124 124),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6834 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4278,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5177 u84 84) u127 127),Z943,Z943⟩,⟨(R u116 Z1858 116),(R Z5845 u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2851,(R Z6875 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z287,(R (R Z4768 u12 12) u76 76),Z287,Z287⟩,⟨Z1183,Z5345,Z1183,Z1183⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7158 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z483,(R (R Z4864 u12 12) u76 76),Z483,Z483⟩,⟨Z1384,(R Z5501 u124 124),Z1384,Z1384⟩,⟨Z2270,Z6400,Z2270,Z2270⟩,⟨Z3547,Z7727,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R Z5052 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),(R Z5696 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u64 Z2462 64),(R Z6652 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5209,Z984,Z984⟩,⟨Z1905,Z5960,Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6909,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4792 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R Z5388 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6184,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,Z7310,Z3355,Z3355⟩⟩,⟨⟨Z535,(R (R (R Z4887 u12 12) u76 76) u124 124),Z535,Z535⟩,⟨Z1403,Z5538,Z1403,Z1403⟩,⟨Z2325,Z6438,Z2325,Z2325⟩,⟨Z3596,(R Z7762 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z799 80),(R Z5091 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1717,(R Z5742 u127 127),Z1717,Z1717⟩,⟨(R u121 Z2544 121),Z6727,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4690 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5261,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6000,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z7018 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5425,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2188,Z6232,Z2188,Z2188⟩,⟨Z3417,Z7531,Z3417,Z3417⟩⟩,⟨⟨Z628,Z4928,Z628,Z628⟩,⟨(R u85 Z1484 85),(R Z5606 u124 124),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 Z2386 126),Z6532,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,(R (R Z7823 u99 99) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5125 u84 84) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,(R Z5778 u127 127),Z1751,Z1751⟩,⟨Z2613,(R Z6801 u104 104),Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4749 u12 12) u76 76) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5301 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7097,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4840 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,Z5457,Z1349,Z1349⟩,⟨(R Z2240 u99 99),Z6360,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5000 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,(R Z5648 u124 124),Z1582,Z1582⟩,⟨Z2428,(R Z6602 u99 99),Z2428,Z2428⟩,Z3712⟩,⟨⟨Z897,(R Z5148 u84 84),Z897,Z897⟩,⟨Z1788,(R Z5812 u124 124),Z1788,Z1788⟩,⟨Z2719,Z6840,Z2719,Z2719⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5182 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5852 u124 124) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 Z2857 120),Z6887,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,(R (R Z4775 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1206 u56 56),Z5353,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),Z6120,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4869 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1388,(R (R Z5508 u124 124) u127 127),Z1388,Z1388⟩,⟨(R Z2290 u76 76),Z6412,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3564,Z7738,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5707 u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2487 80),Z6672,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4586 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1050 85),Z5235,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R Z1919 u69 69),Z5968,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2952 121),Z6946,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z5401 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z6196,Z2164,Z2164⟩,⟨Z3373,Z7491,Z3373,Z3373⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4892 u12 12) u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1412,(R Z5558 u127 127),Z1412,Z1412⟩,⟨Z2334,Z6496,Z2334,Z2334⟩,⟨Z3611,(R Z7771 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5100 u84 84) u124 124),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1726,(R Z5749 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6744,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5269,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z1959,Z6008,Z1959,Z1959⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4819 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1316,Z5432,Z1316,Z1316⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨Z3427,Z7561,Z3427,Z3427⟩⟩,⟨⟨Z635,Z4946,Z635,Z635⟩,⟨Z1553,(R Z5616 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6550 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,Z7850,Z3671,Z3671⟩⟩,⟨⟨Z864,(R Z5130 u84 84),Z864,Z864⟩,⟨Z1756,(R Z5785 u127 127),Z1756,Z1756⟩,⟨(R Z2634 u52 52),Z6808,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5308 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6052,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7130 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R Z5472 u127 127),Z1363,Z1363⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3501,(R (R Z7613 u99 99) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z682 80),Z5014,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1591,Z5665,Z1591,Z1591⟩,⟨Z2434,Z6618,Z2434,Z2434⟩,Z3727⟩,⟨⟨Z909,(R (R Z5155 u84 84) u124 124),Z909,Z909⟩,⟨Z1818,(R Z5821 u124 124),Z1818,Z1818⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6848,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4183 u84 84) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R (R Z5164 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1825,(R Z5831 u127 127),Z1825,Z1825⟩,⟨(R Z2766 u118 118),(R Z6858 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z247,(R (R (R Z4759 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5318,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6074 u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z7137,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z450,(R (R (R Z4857 u12 12) u76 76) u124 124),Z450,Z450⟩,⟨Z1374,(R Z5486 u124 124),Z1374,Z1374⟩,⟨Z2253,(R Z6382 u104 104),Z2253,Z2253⟩,⟨Z3512,Z7693,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z693 80),(R Z5028 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1604 u127 127),(R Z5678 u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2450 u127 127),(R (R Z6634 u99 99) u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4363 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R (R Z5189 u84 84) u127 127),Z972,Z972⟩,⟨Z1894,(R Z5864 u124 124),Z1894,Z1894⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6893,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4782 u12 12) u76 76) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u120 Z1217 120),Z5364,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2125 121),Z6136,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R Z7265 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4876 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1393,Z5516,Z1393,Z1393⟩,⟨Z2295,(R Z6422 u99 99),Z2295,Z2295⟩,⟨Z3574,Z7744,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z5078 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5724 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6706,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4659,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1058 85),Z5240,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6963,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4803 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R Z6208 u99 99),Z2175,Z2175⟩,⟨Z3385,(R Z7515 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R (R Z4899 u12 12) u76 76) u124 124),Z609,Z609⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5576 u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2345,(R Z6508 u99 99),Z2345,Z2345⟩,⟨Z3641,(R (R Z7798 u99 99) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z811,(R Z5106 u84 84),Z811,Z811⟩,⟨Z1739,(R Z5760 u127 127),Z1739,Z1739⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6757 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4739 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1103 85),Z5281,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1975 u118 118),Z6018,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z7087,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4827 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1337 u94 94),Z5437,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2225,Z6272,Z2225,Z2225⟩,⟨Z3445,Z7589,Z3445,Z3445⟩⟩,⟨⟨(R Z649 u69 69),Z4955,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1566,Z5634,Z1566,Z1566⟩,⟨Z2404,(R Z6574 u99 99),Z2404,Z2404⟩,Z3690⟩,⟨⟨Z878,(R Z5138 u84 84),Z878,Z878⟩,⟨Z1761,Z5796,Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z6829,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4247 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5172 u84 84),Z938,Z938⟩,⟨Z1833,(R Z5841 u124 124),Z1833,Z1833⟩,⟨(R Z2848 u56 56),(R Z6865 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z270,(R (R (R Z4764 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u71 Z1174 71),Z5341,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z6084 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7149,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z472,(R (R Z4861 u12 12) u76 76),Z472,Z472⟩,⟨Z1378,(R Z5493 u127 127),Z1378,Z1378⟩,⟨(R Z2264 u12 12),Z6390,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3534,(R (R Z7713 u99 99) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R Z5045 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1615 64),(R Z5686 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,(R Z6642 u99 99),Z2454,Z2454⟩,Z3755⟩⟩,⟨⟨⟨Z35,(R Z4419 u127 127),Z35,Z35⟩,⟨Z978,Z5202,Z978,Z978⟩,⟨Z1900,Z5954,Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z6897,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4787 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1228 120),Z5375,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3351,(R (R Z7273 u99 99) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1398,(R Z5531 u127 127),Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6430 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3593,(R Z7754 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5087 u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1704 65),(R Z5736 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6723,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4686 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5256 u124 124),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z6996 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4807 u12 12) u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1296,Z5421,Z1296,Z1296⟩,⟨Z2185,Z6222,Z2185,Z2185⟩,⟨Z3412,Z7523,Z3412,Z3412⟩⟩,⟨⟨Z621,(R (R Z4919 u84 84) u124 124),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5596 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6516 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3647,(R Z7809 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5113 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5773 u127 127),Z1746,Z1746⟩,⟨Z2596,Z6795,Z2596,Z2596⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4743 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5294,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7091,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5442 u127 127),Z1341,Z1341⟩,⟨(R Z2237 u99 99),Z6350,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3454,Z7593,Z3454,Z3454⟩⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨Z1579,(R Z5642 u127 127),Z1579,Z1579⟩,⟨Z2413,(R Z6584 u104 104),Z2413,Z2413⟩,Z3707⟩,⟨⟨Z885,(R Z5144 u84 84),Z885,Z885⟩,⟨Z1773,(R Z5806 u127 127),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6835,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨Z1859,(R Z5846 u127 127),Z1859,Z1859⟩,⟨(R u120 Z2852 120),Z6878,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z289,(R (R Z4769 u12 12) u76 76),Z289,Z289⟩,⟨Z1193,Z5348,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7163 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z484,(R (R (R Z4866 u12 12) u76 76) u124 124),Z484,Z484⟩,⟨Z1385,(R Z5502 u127 127),Z1385,Z1385⟩,⟨Z2273,Z6406,Z2273,Z2273⟩,⟨Z3550,Z7733,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R Z5053 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1649 80),(R Z5700 u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u64 Z2471 64),(R Z6656 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,(R Z5221 u127 127),Z987,Z987⟩,⟨Z1908,Z5962,Z1908,Z1908⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4793 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R Z5389 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6190,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z7322,Z3357,Z3357⟩⟩,⟨⟨Z538,(R (R (R Z4888 u12 12) u76 76) u127 127),Z538,Z538⟩,⟨Z1405,(R Z5541 u127 127),Z1405,Z1405⟩,⟨Z2326,Z6440,Z2326,Z2326⟩,⟨Z3606,Z7763,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z800 80),(R Z5093 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1718,(R Z5745 u124 124),Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z6734,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4691 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5266 u124 124),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6002 u99 99),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7027 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4815 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u58 58),Z5426,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3422,(R (R Z7547 u99 99) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z629,(R Z4935 u124 124),Z629,Z629⟩,⟨(R u85 Z1487 85),(R Z5607 u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2388 126),Z6534,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,(R (R Z7824 u99 99) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5126 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z5781 u124 124),Z1752,Z1752⟩,⟨Z2629,Z6802,Z2629,Z2629⟩,Z3862⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R Z5302 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),(R Z7123 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4841 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,(R Z5462 u124 124),Z1352,Z1352⟩,⟨(R Z2241 u99 99),Z6362,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3488,(R Z7605 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5001 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1584,(R (R Z5652 u124 124) u127 127),Z1584,Z1584⟩,⟨Z2429,(R Z6610 u104 104),Z2429,Z2429⟩,Z3713⟩,⟨⟨Z899,(R Z5150 u84 84),Z899,Z899⟩,⟨Z1789,(R Z5813 u127 127),Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6841 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4307 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5183 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5855 u124 124),Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z6888,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z293,(R (R Z4776 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1207 u56 56),Z5356,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7217,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4870 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,Z5511,Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u124 124),Z6414,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3566,Z7740,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5066 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),Z5711,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2493 80),(R Z6674 u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4643 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1051 85),Z5236,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1920 u69 69),Z5974,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2953 121),Z6949,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4799 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z5402 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2167,Z6198,Z2167,Z2167⟩,⟨Z3375,(R Z7494 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1421,(R Z5565 u127 127),Z1421,Z1421⟩,⟨Z2336,Z6498,Z2336,Z2336⟩,⟨Z3613,Z7772,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5101 u84 84) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1729,(R (R Z5752 u124 124) u127 127),Z1729,Z1729⟩,⟨Z2556,Z6750,Z2556,Z2556⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4719 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5275 u124 124),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1968,(R Z6010 u104 104),Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z7082,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4820 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1317,Z5433,Z1317,Z1317⟩,⟨Z2207,Z6256,Z2207,Z2207⟩,⟨Z3428,Z7578,Z3428,Z3428⟩⟩,⟨⟨Z641,(R Z4950 u124 124),Z641,Z641⟩,⟨Z1554,(R Z5623 u124 124),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6554,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨Z866,(R Z5131 u84 84),Z866,Z866⟩,⟨Z1757,(R (R Z5788 u124 124) u127 127),Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z6810,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5309 u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1997 7),Z6060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7132 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4851 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5476,Z1369,Z1369⟩,⟨Z2245,(R Z6374 u99 99),Z2245,Z2245⟩,⟨Z3503,(R Z7614 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1600,(R Z5670 u124 124),Z1600,Z1600⟩,⟨Z2438,Z6620,Z2438,Z2438⟩,Z3729⟩,⟨⟨Z910,(R (R Z5156 u84 84) u127 127),Z910,Z910⟩,⟨Z1819,(R Z5822 u127 127),Z1819,Z1819⟩,⟨Z2757,(R Z6849 u99 99),Z2757,Z2757⟩,(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4187 u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R Z5165 u84 84),Z915,Z915⟩,⟨Z1827,(R Z5833 u124 124),Z1827,Z1827⟩,⟨Z2825,Z6859,Z2825,Z2825⟩⟩,⟨⟨Z267,(R (R (R Z4760 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5320,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2041,(R Z6076 u99 99),Z2041,Z2041⟩,⟨(R u64 Z3219 64),Z7146,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z459,(R (R (R Z4858 u12 12) u76 76) u127 127),Z459,Z459⟩,⟨Z1375,(R Z5487 u127 127),Z1375,Z1375⟩,⟨Z2254,(R Z6384 u104 104),Z2254,Z2254⟩,⟨Z3528,(R Z7705 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z703 u94 94),Z5036,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1605 u127 127),(R Z5679 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z6636 u99 99) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4395,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R (R Z5192 u84 84) u124 124) u127 127),Z973,Z973⟩,⟨Z1897,(R Z5865 u127 127),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6894 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1222,Z5368,Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,Z7266,Z3327,Z3327⟩⟩,⟨⟨Z493,(R (R Z4877 u12 12) u76 76),Z493,Z493⟩,⟨Z1394,(R Z5519 u124 124),Z1394,Z1394⟩,⟨Z2310,(R Z6424 u99 99),Z2310,Z2310⟩,⟨Z3579,Z7745,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R Z5079 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5730 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4666 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1060 85),Z5243,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R u121 Z2958 121),Z6992,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4804 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5413 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨Z612,(R (R (R Z4900 u12 12) u76 76) u127 127),Z612,Z612⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5580 u127 127),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2346,Z6510,Z2346,Z2346⟩,⟨Z3642,(R Z7799 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z5108 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z5762,Z1740,Z1740⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6759 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4740 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1105 85),(R Z5284 u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6020,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3030 57),(R Z7088 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4832 u12 12) u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1338,Z5438,Z1338,Z1338⟩,⟨Z2228,(R Z6276 u104 104),Z2228,Z2228⟩,⟨Z3446,(R Z7590 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z650 u69 69),Z4961,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1574,(R Z5636 u124 124),Z1574,Z1574⟩,⟨Z2407,(R Z6576 u99 99),Z2407,Z2407⟩,Z3691⟩,⟨⟨Z879,(R Z5140 u84 84),Z879,Z879⟩,⟨Z1762,(R Z5800 u124 124),Z1762,Z1762⟩,⟨(R u116 Z2648 116),Z6831,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4250 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5174 u84 84),Z940,Z940⟩,⟨Z1836,(R Z5842 u127 127),Z1836,Z1836⟩,⟨(R Z2849 u56 56),(R Z6866 u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z272,(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124),Z272,Z272⟩,⟨(R u71 Z1175 71),Z5342,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6090,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7151,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z473,(R (R Z4862 u12 12) u76 76),Z473,Z473⟩,⟨Z1379,(R Z5497 u124 124),Z1379,Z1379⟩,⟨(R Z2267 u12 12),Z6392,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3545,(R Z7714 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z5046 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5691 u124 124),Z1637,Z1637⟩,⟨Z2459,(R Z6644 u99 99),Z2459,Z2459⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4463 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,(R Z5206 u124 124),Z981,Z981⟩,⟨Z1902,Z5956,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6898,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4788 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R Z5380 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2138,Z6180,Z2138,Z2138⟩,⟨Z3352,(R Z7278 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4883 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1399,Z5532,Z1399,Z1399⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3594,Z7756,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z794 80),(R Z5088 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1706 u99 99),(R Z5737 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2541 121),(R Z6724 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4687 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5257 u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5996,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6998,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R (R Z4811 u12 12) u76 76) u124 124),Z334,Z334⟩,⟨Z1302,Z5422,Z1302,Z1302⟩,⟨Z2186,Z6224,Z2186,Z2186⟩,⟨Z3413,(R Z7526 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z625,(R (R Z4920 u84 84) u127 127),Z625,Z625⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z5597 u127 127),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6522,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3649,(R (R Z7818 u99 99) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5114 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,Z5775,Z1749,Z1749⟩,⟨(R u116 Z2602 116),Z6796,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R (R Z4745 u12 12) u76 76),Z164,Z164⟩,⟨Z1129,(R Z5296 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6034,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7092,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4838 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5452 u124 124),Z1346,Z1346⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨Z3455,Z7594,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4989 u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1580,(R Z5645 u124 124),Z1580,Z1580⟩,⟨Z2426,Z6592,Z2426,Z2426⟩,Z3708⟩,⟨⟨Z887,(R (R Z5146 u84 84) u124 124),Z887,Z887⟩,⟨Z1779,(R Z5809 u124 124),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6836,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5179 u84 84),Z961,Z961⟩,⟨(R u116 Z1860 116),(R Z5848 u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2854 120),Z6884,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z290,(R (R Z4770 u12 12) u76 76),Z290,Z290⟩,⟨Z1203,(R Z5350 u124 124),Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7202,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z485,(R (R (R Z4867 u12 12) u76 76) u127 127),Z485,Z485⟩,⟨Z1386,(R Z5504 u124 124),Z1386,Z1386⟩,⟨Z2279,Z6408,Z2279,Z2279⟩,⟨Z3551,(R Z7734 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5056 u124 124) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5701 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2481,Z6664,Z2481,Z2481⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4582 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u52 52),Z5226,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1911,Z5964,Z1911,Z1911⟩,⟨(R u121 Z2950 121),(R Z6912 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4795 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5395 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6192,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,Z7359,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4889 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1407,Z5545,Z1407,Z1407⟩,⟨Z2330,Z6448,Z2330,Z2330⟩,⟨Z3609,Z7765,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z804 80),(R Z5095 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1723,(R Z5746 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6738,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩⟩,⟨⟨⟨Z87,(R Z4707 u127 127),Z87,Z87⟩,⟨Z1076,(R Z5267 u127 127),Z1076,Z1076⟩,⟨Z1955,(R Z6004 u99 99),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7031,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5429 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,Z6244,Z2194,Z2194⟩,⟨Z3424,(R Z7548 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z631,(R Z4936 u127 127),Z631,Z631⟩,⟨(R u85 Z1490 85),Z5611,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2390 126),Z6538,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,(R Z7827 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5127 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1753,(R Z5782 u127 127),Z1753,Z1753⟩,⟨Z2632,Z6803,Z2632,Z2632⟩,Z3864⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5303,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7128,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4842 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5463 u127 127),Z1358,Z1358⟩,⟨Z2242,Z6364,Z2242,Z2242⟩,⟨Z3489,(R Z7607 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z679 80),(R Z5010 u124 124),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1585,(R Z5661 u124 124),Z1585,Z1585⟩,⟨Z2431,(R Z6612 u104 104),Z2431,Z2431⟩,Z3715⟩,⟨⟨Z907,(R Z5151 u84 84),Z907,Z907⟩,⟨Z1790,(R (R Z5816 u124 124) u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z6843 u104 104),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4310 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R Z5185 u84 84) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,(R Z5858 u124 124),Z1876,Z1876⟩,⟨Z2863,Z6890,Z2863,Z2863⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4777 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1208 u56 56),(R Z5361 u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2119 121),Z6130,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7223,Z3321,Z3321⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4871 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1390,Z5512,Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u124 124),Z6416,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3568,(R Z7741 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5071 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6678 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4646 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1053 85),Z5237,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1921 u69 69),Z5976,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2954 121),Z6950,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4800 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z5406 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,Z6200,Z2169,Z2169⟩,⟨Z3380,Z7497,Z3380,Z3380⟩⟩,⟨⟨Z545,(R (R Z4894 u12 12) u76 76),Z545,Z545⟩,⟨(R (R Z1441 u76 76) u84 84),Z5566,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2339,Z6500,Z2339,Z2339⟩,⟨Z3620,(R (R Z7777 u99 99) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z808 80),(R Z5102 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1732,Z5754,Z1732,Z1732⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4731 u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z5276 u127 127),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6012 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2216,Z6260,Z2216,Z2216⟩,⟨Z3430,(R Z7581 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z644,(R Z4951 u127 127),Z644,Z644⟩,⟨Z1557,(R Z5624 u127 127),Z1557,Z1557⟩,⟨Z2396,Z6556,Z2396,Z2396⟩,Z3677⟩,⟨⟨Z869,(R Z5132 u84 84),Z869,Z869⟩,⟨Z1758,Z5790,Z1758,Z1758⟩,⟨(R u116 Z2640 116),(R Z6811 u99 99),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5312 u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6062,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7133,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4852 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R Z5479 u124 124),Z1370,Z1370⟩,⟨Z2247,(R Z6376 u99 99),Z2247,Z2247⟩,⟨Z3505,(R Z7623 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z685,(R Z5019 u124 124),Z685,Z685⟩,⟨(R Z1601 u127 127),(R Z5671 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2440,Z6626,Z2440,Z2440⟩,Z3733⟩,⟨⟨(R Z911 u84 84),(R Z5159 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,(R Z5826 u124 124),Z1820,Z1820⟩,⟨(R u85 Z2758 85),(R Z6851 u104 104),(R u85 Z2758 85),(R u85 Z2758 85)⟩,(R Z4131 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35127 ok35127)
