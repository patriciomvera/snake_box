import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 9150422824656682041388) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 1044909887320358920) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 84666153828378) (lf 14967038159) (lf 14967038159))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 8633941017687197483062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 7969687071156861091852) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098570) (lf 7453232293481722200100) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 8855473088855513284672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 693635710233821204) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 972870983906361386) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 15704612970) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 5903624711100845686792) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426780905495) (lf 7674593214670058078230) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326229) (lf 891817184522174526) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 1297071879269629980) (lf 119858310889516) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 891787497708224520) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 7969930273233320935450) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 9060286475) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046733833) (lf 126456051843126) (lf 7046733833) (lf 7046733833)) (node (lf 99740291179273090748661770) (lf 747674507715854348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 909817289648832548) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 105557948629003) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1080990361923141704) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 8560036929110215540756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8120901689) (lf 118753161838640) (lf 8120901689) (lf 8120901689))) (node (node (lf 85232590831888008332066826) (lf 7822230220953321111580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 7674521149379438624776) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 972859988790149142) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 1071971067906097220) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 8633941016587685855284) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 5682263784414951669772) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563297027211302) (lf 1044923081459892256) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 647179) (lf 864785695783780396) (lf 647179) (lf 647179)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 1044912086343614476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143398363182) (lf 909818389160394790) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 112159514787912) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 131955623329876) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 972858889278521364) (lf 14430150867) (lf 14430150867)) (node (lf 925761) (lf 1071971067906097200) (lf 925761) (lf 925761))) (node (node (lf 18143888236557) (lf 8486367050803601473564) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 8560009900915381501960) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558295504352788506) (lf 7969885235038023893014) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506477) (lf 8781623070961850581072) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 8486466143189543338036) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 5903633720499123699724) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 999887084515262496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695879) (lf 12080021515) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 7969885229540465754124) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 7969849215037097885734) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256632915856606773254) (lf 1117004867103031372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996995749) (lf 128658296356966) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522401300) (lf 7674539171474529533974) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 936857579513495608) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 119857237147676) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211759) (lf 7453232278088559411208) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 7453223280784909303834) (lf 14832853149) (lf 14832853149)) (lf 3473723)))) (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 8855301941074556616748) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 891787497708126216) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 855768595756941338) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 7046750245) (lf 1053942375476953142) (lf 7046750245) (lf 7046750245)) (node (lf 48933166948361) (lf 720652909414711308) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245323) (lf 7305676355290286866468) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940553) (lf 102263910105146) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 1053954470104891464) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7969687075554907602964) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7674737340853250474026) (lf 1859795) (lf 1859795))) (node (node (lf 14563942537) (lf 16644104312) (lf 14563942537) (lf 14563942537)) (node (lf 104465887019174) (lf 666607516205088776) (lf 104465887019174) (lf 104465887019174)) (node (lf 119311441748119) (lf 8781415873493153955862) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 8560181067388035842110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 131952938975276) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 1044909887320522760) (lf 5033746499) (lf 5033746499)) (node (lf 15839592674) (lf 747685502832132128) (lf 15839592674) (lf 15839592674))) (node (node (lf 112711552966797) (lf 837755296490422279) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046897673) (lf 9150620988537844842550) (lf 7046897673) (lf 7046897673)) (node (lf 120410416455883) (lf 765688905688498188) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974509) (lf 1071946878650089508) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 981890277923356683) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 116561923440716) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 8781415872393642328084) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712007896) (lf 891817184522125360) (lf 16712007896) (lf 16712007896))) (node (node (lf 102814874558611) (lf 7527091322972686172188) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 693629112627183624) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 7305766419586253045782) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 8781560015069509140550) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 954862082686779444) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 6272559594774731063308) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777095) (lf 891800691847659552) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 891789696731381772) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 1071947978161651750) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312389) (lf 119856096297032) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 936830091722784788) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 891817184522125368) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 10469572636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 738665110243147784) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 7969930271034297679894) (lf 121510733373595) (lf 121510733373595)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (node (lf 810742502000967812) (lf 126455917625396) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575865442438) (lf 7305586270103599759372) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274569) (lf 7969885240535582031904) (lf 7047274569) (lf 7047274569))) (node (node (lf 7600842271574581133446) (lf 1080962874132037643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510409228) (lf 8486457142587358347328) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027697804) (lf 7969930265536739541004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129454063665) (lf 972868784883269670) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366241173652) (lf 136355146301546) (lf 103366241173652) (lf 103366241173652)) (node (lf 990910679573217428) (lf 7305631311597431685142) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293453) (lf 1071965570347876408) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939732) (lf 136349911810076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691405495) (lf 8560036922513145774088) (lf 106115691405495) (lf 106115691405495)) (node (lf 995415378645057692) (lf 7453232287984164061210) (lf 995415378645057692) (lf 995415378645057692)) (lf 3277119)))) (node (node (node (node (lf 286731) (lf 3293515) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 11543314476) (lf 12819095707) (lf 12819095707)) (node (lf 4362592289) (lf 999873890375630856) (lf 4362592289) (lf 4362592289)) (node (lf 1892579) (lf 936833390257569818) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825524745) (lf 116560447045686) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874249) (lf 7674566187574735667212) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 90163711967268) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 12482723851) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 14362001480) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 7305631310497920057364) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7969903260431649685546) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757323341960) (lf 1117021359777448042) (lf 118757323341960) (lf 118757323341960)) (node (lf 855784546461073558) (lf 5682272789415183171592) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631495) (lf 891795194289455126) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 936857579513495620) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 7822239241346715402292) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 7969903241739952013320) (lf 14161633475) (lf 14161633475)) (node (lf 15839592612) (lf 8560036935707285307424) (lf 15839592612) (lf 15839592612))) (node (node (lf 7527046286980976582794) (lf 85770967253020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940896786848186376) (lf 918836583665827898) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 129207314784459) (lf 7453250294686092181516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941677) (lf 8560262117887677497380) (lf 1941677) (lf 1941677))) (node (node (lf 29139004465157) (lf 12885426187) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446957) (lf 128656551526476) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118928) (lf 891794094777827348) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15839494332) (lf 114354578554928) (lf 15839494332) (lf 15839494332))) (node (node (lf 120409073868947) (lf 8486322014807327686684) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 6125039683181291503624) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384981) (lf 8781505945485701529622) (lf 14564384981) (lf 14564384981)) (node (lf 3162411) (lf 8560262136579375169606) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 112162266251316) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 666609715228344332) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 855771894694527008) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 918839882200711232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 1044912086343680012) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943847) (lf 909818389160460326) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295408773) (lf 1138760) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7969885233938512265236) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1071961172301299768) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 7969732104954111623176) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 6125039693076896153626) (lf 120410684874907) (lf 120410684874907)) (lf 3522869))) (node (node (node (lf 4899086345) (lf 3457387) (lf 4899086345) (lf 4899086345)) (node (lf 6912598055) (lf 8855473082258443518004) (lf 6912598055) (lf 6912598055)) (node (lf 57729259987013) (lf 8781325796003048243212) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 7969930276531855818784) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288473613) (lf 100064618414134) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 8855401031261475225664) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 8781623033578455236620) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 7969903258232626429990) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429708439) (lf 14630469643) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 5682227753418909384712) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8781370837496880168982) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 999913472794427448) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 7674611221371986198536) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 7010528444612839030810) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 106115624304800) (lf 7305766411889671651336) (lf 106115624304800) (lf 106115624304800)) (node (lf 15772475619) (lf 7453376403172240179226) (lf 15772475619) (lf 15772475619))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288637449) (lf 8486466144289054965814) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 7305649320498383061004) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 1044925280483147812) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 15704342600) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 738671706507608084) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 4563861552) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543159) (lf 675614714654539784) (lf 4362543159) (lf 4362543159)) (node (lf 999917878962176150) (lf 1071939182068629526) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326235) (lf 936859778536783940) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 8560262102494514708488) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 855771894291759136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 1053928084040663068) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 9150503897146556252218) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 855760899175481356) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 765703200681836582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645083369476) (lf 1080969471201902603) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 9150548947436481200212) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1071938082557001748) (lf 1728595) (lf 1728595)) (node (lf 1818814) (lf 1044943972181000240) (lf 1818814) (lf 1818814))) (node (node (lf 8043618171440365453450) (lf 7896044218846057807900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 7305631303900850290696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 972859988790247446) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 8560262138778398425162) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 3557138469) (lf 8486457135990288580660) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 7969660049559096819724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999206) (lf 8781505950983259668512) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1433739) (lf 864790088797028363) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 1035933474257174592) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 972854491232108556) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911023) (lf 1044926379994841126) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 131950724382792) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 131956025983066) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 8781587009179482718228) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 122052099473464) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 9150539909450900865052) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 747672308155727880) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 720660607338283034) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522871))) (node (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 819750800901554310) (lf 9150422830154240180278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 693631312992616460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081641) (lf 747687701318516772) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957257) (lf 12214255623) (lf 5435957257) (lf 5435957257)) (node (lf 846771849111306380) (lf 126456722931776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 7674521155976508391444) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990160) (lf 855777391849898026) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10134659209) (lf 15436144742) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 630578718380752904) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 747680005273993238) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 1044953867785797688) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 8855256905078282829868) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 891787497708060680) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070935) (lf 7674611231267590848538) (lf 14967070935) (lf 14967070935)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 864785691287486508) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 1071931485487235080) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 84666959134746) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 3288653861) (lf 9150449851752004452406) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 8781343810401557757964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098538) (lf 7969741127546529169444) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 10805715085) (lf 10805715085)) (node (lf 1062952877763625100) (lf 9150620994035402981440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 693635711039127572) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 936842186350592042) (lf 811059) (lf 811059))) (node (node (lf 10805747849) (lf 16107233392) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 6124985639985762959368) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 8560036930209727168534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 1044939574134472766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 936823494653018120) (lf 4765294659) (lf 4765294659)) (node (lf 15638225061) (lf 8560262112390119358490) (lf 15638225061) (lf 15638225061))) (node (node (lf 95118293049477) (lf 1138695) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825606665) (lf 128655075131446) (lf 3825606665) (lf 3825606665)) (node (lf 99740291233317385855918090) (lf 747674508521160716) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941739) (lf 936838887815708708) (lf 1941739) (lf 1941739))) (node (node (lf 12013723795) (lf 918839882200645643) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1117019159478976584) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 765693303735009300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543862660726840) (lf 127550328602672) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 7969669054559328321544) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 1044917583901818902) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 1044953867785797700) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 8855301945472603127860) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918561476612) (lf 5903624713299868942348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777123) (lf 1071944679626768416) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385031) (lf 94562832187403) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 9150566947541339553850) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 1071933684510490636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 936839987327270950) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626131) (lf 116553870278663) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 136353669906516) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 1044916484390191124) (lf 14698586323) (lf 14698586323)) (node (lf 211114286514240) (lf 1044953867785797680) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 15944730714125) (lf 8633941003393546321948) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 6125057697579801018376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 8781541974282720559126) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522861) (lf 8781650092559614853200) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8855401024664405458996) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 6272568601973985820684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161895) (lf 1044923081460056096) (lf 7584161895) (lf 7584161895))) (node (node (lf 1433759) (lf 12080734260) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 9150503900445091135552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 8781541968785162420236) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211025) (lf 8560145025396877279270) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777031044682629126) (lf 14228185172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 131956831289446) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 720658406972850198) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 972886377069330488) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 126454307012636) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 7674593206973476683784) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 6272640667264605274138) (lf 14832804045) (lf 14832804045)) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 9150449846254446313516) (lf 12819112095) (lf 12819112095)) (node (lf 35738356228145) (lf 909801896486043656) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913024067) (lf 84666959200282) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 3825606695) (lf 112162400469046) (lf 3825606695) (lf 3825606695)) (node (lf 57729259970569) (lf 720652909951582220) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245291) (lf 7453250307880231714852) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027071633) (lf 918836583665713163) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 1080976068271767624) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 6125039689778361270292) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7969885246033140170794) (lf 1859763) (lf 1859763))) (node (node (lf 87970997764232) (lf 16643981323) (lf 87970997764232) (lf 87970997764232)) (node (lf 104465887019158) (lf 7305577260705321746440) (lf 104465887019158) (lf 104465887019158)) (node (lf 122610110881991) (lf 82467130572822) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293463) (lf 8781587032269226901566) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 136350985551916) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 7674737322161552801800) (lf 13624729795) (lf 13624729795)) (node (lf 129757943185572) (lf 747685503637438496) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 6346382602072256233604) (lf 864776894657298439) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940896786848202788) (lf 9150639002936354357302) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 129206509478091) (lf 765688906225369100) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177933) (lf 891802890871013412) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 981890281211904064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 9150539935839179931724) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579089) (lf 81367618945044) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941725) (lf 972881979022753840) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 7822239228152575868956) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 693629113164054536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1549287205854937160) (lf 7674701301061115166742) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227943) (lf 7969930297422576746566) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 12080185396) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 666609713886167052) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777063) (lf 936836688792453152) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 909804095509299212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 855775192826708006) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147990677) (lf 589831) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 972858889278619668) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 936853181466918968) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 1035913683047874588) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 7305649318299359805448) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 8191291199919214952470) (lf 122610245066955) (lf 122610245066955)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 7453160222693544607756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 8191246169420499304480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 1116991672963498036) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 117660629778496) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 8191291194421656813580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7583965233) (lf 7674737338654227218470) (lf 7583965233) (lf 7583965233))) (node (node (lf 12282159251) (lf 14362402902) (lf 12282159251) (lf 12282159251)) (node (lf 99517749035156) (lf 136355548954736) (lf 99517749035156) (lf 99517749035156)) (node (lf 118761551708308) (lf 7674566193072293806102) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326221) (lf 936859778536783928) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 8634112140179386712092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405487) (lf 8781397851398063046664) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 7674593216869081333786) (lf 1826911) (lf 1826911)) (lf 3309887)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 1053936877918814252) (lf 14966579355) (lf 14966579355)) (node (lf 35737953509409) (lf 1044909887320424456) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925347) (lf 972862187813404698) (lf 1925347) (lf 1925347))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046897703) (lf 8486457137089800208438) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745161) (lf 7969714092754625363980) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 891802890870849572) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 12483387450) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14630469704) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7674566191972782178324) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 8781587021274110623786) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994446984) (lf 1117024657037197323) (lf 118757994446984) (lf 118757994446984)) (node (lf 35737953558581) (lf 5903633718300100444168) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976631447) (lf 909809593067372566) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244315) (lf 972886377069330500) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 100067638165556) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 7969930263337716285448) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 765699900804775968) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 85771235688476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 12482838586) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 7969759128750899150860) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 8781695104366632828964) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 12886040640) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583834161) (lf 131955086458956) (lf 7583834161) (lf 7583834161)) (node (lf 1080978823360118928) (lf 936830091722620948) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16040845503) (lf 118753161936944) (lf 16040845503) (lf 16040845503))) (node (node (lf 6862900449933387776138) (lf 8633895967397272535068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 720650710391455752) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 891795194289618966) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 8781623065464292442182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 9150503893848021368884) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 7305577262904345001996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 7305766425083811184672) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 819754091852234763) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 954868679756546112) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 891789696731480076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 936839987327336486) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295670933) (lf 126452897726536) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 9150621006130030886998) (lf 12550824083) (lf 12550824083)) (node (lf 8043744303020015894674) (lf 8781541973183208931348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3482023) (lf 108856349327416) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 8560027915313891016712) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 6272613645666841002010) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359031))) (node (node (node (lf 9740205138888510980100) (lf 3506539) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6912663591) (lf 9150639001836842729524) (lf 6912663591) (lf 6912663591)) (node (lf 40136939708425) (lf 6125012663782550487052) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 8191291205416773091360) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957261) (lf 954863185889493046) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125901) (lf 9150548936441364922432) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 675621311187435540) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 7969930279830390702118) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905047) (lf 14630871130) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930791) (lf 5903588682303826657288) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 6125057705276382412822) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260687) (lf 1044949469739221048) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 8855247897879028072492) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 74770549178376) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422429726) (lf 765696603612069914) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 106115624304800) (lf 7674701293364533772296) (lf 106115624304800) (lf 106115624304800)) (node (lf 15504007363) (lf 7674737332057157451802) (lf 15504007363) (lf 15504007363))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 7046832165) (lf 9150548930943806783542) (lf 7046832165) (lf 7046832165)) (node (lf 58829979623499) (lf 7453223273088327909388) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 1071946878650023972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 1080966172666970123) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 16107044936) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 747678905225494548) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 108856349229104) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 94568469331996) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023607) (lf 675614715459846152) (lf 66524816023607) (lf 66524816023607)) (node (lf 972895731106496662) (lf 82467935944726) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3375389) (lf 972888576092618820) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 9150422829054728552500) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692805) (lf 8781623031379431981064) (lf 46734143692805) (lf 46734143692805)) (node (lf 108203214782563847118798886) (lf 87965494018080) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 1080949679992307723) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 76970377740300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 91263223595046) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182981059645553156100) (lf 1080969473014235200) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3691421747) (lf 9150566961834990714964) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 81368424316948) (lf 5839167571) (lf 5839167571)) (node (lf 15973728446) (lf 1071965570347876400) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 7674566185375712411656) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1071939182068793366) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 8781623067663315697738) (lf 3375405) (lf 3375405)))) (node (node (node (lf 738671712145571973) (lf 3342687) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 99517413499043) (lf 8634031088580233429044) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 8191020978444014092300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044962122311188646) (lf 891800691847757856) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695883) (lf 864790093830291508) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 1053947873035092032) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1071933684510654476) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 1071947978161717286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957683957892) (lf 13691347020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 136354072559706) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 8781623037976501747732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227913) (lf 127550328700984) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084401006900703232156) (lf 747672308692598792) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 999919527894007962) (lf 7305631313796454940698) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 7896071254737473241142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 7305604284502109274124) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355549880550) (lf 747687701855387684) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 1062952877763674276) (lf 128655746220096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302214727) (lf 8781325800401094754324) (lf 5302214727) (lf 5302214727)) (node (lf 132506990739664) (lf 93463052156970) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14563860629) (lf 15435874315) (lf 14563860629) (lf 14563860629)) (node (lf 93696104730989123407855654) (lf 630578719186059272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 747680006079299606) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 1071975465952673848) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 9150404810258172526636) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 909801896485978120) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 7969759136447480545306) (lf 122610245099679) (lf 122610245099679)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 105564659515436) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 855758700152291336) (lf 12819292319) (lf 12819292319)) (node (lf 1004422578034032798) (lf 891797393312710682) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 3825524773) (lf 954863182198407222) (lf 3825524773) (lf 3825524773)) (node (lf 44535120437257) (lf 6125039685380314759180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 8560036937906308562980) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940557) (lf 864793392365174842) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 9150639008433912496192) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7305604288900155785236) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 972870983906426922) (lf 679987) (lf 679987))) (node (node (lf 14563942549) (lf 16107044875) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 666607514862911496) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511405016791359471638) (lf 765694403246637078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 1297071879269629968) (lf 126455380754476) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 972852292208853000) (lf 5033730115) (lf 5033730115)) (node (lf 15906660517) (lf 6125057710773940551712) (lf 15906660517) (lf 15906660517))) (node (node (lf 112710479093893) (lf 819740897712504839) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046897713) (lf 131953610063926) (lf 7046897713) (lf 7046897713)) (node (lf 99740291233317385788735498) (lf 7453232280287582666764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 972867685371543588) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 918839886428602432) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 1117021358502264904) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226540220432) (lf 765693304271880212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040040) (lf 130849266139184) (lf 2040040) (lf 2040040))) (node (node (lf 102815008792731) (lf 7084369465202851627036) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 5903651732698609958920) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1071939182068695062) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 1071975465952673860) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 9150449850652492824628) (lf 12013838499) (lf 12013838499)) (node (lf 11953868503918762827780) (lf 6051198665889813790732) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 128108608643271) (lf 855771894291824672) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 94567328710700) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 855760899175546892) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 972868784883105830) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 116557292929096) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 9150621005030519259220) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 1071938082557067284) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 1071975465952673840) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 9150449837458353291292) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 738665108900970504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 7674755344256643710998) (lf 122610379350171) (lf 122610379350171)) (lf 3309873))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 9150548929844295155764) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 675616913140924428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 1071944679626932256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 1035926879670681652) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458380) (lf 7896161332227578953792) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062970472298815690) (lf 7674755338759085572108) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584210993) (lf 891803990382641190) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256777044238822162438) (lf 14228217940) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 7010483406417541988374) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 999907975236206648) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 128653330300956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893935505438) (lf 7969741112153366380552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 747682204297248794) (lf 14832803997) (lf 14832803997)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 14966595743) (lf 918828887084433452) (lf 14966595743) (lf 14966595743)) (node (lf 35738356228129) (lf 936823494652919816) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024035) (lf 891797393312776218) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288653833) (lf 9150503894947532996662) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 720652910756888588) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307900137643) (lf 7674611236765148987428) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 936836693155217544) (lf 981886979388424203) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7449485359) (lf 14227767368) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 720657307998093332) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 8781541985277836836906) (lf 1728691) (lf 1728691))) (node (node (lf 972865490509791368) (lf 16644137080) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617260679318) (lf 7674512142180183867400) (lf 100617260679318) (lf 100617260679318)) (node (lf 122610110881943) (lf 855766396733620246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326231) (lf 8560262132181328658494) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 12953329823) (lf 8855473077860397006892) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 7969885227341442498568) (lf 14161600707) (lf 14161600707)) (node (lf 15571108004) (lf 7305658338692754096160) (lf 15571108004) (lf 15571108004))) (node (node (lf 7526974222789667537028) (lf 864776894657298443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940892388130586632) (lf 105565599039546) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 120410282221763) (lf 765688907030675468) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177901) (lf 936838887815807012) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (node (lf 3288702993) (lf 117661435084876) (lf 3288702993) (lf 3288702993)) (node (lf 131955422773452) (lf 855765297221992468) (lf 131955422773452) (lf 131955422773452)) (node (lf 1941693) (lf 1071961172301299760) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 7896026204447548293148) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 7674539163777948139528) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549304248486494280) (lf 7969849206241004863510) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3260711) (lf 8560226107782356140102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 1080962874132201524) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 666609714423037964) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 972865486348288032) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 1035922481624170540) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 9150620990736868098106) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 936825693676175372) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 91264028966950) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 1105992) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1071938082557165588) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 972881979022753848) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397517) (lf 1116978477548503068) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 7453223270889304653832) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 8781587010278994346006) (lf 122610245066907) (lf 122610245066907)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 131953475846196) (lf 3691307043) (lf 3691307043)) (node (lf 44535120453701) (lf 7674521151578461880332) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098345) (lf 8560181050895361425440) (lf 8121098345) (lf 8121098345))) (node (node (lf 1140957193) (lf 837769590141796363) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 8486466149786613104704) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 8781587004781436207116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488242360368) (lf 7969885243834116915238) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429642899) (lf 14362001419) (lf 14429642899) (lf 14429642899)) (node (lf 846776247694688404) (lf 9150639029324633423974) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120960574963860) (lf 7969714098252183502870) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162383) (lf 1044946171204288568) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 9150620974244193681436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 765686706665242632) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909938767) (lf 765696602269892634) (lf 52232909938767) (lf 52232909938767)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 1116987273641525292) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 1071931485487300616) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 1044919782925074458) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7046750217) (lf 9150539923744552026166) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485877828) (lf 8781370831999322030092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129207851638955) (lf 909817289648767012) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 1035930178205564986) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1117012562409111624) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 7969714097152671875092) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 8560262121186212380714) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994430600) (lf 6715389547731715719196) (lf 118757994430600) (lf 118757994430600)) (node (lf 3825655861) (lf 6124994647185017716744) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 936831191234248726) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277083) (lf 1044943972181000260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 9150404814656219037748) (lf 12953329809) (lf 12953329809)) (node (lf 1017928978064261315) (lf 8560226073697495678984) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029808365639) (lf 8781415878990712094752) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 139275) (lf 10469212171) (lf 139275) (lf 139275)) (node (lf 32438747504683) (lf 1116994970222919738) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509461699) (lf 8781415867995595816972) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 765703199339659302) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931262867980292) (lf 1035933476740448320) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7583703057) (lf 136353133035596) (lf 7583703057) (lf 7583703057)) (node (lf 131955422773392) (lf 972858889278455828) (lf 131955422773392) (lf 131955422773392)) (node (lf 1949918) (lf 936857579513495600) (lf 1949918) (lf 1949918))) (node (node (lf 8043492070650799079562) (lf 9150404801462079504412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 720650710928326664) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 909809593067536406) (lf 16711885013) (lf 16711885013)) (node (lf 3244331) (lf 8781650087062056714310) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (node (lf 3557072931) (lf 7896161325630509187124) (lf 3557072931) (lf 3557072931)) (node (lf 98531217785703672605851654) (lf 7453151215494289850380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7674701306558673305632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 819754097556504628) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 963875879145504832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 909804095509397516) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943791) (lf 972868784883171366) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 128652189450312) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 9150639020528540401750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 7674755343157132083220) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 111055641018424) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 8486457122796149047324) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 8781388844198808289288) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 720660606532976666) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408183))) (node (node (node (lf 9731907717) (lf 3539307) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 837769591081353270) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 6272586616372495335436) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016103) (lf 8781587015776552484896) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731785) (lf 963870384875814966) (lf 2214731785) (lf 2214731785)) (node (lf 103915460010125) (lf 119859653066816) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 675621312529612820) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919587536) (lf 8191291208715307974694) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551422750854) (lf 1080983764853276683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930775) (lf 6124949611188743929864) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 738672806019235862) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 1071971067906097208) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 9150395803058917769260) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 855758700152225800) (lf 12953575599) (lf 12953575599)) (node (lf 1576312102153994270) (lf 7305676349792728727578) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 9150539918246993887276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567392) (lf 7969849198544423469064) (lf 12953567392) (lf 12953567392)) (node (lf 15504007331) (lf 7969885237237047148570) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825508361) (lf 119858981978166) (lf 3825508361) (lf 3825508361)) (node (lf 58829979639883) (lf 7969732107153134878732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1062978719843958954) (lf 855774093315080228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 1116994971498381370) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 16643981384) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 747678905762365460) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 111055640920112) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 9150359765465805717532) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639543) (lf 7305586267904576503816) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962077846) (lf 891795194289520662) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3440925) (lf 972891874627551300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 864790089333997620) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 8781695088973470040072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214755541699262988326) (lf 891800691847594016) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253963) (lf 1116978478823964700) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 9150539925943575281722) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 891789696731316236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 91264028901414) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312403) (lf 1116998270033264704) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 891794094777892884) (lf 6107603027) (lf 6107603027)) (node (lf 991345) (lf 972888576092618800) (lf 991345) (lf 991345))) (node (node (lf 1286173) (lf 7896071240443822080028) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 7969714090555602108424) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224275530) (lf 7453376400973216923670) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 8191327260602071187536) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 9150539922645040398388) (lf 11611185315) (lf 11611185315)) (node (lf 118211393151171) (lf 8559955859918876213260) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 936836688792551456) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 98965106786356) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 1080969471201968192) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 7453376395475658784780) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 7305766428382346068006) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1053954470104891403) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 9150621008329054142554) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 5903651740395191353366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260681) (lf 130849266237496) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 8634040082585348653084) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 747672309497905160) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 7674566195271317061658) (lf 14832853205) (lf 14832853205)) (lf 3391803))) (node (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 1035927981061849222) (lf 105565330604086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 7453178237092054122508) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7010510435711887654948) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 131954281152576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 6125012668180596998164) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 891806189405732906) (lf 974947) (lf 974947))) (node (node (lf 10805764233) (lf 15436177510) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730989123407855638) (lf 8559919828922833928200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 7305658333195195957270) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 1044957166320730168) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 837764093523214380) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 936823494652854280) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 8191120065332397817882) (lf 14967070927) (lf 14967070927)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 8486367059599694495788) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 74771354550280) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 909811792090628122) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3506547) (lf 1400971) (lf 1400971)) (node (lf 2617548809) (lf 12214403126) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745221) (lf 6272613637970259607564) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630361895557480490) (lf 765702100364902436) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715081) (lf 102263641669690) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 13690830920) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 7674539170375017906196) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 1044928579018096682) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563844233) (lf 16107266160) (lf 14563844233) (lf 14563844233)) (node (lf 105015642742935) (lf 666607515399782408) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 7305676347593705472022) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 1297071879269613584) (lf 128654404042796) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 6644342851) (lf 999873890375729160) (lf 6644342851) (lf 6644342851)) (node (lf 15906709669) (lf 747685502295261216) (lf 15906709669) (lf 15906709669))) (node (node (lf 112711552835717) (lf 819740903416971292) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832137) (lf 136351656640566) (lf 7046832137) (lf 7046832137)) (node (lf 113813212455107) (lf 8560036924712169029644) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726061) (lf 1044925280483213348) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 1117024657037197384) (lf 4362477615) (lf 4362477615)) (node (lf 12396716465226540187664) (lf 7305676346494193844244) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040024) (lf 104458168549424) (lf 2040024) (lf 2040024))) (node (node (lf 120407194837147) (lf 819740898920677404) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 6125012661583527231496) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 855766397136388118) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 7674755370644922777670) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 918833285130944564) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 87965494083616) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 918828887084204043) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 76970377805836) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 1044926379994775590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 117656804573256) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 9150639019429028773972) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 891794094777991188) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 1071984262045827120) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 954848888547246108) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559227) (lf 738665109437841416) (lf 12953559227) (lf 12953559227)) (node (lf 121510733439179) (lf 8781559988681230073878) (lf 121510733439179) (lf 121510733439179)) (lf 3375413))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 119858847760436) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 675616914483101708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 7674737335355692335136) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695919) (lf 1053941277911760948) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 116561118134336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 990906280989769868) (lf 8781559983183671934988) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856716849) (lf 936839987327434790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044239291965446) (lf 1080980466318344203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103366241173668) (lf 131957099724906) (lf 103366241173668) (lf 103366241173668)) (node (lf 120960776315090) (lf 720658408315027478) (lf 120960776315090) (lf 120960776315090)) (node (lf 3260685) (lf 1044943972181000248) (lf 3260685) (lf 3260685))) (node (node (lf 8117288054694580748428) (lf 131951865233436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732412989545260630046) (lf 8191102041038283653128) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 747682205102555162) (lf 14832738461) (lf 14832738461)) (lf 3162431)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 954857684640268332) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 972852292208754696) (lf 35738356162593) (lf 35738356162593)) (node (lf 13060772241828601151522) (lf 909811792090693658) (lf 13060772241828601151522) (lf 13060772241828601151522))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046832167) (lf 7896161326730020814902) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 7305631306099873546252) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 7969759141945038684196) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 12482723847) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 1117009263874179144) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 720657308803399700) (lf 13893198023) (lf 13893198023)) (node (lf 15168323762) (lf 7674755355251759988778) (lf 15168323762) (lf 15168323762))) (node (node (lf 118757994446996) (lf 1053968765970890854) (lf 118757994446996) (lf 118757994446996)) (node (lf 104465886920854) (lf 8559955857719852957704) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311441649815) (lf 82467935879190) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 8781623061066245931070) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 9150620983040286703660) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 8560181037701221892104) (lf 15235342531) (lf 15235342531)) (node (lf 15839543460) (lf 7674593220167616217120) (lf 15839543460) (lf 15839543460))) (node (node (lf 7527046280383705464964) (lf 864776899690758172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940896786177097736) (lf 9150449853951027707962) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 129206375243971) (lf 7305676342096147333132) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941709) (lf 7674737337554715590692) (lf 1941709) (lf 1941709))) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (node (lf 7583703085) (lf 126457528238156) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199888) (lf 81368424251412) (lf 114912791199888) (lf 114912791199888)) (node (lf 1810621) (lf 108856349327408) (lf 1810621) (lf 1810621))) (node (node (lf 102815008776339) (lf 100066027552796) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 6051252706886319079432) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762043093) (lf 8560145016600784257046) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457321) (lf 8781587036667273412678) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 1116991671688036404) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 7010429357724455305228) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 1044923081459957792) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 9150639005135377612858) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 972854491232010252) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194287) (lf 891803990382542886) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 589835) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7674737328758622568468) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 1044939574134423608) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638235) (lf 112160655638556) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559221) (lf 7674584199774221926408) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 8781623039076013375510) (lf 122610245001371) (lf 122610245001371)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 6912532515) (lf 136351522422836) (lf 6912532515) (lf 6912532515)) (node (lf 48933166964805) (lf 7969669056758351577100) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 8781541979780278698016) (lf 7584161865) (lf 7584161865))) (node (node (lf 2214731789) (lf 864791193341919286) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 8634040102376557953088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815628) (lf 8560262104693537964044) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192107241) (lf 8560181054193896308774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 14362435670) (lf 12282224791) (lf 12282224791)) (node (lf 103366241058964) (lf 5460866824533992112136) (lf 103366241058964) (lf 103366241058964)) (node (lf 120960776315028) (lf 8560009908611962896406) (lf 120960776315028) (lf 120960776315028)) (node (lf 3211535) (lf 972891874627551288) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 9150638988642703196188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575611) (lf 765686707202113544) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938719) (lf 765696602806763546) (lf 52232909938719) (lf 52232909938719)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 12953567420) (lf 855758700554993672) (lf 12953567420) (lf 12953567420)) (node (lf 1859747) (lf 972862187813503002) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825606693) (lf 117659958689846) (lf 3825606693) (lf 3825606693)) (node (lf 99135754527527676485877768) (lf 738667308461096972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1071986469458690250) (lf 972867685371478052) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570224147) (lf 1053944574500093963) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 15435874376) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8781370836397368541204) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 8781623050071129653290) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 675614714117668872) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917878962176198) (lf 972859988790083606) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293467) (lf 1071965570347876420) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 864779649745649808) (lf 837768491569725492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734143692867) (lf 8191327221019652587528) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 87964688711712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 10470121500) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 112162668904506) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 76969572433932) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 765703199876530214) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981046450943836164) (lf 1053947875249963072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494649641645491191824) (lf 117661971955796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131955422757008) (lf 1044916484390125588) (lf 131955422757008) (lf 131955422757008)) (node (lf 1949886) (lf 972886377069330480) (lf 1949886) (lf 1949886))) (node (node (lf 8043618172539944263818) (lf 837755297430192156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 720650711733633032) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006221012) (lf 936831191234412566) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309867) (lf 8781587038866296668234) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338083) (lf 116560312827956) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 7674512144379207122956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999238) (lf 7969849211738563002400) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1302667) (lf 837768490630152203) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 12885491776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 936825693676273676) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 999890383050047526) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670533) (lf 131948912115719) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8191291198819703324692) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 114354578554936) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 8634031075386093895708) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 6272640657369000624136) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 7010483408616565243930) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424567))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 693631312187310092) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 8781623044573571514400) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473609) (lf 981884780365135883) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 9150566950839874437184) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 7305586274501646270484) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990184) (lf 93462246850602) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805764245) (lf 1117012563684425818) (lf 10805764245) (lf 10805764245)) (node (lf 31339772698647) (lf 630578717843881992) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 7010501420816051503126) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 999917870841004088) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 74771354484744) (lf 12953575583) (lf 12953575583)) (node (lf 122610245099727) (lf 7453250302382673575962) (lf 122610245099727) (lf 122610245099727)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 1297054836638056464) (lf 117659287601196) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12953551008) (lf 8560145008904202862600) (lf 12953551008) (lf 12953551008)) (node (lf 15772442819) (lf 8781541976481743814682) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 3178881) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046897701) (lf 9150566945342316298294) (lf 7046897701) (lf 7046897701)) (node (lf 99739700883462732043010058) (lf 747674507178983436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 891802890870915108) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 105562176553024) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1053968763756265544) (lf 12819226791) (lf 12819226791)) (node (lf 44535388905489) (lf 7305658332095684329492) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147481) (lf 114354578456624) (lf 8121147481) (lf 8121147481))) (node (node (lf 85231410240267290920763402) (lf 810733699665920028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 7453160220494521352200) (lf 4362543157) (lf 4362543157)) (node (lf 999917328870719638) (lf 936831191234314262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490077) (lf 1044949469739221060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3178841) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 5534689831825006821388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118569510) (lf 972865486348222496) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 117660227125306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 972854491231944716) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 891803990382477350) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925139) (lf 112155286896647) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 936830091722686484) (lf 6107619411) (lf 6107619411)) (node (lf 991297) (lf 972891874627551280) (lf 991297) (lf 991297))) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 8191075019440519381000) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275482) (lf 7674737329858134196246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 8560262142076933308496) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3309923) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 117659824472116) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 8781316788803793485836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 972865486348386336) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 12080701492) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 1116998268757803072) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 7674737324360576057356) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 7674701309857208188966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 1080976068271767563) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112755220) (lf 9150639022727563657306) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 7010456384819777716246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 909835981346619448) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 9150548916650155622428) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 7305658325498614562824) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7969714100451206758426) (lf 14832853197) (lf 14832853197)) (lf 3440955))) (node (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 1035927981531652230) (lf 8486367065097252634678) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 7674539165976971395084) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 7305658340891777351716) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 1062952877763674252) (lf 136352327729216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449731147) (lf 6272586620770541846548) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 936842186350526506) (lf 974931) (lf 974931))) (node (node (lf 14563942551) (lf 15704342539) (lf 14563942551) (lf 14563942551)) (node (lf 93696104703966975552176150) (lf 5682263782215928414216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 7453232285785140805654) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 1071984262045827128) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 102266124582956) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 972852292208689160) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 8781415875692177211418) (lf 14967070879) (lf 14967070879)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p36105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be04180ae84f301ac13c44bd811212f2260c08909810a06035828084fb01ac13e427b80d609ea13fc06b04fd0b5e04382d6859f021c16742d1810e0b42169c08705a53f6e0438fda85ab021c16a468b810e1a2a232c06d08c905d60348174815b020c05640ab810602aa058c08301613f560428fd4836b02140da41b3810a06ca0dcc0850371119e036846688d301b4234446380da118a802c42b200944ce08490ac9f9f01ac7e7513185ea1cc2897c323218944b630a8434a25701f408981bf033d44a630f803aa24f1a9439851258f9a1efe43f87bea2470f4417d41e78d5e1cc20f2c1e70e5e079286dc6b305f51e1e3da88890f0e436a890c04f02023fca86dc1fd00c60de486d446b80da11aa3f5c8590fd54476145911ca23f1cbc20b511d85222fea409c7ed1025446e3b0878f912e1e3a88cc07b01e20b84023808e82c304440b04fdd82d604aa3b9c0871fb901de027807681971dcc06551178056008c03b51158a1603a2889d0b901251dfe43b877ea2231b9c291510f881e0872886c7fb0ead442e3c887fca21318e4883c88310c5435e86b8224a1ef10a487b509d8ffa203644c880c897f022425f47ff80be441a3b8c0cb213a058a3b6c0cb0eda1dc444b88890eae1ffc883c0730012114a261c089098544162428520a20707f403e811506f242f2880c03f012543fe02f847908a943f640f85228eef1ddc06550fb80be058a87cc16f071543de33f84a4a1eb0f7c10e50f38eb6208a878c76d0195220e44d88830e0d43be02f8043091601ca3f4c8770fd1422e065908b044943b684f8792a127006c06590930e8d1ede42c87b6a12f021c84b50eb81ce14d23fac8890fe943a612182fe900b1fb440250e78fd621643cb506da0da431a85cd0b90195439612182688edf1dbc0655095874e032c84a819e9fe3032c7f88520a1c7032c2938ff19fe21db2870c04100be03d40df80730ef604d286fc24104d143763ad8764a1b704540b042b9874e0ae286cc07f05711f2644d87c88fbb226c3ee50d7a13e1e9286ac8290fda1daa869c7b710b21da2868c7cd0f5f21fc3d750cf8b3e05fc2cb50cd82ee10623bac775019520b644d882ca1970cf41ad50c9867a0eaa863c33d06b141fe20f810320fd1dee3bd88990eb1431628680e8a16f040485b50c3833242ee19e90ba8f63225c3d847ab91121eaa860c7a50eb722243ad50bf837e087285ec061019642740b450bb86b241641d547db913a1f6a3e4c7c906b11d8e44c87628f6722643d950b98eda225c3b050b78106013c05550b58ee2032a859c0cb08aa1dc4858c8890ffd42be214857f08b51d36030874ca15b014c7f9509ba136032a855c1150e9942a610190a780c20582852c0892147141c07450a1a13a032a3a6c74d0195427e4448786a13b1e1c44487708e9b1d343b9509b8eea1f1619b87518ea21f1283fc08303b641fa3c1c8970f05420606590810ead1e5643b87948f1308c420f474d8e9a1e240b0509983f605823c8c8990f21425e12182d68ff7225c3fd50958f22424e44c876ea1231e8410f508f80fe0c1c20980fb211b0874065908ba1021e820dbc085036d1eb63c488770f59422610e8135210f1e8c842c8990ef5420e0439082a0070224801486d913621b2841c31b05a506ee04281210375420644b876ca0ff0154055507d80d60c7c120827890fb01ac18f824104f51d4e3a9887ca0f7009401c8268a0f302140dd50778d961cda3ecc173069a0e2a3aac7550fb1416682c87daa0eb16bc393507384960934387503587a6179c81a507182e60e32837c09f09dd071e0cc81c6a0db2234835c89b0f9141a60858236a0cf1c5c2288582a0cb0d0c1b45063848e00ea830c3cd0296417a3e9c89d0fa5417e1a28368a0bb15042d8905b8bca05342b45059913a1f1a82bc34520ab054c1b450538a7a156a828c33b209f09cc1bd4885910a1c1a826c52b0df120be447882e9093212444e879aa09716fc1d59049909e21743f150479056411644e8848a087126c0cc8e18a0831c1c425888f110940fe2c1903d905620de44e8836a0770efc1e0835105a11f2e44787caa0731bbc398503784a20c7416850358466027c0f5503387a61cc2818c31b059d40be18c82d0a05b178c815c6af09c914de35285df09621392296c52d01aa14da814c5a3204f14ec2ac5025848a090c1e15023877e0f0c810c08704860c6c168501f84860bac167501d87de0efa7f7c42b1fdd406e044850f0856130a80cc3cb0785405e28a82170b2a18123f3c8970fcd40561e88730a027166c7fd50119002403e43b8788a01b1194805c6450e1d40261e4834506cd401e06d80e10075091e12282470e1d4016036850f08c5400e28884c2a00314640744fff8e1216627fec50b1ff70834302452589e61492429c89710a53fe606780dd046d3fde28585349feb038c11b4ff380ce01da7f8c897103d096e09f825b00753fbe044850f09753fb628485349fd7019c08480769fd314242314fe78a96153438683671fcb099c12f803a9fc71acc2f38fe187b21cc27efc5e70e611a2e3458fdd863a0b4a7edc249059d3f66386820f04220e2a7ebc49b0b813f5609481b49fa715142a3803a9fa30d041ef83a89f9f092418c82809f9b14fc2de4fcb95d6169c56b4fc9952e169c5434fc78a3a2cd27e2c4510929) (ReplayFast.packedGroup 6 0x1cd43278464a4bb16ec24f50d385ba434a86cc48f090a36e2869c08f21a64362251c67f0941066e27f867f062203cc26480910ec21ec43f784a10946003400c91db03360afa89ec04d2279496e043831b01d1496680d8fef24af1a9434c45338912155c2998072a4ab049c1db85f920f1494e0888115188114ce3bd813689c7138c05786ad0a65494609390788ee301843b850ed83f6067c8768162a49f186c387524d87a21acc925c0a105fd492631786af0d6202ca923c307047a0b6c15d524581ce035488bd11704f5490e107812102e949062c5923f8a2a11a2914c50f245142860fa90a102cd48f61a183d706d148ee10883b90636101a91cc3b9206148de1f4834b077948d60a58368a46715242ea5231823606ca917c5430acd48b618e901ea4571a84398522988561192913c25905cd489635486faa447041405752218e1618ba90fc6790c5148762ee85430ad1486e1a283c2a433150c2b6521784c60db290ac1730b3d484e2a0856aa4231c24314520f8a8215a2906c3cf0e61482e1a1836aa4130f3c1b45207a0b2432a902c1730715480e1649018a403184c34b51ff8bbe12c42e951fd8bc247e28fdc1730b6216628fcc1ad0ba947de21f87f3104147d630b8615007547ce2a185d2a3e30f2c39851ef8d9e03a28f6c133039147ae1d887308f371f6c3cd51e985921a628f3c2c90779479619e83aca3c719e439251e1863a477e12182d0a3bb14f42e051db810213fc40551d98106040c07451d7804209a28eac5e7206a0f4c074808303d5474e396872f09c947462ef85d8a20f441c31d5163843a458c04751cf874e0f9a8e6c7630ff932e6186831719713e2e7a0830b1f15472e106810b222905a6030857f10fe40440b451c9808a018407791c502c2471e3c18760a38b071404751c38c321a5a8e0c0f10996012404951bf81e2132c0248896a37b010c2398455221b44340394ce788e611f47994cdd99ce18dc66e51bb809e02b28dcc20f024206ca8dbc6b309d946d62e68fd4a3670dd485351b1811e458c10f51af824e0d140d9458982ea46ac0ca85890ba546b61008379214d46ae0ba858d032946a60798049099a024a8afc6a322bd469e0d981b70252174a8d2c0e70a61468e2b885f4a253188489451a18bca1cc28cfc5e7015d4676217842d0e1d425603f830f2129466e42b85f4a333142423251978d9a1cd28cac34306cd464e27b880aa32301a410a80e8a31f00fc24284cd231b01cc8c5d0dd01214626352869ca30f1b4c39a50918f0642428c2c01f1fe5460e3098628a3031a848bfc6c50d3545f60288ff2a2f70e9c1f2517981ce14ba8bbc219080d45d61d381fd033d45ce1ec86ad06010fb61f680e8a2e31aac7ef516f843240028b6c42308a545ae36380e8a2d31aac3985167823205d2897c21500d244ba8b2c21f0122458e3b187a2a2c30e0c3875001864640028acc51522b1457e309869ca2bb023c09a915b8efa1d928acc59508d1455e28a8462a2ab1e3c0d05153898a14ba8a8c6230e1d450e8a18134a29f0cf41d4514d899a02423d6c1630f5a09da8a5c1630e97403c3a551478de6451a8a4c5090a5d451e08185348de71bcc3985145820a078c27080aca2871e0c3bc51418afe05a289fc80b212143f640590fca27b155c09b513b8ae2181289cc5e30e6144c60818236913f03dc247889ea2271d3c3e35105880e0c8c39a42fd8846115217cc2fd0e5a0be2881c81f0a41440602b810305ea43fe0ee80aaa1f702ac0ad80b3020a40b287bc11503e61d943b08767213e1e3c3d390a7033e08741b883a50812101a878c6a705fd43860ee81df0e6142be17b9130a01b07fc405489f8dce13e4291489d8fa61f1a44dc10b0a5d226629e84390ab1225e03d9112911f01b4806425b829e096a15cc07f0571222607c9104910f13dc2934885810243da440c313220521fe27e90ae90f7044c870416183ea058203bc06700ed21e60fa90fa90ef13d487f487180f64402039c05f00e5067e03e819e812701ec049409780f6025a15dc07f0575068603e81a0834701f40d1445780ca115a22ac06508a9023e03d808e89430204250445380ca114a22dc06508b51166032845884ef018c13b416980c205a20b1c06102c50596030816482cf01840b3449f8102127a251c0810945024603d8090812b01ec04a42bf80fe0afa252c08109490af603f82bc90cb223c442485d911e219241dc88f10751f5e44787d6902f226c40b47bd91361ef23a4c8890e91210e44488428efb22243be480b912e43c23a2c8970e891fbe44b880a8fcb1fbc3f247d18fde1f423e1c7ef0f85213e42e884e90672174419481d90ba20723cfc85d0f3d21ae43f887090cf21fc433481b90fe206a404c87f10111d3e44e874e90c32274435485b913a21823f6c7ed10f521663f6885a908f1fb442348298fda20a23fcc7ed0ff1183e42c860e90bf216443c485790ee215a422c87710891e9e43b87a68e8f22643a347f391321fca3a1c89f0e851c1e44387068e9f2204383460f90be183a00dc74f00351d2e3a5801a8e931d2400d47478e8e006a3a2c7450035426608a8061213144ae0f9912aa0bf0f2482f50578792415a81bc087206d40be043902ea063021c818501f810e407a7f4c06d1fd144de0848feca26b042c7fb44bb811212ea059c0830165)) (q (ReplayFast.packedGroup 6 0x70c0d050d3861a03c485a47978b9a41e23cad07304f1001e1d382dd000e067c002801521a5001e3cb87950f6e1d9c15c8007011d4ba61e68fdea5cf16ec0d152e5840a0c5c1f350d3860e434a971c54b25c310cc38746bf8b9e3fba19ac0650c6e020433f823f25c20aec3dc87b30fda1dbc19a86bea5c30cbc19692b7a56e1afa926c0590c5d40d638789878a261a3c21984bc909b21ac426484f90c21f1a37ec7110e261c5437f86fd0e7a1cfc9268873109e261c4c18b63154a2d3c57e92d507e617ac2fc86030c021cdc5ac86d90da216fc2de80e916ce065c24d8b33206a279c0cc8ac906960f1c1df524d930e260c5b18aa5169e2bf496a83f30bf2180c300873716b21ad436c86d101d22d9c340868309360acc599924d14520adc5649237878e48da96fc06b04f600c407452dd878e1cc296dc6cb0e694b662a0870ea5af05cc96952b18dfe1c0495852d587e61ce2969c5490ba648a42cf52d18416496a967c72d0e5607ac0f48055015d48b6309915f245a1a5a966c4b109d94b2e30982c30d314b261a4814706d94b1e35b86090d013d767ae8c1508e63da28ead1d5004d4b165ed8ecd08e63b3a8eac3d10106021c35882fe9d933adc768867f1db53a2e04180870d62098c1804e7d8b6a1c9a013c027122533567838cd105ba3c8a662c67f1d911a7e1ba8e7c856b1864368869e804f009c15a898c995b0f7439b4981879e0d9a15ac2b5251a25ba4bec273220d25ce327859e92671b6c39a48b7811202142f085d68e871d0c63684c718cd1d0e26484cb1b6d0ad615a851f87a61e2215ac7270b6a25941be851f11961c942b880db01ae181401384090112020c45b82b50e6a1d0c451872b09d1228e06d80cd0faf1bc429a451f91fe022404287d70bae17642f585390e4a147c393474381b6033404480830d5e19e4953451f8b421c6c1a08089010e254433a897d20ce20e444186091d150ad64a888a301b60334044808300f2021c042895b0a5e023421c8c7919ae32b46338cd503f613cc28f851d056a202c3a147d7a546020c04385df12a2232c45b896512b610e404692c3126632b2013c8ff1196331401388b725461f5c95788ef13011f5e4b981990fad33164658027005e007c0438cc5116e259495788ef13020adc3548731079e056c4718133072e3492477c6a111dd331646580270e5622dc8ea85df12e606643eb8cc513011f5e04380850fad47561ce88b712b602340448083010e32ac15b8e8ba2be2602013c0db01b2035c0138083003e00c404283d3046207ac0f291d50e5617840a5895b11c609a474552c38112021c8af47078e0e20cc2ac52c18d521cc2686c5e709d534066868d0103823132954d2a90f9d4afe35a8736a57b0f4420cc083010e106295dc33b06b54ae636092b790be1dd2745c089010e4abc4b988ef04b23a2c4c052b589361a02951c089010a177495152b384b23a2e15b849b1d154ac62ad92ad86b64a963e88834a547150c2ec52978b7e17ac39c437d86fa00bc06b929702e94a6633c87288c87190c3875297a51a263220cc6ad05fd0df620c837d07ba447c489929906fb4a5c1be88b68faf0adc1ce8dee86fb244c20c87d7005e035c0ba917f0e560df4662c8ef255d0df6041872b0e5e021c17f88ff02ba0d0438a8cc50faa0df420f817f1196021c042897303321c844c092a1856e37ea8bfc089010a3912662c7dd0752232c499c2b7130123be044808722fd1f5e4779297254a035c489802f02ea022404287d71c8a4ab23ebc715068205740cc83ab0fbe1f5c1be839b1265106606b802f02ea331420c80d9080e163439c4419a52e22dc489802f01ae33140bd92a102ea05fc2d8858d08320f7439a92a3255f1cf44c352a383321b1436588ff06821c541d587df12ca26044be853d0c12219220cc199254610641e7839d07422352950c02f01ae05d49508972a55b1cfc495528b8fba1f52662ccc5252e23fc01780d702ea483c45b8965251616a44a8528b810602141ce928aa547020c0428dd518ee07146804cc581ae4a5c489815d01b204b40bb8cc507ba101c956815325454ab6017801f02b64aae1e7841ea55320cc2ad4cc5998a05dc20e52a78a6a13aa662c177252e3314477c73f11dd331666292a58e7e22ba662ccc512654a8604480850a92176286ec03f00e643744385297a52e4a8494b80d71226057406c8083010a0f74203823103ca04b40a592a391fe238c38a8341072e0d6c44e837ca5434a6c94fc3d3253b08c420c529b8e7e24ca94cc93307be23fa94bd2950e4e263294ac083010a05ec0bf81e4a52707140df8c7ea5231cbc20f528f8d8a1be2649c1c319254a362d987269c8b15242fc85da9c13035c0668236998b020c1cd8e09251a33140e08e449c130214704928d87be244a945cd411c26070c66752898632092413d52878a82159a942c24f04a21c3a941c07f060e1dd2940c24104f508ee031823b0e8949fe08a8770a4fb177c919527b810213f44055279854e49a476c527781e203ec5b9527584220ee40d95273841603a2938c20d01d149be28b8468a4db090c1675269a4d230041488ec6a4d733440228d42a4d30a9414582a317d1499e2a491f8a4cb496c07480850785498e417886ea21b443422952618d3e1a9425d477b826a1dec039525f8a2e1cd2327c58b085e) (q (ReplayFast.packedGroup 6 0x1ac0338bdb01be0174015880d0ec64cac2508bef0cfa0b4416c809301e22fca9b3c2030afe058a777c28d1ddd4d96170808ea6c74d8c242848b1f594d8e7c884911f294d861468e2ca6bf0074096806900ce062a5bfcb7f0de54d761438e92a6b70a0c5fc527f838a49fa995c07f047e1d1a93fc0ef0121451602281c3026d446e3be879297cf013488d4b87838a4592335c04501de2f9a19ac62905e31c242b6401d81c2033c99585350a5e4cb4335806d00d601a4033805d003a2e1c6048bdb1732301c2808c3b040615fc21187d711ea3d745f9863708b620149ad8b79228a136c3798c0b24fe0cd41788beea6574cb40368067265630225ddcbb7177611b45dc535b80f60c240788776a6b311b45d0533788ee4cda9abc2e101254d563088628a337466c4005353906a1f441af53518dfa1c8a9a7c4511dd94d361468f20a69711ec2438c20a69311e47b75347891e3d829a2d3451f26124c7ca53458912122c7d8534388e611fc23e8fa2a68330bc2378c28a4ff033c00e927ea67f07d411253198da21cda613ce5b08f23972335c15f13122e2c61385a10cd625e422886650e2225ac391888d105a4cfc23985a10b624c6299fc66b12f2057c4c4866500ce304c3358979171601ac0338bdb0c6e30543eb932b928e303298cc56112c519ae5c5866b265603840678067180e11b46068ce78ce614d2335d32b02be19aa61dcc1308e2301a335c98900ce19ac6094c279716309c23e8ce6984f30ec5c5931901c2033c0338c27184a178c236852f186530ee5c5815f13120384067806b00ce258c2d4933f17ca30942368471186630e429a87d70ce630ec4bc533f82be26244b185a91716339e239806b1dd20a34673491fa67a2622335c6650cd625e448f8982a633057c4c485a7263225aa99ec73d13054cee391874f11154ce640090b1201e42d40078162a66f11c46114c378c2218aa600c7090b352fa66008be8984f038406e80670ace15042a18605186e11bc61353358cf618443175333851a3a5a998c6b320294cbe2398f56a65b2e2c995c47300d63b341468f18a6533b641468f22a643004c22d527f83c202aa5c5c06d00d62e2a5f3c1c517cd456e8ad8ddb0386323a8adc1c5037e31ea5bfc5df16fd40f62f1856c923f19cc48f4ef589621a5a772c37906264282761c429093d347e31b86c0970307ec93f4b7f81ba00a40da92e920f12dce0ad818a96e32dc45c08b6f03822dfa5b8cb7116e6070c5d24b71838a06fc5b84be78122456c09b495380ce01a45cc81fb03ea2eac5da81cf1ff123d61848bf282bf23d44a6815f00da01ac4a98b8b9d863b3a4a9c06708f2251e2368c06920f0f8c604415f82be24bc483839f11bf23ec77a88de920f057c1cc892e82bf1c9c2da815f0e4923c6354862882bf057c4a648dd808601cc2aec43f0fe61d620afc67502be04b439385b311ba258c39385a10ab9237647a8485265522c629d906691430f4420f455d92d625e429d9067207a157231ac6d10cb9057e0af8727129a19d42d9806d00d6019c4b5897908a234f468f82911715057e5f3815f0522253447a806d00d6160623c84851dc9057e5f3932902bd0f8e23c84851ea5057e0338069031608c439385b3008223d407c806d00d601746bc8ecf1dae13d423c88a1128a01cc4a388b125fa1d6c29d8581026623c446e815f079e0da482f90b506721c2c48383e31d960dec39987d50cba3b6c441863512a52f9e39380dd00d2019c99689450b66062c11888b10266237477a83cf06d20dbc8d7932101c20374067806b00ce00745f38ba70c0a070c5ba80ad0156177c857520d8bbe4832996c06b00ce4cac9948bdca65723d4036806b00ce11b45ef9329a5fa4c82993c479090a351a5c4cb8b08da2e22992c8290a414c8e3588730a64319d498a51bd884646f298fce7f05323afa889d11306b14c76141828717fd30ee0368067187618dc616531b98663bcc1468f3ea63301b403485410b354c5e3f9843ca62b23ec139897891eb23d4393531381c2033c29a86ab0a5d30061418c00a6230f243984fdf87ae3f7a987cbb1051e2eca713c295054e389a986c3ef26170f1c20d4d378bc21cc25c2cd37170a0a5468d5309a54a432a983c28d050e3a4297fc6b104c648841b34ef580d601a41a1838c91eb16cc39288f50e6a1f5c7b8806b25fe3bd2982c6b10c61247e036806b0c22196a47ac0e1019e23d448f91e30a6a019c981cc0d26030a3478f4ec380da019c604828d1e35247e39280e1019e01ac48f8ed291eb1c9407080cf11ea247e33c853492030a445fc48f58e4a01ac03489010e6e3b0c47a83f3071a0d0c97f9301123e0e7c46e530180d6019c5f1806d1dbf4c047754ec39dbe3b0a980c4731dcd3b0e035806717c60a8c7614edf80d2019c1bb829117412406392806b00d21ccc1c78edf11eb23d448092ff80ce0a2c1488bfc920323c4036806b1dd6114433a89009dbf01ac97f837506ee3b7a97fc06b00d236041b98daa8faf038406787d6a5fb01ac03483f3071d4bee01182788fff1d7440084790ffd4be616b82d106964bde1e583bea23703cc0ff81c30b76453488d92eaa5eb17840f752f3884611bc22952f1804a00b401980391fa615aa977c7f5101d4bb628b84649c8319349404e319c820a34718508d83ee103484652eb8226) (ReplayFast.packedGroup 6 0x2c0c19d871904e60e541bd889d257550160998b65154e18241c994052575501e099873f14fa2be49cd8609280b1f3443586810d6a1cd2a01d3c32725171e07083cb0b8d50069e193ffa4f22da29fecfe109794fee30886730c553f862838fe0a06b141c25e45c78e721cc439a83b50b8e40d29fcc3fd0e714e7e1a5924ea49710ac28784bc92bf17848f840e192be4e7c0708739079602241ff8401232e492a9fbc5a513b5492e92580e8a7eb0f4420d53f38de21cd23cdd1ed0f3621ca424c84923b94f4e06980d527a54fc606a84c2a7df130c28384eea7ab00dc26153b78b4e2d324afc95f276e4f529f6d04907594fae5a093e98e7a2d0a9f3d3e70e821cfc5b553e795fe1cf457e52e188624b829f2ca6f27c71cfc51f4a4194e61cfc52040e1805a03829f0c54b007508a611480e881c3038426153df8c2219729eec513063a4f4a9edc4c327b310cc31453d784a2090c31553d58e721cd418d851327a70b5c01c84c2a7a316a458c53cf8b522c6a9e6c38b2797083c09081b4a7932234835882d06b64f1e382855aa78b042c29a53c387de1ce2931d2630ab54f0697184c2a6a74d4c2ad53558cea4d529dfc719272d35166a286e71a7d4ede39a8513098610c421993b6a77b168c52f53bb80760d4c9dcc54d0e1d411e29e91dd208e15629dbc70f276b0ed439c53b388021ce29d8c0ff21f9212642491ec9fc3144c37c495f92be177c7f05377a6ee064a9d7d1e520b2431a9d2c4510c71257e4af93a4a75b21944378686a757090c31753a58bbe175438493a4a75328fc9d3c74114d94e9639882eb0c5d4e8e231865c81bf037c01d53a18b421c9a57dcafb0e822d9a9cfc5df23e14e761c992baa7370e5c95d539984ca18ba9cbc86510dd4e5610380e8a7272d0c9c8c73f15cd4e0639f8ad6a4f31cfc57d50a180c242824afc95f270249e29c7cff303154e3618e86f6a717092418c82d6a703034c06882d7006a06ca93cc4a924f14dfe08d815aa20f14ec883536b840e08da93cc0890e720c6c93a8211005203a2003c30b000d46c60379278a35703bc8d850fb842e46aa84ac1fd212938c602a90fa9a3f03ec68f4b8781de2e1a3ffc0f90ffd389e7138e30a1a701ec869535781ea087a9a2c5b1250d4d0e10c925482d3080c0b451cf861e473a99bc70b26fd324e3898c92a65b146c9b55001810640028a3c6a7228d45160899144808f011c9ab530785224c1a973c47f266d4b369a19344a45b1cb491652cb83fe4b9a93fc5df25994536079914ca1db045487651c5808a47128d9c2012365463e079918e85730c3c15c488781fa221a442c4fb110921fe032887e92171784485527789e64cb2933c213171548d6022927ea4031a9c96551f981ee49da82ac3cf20a946d61eb9234a0d317849335037841a41a20b0c06102c121c60768870a03b0f1c80e4fdb868a4e0274ac6a324011e5e109879696ff0c6c5bf4e8b87aa3a2a63dc14b24792fee10991b4979b1a4481b497f86323f6a4afc3b90e7125763728c7a924712fc25e8039086247e416a490b835a175a467c72d0e56231e0d688c38baa1c341e1487380fa01fc8f246858d0a1aa44c2481d8a320c7407447c18f822f341468e948f830a0c1438bfa8dcb18dc32e897a8d0b1a14351897e8d0b231c34280810dca4b1c4bd86b1270e233a375c24104f11b96463808100f621cc40e84d10a3a1a1435888c28d0b020403d807f0dca1a1443a88730f86207437582e48dcb01ec03f87c10dca0b923e0c08100f61f0440e86e309a1231e03e808100f601fc35186b10d521abc4ae895f118e4e2c34286870d6a1c0c39b86e505ca1eec3ed83ad0e82242c491538b80f601fc43a87c3065e0b92467c73d119d4e261a5838892170fbc48546eb8dd613429c3c6750e494e161f78736a7070fcc39b538187920ef23b6c76d0006004c886537f877e0f141e59036a1ff040c87f537d848209f29bdc70b0cb549869308698a6f31c341c650df80a6437a22bc42308ad4dde8b38194a6eb041405853738a260c7434986daa6e315242fc8596a6df17e4919536d80b2056a6efcf6d1efe19fc7834c938b4a14ec2c2405d80ba324c6ef536b88f24d8a9b4c6110cad2c8e336866316451e5e0948796a003019c0809000a37704048dd53658a8617529afc21324614d7630e803aa65b1094263849ea6571924976502f849240ba98fd31f051a4d7297fc3d525fd4c4e352861f095e1a5a8b1c08900d20e14839870f086600ea8a3c2c905f53fe62f381ee9a3f07149b24c81839a02b261dc53d0ab12e1e0228b86980b20b48144b998b7218125c5c5cf03692dfe1d7901e92a707d407d877091eb09a431741dd838a033e077916280bb07140df8c8080571c341c8401d80ce4cb400e8c0d128e2e2a00ed32d003a1e2c42f8b8b00ce30ec0358bdb01c2033c03685350fae1b7447a8f5d0a06347a00ec0e1019e14bc5c5806700da4cb461d935f0fae3d7428180e1019e14d45f9806b17b623d40348b99003a04448d68c05180e013406e805d098a07745bc807b005603c426b86f3082a254c11b880b037a1d8404841dd89c203848a381dd082a3fe2015cb8b00ce4cb460584fb0102131400e8c07009a108c61d8069173204440358bdb01c2033c02e808b00564c4c27685350e5e23d45bf8bf3175603c40fd876e8057)))) (q (q (ReplayFast.packedGroup 6 0x40a299dc4bd0bb14a763a287f1087d411e308862c95d30f3457448e78d524fea415c5eb0e692056354863083db4eac4ef81ed28b2295c9f28a511496299c53584390a7a126c41541eda8ca4eac47389df03da2a9c59a8b1d28b62d6c5b48439093650fc9f388150e32411a40acaa706762da45158b3527ce50dc40a8609208f29fc5b248158e9e21943e3881510de0d6426982df0d0d07b639f873d03da2c4c54e8b5914422bd42d4833b0e2a0e5c1f7907716ae1994449c723111a41aca0641ed8e7a1cfc4ef83cd0a7a4ceca22833b0e2a0e5c0f685a9253a2b5a0f6c53d0e7a1cfca36849b03da10e456b8b1b28d629fc3048b1683db0f3461d9047106220d4419819710361f44449945d09a60d6c1ac8723011604b4129865f03da1cac315546d8e7a4ffc58c8b6707de10e483b8c3b16c220cc33288930e45511629e945515462a1c53e849b087220ae2ac882b208a511299dcb3316622c1c5708a8b0b520fbc19d8715072e41dc59786650c124ceaa35c49b10ca212ca22546593be0f345a1873f253a2b9a574d45d20462b6c31780230e5651a2473c3cd25522ba48f581a528ca239c9f3546983d207b408180aea8cf05cc1c8546587fa0d2c9fc87370d9a2f3430285930e1d518e308870ea0d317e4834439b947e0e6c5194a938e2a1c445495461865e0b8aa2fc33b0e2a0deaa2ec70b0c2e2b6aa2dcb5b0a7a2d0aa2cca6f28af292c2d48a56a8ab2a442d48a86a54f020c04480cd01b64a9aa29d43b07795146a2a945328a1515659b8b430b4e2c32a29c5a50b522c42a28cb1d0b462d429a6ced5269a303aa00c3ef27861cdc28c860501ae5002a27c4bf289b14444e1544b8e7a29b2a22d4450b79512630486b70d05511e1df83c1010e50eaa22c5eb2785510e04280870781510628c8ffaa87f0f3494ec3ef253950f606a8604a8770d441a9803aa0770f04043903aa8730f7439c53efa7de13b2a17c4ed020a14d24efc5e5285e150c4ef5437954e0e4c57f542f8bca50bc4ef540184265002a1ac53f152d50bea1b83cd0bca4b04a1783ef286950de1e685e525824f0ca1acb5527cd50ce552874114f950be2a0942ea0770fbc81d83c128630c7439b4ae986960ff45748390a85f1c341df8213285b181428c8736a857039c3025429877a2f343875427826e5096843821ea8330d4430b870e96ab17945aa50ab80c242aaa0bc6750e51504e119841aa81b09641ac54058a2e118aa00c0e3043240ea9d5c6af25d14e5e1238268a55b0d2c1e6941707792d562da8b54a5530d2c1fe83bea4c70acc8f5c34b07fa0ef2837c6af0c5d413e02a80aa96ab05342b74aef8d5a47c2576c61d0e1d2ba681783bc95b70f0c1df831b05a12a0635585e325b927b62f289df829a15b2070ca8113da038435585e323e2277a23dc48d090e11ec7c84a8f8e160ef2542c6a928192a0607085dd0d52150c2ea91eb0e7129fe35486110ce618a253dc5dd0a86296e02c856c91eb1aa447a4a5986961c3a4f5c9eb05a129567f084be93df1ab437c45c786960f12070c5c713be03844f749df8d52277a520c65f0e4928c62f3906e81c31aac07049ef8b8e27b68cb84be93d7185c9d549df91ea3f8426149dd806a0b42491c5130de9233e39588cf1246270e289873493671cfc50245c78b8e1cac3558739232e1cd425e8987086217541db870e928b4ab42b048e7869648dc1f4902f0711171e2e394130952177c9e187350d6a1b3c47389c327661cc4a128b3f27f24b6c24c89dd128a2ba45698ae50c121c644d94945a5b64fe44ee808907262514074852b13be2cf424c86090d0221bc3e58259281d277e39f94011439277624c8a93151e2a14304871713671144340886f10ba26ca4e1c8e72826177c39a86b527f24b6c24c8a5b14b228c430487190d0221bc42e87311492509452a89bd88a226ce334863891cf504c2ef87350d9e50649e193f925b612a40448731284a26f447389df13ba270c4f589b30e360cec1c9873f13de19e439c863107ba094ca0787c70fa6413a4efc731284a4fe409991e313be2a0456d8aef14fe2c124efc1330e7e2aac5928b55273a27062d1853b2551239e4738a410cf21ce420080e90a561bea4dec5df0e62509439a86b528324f0c9fc92db093250a44ef89ed137a27049cb89a493db1cc4a1287350d6a4fe496d813323c627b453d8ad915da2c0c53fc5a30a764aa49cd4a7b867604cc30487190d0221bc3e58865273614ec57949ed950629fc53d86090a76169493149df8bbe1cc4a1287350d6a50649fc92db09325014a13873f13da26d44ef93978c121c6419d853b272d50169fc92db0932478ca0254298bbe1cc49e193e5284f19e439c83b124221752a12d36f28470ec439c5397a72e1a02931d2630d0150863e38609283f0cec38c874ea80b1cfca024945803a2512a0ec33b06b1506e1a5838ca8330f343985417a05e4e229e3c7cb105e4f1c1ae54158cee1c92a09c5c7281950461ca8358a81f0cec1c98358a81b23d49fe540b80ae02caa03c33b072e0d62463c5e1079a231aa01c53b0ab523d601c802511e9487e1e3834b07d20efa47ac43311e9257e02b80ac8b8f0f2c2e3895f0e6217241e1870b243d500633c86fa92bf500ca00895f09321ce49fc93c307ba4f94a0389e928131cfc4df5407a5b604cca0394051506) (ReplayFast.packedGroup 6 0x48be2ee922e9dcb018c77244e980c24ce2273c4e90e56139aab3c1f529e94436242804300e500163ff8479201e21e400b800522192e0603e8b80aacb1cd41918738aac71b6439b5561a2420be2aafc4511ec5557609990caaab70f543985559883e1cb437c50c5821643127ebc737063a3f5c1e08127036947be36691eeaaaf105caaac3f707ea03a2aa9c50d0e694f469e88b3eaaa30274181554f8d3225fc32e554d9e423a941418ed4aa97020c04484ecaa93021404485d8a9bb4b3461294dd1871551e914919909c93dde7bb857f1ec5551627e85bb1d85550ea6593b8aa8305ac1c6553f8e1a0e2aa91d43b007604f40d4854d2a4554f608080ae9caf1854314440b88163cac2098e56800f03c400340df81b2037aa9dc1e52486062aa9cc7910eb154de02281f7019d54d6283852eaa6751545535437845e50daa98c61704ba18aa9ebd3d705ad54be1ec9170aa5b0d3c83c552b84160792a94c6171965549e01d81a9288d54962a58434aa4705b4095552194ae30ec5334a3d87460e8451e551f848241c2a8ec343249d2b6636486f885c70adc1714ad58cce2b62569cad30b4a16a456a551b80b209a2a8cc2b729a2213e4278682aa2f1f4444a8722aa2b15142b65513810a021c1e14e978292016a747cef71d0e0b846554ccf9e0a3c8416e8cce99671aa43174c9d84320efa461c8c31e0232fc16f8e969187230c16d82e11965230e64e82dd1d1d06ae0d588c2aa231524387550f91ea130aa86c8f50979542e15b83a8a8eb0344a3a55098cce2c5a8a6c0492299541e12182d4aa0b1c2c314550381a6540607394ff8a5e1be28ebc21120f13cf615b93ae9de300d48eb4c319de230c41468f3ca9fb2acc2d48aba89831304a7dc6150c5d53e61398b3ca9ef058c007880aa9eb04440b15435a86a2a7251dc31b05ad27d651d89f4a9e719fc15d54f1886212eaa71c069042a04949f08174a8e7538c9dc9472a9df05cc83894ed871653ae18f827aa9d307340e88194a1cf044c8ba90e7239d539e28a8464a9cb15fc5c054e386861c3aa70c4ad09c9537e5fe8f3108e63cd2a6ec4711859536ea2285d8a9b3069c2ea54d78c6e46f2a6ad4cb0e1d4c1e020807290c321843414bc7a60e2f1aa69c2590555534612c90c694e70e34092870e947728ec15b8a728287050c01d54cf83ae1cc2a66c347069200eaa65c34d29954ca62a494aaa60f4ca498354cb869e00eaa64c50b0a5d3c5678a86fa9f1b0c8413d4f158a5e143437b4e239e2a3e341d38e22a98f3b547528287181d50de0bf92d1071d2916a1b8a44a98b156461d853b16914ca614c828317b5304e9948c12a98715341a7870ea98305bc0c654bf830e0792a5ec173071d52ee0a5836ea9731c341c45215a42a16daa5bcaff296b2b9c2d48ad69f8b14747e24e4d9e9a3c842078e4c8817102c2068e3ea60f3aec9838bf2a4d30d54387476d80ca1db2149d26905520a941498bd8a967047408f870ea9631a9c398465b8cea196aa57c34f071108a6117822887370e6c75d829517e552b62f391b6a95717842e954a1867a0cec53b5437873e0e8457f4a4594de0e8c51f48c38aa217521cdc28f054e2f6a0d6c39b148900b61ec86130d4e0b2434c802d035a17844618733078100b630986a705921a6434e8513275612ec016808907b22b94a504a45a86e28d41cc8a44a9531ec43d054a78e3a4f9a1cdc3a10735528636a80e908025282a52c1d90e610fb61f583eca94709cc15754a1834a0f02a4fc3d915cb027417f4ad395a6169c572549d89b21cc2a4dcdb7173611e46d94bc7978e39ec1468e90a9330ff483b549787fa1cda9d2c6b7274952561ff94938d9e1cda7ebc3ff28620ef2426c84d1fad52463048682a6bb1c14a06461b8e1e186c9ae4aed95da00eaa47c6ab09dd523686a8520a9171b2c37b54898fde1d82889c33b072e444aa43c6ab25d1157e952855ea87350e43e354858b6a1ca2a41c50b0c09520606588570be151fea168738a8fb02947fc54698c121c6435b943384e618eaa00c7372753146439c53a18a221812956c51325c2130a931c84d0d01441e01c8552899f126c26748cfa33a11aa0f6c8cf20c207b27cdc73f15c1277e21c8f9d1f36132466c48cf879a50044ef88cf15ce1d048f18b40919f0f34a0091e3119d2bee28e84ce919f4184467910727564ab4a3d8afb093610e429e93a9079a498c9d08558a677180439a5263906220d43df881b0fa2133c28e9262a55b2ccc3a08ae0a20f2bd4574c74116b1233e95693ab13be0f340d685e126de1cc496088cf15f650cc2fe906127520cec392865f0cea51ec57491070e4e06141ca947ca20f441c5994ae98bc206b41e6946915d20094386933aa8fb10e40f481eb025a022c1ad87cd0f9e206c41984d5205214745a7547b95ae51e63a08b1aa80340ec0d694008e0f1c5c29d8706a8034a34a00547782960db2467c5e1035a233c2eb547581ca14baa39c54b1fc951c628c8604a8df181439d546d8d6a32b2501c333140551ae28884bea8cb152c387545da10a1ff2a1cd0450b7d504619d82592821503e2f59438a55b0ff4956526395fa28a412c832b281e0b8c9318aa4a20f2ca45458b2f165a0cec13987190c121adc88341ed879a07b40d6945d27ce40ee1f7903aa8bb17841e692c0a88b144425e53fb8872)) (q (ReplayFast.packedGroup 6 0x5a0632f87251319456e134870b0c5534168ad8d04acff036406b8027080d46160669184acfb021c0428beb87fa171a5ebcbd70cfe2faab3dc1c1043d59e6b2f9677810e0214965c3c70781486e1cf893ca217021c04283c9243521fe43f910b259559d62a485daace700e401b8354ace31abc314566f8d5a1cc2b36c5e507a64b02178c5e305e241bab35c0370a9e4744ae185d2acd3184c01b82c906a647a48af90190a2606c425d53998d624e62b33c61704ba41bab32c3bb0e1d0cfe2fc8734825f0cfc097835aacc71cf45525661a242062a255c4ab0d2d597e95e8026acbb04441018162acb70e84b2cc39d1465595e2e78ffa8fab04440b247c98f921f52434c75510d1595607a8072aca71fec41f565189b604142838530ac9f1d8c91a564d81420c0ab25c7fb0fe1592610094f4ac8f03e488656458c02465ab21c9e902662d0ab20d51306f94c560269314ac7f4bb42cf563d867a0adc1d6563b8d4e186434c56398bc6449aa19c719286558de33c96358d521bdab19d5a90ded4f669ec84bcac633b646d183791e9d434686894d2ac5f08349e1562d87de0f1c20b562b87762feca14562986761c641398395281a18ec42dc85b0f8d589e10c8604ac4b401432e562387b24682b10c65d2c3a0e04387424b863e41f413c900904962604203561f8b164012b0ec31f0f29586e21885cb09855866a59803aac2f015405956158da24e0ab09c6b10c55550e2428f32a74b178c2b34ec7aa8600ea74cc6d10e69242e258890a9d0b180c39c4c9d8a3214448e14be98426327232cc6d10cb12f4e2a494f086f709cc1a0837a8cc319849d24287850e2fa45e942879d0a0a341438e989d0b3a1414c8ec6ac23017c03080651739583e0fd81f31725583627a84f91e75582e02f80f7060e032a0f5c72b0e5a07aab04c3f107e61cdc20e823523dd581e2a081730b3558162ee8730a84f04440fa9426ac071cac39782feac03109425092efa5de10faa9ec04f2a7947ee02b9222a07f15048fd5027a04e14ec81f55f982e606426eac6a705920f041de870b024e499c34e4c8babf2322c0e18dd4abff1abc31855fd8236047c2ea55fb8bca15b2afcc1c5191557de0e281bf18e557d612083872be70c7c13c53a9a7521b6aaf8c31d05ad1f5e38c82730fad57be2848468abdb57b479182831db157b674c8e8505163a9aaf5d5550e7157a62f1856e98f331e40e181bf191931e663c81c51bb134166828c5299fb33f462355e787e61072af2c1092bc73fa468ac0251fe5342662c8d0903823452685cd030382343a682cd110382341267eccfd0382342a645cc8b037e31daaf0c03702e9577e2378557138d57760108ff2abb7014c9cb4ca7851a329aaecd07304f5575e01f808eabab04540b155d3a50a0b3aae8c2110772469a449c5a70e2619c41d0889284930924325827aab9f16e40da55cda50a40c2845c30b2115357e0fb8d5eab970c4c40555c9807e01caae3c12502e957161a083aaab87084c0d955c1870e1072adfc07f00fa31d286bc4f90a06337a7a4c1f521ae429a6b9cd7506e635ca76ecedd1d9e0de47a44edd86ee0dd476e55bd8ff21daaaddc05304d256e63588628ab6f0e641ca8a3eab6b03f410f55b3935e09cc4f155b18c2219d431555af84920c6413c55ad8a1e10ac235559988ea14824bcc6a312f1448e35691228e970dfcacc80610e9556ae25891d0ab530c8413f55a782664aeaad2c5dd26dd568e0b98192ab4313cc291559fa99a00ec09f8368ab3b0f241b6551f8686547ca7750cd86860f3c83283f3219a0e2aacdc7090baa17642199444ab330dec1bf820102c5565e39a95958bf2564e28884baab231c342cc558f9fa6159a363cfe10d8e1a5a2b4c72f0ad10fc611683f1083956361e79194ab1715342cd55898bf24ca2ac3d0490b7d56162dd8de4a147081c042810b2145560e10381b2a22303fc888558183a206d2abfd07304f955f6134905f206154e60208113037e03d40d0953900e555ee101857929e955e628092f2aaef13d42bd92f2a22b04240338219222955d627d842908a555ce08981f30341463624484cb231955c616982cf04a21a5aab6c1f926ad4d9609092668a670104299533d882a1cc28a0c20322814c56211846f0aae10f297ed235238e05828f3c109299125e630986988c8319044bc837ea0671b1437b4c058d8a1a624c4c5dd26c9260e139863e900f20b440349798afa1d3a13ac2750c7525ae34984bc822f045c088855a92c703d410e90c100e525362398f9e925f1794819491f8a9217e42cf48fb9d9e15fc76b48df8e160e32415c33d0e9d01ae415898923c601aa415d2fd2ad91f5e1a083df06f5196e3628e9482bf1ab437b406d8796479a035c15f123e1844036806b0cb5057e41586b5130601b4035806712f2198c99e898902be17acab688df0e4a1c9c49792d511f64c5438c928d0b6a25ac3eb894d12c611445ef8eeb0c7e12146028862a5fb0e8c1ce892f25fa23ea415d33d131220ac0af556f85e218ba8f4c6a723d1237e1cf839911bd55b600e894caad70c7494292f8aad319547c64d1f808a347a3ffc4f50ffd473e0fe91cea95b02a4a5654bb87ae52eaa98c6b327314f7634993dca003086480051478796451a023c0f1008d49fe352927ea38b03bc8e241ab8bc206aa99cc6b12a61) (q (ReplayFast.packedGroup 6 0xa7c62381f11102310c07e91150afe316c10c8213189e3104929831306f25b4ab6ecc472d170c246255115ad12315c4408c4309ea03f40028b6f01a242b4b454881ad12315c27a829f188e4454103820d04162dbc6208c5b189e03e42bf8880ad7703440728534ad135ab45b79133188a0a7cb4456b186ee3132b56c29f2d62311a8cdd28505ad445e07d80f71c83310c68a8b6e853f07c40719117187e085c62d8e412d5a09fc3758c450302313462c96bb053e317c62e85050c9a31448cd8c52ad5b445c0b78c3ea22f5ab488b8e40adb71e344028458ad5b038c13c802301a23fcc720569984261ce288bd1170c660344b4c864b0c9a317c6298c5106e2345462196ad2da3315cb66d1332d173114b458c4cad5b140c21180fd08da5b4422a8c4f1002084410c900f24a6450462d511781a2038c88b4e4181c62dbc72092812d593906b658c5d16de18cc325864d18be314c2818e41187e082462180f52d993906b658c5d0c96317c3268c530a062dbcb6e96db18b6083472056dd96de038c13c82412d5939067208c42adb7314c2bf8c5f0c6607c41b881670f1a2014b6a845b00e2004c00b874d2db30c3462556d7a022059ab5dc0e302de1bac13f8c4d188a192cb5d519b8aee466cabc56d58afe1162720cb6f1c825ab2b68c1f1062e140cb68857f18b6084c62092532da701f43a656d189d2428403f96cf8026312422d863325113906b658c5d16de03d40718e412502314c319864b18be140cb66d1bd18a15b2e62582a716dd5b261b88278ac37172c930961aad8f145c23556c5842a05d2154c2a918995a667f98c5d00a65a62b56d6ad18895b0e279842509415aee14f8c5cad170a5c6254d159a2a31740839283989a0a7cb5d5115a506311a68acd15222a314a68ac1072506311c68a96b6a22b44546255283820e5a2a370c63306323124625832118be018418292832d66217c85886c10dc231743268c5308b6108c62856c1881e089295cc6e725711eb6100806106f2004485a90bd0f56005413b4011801e00443d653b18dce4ec2b5fc73318b5438e27b90e2ad7b194c38756bba15a3112b5cc1092d1742b4b4554f79046207c84f94f6ad135a2462356b78c9a491423245f583f217d2b5ac1f70616202ab59c07f061e42d2b58c29118995a3628085032d1a316ab57d19d1fd15ab614e8c4cad3f5a7cb54c46d18a15a7e07e806509e6020462582492d52208c85a81f703f207d46278c5b187e5ab487a969ead5b1b9cb4656ab870e311ab54c4f3085242c422a92fb8c664bec62290ad189a034c94096a78516311ab50c08108ee317462582492d42310c07e84f500ca07e440596a684930c141838309061a3124623824918bd5a9eb508c4303f2312c07e96a58f423134b51c41304495a7e0c08c58ad33311414d8c4aa22b4454987d69b188d445688a8c5f0642192c9408c4525f70a5c6265115ad3205f461f8c4b189a5a6c623818918b2140c0838c5108de4bcc40090b1201e208c88a837106ea313c18f92faa22b019c0b2816724a607c41008203010a313c62d831f222a03a462b8511261e4442b4cd6990af65a7a374c0ff0dd2149ab50c47908ea2dbcb4fc18918b14bee97d8ff2ad3b1444b0d569b85163132b4cc17d187d5a5e2e7901a904f217c413569583e2086c0fa81f3187e310409085cf26ca41e4b49c3cd1ff15a4662682a316dd5a3e14c8c44ad1b1ccc62f568b988a5a261428c4cad07481c86443af875e0f6481856818d624cd2b1fc3d9013a07ba967c6ab259d58d607491ef232e142c37c55a1ab42309423c8f9cab4311b42398c32a9b31504b1f4d01991634025bbc3cb16ed39362f094d88817102c7264d55a61e35542658c56a61f13342638c54a2b745f40c7511383ea15ec0b350f589ea11d429350dd804a1192825c1110e99406603f968a9c4f10ac7f44d2181da437268dc05502b5330626395a0994f03e4247852721e601ca64fc16f0721304e0c0838c971f1dc42748b7d802e114a5bbd01904220ef25bacb7d171e2ddc1478b74971f0a541538c9e96fb33046538b7c87370a4c1cd8c12970b389c9878bc09707041427094c885132e141448b8f051a34824c7c12703650a2668d828f17050a1e14382892d06263c14382892d062f12144c28705360a841448bd8931f0a3c5e1496f8d421b2437b49358332412a48ac1150eca1d843b3909f0f1e1e9c84c90f5033d239623c846d185123362418faa9183197cb4088c12c6a233439f91131269233646086a90cbe4af48ad8027219a230495e865f0d52456cb1a92c32d02007c043803104d2239c466898f11ca245412c83a112dd456e00f80312216456cb4456358cce5a0295ac6092569444e3659634a0771c54889496f856e3a1a4acc3c720752306b4088c10cda2562460c6712d0122be45788c0926f25942d2896e925714ec2d2855a924b0224043808507820f14397870d0bb12416357968c915f22bc49b892b124a241448cc2b70112020c0438085011a32c463a849b03322462684c05d1a115a362f1954a919b5a0433388e7119945ce041808722e5498e13488e68b7b126c93185bcad170c3c3a64d1b852a0a9c68d5689878e544ab43c70b0cad218617182b710c21eeab42c08d09a94d8e32f847f26c55a0e14a82a7054239e2892d4d1224a0b8a642c1c31909) (ReplayFast.packedGroup 6 0x311c0b481f529e505a643f8c3f0052311cb58887f187e1954087831902d2317c361874c82d321fc61f8655021e1d340088c530052311c31b86b502d2316c0b28c41006e01fc040897b1892315428885cf09861a5432e43198052311c0b48c5b02ca31040088c53006e039c18c807f0102312462a831d0b9e130c62f86950dc90c6643f83e7187d00a6014816918b60c64624832118be01fc32a8c4b222e21fc61f8061063e313c100877710262214073810f017e44ec3b8488582ca31040088c530b72173c4428c54805305946208129006e0084014802f006a09e413d94d50c8e0a7e14f8c5c98a31444b2b48818a221b862e7860482d300d44408c470dc20c7cb648881188e1b8418f887f187e080c0088c530afe05946208129024e19540878169217a01fc0408c4918aa0ee49c586950e1d05a601a81690c6609ea370cc4f0022314c087887f187e1b848a0878d100a427c4408c47040615fc0308655055242f4b5996ce8dc322046238c4b222e0dc443f8c3f04060044629857f006a09f437082788d8705946208037006a01fc0408c490d8631525b7c6932be11b0e289869305ae06c426146578a0253920b2c16525f105a60088c5310fe30fc0878029005e02fc0758e4101d2315c285850718b605a462a41658552059436180352ad6195a361c01118a600a401780bf09e2140c27a8c5f18ae0c84074810922b22dba0b2c01118a600d40b2831f055209e41b8968d0cad05960b282a9a22e312a0b2c633189e059462e86470c960aa40088c5318be140c32bc87f187e01f40fd83e7821e19543a642a98022314c62f850310fe30fc0fd807d00c219540878037006a0dc4625911704f256bc3b7877501ce31243c8885f074e068c2dc926109861b0c62a4165989e065c0088c5310fe00a401780bf0cbe059419082a909e213d484580e8855321fc00881970cbe0594190930f0c6630fc0fd807d18a6018432a810f005200bc05f87750eee032c3f58805201e57748a08c5b0a3203a4845847708aa10a462a91cf07ce31241d2869327150596b4386570e1204aa008c87f187e0044628910d16de059432682a8a21b00441b8887f187e008401a8ff301a609e4628d6b1188d059601b846510fe30fc32a810f09e21454287850918b6315462b8203010239043b880370ae2119a008c0110a2a316c43f8c3f09e2080c2848c571c82043c32a850f18aa02043a640118042004462b81651fd62dba0b2cc4b006e11941468c470c9a0a9c62e40118022316c13b8b6f189600dc2318165201e1d7462840119c8200dc232863308c615342b8887f187e1954087820309ee42f403e80111882311c09396bc98a3445c8868c5082cb21fc61f810f0ae20592aeec0352d9155ae1b8827c90ff312cb48887f01a65772a79cc431a2a53caa7bc4c3097a177c2ea54f398960a345b7468f8d1e1c3a987c029005e02fc0758e4101d2143462b487f90fe4be64408c4690ff05ac43f508b98ae0424b654655adb2317c32a86d12dba0c1401a827a90ff00d413c4655adba0c1401a82792dba195462f831118924e2c18b83fd189d1956b6e8305021e00d432a850d0a2e14642898c5718a6316c62a887f05020dc4b50908b187e15fc8a090112ae9422e01a96dd060a21fc1408121024a0e1c627956b211521fe36b8655860a00d432a82d718920c1c62542a98552317232ac02f060a00a4b6e8037004200d4a1d865504f619443874655806e00bc014802128760e94b6e8305021e00d40928551025230fc2618c4118aa4be4319865518a64bec43f96bea5f74bdc81783c4a5f30a041fe92f90b8d1a46348870ea50713147f750e383f2438a92ac06100c65aac61f515998960c841538c5d0c964a04b47508b861e31226aac40f211531662b885b90be12206b4d8c4a8d8719fc36147ad8f2e58823d5c31129e51b7e97d8c4a862b13a4229427784ee009414f8c5d1fd60a9662582491a2a310c07d842b18aa0204628842d006e02fc62b84e71aaa13cc1528c590902148449f8821103e203440596b524ee07d40f98c4f0b7230fc62091590b2a05d49cf91d6854b4904326930e853f31341528c4a84ef145468a8c4329ce118c2b8858b0b2a316461f8277188e19543268c5f18ba5b6414f831518ad0a7e27c829e862b31740849282853f07d40308e410dbe1234a7b852684ef14542318595187e16442b894e70c6602fcb5c8c57053e390413b8c5d0c92223c62f831517021eb46209255189d0a7eb5c8c5709f2317c9958c5d04ef0a3c62540bf853e311cb448c571c825ab45b78d15188602fc62d82170432084c61f8c4f24a60de413b40bfad12315cb568b6f1a2a310c27b8e41053e311c03181f1017e30fc10a820f189e3104189807d0f5502feb448c5709ee5ab45b78d15188639044408c53053e311c072968b0422313c1898379017e18cc23492290ae2315404090a0ad170a7c623968b188201f4929968918ae13dc720829f188e07c4b58874c84ef09dc7a447ab81961e9c1128277881e312a05fc29f188e018cb448c571c8202fc0f88313216a1eac1bc8277002a1d3205fd68918ae39044408c53053e311c072808100fa02fc62a8c410856083c1088c3f189e1eb42b88462adbf1d044434e4181f203f47204881910230fcb69c215042e1ce288ac46d22d92206b448c5709ea))))) (q (q (q (ReplayFast.packedGroup 6 0x16ccafc511189f24442363c6a10d8d001e0fe8006a3630a348d84ec389f63b0ab03c4c72d85445627a911498931acc62453e1870e4f82620c3d51881196630c8658ab9303b4ae455798b62581aab9c5772af149ce0df9572980b1a8460252718d5a5bca8f9c5dd23e5076e0ed92708397072c93951838d46460aadfc07b2b7d06ee10781ba9faf0ffc7eb5527879a549a539c34f14e55bde3568302a1cf07f487356f587ea50c2a70c5df29c12b663508ad8ade70f44181545f872e517a9d9c5ff27655bc6216856caddf142444d4c818206320262cc5cf18b1418e02c9062acf703bcb3d55d583f65752b76c22d0839575e16e95d6add7173c80155a1863a1a4c8ef4f918be6214c3d04c2d985a568423e847508de308a616cc2d1f2212242408c2a9f233e442478c20985b30b47c94907920e3d82b74c70b24a55b9e60791331edd5b9618f827eadc7054c62653718bf217749b8924b23e5260e35696228cd319a44c156e18466107a1bdc71906f55b763659382adb317f48cb56d187e6105ab67c7bf05d15b3640282a893071c6c2288982ad97137ca2253cda5520d2c1fe93ccad93184483748998b522262b5fc50d0dd530b66168faaad7b0f4420b56b985023f3c1de456182661582b58c5df0d5e12b427656adab3e053c83256ab8bfe1cd2b53d6a701d15aa6b5380e90bfe57aab53c5fd230d5a962fd8e4c8c3b186430e82d6ad47048c1aa56a186060be41e595f0ad3f3bc49b6569bace64672b4ac8670d6a18eaa34c66328d14c661f79318ad2319e4426568f867a0d72b46c38b071a0c7caec484d8d5218aa140c31f05011a0624d884d0d0151ce1a19472ad1741cc7c652e98d4a4ba20b4c6a302d142f639b869907ba42f2b44c34111055a1ea8f958c888f111c2cd5657809210f4ade8090aca739ec74e83791ae9001627a8004a4ff07d410f45378c26310c357816924fe090c02b82ed0a6d5796aaa8e8523dd577632595a8ab3b1b5c39a5581836606e410985d2894713fc2514db58e8636d2ab6c08b05ba3a3aab5d19d08c554b618f9176aa57040c058551d89de177c26184e6a9e71b149c154e58a0215fc22d40bb8b5620fc42187fb0f4a114c06380bb043d522e280857708a65126b2985aaa20b441439c53e1842a0c7c20353a18aae04ea989c5070975497627e85f0a1831224ab690c12ca9421eada908722791e1e0898532857313f492e423f847e1e1c15c530f856e512208fc11f27c121a61bd886928654be6353901495db0d0ca8e8aeca5c70f443569604a59f47d41318c46a4f7046c0da52738236081c0da52718206495602a80aca4a746742335223a4420db290bc5510a9e3f92907d4cd0e1d3bd63528ef4a39f00e416782d5063a4c4a8d9c4b12301468e33b948aa343138437951938d5a4b3a8b5c3b90f2d458e10c9076a2b3099c15251418d8a1cda89dc6ad0df5445e364916aa21b0f3c1b750dd8686053c1b550bd85660ea2845c3d903d139061ea92169a2b0f3c20b4c5f8a0e136c25f4c5d811214449384c5b8e5a105a62cc2132741315e109907898ab0d2ca964c5388a218fa616d5a1090a30b2627c541274931362d8920e989704cc98485609893177caad4c478d6218ba622c6a705921a72621c4b123113106130815906d914de05580d3020a14dc1684c3f89da24b608280aa910b0f348d048818e160e22430c6b70c12218243fc4f7040a202a375c32324e51b9608d9580817f03ec05f46e187a6106a36fc2112a551b0e26d9223004a40d2347c0fd232519561e790648947109425144e98d4a470a1f3c3b924ea48e483c85e12c7d0a961a2959c853f034c13c4277898a4522008cc4b00225a42124cff3248a437205fc30d2169004614f96cd18ae390468a8c43002230fc0fa80611896092413b8c5f017e314c324932b24520a9462a8c5b24f65a9205fc27718be5b3462b8d1518865a7c62a8513002230fc05f83e70ae215fc62d84e900fa1b8462044e9989609240088c3f00c2345462181f52d9a315c72084f5216a427c1f3857f18b615c413b8c5f2d3e315428980bf189a18142e7873324a646cc62743e79a2a310c0088c3f2d9a315c7208c4b049213d40fa83e72d522e3a1f3cc4b0492004461f96cd18ae13d468a8c4303ea390427480130dbe116a18cc4f503ea11d42bd831900262e3a18cc47506310bf68028c591fdd09deb668c5709f2312c1248e411a2a310c0088c3f03ea0184626841304ee1e84405807f001e0a2c6248f49188e0dc4ad7401180225b4213bd1172d45004613b8d151886004405f82fd03f207dc0f98c5b189e31042ca8c532d3e315428896950b9e12ec83c83b725c509deb668c571a2a09dc6298c432d3e315417e8c43017e07e40f98c5b1102310213bcd15188609dc62d81f905fa579462b42fd9896092468a8c431c82004405f82fd18a631342098277044a316c3d084f707ce40140ba8c5524f6495420e892c87cf34546218c4d082608943d0885304ee468c62d42fd83023134b538d1518865a7c17e8c54863307d42bd831485fb3454044806700220a5c6228241215a014c01d80d308621bac8b1818e855313d423682fc82d3184c3174165821600a6378850d0a69004601b801118a605946208127025200a427885030a0213ec62f8c5b18aa173c34784c280530aa443f8c3f0052) (ReplayFast.packedGroup 6 0x12c09a877d0eca07a206ec0dd1e3d068e07780ed05ed03761b7806920be419400e91b91c2234fc06e8f4b0346098483e8ed309660de407b80fb05ef0bdc60644b39a7e01140208ccd181a4e847f9437985b20d5c15e8ccd051a448460642f782fa392a15ec113038645720d1c36900d203747a5870d06de34fc00e905f237238440898357034e57346668f03008a070c07882dd22b903761b78d3f003a417c03491b91c22044c03e8357061607f4b8881a7199a01140e180f1000e3c0c4bf926d1da60c740318f75026a1de43be878f1016476c3b281a10a063dac04885b925063d82034c01d20be34fc6cf8061022201a41bc808302063c7c259906506de0da402b81a712be1c2c12282d905da0bdc06e8f031c2201fc18381fb2242303407b8589047e0e9c769937d04f218cc1908f750d32068c3c2876f02c6140c27f85711ec240147b541a38f661e4415e81a30cfe16e47b5901b1ec23d5c28191bc8b133d2c83e953a89673c7c1bc8069003a0f5488090b71d460a6460643799e3e34fc6668069003a417c1bc836b0692560c70881c30e1a0dbc1ea8d9f06ae46b21bccd3f199a01140348d9f0222007482f835706f20b641ea83690692560c70881c31e3e03c48ae43799e3e34fc666804500f6367c82f835701e212cc121897f24da40c418e8ed301c60c147a58f7504020de42c48e11038604448a190988b1334fc6cf8111003a417c0db874d09fe14143bd44b3999a34fc034801d20be0d5c78184b303863844ac18129024e0da41e785888ef73dc42e78f6a8b13162460682a722a23dca2c4c207020e08da259c2dd01e234fc0228d9f022245720f4cea322323c7a0d3c01d00ae4e8405540699a7e367c725835700d25984666406983ea044402281c501de509409a401da0be0d5c69f81bd07ae467c1b48e4b0692069c6cf801d199a4c0c02280ef00d23d2a00ed1210039069e00e83d7233e417c89092f503c900761eb836906920dbc8cf8e4b247a06f482f83571a7e303402080f526023d2c0fb801d00d2367c0f4837d037617840f780572742533404181d9037643ec7b881952486163c7b085010ae2392c60680f5034e16242598f5701d211cc182876c80d307dc0889089081e3c7a00ecd3f181a0104034801d0ef54c0e0f281ef0bc2475a980d23d07ae0dbc83e93031da5467e980919ea743034c0808f1f181a4e841eb923d06d21c343ca953b851a3b4a9d0c1031c9634fc0808c0d00823c7c075905f06ae4e846cf91b91c22044c0df81f3211210242078f4b051a4f8476953a1820604040ae818a8ef730341ab81bd233e1dec07a8e4a81bb263cb7c80dd0bbe59aca665301820e0f5c856836ea33f30348cf8d3f008206f41ab81e9039a05fc6668f6f2e1a57243ac908527423d5a8cfcd3f181a01041eb836f247a06f41ab8d9f0222467c09a8e110ef21e3ca9d93011da554ee83e95af1e9645d4781519f9a7e0d5c02081bd022204d43be876507ae0da4386905f039a3334076808f05b246b478f41e983d203dc78f41e99a7e0d5c02081bd1c22044c09a877f0eba48f403783d706d20d241b780732e225c347b78f5708e63d842c7817502fe54ec06881e900ae467a3bdcc0d1a7e367c088877aa5eb4bd40dd51ad822203c402281350ef21df43c18765011e0b74781897f2b9a3b4c8d68f4aae230f54131836eae1b12247ab509d80fe0c1c85a4caf80fe01ec65748079d864274aba46818a7e066434044958b4640a44038494a50f55ac32e4c4da74a1c2483743ab87b227a20e3c3d907564a344f483ab2e224a34b86972307aa0f2c1e88acb148a071a208c5a1031d071e3979287038e04b462641c796b6066486587c70f9e1f6c3cf90c90822071a943cb5b03321554aae87c7208a1f6c943570d87560f449468afea54b4a9482947d7ae1a4a2c3eb5723a51a5c8ab92c72d09dd5c6e6279458a703084c0db529794fe4f9a82cd39d20b25c32943d0c907ba2d6ca2d9296989b31345a146ff8e822d022dfc74115910eae1ec83d128121cfc9c097292e4a5c6cb8883d507a22bd40cc867115ea1c7439792870e3a291419e90cb2e561f1c37f90450fb616fca0783aaae57545c86552878b424a1ca5b538187a24e02b94c3cb07a25c9e39f8aacae4b1c74b91c3d507a24f928e1c6d123855c8608390acae3f184c387571d8c1250cab8dc3d107b20f54b8d94090e3a04cc9f2571b87a21cbc096871d189a4e4ab8cc51309755c5e04182f8ae2b00dc012815aab8b539c6005587833214f4ac395c4ae273fbca78859a863f54fc18f9378a6134c24829571187960f644b9570f81de024ab86c3df2b894dbe385968c92e7152439785f9067e4dbc969970b0ba6144c8dc89728bf715249b582370bf61752b85c5490bf24dbc8dc8598ae130c4c1878eb6ab4b4a941ae52d38a9217e49b787390e1e08444c75233a5a616348dc9232a3e715242fc833f2b4a47cc8dc859f25a61b4492557078d8a0cfab82c70d23355c0e300925eae031cf45a756ff82465b12b7ec3810e6d5beeac085d8adf3049c0dc54058b62118c28a94050e695b560a08151007559ee0f9967aad7f042cb5f553983e654e2860c04321815b0e28096d4863303f418c50f581fa43d2472c47711c959ae256966a9bab0f2c6ea541387a6504a3ebc3990fad582e03f960aabf3)) (q (ReplayFast.packedGroup 6 0x34c9408241053e4da4319837102125c8489082d900ba0bac17780c3019e10341858ad318c222a473b81871a2e04447328cb5214d22a6890972100a63fcc0848241053e0dc416c8c6101a64a0432386331152061c7bd8f8f08260e049d88db509ce3e947dd83e908da2b42454c371115247240b08cdb196b5b343c648a98022353445482a898c33f0473a8ced030e47246ac4ad3819203141b8857b02ce1e34402845925e611d47d0440d9e82390c66184751bad033e06180531fe6034c9408241053e0314319837102120c34067857b1f0a11d42378f30819f0c3406180531fe6034c9408241053e4da402e82ef05d60b6432383712e4244840678381070a34d49d8840c870b014c7f980cd0482019c0699281053e4da43238384881b0ff46da40cf861a0c5c65c8e391e5647240c38d2c8187030c18b830d019e1034afa81811e5510360298ff301a64a0403380cd04820a7c9b486471b2e36341c2c3812c423b1c7e986750b6d033e061830d062e014c7f980d325020334120829f26d2017417782eb05b20324323863302125c8489085a1019e36346ca838108ea063c0d193b1084236d43a183b918c1033e1868317018a5c8489095f502f232e471c8d2d008a07148d540c380ce014c7f980d325020334120829f26d2191c0849721018636647a08e432bea06041c295c102e63cb47928f450e1e103433a847515a5030e03380531fe6034c94080cd04820a7c9b482d90192031432381092e42448418580cf018632d4afa83852b8205cc7c58f511cb21c3c23a84130cea2b4e7e98ad315bd32d606180531fe6034c9408241053e4da4323810901d65c848908dcd18e236c423a8381031e4ec46e38743291a47046dd40cf8302061c6b88c7119f6369402281c50826033a061cdcf2bea3e3a02ec2d90192031406180531fe6034c9408241053e0dc40689721224258ecb018f0f196a36146c495f502f206041c2816b235a356cb1f8f7b1cee3d1478b81b300ba423a65accb506220c347198ca91e0247240c38d22996b330c1838f17196a38d40c391c91a51330e7a28cc31c86061c8e48d389b1336146c44f0f80a63fcc06992810c8e090414f86330212035406680671e1e361477c8d899b120c1c6cc4ef9abea1cda6c2c31706220c346c295f51df13c3e06480c506e215ec0b3878d100a116c22c8421085211d4a65855109863edc1888f0e9e1b3c3479d83111df93c36183830d1e192e3e7ec9620862b080c2bf96d72d85004e5c78013062939560fa82011ca931f603d808118f942ae03e90aaa7630224387843103454e862e5851129e14c0697592f506323e942668cf0a5eb3e5c2668ce2a5d739942668c949f773e942638fba9b6b1a5c6da4fd9810a3f642a8927aa50713e4030807d03f60454034874d01fa38f2413cf4b104e48f627c830d0dce1b0222bcfaf08ae3e828edc24122013c0e0888f02a35b0f2c1de519f8b3630043868ec6a2bb3eac3738f36a1ab13cc264852121aa024a8a1c07f00f6020465851319fa615b288cc42321653b1ea328ec69a6b32fc71f91c91a693ffe7ff8e428caf01f432b50b380ca140c8595101a9d63e3439b5099adaa15aa6e2c343071511062ab804d088136f60de92669b6b4e2c17f4c619b6a03cc07e8c609b6b52342908823104a42c43d384551c0a36cc63491c11b791546387854f8aa2153c01d49a59b6a26941ce89c49b6b0e641d189b498d71844add47438e8636d463584cd1b8942260fa90a6a0db47246985019881e426a702ce3d1c0a59ec65e500d80fe02047884fa989ea13e42798fa89fff0c6479d4f759eea15ec2078f349f0b140cb6d81669eeb36ac2bd8f849e9713e437385269e07080480c4dd7a22615ecb6d4daf88263d226b7c1c521193596832872d0c51357e9b6862e9abb29bcb478aca9723583c5d281f5172125ae3538621058e1a62455c8ab03f607d41008dd6915722ac0f981fd1ac922ae6af8d5c8c9b144c4b54249ad6e193401c824901a609ea454d1cd23512076043881c914b01f480647b384220edc4c7477b950e2a842288a968d3f1cbc88f841f046a1baa2c4d06d0e4512ce1f783c707790e9e1bb869e86f357147ff42f78b52284215ec1f9040635ba14fc29f1fe5069e1bb8dae8347019c0289618833f1be48f38734827b04f40f240dd8a921662034c4f92761007669f835720be007403491b91c22044c06e83d5033e482c0d38ccd008a070c09a87790f1e068c5bf8f031e3e07a602280f105ba0af20d1c1c302263d2c8ba8f03286249b20cfc0dd07aa007482f8069237238441ab8d3f033e00d401b812306d6069c6668f1f0386044c02281350efa1d943bc878f01e20af404882dd098a3c0c4bf926d20620c747698f4b1eea018c0fe90d30a0a13fc9758f711ed616e4ac9419f81ba0f3c00e905f00d246e47088d3f033e06fc0e18e4b199a0824898419f81ba0f3c034801d20be067c03188ab1152229476983df27c23d2a0cfc0dd07aa34fc00e905f00d246e4708811306ae07a41b581a7199a01140d18135057a1de43be878f05ee038c0f8821524da067c7a583a71e050bde0ba8f1f05ba3c0c121926d20620c747a58f7503fa434c28285031ee216547b041e981ba0f5400e83611d4607a466690b7181a0a6478f41e99a7e0d5c00e905f00d246e470881131d46) (q (ReplayFast.packedGroup 6 0x39bc71e8e5b09f21b9c24084cd0092148c87e9283104208046ed87631ca602441c09621037a3f640c7401580c201ec0b085a100a64484120829f1fe6034c94093690c8e01741b880eb2e4207d4205801526023ffc7cb8d53009252cc7b484131b5e4cfc08a87a30f42387c3b1880b0d1e02447d48dbd1f69005689080531fe603ac120829f06e20174205816103ea0574030807b09f21d34855880b0eea043c00a87610f42207c3db95b5267e06f40618d471a6212047a540c380a63fcc069928126d2191c06480c305b246a479784131ea503260b085a100a644841208ff300ce0334064826926da580cac740c982c216840298ff301a64a040338241053e4da4323972122420d0c6e28b8f019237d47028e1905ba1eaa0b0c05d00a63fcc069928126d2191c08480eb2e4244840f4806103460bbc0b0818719c23cdc7348f631f6601ec0fa841322ba13e484d82d905ba030c785416185de068c0f480532242090414f8ff301a64a049b4864700ba0dc408480eb2e4219d453f83b1191e338c65e801103ea435c373811102c21d344c98cc90f1632bc1d1875101860b6419b43b185de068c0f4805d00a63fcc069928104820a7c9b4864706e203acb90807b0caa3444737811109f21d340fd82010406376c72983b11cd5195617781a303d20184029912104820a7c7f980d325024da4323805d06e203ac0fa840b1aa6351c69884f9099a012444b82d905ba030c693440b83ea01ec08892fd0e9a13e497a42ef834607a40298ff301a64a04120829f26d2191c1b881092e42448479a8cdf1f56399c0c38d4f23920b6416e80c31e11068e0298ff301a64a040668241053e4da4890972101d604241b8864700ba07a417781a30c66102c66b8c9119da004421181f50a0604440b090ab0e9a1e3463f8081100a339422d94e50ae23164675440b80a63fcc0699281019a090414f936922425c84075810906e2191c02e81e905de068c33a807b0816344c73a81110a061d340fd8203081b39546ee83b11ce5102e03d824100a60a7c1b88ff3021203ac0fa840b1e8234cc281904a881701ec0ae9721031e0904029829f06e23fcc08480eb01aa0344066912100ce102c2818c6105b20b740618f12881707d4850874d0ae215fc0888d570b6e18142ee91308347018403781871e7e3f04b738e7119d2068ca598503082607d403d880b215642843d08e210afe08747de81bd24ce2fec21a42ef83d201740298ff301a64a04120829f0c6603acb90912105de102c206846d0552200440190b1201e217c4118655030e3d2c67846558c660dc40088161247a3252206c40b04824484029829f2e423fcc07580d3250218cc02e81e905de4da41b88cd919b632340c386e70cea29fc2068cc71326104c1d089390caa23a2205c2412242014c14f97211fe603ac06992810c6601740f482ef09ea4da4323837100f60e142058187081a343c088874d03f608041018dd91ca239841d8d62122d61e5c1d891ea881b13d403081f50eee1d343f68111247a3532205c4f500c23e9472f81f525710bbe17781871e8a38fc65f8f3303ea01ec236911885df0dc41778011191232ec65a816085df13d403d83851c7634bc0fa904a83d3014c7f980d3250218cc0849721224207a477c82ef1ac631946ca8d97030e33cc0e28d8f229a473415442ef80a63fcc069928103d23be4319810922420bbc6e683bf98e236ec1c2c4cd009211b421182a92c9610fa177c06700a63fcc0699281019a090414f936900ba07a417781870cea3be40328647021203acb9091210a060e146b58c6d19f2367c03d81c5211a0efc6d5438583d2140c0298ff301a64a049b4805d05de061c53f86751df20194075972122421b9c1c2841d081a11b4633807b0815103656e873f164d102e6b38c671b4e366c6b78cf4877f0e04b108ec71fa616da177cef900ca014c7f980d32502191c120829f021203acb90912118de373c6e48d6d00f6140c3738da108260bbc06484e70e8636e42368ad12ab22c2a177cdc51b5a09a40fb82d9213507a60f48d9103023cda0f4c0531fe6034c9408067019a090414f93690c8e448417782d921be030c1ab834318f615441df817903024f2c6a88ce11e1607a470e43bf98d20b746c342ef80ba014c7f9810901d65c8489082ef1b82370c6b48c691b7e061c3738cf71b3a471420987c50ed10bbeb9091212bea05e40c0840b1aa233847c38e69038a54da02ec0531fe6034c9408241053e4da432383712e42448402e8f0d01860b64177840d077e57d40c08f8706163cda206c40d061a338c7d98e6f2392061c6a9440d9e6e38f465e818720d90efe6e1830d1b210bbe2d0805d1e1a014c7f980d32502090414f93690c8e030c17782eb2242525c6da80cf8e6e03261208053053e5c84afa83812762063a02ec0531fe6034c94093690c8e017406780c312f23c3c06440c380ce014c120829f1fe6033486f83430aa231ec068897f01861c3c1e48fd5077d03266c28d8903020322067c06700a609047f980d32502033414f93690c8e017486f83430aa231ec33a810901d60344b90912102ba3714b1094731fa63f5406189791e1e033c188830d1bda32a477f8e331df6070487b914c819f16dc064cf45060e3c5a061c05304820a7c86f83432afa40bc9d88e9480bb032406280531fe6) (ReplayFast.packedGroup 6 0x13346654db3999a3dac2658f569b630fccb3f8d609b5f1804ace4dad8e72510439b4dab9a6a0e3236fd1050dbe1ce26d4c2150b3d369e384870d250d0e16b22838484570fbcb3b86e1282608ac6d2cd530e6d36761f7942d2785366e5fd81b506a650a2035c06b22612076035881c855301ac1544d9980d6555a2a8c06b0aa1153e035854e9b2f01ac84c469f80d61a7a22fc06b08bd364603590629b1b01acb6a4d8980d65afa6c3c06b2d51361603592169b0701ac9674c5d80d6317208fc06b023d186e035861a9afb01ac9074aed80d62bb26bbc06b222d0e1603583849ae701ac85246eb80d61baa6b8c06b2c6935be03594d49adb01ac8fa4d6b80d64eea6b4c06b2c11359603595ea9ac701aca294d6180d655526adc06b2189356603590a29aaf01acacf4d5380d647ba6a8c06b2a4d35360359522845301ac1144d4780d650da1f6c06b07d934e603594cc9a6b01aca654d3380d650ea698c06b288d34be03592d09a5b01ac92d4d2980d64992693c06b23b1348e03591ca9a2f01ac8b7425b80d6096a689c06b1fc933ee0358fe681d301ac074403b80d600ea67cc06b1fa533de36282c919ed218e436886299ef2e4c39a4cf5868a0f242008be90e7133ce30f946499e331848f44ced87e65af2675c06b0d561b1447791b319d25aac161904d2d4d33a635586c5096246ccab8831b228133969ba86f899c7470c30c962499c30fcc94f4cdfa496176a66dd2332e15335e8d385d699a706643eb4c9199221f7c1d64cc38e160d1c8a09031180932fe1ee90c8997701ac95e86ab0d8a1be429585292aaa450265cc2d72be20c6c39b4cb58c32553a657c3d30bce449a654c3f307e251fa64bc73d1635325618d957118de57325c9d18117263012648c3410e2a2192647cad70e7e2c72646c06b2dc2555a644c0ff212531fe3a08ad698e300d48834c6fa9e24e848c34c6d842a4412635c05d163531a61e594b0951f0b245478c4498cf49342b640b38166015c0b44c4398860ee4ad54c438d4a12c4399869a921747fc4858709188531961e68d369887177c2588c432ba2175a630c06b22512f1611b93769727187cac94b8f8d4240ca5c2c5f90b31231e03588c723fa0b142a74155877206da0a1c06b02aa050a330c6090cc10e9eb2983a71ae635da593c42308792c2e131830295a73d8c76a89938c6e3dea4abc6ab2271089e35386988443089c05b8220929b11cc733493f811a0ba2259c345096524e62e28738926b177490c48e5970a07145ba48cd8d62588a454c3d901521acc181489d816e01ca3f6c7ed1d3d209e1458bc490072e4c2398d688fdb18dc75443758d5a556a1b9c37506e6360a0d3c1a71dc51f1676e8da906e635f23dbc6190c691eb614c8be48f57150c7ea47778e1e0eecae947698a7e24d222fd0550e1a054c2b6845f20aa1c2c39586288ca7194c61a894d1f59117e3b490551cfa0d24385870d079e054c832910d1a2a41f42b6872b083e0fd41fb823501d258d433d8fe508be1dd636b865c8ed30f3c0a9906520ae1d3674580268e871a5c34e831d2ba5195618d97048ca74cb44728c2e8c8f0d0419e8a328a474a249c443358d5e178c19a44598bca15ba22bc1890add103633c9484881722741bf43bf8c2e090431543b1880a3a121c2d5e52aaa1cda1c0c3fd22810c567fc85e72e490bbe17781c30382344a177c011037e324216dc67f1e390aa60429394800f0704003429f853e333407f8cb6853f03c40798f1e83d333440e28e4e8347092400a904681934f3c5a0406785b6325a02ec73d1639005602982411fe60a7c0699281002a092432980cd00ce31ac6b2834306ca4674b56401580a63fcc0699281002a192c02e80c882c311c4466405d80ba033eb9092aa81931c9436593e681873e8c7d8846d1f7d017602982411fe6034c94080150c9631aa00ac24100a60a7c7f980d3250218cc08480eb2e42448403393690c8e01740b08ef9002a030c23a80c9077e033c4138d8e819f11d41548385216231944118f4a819313d423a83190af6116485888230a424bac7a585211c76133464440c38c660dc407580c31ad639746488e750af6108c237807b0a060c548598b810819030e06685a1233e18cc1b880eb0186525c064857b22261e3440280cf0a064c8485040cf9f4211bc22b40c98c6637346368db700f611bc88c81f703e636ac3d68d608187030c2bb8501162225b423790a11b6d030e6e58fc319d615ec281807b214100560298ff3021200547d780d325024da40b085a10c8e030c27f80cf1f4d030e03380531fe6034c9408241053e4da40b08ef9021200546df97211cce07d48908cdf00f6018402e864706e203ac850880b0e9a42ac3d081111c36087c99f8d4f037a3dd41c08b8e802b014c7f98241053e058477c912100ba0dc408480eb2e4200546348c8f19c632f4669806103ea435c2408f4b1046207c84f880b001e422200ac0531fe6058477c805d02125c8400a8db3090213346b48dc3018601ec06486e700d2255c49f86ab0df103266c88f2f02f213345c38d30818700540298ff301a64a0453f80c903ee030c3738d912bea3ca2064d7211df235a2061c01502c207dc0618db32bea3e02061c4811635005603d81610b42014c120829f1fe6034c940806726d2191c02e837101d65c84030815d002a)))) (q (q (ReplayFast.packedGroup 6 0x1cfc2a387151e261c7482d863b23024f9c53f8af90c120e7439188911116219c3e994330d6a1cdc19f83dd0bd20dec88992c0a30318ec2a385b122df054c909505ba302151c38a8f130e3a07b482e916f07ae0e74391888d27ce4e4c5568a7f25822be42f0860920b62bd28b7c54720ba460438a8f130e3a4f9c9f29393035a29fcb22872315f254344458609283e56248b751818a8e1c54789871d038e460431d8c4127ce29fc960839d15f217a4391860904e60cfcb4a88908c771c54789871d27ce4f940d68a7f0e462be4448888b0c1209cc43387d328be51b431d518d8d62071cb025181a302098ca5d51878d6234da8c0c54720ba071c38a8f130e3a4f9c9f29393035a29fc960872315f217844458609283e45be29e8af49a9b071c35896451f4a52548b7826504ba08a40748d4d013a1854a3281e507760bfa8b7d1732aa203a22a3c73f0a8d457688582a5029e04fc6b6862e84c3098c13082a51b0704fc6c15131a3c21cea894d5f10caa1cda88cc72f0e5a55ba88bc5a716952fbe6058c150cfe2fba883d12106053fd648296670add151e1ce8f130e2a3f2c391889110ce1c7488393e6828f051c7fa8547207931061318c40a2270f24556510da7265024ad393e4a20f323c5758a7f15f2182484c50fd872e4f9287cd02f1a2657fa87bc6af266a57fa873d2c127cd437e2a194db1311435e0f68abaa18b1abca7050b38e221c8a852c1c70e61428e30892d8a1434cd4318509ba006038284cc27308a218f20abd5a90df105160ab81451ad9423e13f95a92a054236391888d20d61c749f28a0529a22ab2844c5e5258141b61398ed09fb741f4ad78fdaa0c71824b44505b8a7a5a226dbc6031b6d413607e942684eb182435e8274828f41bc482814705e13f9615982e698830f549648d83188e1c2c6204e6f81da3f92327d7030c9d06be01781ae9b9f18447374db18d5641321fdc3fb1b9d231e1f78db0916f22dc4634f4b81fe3d2a82bc0ed2bad17d627b85f49fa714447e94f8981fa3e22111c0fd0445001607a800482ab08440aa4a8f87962a3a82ac5df2cd540be30a967098fb01f463e4655876a19527ffc3832dfd3fd62a2903c9fcf0ee4b1548698e3221a21f3c21107cd245653f968080d30c3403441fd83fa24527ebc0e31fad3f96024918c9fbf07e492e4fd981f65ad2347c1f90d1d3f4e218961a9f1313d4acc422383f2088a7c1c34329dd3a2e17b8a2a9b073a2c6c14d63a886358a330c7170cc10bde17b8a1a9cb31abc3154c1f9f12307c2398f828cbb1c2c32e8d389ca7394c25e80e52462396236bc6d71b311976230865c9f8714d42734fc18e6650a2694c40107fe34a27dec7370c0235827ddd68911193eae0c98fab2d893ede39e89e69f6b04cc4954fb38a16554a7d7c33b1ed13eae0ca811903253ea610a87389d8f180c39a4d3187a21ab47639122835f0f2c01b80211ac634c416081af01d1374607085d684c309840a782a484b70d1412d905e99fb49ec8114c8599fa57dc6428dd09f4f126c6e34e559caa17e48824fa588023a1254cc71115313e863d9821124620da20a1c14306d93e5e10c82150b393e3e02c803a9f17053c69c4f878e7e29f26e3c3411b8d356ea3a8d5a95331c4c38a8a989ef705b47374f759d8e0bea7b4c13312893c4e78986712a113d4608182fe9e8b30ac78a4f418b42416a2a3c5471a253cee35991389b37084c6cd4c2b820a0bfa610d36325ce30842418c2a92bf04144af4f378d5e48322a6c54d1a253cd619e8e1a87db0f3c1f68f33846a107a796c0e328553c161ec932294c31c4c3888a609e03439c7824b21880a43e256ac97922be1b4c25d466da5120bea1c5cad50cda2c82092c125071519b656a86110cbe18a439696d10e7e19b256acad51e2e29fc32f83f31e0223c256aca7f15a93ca66b6946495ab1cfc3388ad49e2f100ca49466d8ce219b2789c73d14fe19c458d4f0fa95646e2786c11b20452c2e3588b0a828f185430b81469647034c8d24b218ce21c745918667164119b63368adc9e17184ca614f09a5123e3434c4f018c2e09ec4404eff82de0e3a77cd4b303213b8e9fb89d29dbb51140704ec792be0bfa754c26721b939ce3858e729cef3e3437b4e7583225c840c74d8982be44ec6c496bc9ce70e341c583bf29d5313e2d88c4e9cdf18541bc4e6b8a5614a40744e6981aa039411b4e678c1216f2732c5ff0e713986a9f95d89cbb15042cf4e59931214447294e558a925a92729c5430bba3946b7d811b0bb1390e39796fa9c7f4ca48dc96749c73150c3874e3582fe0e321fcc40301d105661fc83fb01d1051e0ac81468adf178c2b385e30a8a36342b74e33843203a2710d2d50a324e0a6decdbd2195051e0a3803a9c3f0d3caa045838bd6160a36cc6d90dae03a270ec253218d386e29d81332b4a156a12dc25b06cd38662a5861a9c0b1f4ca2f455f8a7a157c8654ddb8d563f7a6cec3ef22824f0c6ce8ffb04264fd44ac4dd986820adc6e14dd7a50a0b526e7c34b042e084c97d8390992b1b143508c952281373630291049b970fbc1e392d5270658ac91b43a9a5160ea26e3c2b72759370e24d853f03324fb42e04dc18bf21ce264acc95172536f60cc94389b774ea439b4cdb8bf2336a6dcc0d31fe936de30080e89b6736cc6dacdb50992131c6634db59eaa) (q (ReplayFast.packedGroup 6 0x25262398eae8b3b16741b4870d219d16760bb81850b390fb606783ed14fe5a1a1f6c3cf083e08d406783ed0bef597c1c2454d97ba25221f6c3cf083e08d420b820b019e442c1a283ed20be402409f818502ee15342fb845d1a2517de2ce8c010a3217dc36389ef19f915368a494c90b39064e0c9854d0912123c798454d97fa12045fb419383262ffa249c67b2305124638794650a99123661484910926121c2468c22920f5374966934b120d35260e18e169a0718646a448e591ca0a2261acd0516e211cc63c8011186a07046814d49a772386401d4d11a4524bb474a4d0fa64e35242398d4e971b121423c8f2e97132e245c64c359a1e11cc6884c29892230a42448481186930a6614848f1f3d30ce2b3872b0c5d033e0678789879e1e225d1cdc921b22e8a248c4911866120c2428c38986730cc2458fbe819f117c0674e79a11a39e24aac955114136fe802926f1d293626ad795dd12f12e766c48bda86ef0ddca4d8dbf17393b168858026973b4d645ce4e838b020a2c76f8bf929be11b45fb4be58bc613b25f1cf731eb6133466846578612195a5eecbdd17c612247734bdd891e12045ee40cf819e2f940b44e799ec64d246074d899d9e11e47694c25a00a192474a4be5ac5a2f948c180ce863b0c741674bef8d321a6c0448c608c8710c43214be5879e4aac20b80cf2586097c13186230c4e40c499e86990d3a144c34f4bd18da225e2248cfa31f3a124461247ad8f5a4c749998bd08f5b3b143d68e82921329fc9374193aa863cfa067c3cf019e24240c98be513021c2c4264be5879e105c0c9890914fe21f41cd4955a57a3622484c3cf019e24224a4ce7917c924261e78bef121256344c0870d082e51442db961d161524260c98bef079e16dca2884171616090433994ea918b1c3c30a8d90916725544a08909118a22cc48c89489cf33ba42428ef297df19e40c942db85b60a2c1468bee85b739e477b82db1e4939e6148910c9a2b135c81a40138402004a585d34d16160a2c1488bfe96172f941518ec4922b3c6c78c847317e51dd675e84731d7d1b5e1e780ce8b03160488e42938e7a2d9a125c7250b6d076e83e8416819f033c48a419383260f3c48a80cf0327076c14981931e261c74a2885b704963de20edcd150526260436b81930e3a0f3c1b782350e161c3433d90fd21ee076c58588c68527064c789871d05261dd4a288f7922ba30e23bac3cf0dae08d4866841703261c74131867b0c460f3c83e87750c923e1c39a47758eea231a36bc293219a3eac20e429383261c742db41938326260438586d70c59092e758829d1871064e1e78e791f7616dc79b86d703260a4c12590cd26f9092e308824b18b618a2125c22d219a092a0c9c193083a3eacae0839aa2bb0a8c7a1491586de060c20f46d79f761b5c4c0870d079e0dbc804814f22ba514433d8611249224546eb916f918628aa8aecfbb0b6d1b5e7dd82630cf60f3c20f84172c5a433411a907d004e1b5c46387350a2a4f7a73cd721083d2f3e151829d052239e25e4cbcb179e11b45e4511d97c62f742368bdea2273ffc0c5510da23a300c33f8beca1fb036c36b87350a2a588276fc2910b03160476f4eb5808200fc0084cc59d6a33147604be197ee11b45fc4bd797ae2f82610c0f50449194e61086529b7f12142398dbe920f4b349a043e3920e0f8c9978c0ca11b423460684751811423623e9346a0db1abc89c50698e1610d27d0d23f24de1cd27b7c2b714393cde7dd85b728a20f3cb1690691ede2c744f48acb16d63f1c20b8fa11c263cdc0cc8b5aa0d33ecc4a34fbb8e4e43347dd4947a78a107a1f1c3e3128d3eee9c3962d079e41a492091d5082e0fd420f83cf1f7541a6ab287350db6036c8344fbb830a08d41b4836f18ba3eea834c3cf082e0fd493786db289a107c0c2836906de3eee386870b069210d46894f878a2a118c0198d989cab105c3999620892b147421c849485e30bc448285e30d5e54549f7805700d6599c05580d5020a130c8164d83a0d23952648c90505e241bc0a081511ad9151e2a38f86828f24140a98146970b021c04182fe95c315245c2497385e2599c132806a8a8f49e439f85468c77071c355863b0603021c04183008c77071c35596451f4a5254b2680e88a8f529c1ce85470c762b846c1906d211a38c47899391281228145568a7f06820adc57c860912e632449604973955a1c5438e8973296e2bd4391853d1f754236a538ae120da360c2a3863b068a0f2488586af25823e942ef94951cd642348118fd50e1e188c37d508d8d5e4572648c5df15ea14f40cc8c90a0db1c749f38ae11bb618ea6c1c5470c762b840e3906d029e360a836c2630d66488a82dc5df2e1538c62f196e295c3529c31d85471e26313c570871d296e06b438a871d0e462234835910c95c3151c31d8c4f15c21c740f694b721fa1c54789908c95c31c740d685470c762b8462781c722e229fc38e939128124f9457a8af92b4e14f4a104ae18a8e071c31d85df25811c86a71859c8c771cfc31d871d296e151c31d85a122de151c31d906d20b62b842d0871d137e28149b88af509364f9cb2284bf0e42023490981411c62332a7d3c53d1f4d41b639f863b0e3a52dc31d87210a8e150438e8ae1231a2bd49f3849b14fe591457c957f097e41b282dc73f0c76151c82e94b48c77) (ReplayFast.packedGroup 6 0x26743eb93e70a8e2804624874c94030f5413195292dee09f48dd94510b6e1eb24e2c73d168126760dc826302d124263858c61058630123a6c74d15951f5e62081b88e9b2bfc5ad89e903321f5a38dc71b15361c5c554471b8e321c6c5a94361954e1c645b241b9819e06e2171c6050e6906e61718349121226941b0836304ce1d3417893e72582177c0dc899c85e324d4178474da5861d324d2c6af244124261718349134a0d844e2854727ce4b0448485e9140205d4b628e6494030d8c2db8e7492131aa41b083492c0a246452a8d1308ee242491f8734938b0b8c66193e6934b0b8c3858cb327cd0b8e06782e2896f0e74b3142e3934a280417193e7096e151c5578a2f20aa119c4e285b728a2151c7b18c8f16ca11445a84aaf8a8e2bfa517c547138a151cb0b89e9145e0cac59a808d196d28be2a38a2a896f33a425b4a238d4609f46c483be94034f9c5008a0b8a8e288c57f4a0197c205a24d2c15305c523be6b6855085c70da4397836b2412097c1338ab911de2b0c2a382e30b6e514473a837d237226742a785d5134a280468489e8940340dca4749a5a24243fc0ca499da8a216dca83937d133a26942a389c515ee282c5578b0503324a824e2c399154d26762a38a011daa2a0c1398b0285c748241b583690e5a2ae44778ac30a8e4df4129872f05c627a4a0585b728a239d48dc8a2f1a1232149fe42e38a8e29544e282e313392b0e362861317c23bd425b48ef95720dac133825f06d21cbc904814711de24d42a3891900d523be477806a957348249f34aab985a323a517d1b90bb2175c2ff95c6896f1b144bc8e95145e12dc55547d7954e2d943eb8aca9557034c2978ad8945f49b4a9482ce9447151c500c9e915962d6c5538cd316c90b8e4f48547138a0cac5008a2305c60adc3dd87db1fa22a9a511caab16be334c5b64a01959a29e45618ab9159e09cc24d8ec0933b27ec5178a01133a334c511465d8cba2d1a6abc6091b8d352eb7a926c97c3184c67d8d57180a2b649364413971a253420983e2971b537c5c68be09a934b842764cd99a9633646a489e89a17559436d4b459ca212f4a2280e52462175259ccb39168a11445874c618d8a31848a0465d968a182432e4c798a3a273a5ffc69d0d2e1b549364919932222f448e88d112c224644bb4b2b8bf2152467e91050e72167c1088bfe93b32874595808d13b12bce63c8d0b00212b8e327859e938b282c4e28a8315c62bcc5578af71bb22c1272fc77321061cda72ac4071b7538f634c869b0c3e12ea71dc1b71c330844b4c4e17896a1b4c34b4dc98e6e31868bb8734886b153c21a416198c2058401d4d678b861cd26abc6c50a524504b1387348ad315a483249338c0a24ca6a7cc6100764b8434b869d0daa0b3a613d2a3184d345649684e499fb17e45708fa9220932563629707192933ee3628c95992a1cd2128cbbb04a2337e56d8cc524f5309e6308e3897770f0c60f927a929b2eec61384851299331607182d1183d016e053805a983f0ef410883c2977b397c73884851779306660f8c19182e11fc7c04c19891611c460c4c8584125782614c72f0e5a13bc27696bb021235ca611ce6927892f768ce9007119d2ece5d98e3d08e638ea5dacbb517ba391a401c8031acd11ee5a38f6f157911de386906882c3473c30d40c3818611ec6118f9f08ea3e52061c0c302c23e7423b8f92984712042378fac86ef0f8c1bb8580886b12e421a4b3b967606644ec4c018d4a462418e869697ff162c66f4bfd9f8e2c72491c5d50bb61cac68a892329ed2f762398e4897af119ca7395908e9b0d1469c91cf0e99260601b85dd09725bea4a3c6d3267524deac38b5a8e9b1c2c30d8d388daf24dc4c6465d93b22cec55e8b2b0d022ce230dc4af2311167617c83030d4e466a067c6d7019d05de8ce859a819f1e24067928d02ed129e0418089019a036c7e14177a19a05dc2ce865d019e129c1e7841f0c3648a41c286b38a56040c273461b819e05dc1e7859d082e186c32ec3cf22161064013461b8d664b6a16dc2db198a3b241518bd68b3b129c0bb83cf0b3a197430d83690e161a7e33d96708cbb14244a3461b8c3648a41e784e704c641fa30dc67b13021c2cb38459d82ee186c25380cf079e11842ce836f06d20d24689461b810e020c88580272c0619722cec4a7019e0f3c230869f1f162602253c177019e0f3c30d84a7083e105c2ce86b38e6636c47de469f86c633ec09f88c4894f186c253867b02ee0f3c34f8369069243e234fc61b094e19ec0bb813f21f1186e885874c894f129c06792ab046a0e12253c0cf02ee0f3c87b84a706d2016412f861a894f05dc87b80cf0e1a1c2c1a486af1a26549425383cf1caa1cd434f873083b7076c680461b86c6047c09f861a8cbb442c01386b3254d05de86680cf251a05da1f6cbdd0b3d076e5b88291190905de1f683cf02ee0dbc5fe83cf02ee0dbc0ed80cf079e05dc1b4870b06de0fb413382631d8a34e42309525281614b432e851317fe08d46cc4bff883a04340c5832323212fde74183e282ef0fb40bb8bf717fb19ec9be839a97ef19ec4c0870d2afe0e6a0bbc0cf079e04fc0a7817706c62fdc8858263004d2fde67d861a82ef053c1e7900913020d1c0bb8d57010e020c17c802682ef260438680cf079e118420f818502ee166a5eec17b0b2d))) (q (ReplayFast.packedGroup 6 0x4c612d812f0b422bb447386a91e2629a452888b313e2150451989a314965914139808d2afe04c440c885d02d229aca8693712e3a299c35a849b19ca3292098c08d0b4205a4535937114ce126c269412f95da239c12d8f13077a27c44cd89f711922844512874b067609cc391888d111641ac3e9812f27365074a2f813104aa0f7495f844c877b2bb4473862d1e26134412c874b0b121c8c44687bd20d65044a068a8b135e29dc19c808d078e0fbc7f283bc8e971c4438a8aa089a3096c525825b15da239c3548f131466268c5288a690e2a02341398723111a224440b886702d229acb8e86090d6a18f437c84510a36297c268833f0936299a334c3ef22811136139888b0fa62244433863f0cd211343a54aed8c5a096c789873d1f6e1bf4b318b1b166629b4514808d28220cec12c87cd0fa2224c3df881b112a2d3c173872315da0acc5ac8cdf09a72c842694cdf8932126c8af829299b314745254cd387a24c8a661c6b106052f861ee914e97bb0fbc9e187370bf2366a5ddd663072e4d444468fb720d60e5c38e95a727d52c8624084d095db17748f98ae38bf24f0a55cc73d2e02169c58d4361845a08d41b049d186c23a524d5c73d2cc60e5c53649a18e5e0c0a462c73f1f9522ce52f85a7149522be10980e88d37239ca53462d82d2151a312c9a1133250444d545698e7a0322259c6491fde3a521f6c2fb24aa034c16b414387ae1c2c30a86170285096e38e806a833f18b431786a90cf5047e6078ea505323c82035c11f18f6047c035910b07920ff4954900920be4f348f59389036209040a784b3251101ae55c8a7f023e01ac55c8f832a3e54a2035cab914fe047c1a1806b028f0f54131836680d7047c8668ab91e2e0d0c31282672502097c1c48e1f071a01ac12d814711de1b5c0cf81791615067e08f90cd0686099c12f88ef1c12022455c8b210d520da4397954b19ae0654399819e84b7047c1a1838d02f624d42db406b823e0d0c55c862504be099c78b92811c3e0fb45ee838d0d522c84866825b0e6a1ad4956806b028e15a40bc8c8f0cbb241c3788c2c8ad306cc35483690e5e15a485b817d09da42dca288d09281233644e6865d087227422b4c195046e042c555414784be099c0a9856919f2033470490ad032901ae08f8ab906862c8478b86a904b6465c1338e1f04be0fb41c6817b1c6a06042db834306d21cbc12f8267219a051c03580cd115e22cc29784128c4b2ae408f8f170c4a54a413d4625823e482c09f815321ba1aa41a1838d02f605e43178d6d0dae1eb2259c54f15d909361268d6d01b209ea1f6c6a32586353a1e1d29b13190dd607184051b750d8696183ce854b10141fc425b8372181406d8d7083730344a1e411f83720d148da836103720d141e4910b023e0a942a485f920be0fb48ce825a854b047c1b081b9068a0f2488582a507860ef45bb8bbb27960ffc0da8021096659141ba86ad01d20bfc0508be10b6217a2259c1b9054a12cc9f34491a4524bb434d42a5823e0d840dc834522160b14152849106db1854a3242a58372047c1a28e40823f0d840dc83450792442c08f83c3054a15240d8836d118a40221b6c1b9068a0d8415285490e1e0f2408f83c30362442c8ac8d6c854b06e4b1683c9068a047c60f83c306c2442c5dd93cb1faa0a941b686230c4a4f9c37b8fc115c63182642c5b12425047e0dc8361068a0f24885900920be0164121811f0e1e23143098f0c98c33f549e585988e431c842cb4c498a1a142c39d4361837258b41b04c41a63e4d6c5ef4be1a37632040c64b538de204346a94b2b8bbe079a1b0c1b9068a442c1b08b2b1b0a099c1e4826316a6408c0d88d6d0e1d2db6810913096a706e41a2910b06c22cac6c2971e965740240dc436183720f241a2836128ee098c9f394870d5207b436291410c2625e41ff83b9029607b41e4834528ee442c36386f9045247ec0f24a0b8b6e19ec7a14491827e053c01d4361837209840dc83c9068a0d845dd849119be090c804449183724f9c1e48491126f1aac49b873086c306e41e4849127ce1aac39882a5068a442c130825f141633143c48b2b077a0ffc7358360965740848ef80e70d9e51ba505c6ab126f1b1474a84d70df1242689980c28f132b6c6628fd4892306e49f3849102a617a41e492c08923417c0dc4361a2a248920dcc1b90f120d840dc83d70bc2439a1e7c6d50da603a21b0c1b90f120d821b6c49106d90d869f381b902960f5c35483611c82098c1a3890922520bea1b0c1b927ce376c1eb8cfb0a8e4b042f28a7f27264ffc59a8b5b0a7a126c5538acb16ca0d846ab8a2a837306e455c83cf126e17e4b838739220a084459543cf879e597c7998384926f2ae45058b530a8e4b6c2f581b920ee180c20380d317c20f749c98b6d154e24dc5654be18d96591471896e30e5653fa505cb5314152db62a389e89657085493e8b2a96bf1a849474b53957231848a086c5063625e2582d28519712c0e957898c95ef0fd4ab1497d868225f256cc3ad23ba2b3e1598acd8932457a561c6ad01a60c6c7ba82ff09c21be2554c6a70da22aa48e14ab9819e4f9a557c6a70da2470c74c87370a220fdc3024aa99ace4052517c7352c4e1cda0dcc0cf252e06e2500c7091b0a18ba4cec73d15911f5e963886328d106e606781b88e9b151c55341b98372) (q (ReplayFast.packedGroup 6 0x3d04a284b3181fa438a590c3f307112bb63088f7a9583372c90f490b9886242a22bc1fb2155060e0c18456952716a42ac4a219baa1ce24f7c3ef05824fd4b178d270d9a31244f74a0b8e3a01aca2549d787de59dc1e3838513ab08d420d48db8f920dea1f4c3e92d791a6eb3992e08b3f021404485d687e354442a4859e833f0fc434d819e90330f348f547c18bc220620cfc19f07e2096c40b419f8f82004c0cf86a911b63c14a94862f0e121c2c30a917307b25bdc05181d903c63f7401d49b38372207246dc6a9033e0fc446d862f2536051246dc169033e07b412d83f100261aa4789871d0c5e18544d9945111b526ce0b983790b42236e38e873f27ca26cc57c8aad04b21c442c4462581463a5a260c0f321a90e8e1d183a111b5067e38e83f127ce0fc47cd83f1033e05a4009871d0c4a275494d86a92a5218bc30a96e91352130471d94090e7e4ffc6478aeb15f22bd45568451208527561a5967d07fa4fe439b83fb0a3218142a18e39283218544d44625802618940cf49b1a76e2c624d4cd8d126918962d88624933315042d88d968a470f2c1fe852323d5265629d882a8b3f0e0c2cf49798e16311a40cc5f925ad067e1f8825b0e3a29140cf48178e3a29120cfc3f104b63c4c38e819f28a2205a0cfcf1304b60fc4009871d02e620642d08dcf033d206638e8817a7ca50242ac9392849b1c2c1c4863502d609323e0c3f1294d1db663786968e974c7c6208bca828b1c240a295fa8c6b1c249b743f18e3a004c1f883f32706388431a92d50b42107491786251ff518d62d0945102e618b63ec94bd2a7e55a42cd46258a8205cc6e78c32896752cc6af43f180260fc41f99383083a316c61b864b071e05fc0be8b0a87e305a400983f107e64e0c6dd8c5b0642220431743f18966004c1f98d69223e00c49a283f08967004c67084b2899f0fa451d44b38e3a12cc2db8f13099e19ec5058eb1052e3de2267c0132a5212cc1f8c3f11e2e0fcc96a8e211ad209ec88f860529725522259c71d002612cc33d862502e6133a312c0130b4b0fcc62d44cf9ce618aa259c0132a521aa417b85e92bce08d499e94bd04f63e34a8042f78bf24b5213ac3d31a6d032644d82351aee1be2009c01304b603241d08a3281930e74009c0c92cc6004c0b485472a5209d40b480c90026151c1e986a91a6e1304a94825b03da0b545198aa315162a744fb92b314ed04c630984b2825f0d041d640c9802604c4064812f20ba2ae2097c0c9002604c40978f13119a133c17b44b3896618d2064c01302d2151c06486b107b250fc623861719720bea2b0cac118762aea269c3d9230d032639e8131025e3c4c51480c9099d0bde39e8a288263004c098966d0c5904c60099529026205a42a38275a2465bd411582d68263004c0b485470d520f4c69b81ed2cbe239c0978f1304ea04c417b94110f8e1f6c38e945129fa0e1415b8be1282504c638a8723099e223450d8a25144204c44ff427582d204bc7898a2727a2133a098c53d20c504be12d944b002605a42a383d32112096c38e94591e26096c0b480130a8e0f4c3548d370e2a1c8c446882d14ae294452584392a41004e098812f00262a4431684d30b4a05a4009812f04b6158413a84d311ce2a4c789874b13ae2754312899904e618243e682590f5e219c157863d08fa271a3a5c12f00262ca409784d311ce004c2b082751e261c74745941104b21f343d7881b161a53e41de82ae8ac318b426985610b4b49c48dd88e72a521d2a2b0c27509a6239c097801315263c4c391888d20d6504450d4275825e004c12d8a56802709d4097801328a909d626988e72a5209f4316827524e246ec5e345598266158213ac2750026134c4738f130ab2158409989a90872269a2b0d2b127921c8a2acc559111a1c8c38087111ed226c22acd06b105a15842ac935d132909d612d8a33002705a4316812f09a6239c00982750b491d2e13e8bc68b4b096c5358a691e261c54391888b0fa62244433825b0c1250cc35a873707ba0fbc1bd8a3884eb096ca2b401382d2134c473952904fa18b40098f1304ea49c48908bc684eb133c38a8723111a41acad3899a80270cec38a84d311ce04bc3168f130e3a16a42d293d128a2272458b89512b4e09cc30483850f9a1f1c07588670fa609d4b8e863d28be0dfc35d801289a704bc38e93eb0e7a04bc12d8f1314da4f3c5dd412f84b6596c316812f09a649c489091232b5e2f1a38fc3ef1971134e09786b10e3a4282268d6cf0f99133e38a951728210b9e3628978825f04bc098c3a104b65962097c25b15da239c09785a1026227dc5088a17144a169c1398a1f0a8259140b493712a1a55fc5138a2109363b42098c12f1e262bb447381310e3e09641738b17150e05a4139941106762c643e687c90c121ebc433945f06fe58a481d82ab055e09d431e82010d7615cc196876c85cf04c412c8f1315da239c1738a8b165e504419d827302d21f343e4945f1662219c1ee92bf2e390b9e09785a702620964789825b15da239c2d0862d05ce3f244d78541011a59140b4957f154654349b88a9d0936326c74090b70f810b9e12c85a111ce50443e687af0f7e206c17395b313b605a415789e526e2122424784cf13c10b9e473808d05ce0ef41578273169605a45b082b7158a11361e38bdd12b10ef6244848f2d09) (ReplayFast.packedGroup 6 0x478c8668e7d0686417c1b5836904be099c31186270e5e44042a8870f1c3e0e3471a8e3b0aa610c40c0810d23a6502c142841328f10a160ed89be82df0f541319194821b30fc296405b80b60a146768a4480b74a3402d8611050a1ac43148adf021a016c33993e6821b4e1c02dcadf148a1c9c142805b02de33e4a758e1f0c4a148c35883d9021a44840c390ad05fe0f9c0f2410d850a33e402d94eb1c3e18941328dab0a463f8c08682ef050a33e4a7591e30a5a2b7c25a925318fe2932177c3d907060bbc99144b5a3c614b4a75925317ed04368f1852d19f253ac70f86b107b2043417f87d9260628ec0bd8dbf26f25a3423b84b5080a34b23ecc34b07720e340bd81e48c4b1ac431786351ada0604312452399f253ac35883d902fe38d431a862f21c209946d582ff1a8e30dc32a42ef83c6062a0b7c28500b6134c177838f02de51fa177ccf92201016e56f805b23c6291202dc28519f2016a145cd0b0e69016e02d8adf0516505c522428b85162b7c739428b80b60a2ca0b8adf27cd0a2e145805b270e16da145cadf1cfa4f9a02dcadf050a1ac46ae805b02e653bc31a834f1abe4f9c0b981c72bf216cc8908e751985016e1428adf1aba1ac402d87d90cf616dc75889071212428202dc28515be016c29685230e4e3e848808d571c3e06cc14591210312061c56b8e8915e6341423682ef16e23772145c05b22023e8456f852d17ee0a2a5b8c2ef2526341a1c3c4c711b9016e1428adf1aba1ac4393872500b6148ca98862f1b565c5482a838716e2062c89090ad1bb244cc2739603095e4f4a5b8cdb91cd23fec13d8735071a389436d43878a46415471d97150d6218bc7d0816f02fe0604a3f838722c210c46eb932316e232e4b0184e117ee2b5a56ec9bf08260e7c4cf4a4d95ba104c5264add97ee2b725b8d05528fe10842628c370c3634b417680eb16e23a264df839f13452dc65b88c3511ba2bca712cdbf095e11da6ebc72f05ea46da6d5cd351b55016e30a86350c4605ac0c0817b00b600ea6aec6b1197a39f433d8d5d1cae00ec69a816b2d1931e64e48c7913cd029e3588265014e5bca6d5c03b02d653b470f4d5d8d6209948504cf98d62185c12e862e997b1c249cc8cf899333d447ba4c95848e39c25e5c5df266122a6454819e824b04943874bc388723f1256fcced0509290e91f95ad08ce10b42e94a3d84b2386a3ecca3d149e0e7c56f4285850a290c3ec83a114d9218e362914105ce1cd474a840507fa573428885cb0c090cd619a86172ce10a16521828516d61f661428d6914891a0e43186828c9752f43ec92051f1a192ca824a719ace325219ad02f1b1a0cd2521c73d1485298e648819e94870a145218a4514de28ac5a1825914c63384b1682f713d22b2c5a894511e69298e537825916862d6ca2d8ce125aa58b44f485eb159604cc0cc94391ab9290e36e8285148a29bc51582591486150c670962d12022b2c7128c9116d2375c5fe852d056e3a32521d2d5195218b42c595789203150c48049f38e261c445a5490194f64e5a14ec6d10f6e495c74c82b508c25652142cdab050a478c145cc7f14990a167628727251a1c946d5828b23c619d45318a4314e227cc5e18fa108a22404749829d050a2fe475f9121251232f416f8efc85171c9c9468725073e478c33a8a63160228247d0845104b23b0494687271f420a2c1518bcb20f6476c5b98bde97970a2c1518e7f17964a248908e8905ba3262762c7411b564a3439387250cea3e8451f8af9140a2bac228832f04b23b067498901a0f6476c75f8b7312013ac6b7486289d5f09047844e39806a3c245394e258a86177435186131c7226046338d349b574e1c7124b7380a606046d54387a9d60e1c011803516e5079e2f381e685230a44142829d176138966b48e249cc3398413d4ead9cd6523a730cc712bb13896393938307e6388471286db064210740bf838e9c4b0fcc9c183610839371e1208dc69b8b52642914cad8fb61ad4656914e997f065c65f487d868621f46e24ad794960e7c56b4a6395e20e7c5314bcf8e822b9a5e1c333065627ca526ca4d073e2b725d7ce61071d209e7568826852338941488bae904f2f3c4138bc29d5b0a5c142829d17b1343e0cc90c89713343c5c44e419c423902755c741147d1c1e2d187069d4b349c17f4e9780ae24b2745d00509d90de630f83789d033aac7568479179139ce2d993e697fb2ff45b54e71a50a0bea732c34b07fa01b268ac5e31a2a2f92720c60525a918b60b9938307e618b2718cffb0839385e1d0944a9bb705cc8ad95a29bb34484856810909dd375688b8b169b9710147354dc79f1a1be243ec87d071934c645082351a6135de2f1861b095e0bb42764d678d8a2d7c8a08735043239aa6abc4051dfd353e1fe93889a13021cb8b4cfb829200ea675d3d520f1270e62e89c299d317f4ace4cdf99be3542255c6a5079e12aa561c6c5038e4504763922b1586101a485c6c519d63bd4384890b2281337e1668d6293df448c4f7927099371f6c85e4c8d8fde440a547c4b1188a2a3c384890a98df00dc0da476d8e121db262dc1c707b50fb61f68302989316e47f74c438a822c12149c29316d126062a189809883093c8944c3b8bba437a61bc61f1c2d2f863848fd28c37187c30d4bdd8a8a4e925ddc3d119190ece1d98fe69667)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b14766848b1db21bc4324932b24521b6c2108ed10cfa132c27e84a097172f6c962888f1daa162c7668b0309163b62447c4891d99217e0de81c11bca046c5c545879d760414650810917b6023c76d87590ec6161c42f839b098a1bc4296485f9a42011c16c82dd1cf62046ad08eb68b0f3b443ac8763011e3b6c0848bdb020a328475d91b10de23b342c38b1a8d831ccc7654645a21e3b2a10ec17b1af1023e0848bdb020a328401f80eb011e4b14039808f1d9e140c10e8ed71d760c340848bdb00be0414650807b021638a407587570c8a202c0f98de4811f023c76a821d1dae3b3475d830d020a328406a80d10b1649042319483200a18cc21085b91da213fc265849f1022204c42f876b0d82161e19791c0843b3aec186810917b6017c0828ca100f6042c71480eb0a0a07e43b7880b0ec61e842c38d1d038a4714195821c8b0f042c71481f9020a328403d810917b6141475d830d011e3b54766805f21a61d6c1538ed90d1a4b1441380cd00b205ec6bc8e2f0ae2161c4a98247021e00ec215888f233938be7f495ef200a10b4805888f9da20d8c8df82d920f51a36ae48bda811f3b3475d830d02122f6c02f8105194200fc03d810b1c5203ac24496550eae023c76b850503f2202a047c0eb02120414650810b1c523b345ed803f09125954413875d0f4e1d643b1875b00be3aec06a80d30c8a37940e081f31cde415c048808f043a434c7688eb7098a0b642078503274249b48ef8ecb1d9e0ed434a868d0856223c31446458eb21d8c3ab8ecd1d760c340848bdb00be0414650803f00f6042c71480eb0c8a3f644058ecb03ea35e4090809309963b442e79365037606f482b83b91d6d024e049809105ba06f493a8eb68c8b04240828ca1021638a441387590ec6033428184ff1d9e3b4421586bf2d2e173c2629235037248a468e85910cb21914a598d909c4b16346bc4e1397b63b4c2428ecc9c134ba40f648b18b4622c2567d55d0f8e41143ed91dd159e4792602c70b22820ed460244d1865e504412c84d09bbb12cc0084acd85662b342e04dd9a7163c5c6208e2125aa32e472f8391042e090c9fa8d2724e1286652982591431375e7b9926b1eda13046684dab8b9e564a6bec0ef043d3326a44809086e7142c719412b8e121c2c09541a7ac620dcc0d34cc783823342370c6e1046603a25bccca119922de4a6b8cc69aef0f4c0f34d5da8f6033c5258d57872a016c543440b867609cc205941092130f4419d83dd07ee0dec6a987c90df2057c1298909033d21a619d96bd07ba21a41bd86b50f9236c46a3c253033d35160168a209a83198c197827321a25042427c2b7109e432a683c32b1a0d34ce1978d069a1739640cf4d0784b24492064c22d0191338e132825d0075331608890a8987f3ad40394c379dc627a2617c3db2a0a0f125fccd851af90a5612296a2851f0a545fc8c2f051e2f7a5fcc2a71ddd0a5679c8bf9052a3afa218d14108611cee354862f086744cc37c4431a0ee0224354873b007200dc21984310c5218bc39c86790a2251ac035950d0b9e170c2fc85ff15de4b0485782eb186e3c5c9408c3f2e42016c1b8838f030205e49178d0128a23d346a08f011c2530fe39b90771e2e4a0402d8b53071e05fc9179451269930de03592688e7712f4a2285130e75307653f92289823131c660842523ed302e032808109f642d25e3cf2b1dc20a3460e4b5d8cea584a500d5dd1401209e4138bc685a707b416944eb810602242754a9f981630442dd8baa92df2d741398a9e875f090c61b896f187e1a846628ce3075e188c960806b0d8a1a5c2f0907b26262d7a671d141187d33162f38c3f25822dfc8a0448d891a46644834c3f83da541a61bc67912df25bc8c181ec92df090c167896f2a0d11fe23f847109162ee25bed2030e1631124b9c25d0d5e178c6bb8d8d12e52dde67c827c951f0a0c78d461b951e184c16495310c3634cc9018b771faa1c3a42dd46910b64aea5b8c0d301a2101a581c64924dd222627984c711110ede1db92508a031e0c3fd857f0a022df49b34af3808601ccb2380f51c5d2b7e638824695bb135ca4e420b8416083439c4ad7891a5abc4834a4d8da2338a500c7372a5a1cd223fce5b08fe2eda499c1b92991242635691a1060522e6ad782f88fb34b8425d4625ad76520c8824523998a06d456d44b581a645e2209d6e52b521cda1f3ccc916f211cc66343a380be019460442db9a8a34aa142cecf0a023b5a126cd3f1a7611b469e405b850a093463d805b0686036c06c80d7019a0224041801f010e0214704806b0e4e1c947f992c323c619d436d92df071a05ec0ed82db11710a16866824d80b609341d1928d05090e8e126805b0746478c14243a3849a016c142938700b6036c019824d050a118c96180d901ae0334044808525be1c9c49983a3252a17849bc85d88747016c00f83a3019a036c29a8ff3010600bc0428e0902b6076c56e43a380b639f4142c3a3243623aa126c05b049a0a1400f8031257a498a142c24d270e2c0c02d424d850a016c00f8031257a09a41f9824d19650a1602d92c301b6036436d938280b70a1402d928d00d50a16142805b07074e1c035428580b631ec142805a85df57bc93786f8850b01ac02d83431cfa1c9c142817b10fa0e34b469195220231c43968a00850b1c947d0872702de) (ReplayFast.packedGroup 6 0x3284024808f1da613342b891150ffa20343b184c081271ddc75b400d8ae20004aea93431bc900162c580051d9d0006766858717b6003465081031c52023c7698ebb0002120c04a8af30eba1d7c3d388291e96222476d8ed10126031c610840f0d81003676682fd01a63aec2c38bdb001a3b54241808f1da6572469087570ebe0b6417082dd0fde20a473d8eb7113e477c76d867d0d26581c768464390be34722c3c0010a4f120c0478ed301d603440808107194238a476684cd0a4e06f40e281c11a3a379442f927b1da216e42798c8d24ed149e0808ca1011e3b4c76684cd020e38a424180eb229a1d9c3b587a71052148406395b48983040465081071c5248d468e80eb01a2024426081bd038216e40aad27b1bc90036000800d1d9e055465085271d9a023c76984cd020e38a475d84830b0e3b6c32191108b0f01940478ed309ea133436081071c523aec03d8fd90ec2161a321c8210ec6161a293c155194200347678bdb0a4e023c76984f5090603acae493250ebd149e0aa82fd1941130607580d1246a02447618db482ab000400680951d9900162b8858d000a35e2062c3dd081e3f6420e8920812b040c7148ebb02022f6c0478ed31d9e13d4032848301d603540698043237a01cc31987570ebe1d6c3f78829012a1b743738edb0e661b6c765867d03ee5accb038eb70d263b4204ac08f1da61fec88a8571020638a475d84f500ca120c0758cc11da231646f2807d03e63f6405f8ecb0e663b6a006c00101aa162cab54001811e3b4c76b848300023b3c0628ca1012a38a40838bdb1d7600fc0aa8ed1001a0c942604155820e2f6c75d8155011e3b4c27b848301d60bf42908821104e1d8c43882d905ba204217ec08f0bea3b4a04ac07b00ca023c76984f7090603ac04a868f1c2502560aa808f1da613dc2418ebb06160c1c7658eb705fa208c41090b1101a1d8c04a8ed108521324aba82b9093e15fc6f285b91af20ee40dd4095811e3b4c07580d30d2617d40238e7b0486477c5b782d9077238d404a42fd8906023c76980eb0a42149c37484c509921b7476c86431da1055676d8ebb00f601940478ed309060c343738f4b1662208c714875b020e1a32062c0011d9e3b5c0628ed1085204045ed808f1da6120c76680431112131c8fb40c5820638a40fc8ebb00ca023c76984f7090603ac06287570ebe1d6c3fd8829213a05542908f4b1d6e1084262864d1db503160818e2903f23aec032808f1da613dc24180eb018a148429386e91e96131436e8ed91db6190c75b909d05fa42c40aa46438c9a190c9b942fd820638a40808bdb09060024b2a41558906023c7698ebb1e963b6c27b80eb0a4213144c385270dba040c71481f902022f6c06a88770c664dcc75b960b10ae17cc2dc94f10e1d03160818e2902022f6c0478ed3090603ac0018ebb01aa0c341838edb1d6e1a4c06292e10979031675d83071d6e0c3476d810105f9000676b800102aa3b4421580c51942040475d830d060e3b6c75b864d05fb0284ad08826818b3b5c00081551da2023c76984f7018a1dac41480931d75031676b800102aa3b4421580cd018a2f6c0838ebb1c520c341838edb1d6e193434984c52036011c91a85df1cf63474afe82431f1d03160aa8ed1018a023c76984f7090603ac45287570ebe214c4148521098a0bf271ac1c11bc9229624195c882ab023c76984f7114a208c41087f5101a1d8c75d808f1da60c2c1838ecb1d6e38d46508ecd24ee45342dc85bb037a05546f24e3582022f6c241808f1da63b3402184c7084a10fa452c483011e3b4c075852110ff131c7664001811e3b4c76b84f700023284080810317b63aec43f80931da22224766487f97b638a40478ed3090603ac00140938906023c76980eb0a421314049400380be208c40f875b0d1e000c03940939fde120c0478ed31e961ba476d8ed90c92261ca8895ac8003023c7698ed709ee120c075807b000235e403082031016384a000c07b011e3b4c76b84f701d60004714810717b6017c71a88a510fe3794765812117b600fc75d8483011e3b4c07595c90eb21d8c2fa80929c6b120c0478ed301d6384e40f85210beb1334766400d97b600fc02f8ebb00f6023c76984f7090603ac06984c90982148416c82dd103e209c75b88a510fe49b46f283b91d95000603d808f1da63b5c27b848301a617d42b88e130fde1a3c000800d1d76401476884c90982128416c82e105ba19f473d91df1d6d384e241808f1da603ac40f85210992252e8028ed08beb3b5c0fc807b011e3b4c27b848301d6252c4059481103e16e429084c5099217d24a5c483129536d668e885f1da1120e0478ed309063b5427cc4811d99120e0478ed309f23b642418ecc8beb3fbc76844f99c6a023c76984f9160619242b8858b1c2648a476b8101020e36d46508e290b0e1d8442985f489f33b6c27c87349cb30714848956689f3023c76984f91c6a03acb0f8ecd1da2121404084c717b6062408081811c523aec6508d790b0e0c3403081f5217138d60478ed31d9e11b47664e338ede38be0fa8b8b830235e22c3d235030e3472047c0eb020a04246508bdb007e161c03992c5011e3b6c75d810917b60414650858723621bc401f80eb00e6223c5858b030c9216cc33d4587811e3b6c0848bdb020a328406a80d30eae1fbc2c38b8b1dae)) (q (ReplayFast.packedGroup 6 0x32840f5808f01221d943ad90ef2b923b64962814d0cee452491485e709d9074e766805d030e2f6c02181bd03aa074c0e88ca1011e02443b2875b21de57240aaced90de60532047c001098a132ca3a84b51ae63b42002c1550dba0174047817b1af2061c5ed81851c5216dc7668005091604749628ed91da6162c9f94005808603d42b8800100e61d5c3ac875f0ff61e0c3f9882910f2005c21f84c5000a3b4c8a494c91d9e0a148b64005800a221c76b415580ba061c635814d80ba3b34000811d258a3fb4769405d9d9a3b540aa8bdb0912023c39394510002323c02e862d2c5a17dc58d4095830a38a2047c15517b6023c76980951daa053476784f90aaa3b3410ed6470ebe20a43ae88450b5622242b8894a82ab00048be414d82aa05342a08095088d05560a68571012a3b540478ed308ea15542d58179108a1ffc5ed414d812a3b540478ed308ea04b458885770af615cc76b8d7902a6053410b9167149627249178b131a9e36f4559409582aa13142d8809482ab023c7698ecd023a15542d8818717b6010cb2387590fe62c9c21e8ecf084a252a08ec485030e2f6a04acecd011e3b4c2aa811d1d9e061c8028bdb1da212140219647098e109404a411d9d9a023c7698555000211b4211814d030e49545ed8ca10086591c2668095a62e1d62047c001011e3b3404a8ed1084a4524a648ecf1dae04740c392c50b622c442bf821c823b3b5c76785551daa0406237948a812b023c049c0012a69023e0478bdd1daa3b349d2922f0a82024a047c4c51d9a061c5ed8555000206142d88e29011e122c9628ed90a12339caf740939fd23b3c2378b110af615dc6bc8ed7042e520a047c0f5008601cc3ab87590f061fcc593843d1d9e108400b850908c615c42c788791af100fe0bf8d78801b1334b2b4001807e32840808bdb1d76003476b80931c52023c769848301d6025475b800105da209a04ac05f03f213dc03f83072c162cc43d383330449000601f8ca102022f6c02f8ebb001a3b5c0498e2903f2023c76984f700021c2c38680eb01a6093c1678777076a3794765807d1aa900fe0068ed7012638a40fc808f1da613dc24180eb05fa148441287a7043e025468e80931c5200fc06881bd0382055204ac08f1da6003476b80931c5213dc24180eb038a088a02ad5bd087d00fe2dc8095007e379402a8ca10382070c7148d1d020e047402c8826823b00042dc8095007e379402a8ca10386347408e81c11c52041c0068989037a056c0e5c363104d015600680010e1a16e401f85d50bbe1cbc39589890bb6379404a81bd019a040c71481bf1a3a047402a96171a360d8c1a28d39068e12e41f6403f812a06f40478ed3001a3b5c27b800101a2049c3d981b31d960eec1028eb7007e3284080810317b63aec714960b081e1e9c610403f9d76000404a81bd024e03440d983bb1d6e1ecc7659709001a3b5c10280eb05ba00fc5ed81071c52072cb60403f811e3b4c0068ed709ee03ac02f803f0bea225a04ac0eb011e3b4c241800d1dae13dc04a8ca104473b34266948d2299072e0068ed703f2023c76984f71f21031642985f2812b023c769800d1dae13dc000848301d604040818bdb1d7638a402f809503963b2c2078223018a1e820e5c1f91ffe15c42f8811590b21ea410f4095811e040c714810117b6120c0758d7924fe1e943ad8af31d9900360008483011e00340498e290b0e3b342938bdb15e6010c3ab878f0396379404a811512c5025600681b9098232840498e29039637940df8d1d00aa000408e8ecd0a4e0254241808f17b62bcc3ab87ef0c863b4c06685b924ee3b442158d391a36501491741cb9d9a120c04780930a4e2f6c57987570fde190c0008ed301a2049c0da9267039513067668483011e024c2938bdb15e61d5c3f786431c52000476980d1038213046f28ed1024e06d42dc92768c873b340498e290906023c76981bd0c8619140808ebb194207ac266914d14621dac41491111db61ccc765841d081e2b42322c6431bca06f47668001001a024c71485870906023c5ed8af300861d5c4b1878f022b3aec20781b91d9616e47ff81a1022a35e2321c1bd1d9a000400680931c52161c385870d0906023c76980eb01a6190c5ed805f15e6463c3ad8ca1012a027404f8ebb0eee1afc75b8ed109e64272321c1bd1d9a000400680931c52161c241808f1da603ac0808ebb194213348a687670ed61e9c41491111db61ccc322458783ee07d47658fff1af113060e28642876754e46f240939d9a033406a80d31d7603446938ca1020e2f6c000870d0906023c76980eb099a024c6f2918f1a42070c1708d1d1cf604746c8842111b9024e06880d301aa349c650808f1da6133475d810717b6120c0498d20839716e42c3409380021c2c38680d305b20b74049400d8002023c76985711d9a0ecc5ed96470eae1d743af87fb0f061fbc3d38829222a3b3c2ca8d79001a57547658de52c9208040938d1d098238a40e585b90b9e161e93b8ed089834d5c44481bd24ce3b421d9cecd0ae20004241808f1da603ac0688101020e130475d8ca11c523b3c03d84cd0b16165476a8d7900c207d472c80691a3a3b6c02883b30eca1d9c84f88430f4e57542d5927f1bca15540de91af26fd0ece0478ed3229a46a40de81c105b20b746f28eb707664d7a260cecd0202) (q (ReplayFast.packedGroup 6 0x155c02682130002022407481211af2044489e87790f021ec43fd87f92aee3b3c7f79697098a10f400c821d270207348268e28843b19f418283a505960afc75b4121812a3b5c2208ca126ca53a42208ca1012a3b5c9b281cd1c52075c2e781bb0242144476682130002022407480bb1da63b54027821d098a137c19196eb0596337c68b8bee864712040028d1d0aae0134210842b087a3b3c3fa88231f1108762208ca1009e025476b85cf03760484288821301120004a9e84bf01ff0f3c678409581763b4c2208ca11daa001468e80ff043a073471481f901fa087c3d2909f2af635e41078ecd01fa07e410f87a910521e943be87a1011212640028d1d0002120489e88870016003c35f80950d1d087607f84411942126405d8ed3043a3b540028d1d23763b34af4855713a503fe2208ca1093202ec769821d1daa13dc0028d1d037a46ec2628ecd009a155c24080ff0a42208c3fa844481ff02ec76980ff1d7508765ed80f9043902ee2208ca10932000426d84531dae02ec0de91bb03572f6c10e80f781ee3aea05dc4c10ba200042208ca108a63b5c26d8ed50176393410391bb1c522f6c8608ecc817713042e480010882328426d85071ae602ec0569375004200940d98c69097902ee2608001088232842298ed709b6141c76a8089093207340d58e2903f202ec25e832317b603d410e43238cfa0c14027953d00760b64161823912d63adc15d94a9064502ee0028d1d084210ac7668ecf0aae11bc2bb80ba898300042208ca108a63b5c26d85071daa001468e8fef09763b3476784210203155c080445389b602242e782131b56317c01b80250c3e41e405783cf23d1110676a80051a3a000404584411c520714379800d1dae141c2298de50b9e084c6b98ecd0aae13046bc81110cd61314b898c588983173c28385f5037612fc1658b931645114e2208e290de63b5c0028d1d038a003476a8411042e02fc3be84c0817f1e9405f44419daa001468e844117b603b43ff84531bc91ffe2208bdb1daa2044767847d2b921d7442284990ffe3b5c0028d1d0b9e210c7fe8ecd0ae2155c2d54843893211043ff8ed70b9e20441068511001a06f47ea93652025204624c84410ffe3b5c5ed8ed5000a20446f285cf202e0642408c0ed000a3474229c1c308a5110622088110882001468e800d037a070c6f2820702fa0376802884324ce03740da4843a45240140448035004204a409385991a065a5a220cecd1d9e3b540be8d7908de3b3c21180051a3a15ec42192f3018e53d43c287f30881210e2ab9448904b55ec80895728de7001468e80451daa000407781f9038a4594006821f098a1e9476690b12ae61bcc76748118002143c9148a7f0a691ffe5ed80ed04391dde00084db0de7143c29746e381ea03bc5ed84d9a2423282247c0ed05b9087676a8ed1000a34745ed804109b23b4c24780730eae1fec76685572ae6087476746bf9da2144c3718eda8767001468e8209041e0ecc71444d99daa2f6c00085070a5e141c0028d1d0082000426284db09ae13646508ecd091201cc0a68757037a07140e187e70f0638a46f2957b05524dac6bc830508124cf48dc8ecb074a08141f2401782fa38a2006ced301e63b348c7914d17b61d9c3d3800d09023b540c481811c5249fc6bc400d9da63b3426680051a3a0114045800d1daa005c76786bf200a139c5834017a29a1d943fa84cd084610fa006d14d0eca1df40798557227a005c00646e982fa35e235fc58b1dae19143c28763229a3b32346d2410a2a458c3024645800a34742b8858f2cba35e2321c595200917de0028d1d1bca070c5ed8ecd231e3b4c283889a8beb4f2cb4981ba8be3001468e8d7903ea17c42628b868be335e42b9858780024524a6488fa8ae707d40028d1d038a559c84f87a51af913e60028d1d09b6120c65087650ece1d8c03d80ef213e1e9cb3d8de509f206047138d790ae2559a27cc0051a3a13e410985cf290615c42c68527aace35e227ccecf00ca001468e80011dae0a140fc82fd0ede53d41828d79041e35ca260c0051a3a06fc0898ed5227a3b32241c0051a3a131426d9235194102fe75d80051a3a044c0f98793034216e40008d7306463b6c2238ecb063602fc767842b2036496430c9198817f07cc03e80650a0602fa191c3231d76111c76544538f0e3b32208c21b000a1042223c0fb221d0d1eab9945d22790c9e088936685fb15dc2bf8b8b1da90b760c48bda859f591c8798888849f020427984c71fe1088e021965483d7344c0ad41e3ac3e3b5a0b1cedb061a3aea0aacfef0b2d0536ae480ed231504763d083270449025618280e880bb1fec3c18453002e058a001c1f901fa209400187a718420c9c75d400580ba025402e818717b60014766815503d6078c245811d258a053476c8ed30cee16ccaf741eb9d9a00042629255194213340478ed283c7017400285b3030e2f6c07a8ecd270e23747d084231d9d0746a6484c5087d055602e818717b63b340de81551da607448c78ca083a306f40e88de503e6061c07e8bdb2c8e074e3ae87a7043d055610d805d0002061c5ed80f503a637940f581e103c605543ab87ef04463fdc29685352ca23b5c2848ed11d9e1314aa24223a3261cc20aacecd00ba061c5ed804321de055403941eb83a63b3402e818717b6010c0de80050002) (ReplayFast.packedGroup 6 0x131c6608bdb1c661b7431980051a3a01340018ed1060a1ae476d85190db619f4b00406980063b4400b8ecf08521ff401fc7f3000a347402680031da2000401f81d11da500fe3f984c7087d005e10d9241270e00fc2c5851508c610b40128001000a005c2db89352bf61814056821319423404006403f8002001400b800309ce40ac2ef90172cc1005e2c585150a5e14d423192410d1a177cb7894150b6d000e00b800300d2078a001c003194200fc71480051a3a07140068ecd009a005c04984c509f22f6c962814c80d300fc71480031942001468e81c5001a141c00b8001200a19143c28763090614ba001c03f1c5202c476b81f900d2136c76980b109be137476680af037a000c04787572c8e2f6c85290b68007000c03640b180063b3cb0f8016815f00fc71480fd015e087a04ac06100be35e40c08bda800700fc714806909b63b4c0028d1d012a379403e81f3037e02dc00180b10112000418280e904323b2c05fc30b1d7502ee3498772816f13d403280fd227d025603484df09ba533c05880010112000c10980e90b9e499c9c0802101560ffc0d7400380d2136c7698ecd08da13d401f8e2901fa131476b85211046000c858809517b502c603484db1da63b3423684f5007e38a407e84c5000a347428884a91dae02bc0fc821f0a4206f40df881f1bca14049e58d7880d300fc7148ecd000a347400080931da603f403480e509e2144476b80af03f2087c0de81bf237602b46f28bdb0042591c0da87570b720312034c0931da600fc7148ecd002e001468e80b100d215c42c5858d1d9e35e427a846d22da4044ab3406980da01a45ed953d05b246ec0de80931da613d403280b1007e38a407e80051a3a31646f2908b00fa044c0f985e10c0a12fc10c8ecb212a3adc3498edb1d760c5c373901880d3024c76984f51d9a108c0328069016217ac01f8e2901fa001468e804d0932591c8de87570ff61e3c88a871718b2379403e811303e606fc43d81a122561d147e6853f067a183482040b1807e38a40498ed301fa3b3476b81f9015e087c11281bd23762f6c24280032dbd02be3d0808f00da3b343d2875b2c8e2f6c8588ed7012b0bf488a40699d9a11b4036403f80d2328401f850709b6226a01fced3012a01b400b803f09ea005c04a80b11d9a02bc5ed96470eae1e0c3ad80f900be00049b38ed718b231746f2830500fa07ec85a40b1800a3474088803e815f062400b40959d9a005c04787572c8e0b72047c5711d9a005c3fd8783222a3b3c2c586451dad01a600b818900d215c4045807b1d9a005c0028d1d00022f6c076808f0386379404a850f0856162c2c782a91dae35e418286450222080c80787710eba14148778edb26563b6204acbdb0ae23b3400b80051a3a3b3c9628c3f0eae1fec3c1916d018e0a14a7a8e24811f2f6c07680051a3a3b34026800d012a4b14047814c812b003403480051a3a3b3402680172dde162c2628ed70122471c3224069802e06240349005258901a600280171a3a01a46f281c303122f6c766804d029a13142fb406980f6005c0028d1d02fe35e40888c511dae080c0348d59060a401476782850afe123c3b84069802e05fc6bc8c511dae001468e81111d9a3b4c034806da00a3b3a034c46d09ea00669b3857f0f1a20148b640179d9a02540de80af0856143c03680191bca01a476b81ff000a3474089844119423b5489e87790f061e3cabd81a11af216e425d84db1da6421c00b409588823284036804f00d23b5c00c8de51daa001468e8001015a136caf48ed31d9a12042ab80950b5616b42b885790e3a35e461b817d037e38a204ac0051a3a044c420883f210a1e0c89e957b037e0252057c441194201b402780691dae3b540028d1d00023b3c2bb80af015a131426d8ed31d9a4454b259314815f01a476b8ed51d9e001468e80191bca044c0de83471d9901b60348ed7093206aa034c0051a3a11046508ed500da131426d8ed31d9a01a45ed96470eb21fcc98a8ecf0c860642034c06d0882328476684db1da6131476a80051a3a01a476793150fe21fd43fd88232aee3e2404ac0171af101a603684411942025405480051a3a3b54766855709b63b4c24095e909be00646f2842b015e271c7668ed51da61204262807d000a34740df8e2902fa35e403081fb0c624cac75d80691db502be03684411942025426e90ae812b1104650806d1d9a136c76984df098a000404a80ab037a02ec8708e28812b001468e8ed50aae0134240804f17b6591c3ac87f3088901b628880051a3a00646f281130882328476a80011d9a01b405880af2a7a06f40128bdb227a1e1c25d8779016e16e48aa406d800a3474766804d0a2200646f2811300fa11046508ed500020b640368025009e015c25d944517b639ec2dc867d00be1224a9c8e2918ba0c141618eb7047a0aec3da875b0e92591c2118ed30eee3b3a036cecd0a22001468e80191bca044c2208ca11daa000405681bd227a1de43c780bb1c52077c04a84bf0b72068405b81fb0a6601b205dc0051a3a3b5400c8de5022644f43be81f3210e3b4c05f8217082102561ec94b080db35e40be8bda8033110465080890002025476b85110b9e084c0748019037a499c0db8021006e049c05596eb00da345c900401981763b4c76a84411942025476b85110b9e3b3424080051a3a)))) (q (q (ReplayFast.packedGroup 6 0x4bbc761405f801638a410680031da213ecb2380f90eae1d7c8de87ef1052581c93b8cc10d6e16e4a388eda802f001468e8d790222000c7688ecf09f6000426280171da63b342658ca100be4b1400c94c91dad01a6026916d10022014807875f113a53d202fc0051a3a04440018ed109f6002c714804f237632040c481bd1bca3b540fd846f0af644f402e8778802f000c43f8ed080173b34005808f19423b4c0018ed1059e01a2005cecd001607e40018ed1000a347400b806d1941005e04980b9001607e40018ed1000a347400b8ecf0dc6302c04a909f00bd005e00b80930172000c768800b09fa07e4040800100ee163c3228d79201e018405780ca812b02e40028d1d1d9a013400581f900063b443718c0b21621d6c0399575018a2f6a03bcfe9085a009401b850909c64524270873103ae56048f880aa802f005c04980031da23b34212800b000a34746f285bb24e61e4c3cc909f10260ae426284392a722f6c0c08d790b0e575200bc0051a3a3b34026800b00063b4400b8de5022606fc2dd80bf026d01b62658b86802f024c05c80031da23b3421280051a3a013400584fd03f2020400080170a5a14d426285091d9e019437190b5213e1fd421e805fa58a060417e8526802f3b340018ed1000a347400b80e5041e35e408880b7194202bc0028d1d022202e40018ed1001613f40fc85eb01021dc42b8857f1d9e4b6c2344017812602e40028d1d1d9a01340018ed1001613f40fc8081002e01dc04a8ca1015e01b45ed805f216a1d6c84f807321de4b1476c85090c8a11a4058c6770b6d02be07a8068812b024c05c8ecd00063b4400584fd03f202040028d1d01de132c04a80ae80ef3b340018ed1000a347400089350f5606d481e8021021e02b403b401780da06f404980b9000a3474766804d00063b4400584fd03f202040008bdb00be03d400b90b5258a1df484f8645229204ec7f494ad06ae41ec413406d8126448403640938172000c7688ecd001613f40fc821b0102001468e80011daa155c0498bdb018e379404280ed0b7202c410793cb037611641e68b0d08de121c7678ed90a1203a425a9137234217d2076ced501f620fc0028d1d00063b440058ecd018e379427e8557084a000405881211fbe16ac42a846f101a03b2090c20f0bd6000c2b8857724863b3c2848fe908d210b4927939f1e1e315207dc0031da23b3400584fd084a00043fd87ef2ae603b624f82771d9d031e08981bf0b7644f405fd11b24e502e600080bf0ae202e45ed80c52bc63b3a062c2fd001502e603780bf0ae23b3400180010172122c9628ed90a1211a401f86490a623b6c274956b062e0c4476586551d6d02e603780bf0ae20c140028ecd0016086c00080b91d9e14247f4803301d2031c0c540b9800a347402680b900e61d5c28080c4818f000c768820f2b0a0eca05fc0bf018b35e475d800106160c1c1868ecb1d6e3b6c043912e817f001468e9567017e2f6c2b984d8817f403c3ae80b9000a3474766804d000201bc03990ef258a3b642848535007f1bc40b14017801607e40028d1d008203d40e980728017086c76b801700063b4400584fb1d9e13cc76984ff1db600fc76a80051a3a3b342ab80b1042e16547f48b030e5200dc9788ed9161e0e2c0ba40b1800a086c0c74077816e328201fced5000a3b342438ed9160616540c7400b9d9a02c476d80171daa002c4478bdb1dae11bc2438ecf1db244845818ca10ae216542b98d78801700fc76581f700063b4404080051a3a002c5ed804101ea02fc063400b81623b6c01f8ecb002e3b5c10d800500021b8c00580772e1203b440e400b802e3b5476b80031da2001468e8061001635e407d8ed31d9a155c26380c481f7019476780611af2165476a80051a3a3fa476692f10aae250a076c217031d01de01f8ecb03ee000c76880810002202c3d080ed00ee3282076c1f7000a34740e284471d7502c60588ecc818f017c8409654816300fc765831703ee005c76a80031da202040028d1d0aae024c5ed80b1001602dc26c40c580063b4421280051a3a013421e87f10fee1fbc3bf849f026e16e40de81bf2796379205bc4cb0cd502c60018ed10102005c76a803f1d9607dc18b809317b6001468e9121194203bc26580afac9e1dba049c05f091203d48408222807f005c10d8005032a001468e80171daa3b342ab8ed700063b44000803f1db6400468b8ca1010a132c33581131bc900fe76b8219000200fc2858d2d00063b4475b867f1d9a000475d91331cf6491c3dc881322a6128a01fc0171daa3b5c0028d1d00023b4c0478ca10106345c76d803f17b6010465386e71d7500fe04784d8802f3b5c00b803f0126023c26c8b9c812700fc76b80031da2005c76784fb00ca02040028d1d0002142c2978535098a3b3496284711c5e3b643788ebb1db603ec186876f0ec648d426c403f807e3b5a047c0051a3a0714006403f8dc600fa034d12117b500fe034850b00063b4400b8ecf09f610a4766803f0f461e143ac80051a3a01340328081000201cc5ed8e2f0ede0c140c08d790222429c047808301d20dcc1098ecb1bca0f8485f408f80d2001468e8ecd009a000c76880171d9e10a401f875900e62f6c036c1810be23282034c0031da2005c76784fb08523b3401f88210eb201a422a8065043602047698af301fa) (ReplayFast.packedGroup 6 0x286c057809705920b9c9f54097a7262aec057808f143625949f5809707ba02c204bcb43012e2a440358a57072e0cec0478a1b197629fc0cf8b3d04a6236a057cb43012e2a440358a57072e023c50d8965167e3c4c2a386b1015e2aec9f58a7f167a18240588869121102c69fa8235045a3692057c0971686151c1f7808f14360f4499193c30e6e02bc2ff85c52596106c11a881c815f02bc04b8b430a8e0fbc39b93c30a3236744e240af812e2d0c2a389d71389025e9c980971576023c1f48a1a812f023c50d83a527d22d04049c6ad07a20fcc71092d51e2e53cc9fa820d1bb23a92047c09327d6025c03b8ae70e4a197c393808f2c5a2aec02d809316820cbc0678a57067a503412c87cd0f5e1efc9c183f319c25854b6882b105560ba436a89d30e5a01bc135808b175e2204a5791b902fe357c0ed40978126025c52093ea812f2a4404780931682025c52b832f072a504412c8d410f9a2cf43d787bf0c32534ca30826b05661edc14e90050569023e04993eb167e024c5a0807715ce023c02d962d157643346998a56811f2a4404b8a57167e024c5a0807715ce0b641978395282209642688d411a661f340458b3d1576435c04787bf27862bdc1e383ef12b2274c109873717f624fca3f94290f2a2ca433a85c526f61abc745409780ee033c573409380ee2b9c049866929e61a843628abb15220d04b1b8613168601ac1ce8a5729a2326c3e34093967e478c5a1806b14ae09641d08093067a431c3e387db14fe542c59e83dd0c124afca8c4093a3c62d0c7898b3f00ee2b9c55d83c707de41dc59e860901265b445484093968601dc57383ef20ee2cf4388806b14ae0e8412c941129f2102c81d89d70f9a2cdc433857d0c79023e03b8ae705b22aec86b844c80ef1bfc20491e3272501a62c995c680bf291457f8b6914562b2c6838a6e80975b1cb3988ce807f58b45224019850e5a2c00c803f187a0a64759403f854e0a6c5ea40199e8e300c1508e9a802f071c661400d948a230404485471eda25dc4c8849b12c1002e5378395154d00167de87348003005c5ed800d00063b4404080051a3a0004766800b0ae2012c76b84fd0032122c24484851db23b54769858f0a1235e429a8111040600fc034404b8016005c00680050b2a162c0c8400b8032017c769800d0096118c21684691d9a005c5ed800b1c520014000848b09123b6476a96ef0a6a40f40584019800a347400b8bdb0032000c76880771d9a10940028d1d002e2f6c020855c80ef017c769800d000209da02fc0031da23b34212801717b603e4242838680973b3400b8bdb001a000c7688509059e3b4a00bc00b1c5206240058e290dd23b547668001215a39ec26c80051a3a155c0018ed1084a01342658443000a347408880610aae000c7688425009a02043f887f70e8a1dfc12a8138801b002c714801702fa002c71480171d9e2f6c006847d02fe3b52006c0051a3a00340018ed11d9e55d4402875f003303dc983400d801638a400b82091d9e000c00280010ae2003400c8ed50aee3b5c11b804b1da6142c7fe921d0e4e1b5c61b8d6100be05ac6a796d12972390a02fc00b1c52082400180051a3a0004ae38175248600846f291d1038602b4650404b9d9e006476a8017001638a40be8bdb08fa15dc76b857100bd00660058e2902fe005a006c00b1c52005c0bf8ecf1daa15dc76b801917b615c47678ed508fa002c7148017041201dcae381bd001638a476794b9001a3284041804b1da6017e02f8ecc80ef3b543938b328097100c691400d801638a40018ed11d9e10a427d8001001a57242858ffd0eae34bc2dc87330fde3b242524019801638a40be80179d9e002c7148d790032005c2bd81891da9005e00c8d791d9e005c76b800b1c52001468e81891daa209476640179d9e000c7688d79002e01dc3c2880d1d8616e43c587eb0ec61e440058e2900020834025881d1d6e023c05b87331d96024c6f281b52702008401b83c71ac5024e187840903f645ea047c1bd0126023c6f24093837a002c71480051a3a07346508ebb008a03c4048408f801638a41068001103a3adc0028d1d022245d4360404b9d9e000c768842909f635e400b808f08b601dc3c2880d094219f43c587eb210a1d8c00c80051a3a0444032800b1c5202040008edb1d921af48568e7b00961d1c11c80af1bca07ec05c80b7037a04d48768257074a025c16a8093194102e638f84091d960f941d296bd05a902de0058e29041a000411b40af80ca000c7688081000a3474088842900961d1c11c800b1c52083427d880d094219f476185b9000202547658201015e08dc0028d1d009642143b1800b1c5206f40e681351942095c04b40af88120f941d28231036d02561dc8a3a80ef000c7688ecf1af2005c21484fb0032001468e811100ca002c7148081000253d43ea93672baa59240f883711dae379476590ad1cf6012c03b84a1101e1d2411c823d1d6e45ac91d8d2f06360ee491c84150bfa06dc2ce809385e6438203bc001010a345c001867d00ed023e0028d1d0222000c768842909f600043fe8801101a403c25093672baa592433e8ed71bca3b2c0428d1700ef3b248b583b9160901a607b87708033001468e8bdb0082005c6bc811100063b44767842909f6002c7148ecd258a00640348ed70ae2017c7698ffd0b72)) (q (ReplayFast.packedGroup 6 0x1b449c280b684ab27c40f680131466151c535825514d2095e53f944a84ab1c5439e860914da1aa46bb966d04ea294403b8fa714cd08dea2588e31ad108762d0871d033e3134a2c420380b656dc53e839f146506b603581ad154e1ab453f8b6504e6055c0004143856e016c865884f195a1f1a005c05b001502c65158aa703e20e546a08b6501622b2c699829302863a62100d4d9038359cc6794143a7ce02c4013814327ce02c456581f1067a009c10081c107a6107a0e0d3e70e6e0f740588acb03e20cf4013820100d627a45538b6b14562b2c0f8800b065e09642688e37038242ea100c5eb15ee08c4116823513d236dc07486d916a217f439b8b5b07ba1da20c8c7cb2821050e399841d2dda08d436c4135846a4c32078cbfb2cc902c6b1693e680e303c48a340138026016c53b806f1472033c1cc8aac80df004c02d839514ed004e09a8acb133a04d4565807129fa2acc53f8ac50cca1c44391888b106e224440487af111a20b40588077121e24440098abf0b6e24ac22888b12052324c21b843b0222080c03782af092e0ac4184826f09ee3222037c15d025a01bc0c84013826a29fc5628013026a2b2c03894fd156629fc56286650e221c8c446882d00ee244c0a18a390ab226ec1d896451e2e03a410087c10ac10806354807100ee2acc4898439156e39ac518414380d604d68f180b100e201dc55985bf155a033c51c928d043a2afc09685a30a764d4a058c23704a6050c51c80b104021aa47f1819f026a2b2a11bcac9028628e4058825304b227fc7f1819f15961d0412a41438162094c48980cf04b6050c5659691046d080612c89fe816326ec0588acb0e4a080412ac21f1559080633c85be816301c403b94fd04b63c4c2ac8a3880e339f4565807104a6298a038c071050a02c46768aac816339f412a4071816228e473e8acb156608041428257158a27fc038832b065e2ab45648285122635a2038c67100b61c44391888d20d627fca0683390e0a1c0c1af888b106e224443387af06e2244415582b104d609c40389071157e114483386390b0a1414101904a84af39f412b8aca850b39f45658ab30ce2080453b8715073a1c8c446906b050a2b1430881db04a602c4a0e8a38816339f405842859cfa004e565801304b628e2100c2011cfa2b2a100c5a11566169c55f820104af1cf453f8ac884030804627819f0e3a2b14142825704be004c51c42858a8200dc576816d0e1e2f5cac542578a8208f4489836d133108f61aa81530ad508069a2872f2da25c9a058c0cf04ad004e12b8013047a2b22009cacb0cce29dc1398715072a528448789110812004ca2f837f040202c44ff94110f9a1ebc43394d3065a0c941f287e9050a032c56386bb2e3902c65658a7704e652841ca87150cce004ca2f83dd0161004e3aa87c9112a094c39180130b423134a7e428594ee09de1398633072a288c00040b1922602c212bcaad04ab1cfc565423d8e7a2b2a11bc5bf1559087e10f8726844b0f447a2913a843f4a3455f85a10b6a1c9455980cf00ee197c9c3821f158a20c44048867043a19e45648661158e1a8c30994b31abe32bc5e18ab6843f168403b853b0ab604b410ec21d019e28e49c38ac5043e29dcb728223872a09cc000421f87e608769468abf0e4e2acc2da8077019e28e49c38ac508a2087402d929f137604cc7d08d3c843b033c51c8a77072a2b14139820f88260002026c045009a2dea104cb09156228346998a4683ff39b47318473178107ee19e8a7883e301ac53741e381ae3904b2f41dba0de067a0e9c4c5033d0746070909a839b145492f41c58d9a354c2ff8d64835f0a3448a41ab8afe39620d0c7391ffe1c3a0b5ce15198e393a09cc13920f646620b1c8f52005056655a8b25142a293c0aac6092a3104e609c9198829b18243418638827728643f64139885e18ba093c5030c6e4ada087c9cd156a293c8618b1481f7066456740079e9e38547278f071e46001c66840e18d56177c98892c112160384a118dd081c3177c07080fb0d563824960810f0272474a087c5df01c203ec35593111c124b0496e890b20f65bacb4e810f0c4619cc33c8a59148a151c9be8b650e9a000e1398002821f043c0938c2e821f090c08741399d2e13b2070c90b0bbe1aac96e931101c2239c2a395ff0cf22d94522874d04e6000413e861720dd04d633c863081c304d486286ab0bbe13ac960931101f6474c317952909520384b75813901a60b445f5413982b24cdc37c41358bbe1aac294852b2a9620540ac86f10e6d049e39986f682431c94522410fa71a0b4207dc5df079645a207cc84b0fbe2b6205bc6d115ee02dc74c40f787de3512078c613188a09741329669097200ea055d3ef01564fc468a40ed9e2e1aac37c8dcb0e6d031e37c87371b6214a46b040c582121bea05fd633073502e6190838e816f1a8c5e88cb5193a25fcae985911b4d006e02684270e8e006c94e860f0f0a11446628584811f2f4c0aa4077811e01dc573408f816e023a057d5af0001023e05c80af15220e5454880bf29f2023c50d8b77000102fe04b86750e4a025a05cc0c501722f3c05f8b40818b2f3c5a080970cf2023c50d86ad15222b9c1cc95b129f258cc00040bf812e023c50d86ad234502e65738a9126fa0e64a7c8000816f023c6768a1a815f033c52b4097811e) (q (ReplayFast.packedGroup 6 0xa5c1398b0106560e6214bc0cf00023afc14b82a31cfe2f7c8568181030e034c06887c520be101a1ccc3991e350da61ea80cf06fe098c3589107104d06860c583690e1a1c2c0d0436986d2062c1a490fa86db01ac8da83490296418439380cf031244841b643a996360cbc501437f80d61c945008fdb20110db61eb836c86f709cc545437986660cac514436d83de079436f85e118ad0d7e8f1806a868f0d0c609434186ca209a19ac77517b10c8e13983218732000218bc0d501b61b4c002431180b63de2187c031003e09a2183d64507623c5c0744305989a067a17ec3d120d90b9633481ec83ff11fc0ff42dd82a205044c08d35184d01c6961807083a3074476e42d583ee111a01fc06b007d0b3e1ca8d40857f0e7c68342bba6fa22e215cc61906f101367cd8b348083010402642b582165322158c61116b90abe54c871a80d3085c03442ad84220eda155cd9b27010aa63868788854300e421a42518e1609420bbc54b02ed04c60988658853b04cc29e81991b7a503cb4142938de209be4998734845716d490e415f954e09cc5b2415d92aa19e4339815f00162a9c0ae8b6482bf29fc4aa826f02be1c44b2d86b1014e08acb5e83dd053a094c15082a9293e2a1c1598292845709bc0af87112cb64af435880a72d7a0f7414e825305420aa41158a871212004a150c9af2b660cec3e4945e853b09bc0af965b224622a415989af13de0a82149c3dd283a1f1c3ed914f053909be4aa865f014e057cb2d96bd07ba09bc14980772b4e1f1c1398e0485270cec53182530f9209cca2f426f87ba2a1c06483ef25c6298c0098a9d044b094c861415f84de596c95e86b1014e0a4c0af913b2672143415589e3260a089403b83351cae3c5444d895f1b1a04244724225a276057c982825315420cec4f183590f9e20cc99c92bd0d623ed45a58b8f0d9e275c1c282d70a560892155c29302be44ec286965b257a1ac405388a9253e094c1ee83ef0026431c3e387db229e0acca4f8d6085272a8438a8b170526278c154c65f2cb60f4405392c10bca22a494f807704a60fbc2d482a78b12004a149cb170cbe029c550833b2cb603249718b5714c6094c1ac87c72d7a1f6c1ee83ef1a1e004a064ca9300ed029e0538a6d14fe0a4c07b8a6f14d20324b2d8257046e28cc0aec27302b90a86009864707520dea064c0f714de08dc12b80a714da1ab4471851f033e34c445089552d7a097431184cf0d8e0322149c23704ae0f4479d80f728b229bc53487110cce0a4c519965b0e46222c3e996bd07ba0dec14ec3ef00250a4e150823684df4df47e7912282bb5af4b72800081ef029c8f18a6c814f095c11b826f14d61a9c05387e101ee29a430c8ced26321b440098647217903de11b825719da1cf45378257146609bc5358237251a297c13987190c66288c053883d10620f445258dbf08a20a4c5e58caf2c72299c4d180770a7e4ef445885850ab617ac0ae812d0e6a03dc71d83612cc23412149c6dd14a214b466c8eea814f0a4c12b826f14d608dc14e8caf13462f2c53392f910ce1a9c6768a330c264e1c07b80a714d2288c0098e3b1496198c38c8273033205a41298de7054e37ac7f584d7174e1a5c23986b50c7d0a9e33188670f5e11b4242863f0dce0ab214ec23704ae09bc53586dd270e29a452886a71496336429682a719c224bc5198a23053a01da153ca5119b2292c11b825704de29ac07b938714d2198c30992f91036202435383d111c60a9c2ee807719f210e457d84d50932022c34b86d51b0e034418182650aa2153c4c785db0bf2297c9de8fc4854f08dc12b92f91cfa17a2137c23704de0a86676825684df09bc149c73d14dd09be392826f046e0a4c67c8a5100ee28cc36e867514d209f45258cd90a5a0a7613984391dcd0a4e11b826f00ee095c5e58a670a7a28cc525866f270e29a430486b70e3225f4142d62d002509be12b82370d620f44137913914a109be11b86b104ae0f44b028a67093608dc3588a3326aa1f5c53442579d5629b48f193e484ab1bc42774237846e184c525823702d2095411b86a31d5e095411b907b1a2227c40cb8a6d065e29a40018a6f11c609bc51982731d7e114412b426f80b61c9c5b9891484af4a3452f4237846e0956001938714dd08de12a89f1032e29b41978a6b14d21824331823700260adc987886110de21d4129885d0f8650cc1728a330116016c72f8e8e846f08dcb168a3e84ab065c5368a6b000629bc35b938714d108de0cb93a6843b1c5c4de41978006478c537400384d6095c534819727c6512c36282e729e63a547e780031465065e38e93e504de095c5348a6b0c123c4c135825513461c444f8873d14da08dc525821d0e462234448819710ce2b044eb8a332132297a11bc26f1e2629ac13582551346095c53487110e3a27c411b8197111a1c8c2d0971b116508de525825504ae29a438e8ac11502275c519907b26fa516452f85b708ce09cc9a7419790da1f743048711002608dc32382b7075a220c3438197033214e424c91d114cd09be47189f104ae29a412a89a314a2067c535873d14da1c749f2940b011a1aa46b48a3326fa3bc483d827327fa329424d8a4b1946299c21c80772c0a177461d8543078e5602135c05b2cb5095638e873d14da09ac9f2823704a909ae38e82e7075e067c6bb93e4816f) (ReplayFast.packedGroup 6 0x1ccc920859500864034618931b178e13cc647854d17463b945de40439156064c10d824f02ce403c3ae829100e6010c75e8e031e4e08fc77d429197ea2f645d4823f17d9093e6ca8b971b1e0e1c6c9421b9156086c1488063051a0c245cd8b9f049e2e82148cd7b1b022e546bf80431821086e0b3878d108e16aa0c9c8ab0a9a064c14683090436059c3c58751066e0a442408c17081e2eda148cbf1183608fc5d6421b973612045d041eb83be0c1c53f86a907623c5cb22801d1cd607ac23292290072009430a84e70c5e028413441eb83be35a478b81df03d60ec4735821b0cf24484133cc8f00b60f8a12fca5d143a2af40aa8b468437077c78b83b11cd60c1c3548a3104360e0412f421b83be3c5c1d88e6b2c8a086a0acc15916c9097e00e94f318b624da10dc6a91e2e0074a8e84ef09ce1cbc97088f506965c1417f41eb83be3c5c1d881e79cd648920efc1e703be1c941e141e7a57a0fcc0ef86a9003a0c3c315870b2409077e0ef86a903ce0fcc9c188a3223e13aa0f3c1df22fe59f402d929b0cf22414961801d127a23ac4bb891d132225a415f829d11a254bc45e41df83be19e41e18679003a4af4187819f1319077e06686a91e29072e04480831b660f8c4a041bfa98634d401d824128cd001618b8d65000a1b546db41a183be4a420cdc2712125061665c82fe82df56bc17d414f81a643aa0a5c0632b95051e2d19402828712f4b7d413f865e24fa086d6e5082d03f638e945101fa0432055c5e317ba0bc43578151245e02aa07ec0fd04b6151c0ae8ab8821b04342d38a1101fa04347e485a1060a094c12d80a7072e1c4c4d88ab914fe3754304903b0aea102a086c0fd0a8e096c2d08f13152e029c5a68397060a094ca0397010f9a057453f966d0f5e206c50f8b111baa276c304903b0a724e9459683bd294503f607e812d04b61cfc05389b115723f2cb6e83f32d7a58b46ea80130c12050c4658d6881fb23142d0921d195103d61e592a907fa47ac9fc821313661cda035d0cb002501a66a986f8803b01ac393801d030e0a8c0358727019e00740c3806920be16cc1504069868e0054905401d80d201ac9c3801d006a440470f401d80d23aa40358727019e0d7c0b785b3270e3e841a1805b02960614392835701ea21f412f817b2202417c1c491b9003a1ccc07e83a907c614b428688a302c20a2a07ec9151a562fcc43d8e00803b01a40358727270e21f40bd90650686097c880838916fe1cbc0a5905f23721c94311870f0c4e05bc75480cf06be16cc7d0805b030a086c0df873517c204341f1801d09ca0b6c1d480fd2c1a502c0208c8b1e4a380477b8f1d03362de207ac06b0e4e01a49c3920b232a05ec39686350c5d01a60c2821b00d61c940a780f5069204fc0c5836b00d2454207ac14f0296033c07a80e701ca5134a0085fd0a3206d42038e9507920d148048147204503d603587270b664e1c7d0814f019e0dfc0a5818506be033c97f882703422fdc6ae83a91e323c6c5f98f1f084603d446e84c5099a502c65b41a18a5a5aec7fb8105094e1814b588d12829f033c1bf87350342072c0359009221633d41a283c9027e053c39385b30e4a2c0c35a814b037e033c73e835f04c6189c0f58d6d04be23bc39884210e1e0aa42f48539079e131407581e71aba0ea478c88dd17e5079e0678263025a197c2d08bf70a3601dc2ad88310ea61bb419783791409072e0d080cf06fe0d0403580cf06fe1c940d081cb06ce188c035835f019e441407280d7034204fc0a78725029639f41b3938704c6189c0f5828b25c22ffa0d0c739030a086c067905f18da062a0a5c185043601ac39385b307ae31ec8da814b06da06820c2c26700d6061439380cf18f60dfc1b683d70b660d7c9c381e71f4214b45fb4267830a31ec1b6814b00d652ec1eb81bd019e1c941af8d5d03ce098c313852d07521cc400e8e371e322fcc0ef918f196d0616067818518fe06fa0c2c29700b60c8403582670e4e0a8c0c280cf06fe0a42133c32100d61c9c067829700b60dfc2d9872506be4e1c3138fa104ce0d941b78bf70e621cd429696bb0bbe520a133c06b0e4e16cc9c38fa10e4a188c133825f0642033c14b805b06fe0d7c191806b20be1c9c06785b306be062c4a6836921f60df431283490aa10dbe97f862304ce05ec0c2813f06c62fdc4018bb30e1e5aec451892d23f23614a4181b506de2e945dc8bb10cae2efa1b7c28d1c5611cc9b0436980d61c9c06785b30e4a0d7c39a910516065aec4a6432398463a0a190c06b0e4e033c14b805b0b66061c82f82a3054342b402980cd01a6034406a8dcd00d61c9c2d98725019e3724581835f270e188c5fc82a11ca90a8e1b7836b0e5a488214bc06b0e4e033c2d9835f07063e8414b8e47176a39240c3846d1c9614b489989a506d50a5e0c48c2307c506fe03587250cea0a5c63d805b00d61c9c1af8b1b019e16cc3928fa102de0a8c19089bf15e224ec58084511e3639240df818702f6302443e82991d3d06fe63d834300b6482c69e825f04ce188c43e81bf0aa24f2c706432186422d8c2288b4e86430de478d42a382fe061443e920a852f0d7c03580cf06fe0da49c3829713f228241918a2c852f0d7c03587270b66033c9c38fa106fe2a949c380cf163616cc14b82a308a209cc1908af085474e1c5b14297819e))))) (q (q (q (ReplayFast.packedGroup 6 0x475c156803502521a4416b40a3a89a0254054809d014656fc7f18739055a1f62051c095005a02a49ee8734812b00b4054809d00fa01ec03f80950426086463e8c7527ba1cda04ac0a9005a027403e807b1fc60254288946b2b26181401b814118ae016c63b409598fa41e49288797006a1c3c04a860520ea0074051409580f6020403f8cb101ce146428a861d01fe25ea016d3ab013a01ec040802d00fe32c416282c918fa02540d282c101520704a3f8dbb0b66505a0e0c07b010201fc65882c5059231f404a81a507b201e4b3781d51a9a51fa016c0a9005a513a0b6c07b00fe016c65540ff99ba09ec65240a987b205b204ec3d902da027400e81c101520f6403e808100fe028c2f2962329620bcca278df6814701f40408971002601dc07b91dd209221ca04ec1c1013a028c05483d900f201f4040807f255203fc100944f1bee0bb46f082b11c0e3f3c1418de88403027405183d92766319445b82f30bfa0f041ff80e881ff480c16483530782100407f41c183b20f640dfc6850e6106b6903887282ef05dc4c58971251a25b429f807d0102033c2e080f710a21f94439828482ef007403e807b131603dc0bb88b5035a23241e886852c0a01dc946813323da25b44a7879d105e051a0d6c01d01ee05dc45a87270b42096473e818d80fa01ec03b813323da4f1c3ce417787a605b63428d3682a303f4098c5a10c59040e00e80a680d701ac053408f9a0227a201cd69b08c9003601c81bf001900e683a800d0262023c01c8ac327cd00e600686a7038e58e4b02803925860544098800d011e050435381c72c0a58e40818ad4828300740e04103820600340e386a7258658e4b028039062e023c09884bb0076470c74a801d0a821ccc34881230401040e00681c725862754002408f801a071cb1c800d0d4e588c2d88541011e17742b3408f801a0b243538947144238f4200873318c2023c5be400da0ea003204dcb6304e62a92006c131001a151c46681850135003682e898d0b6200340a0856f26e2071c2a08151020605b42cc860302ee36da0b6c1c702e205b401d81771b6e03a422e859682ef0ffc1608266820716c400681410ade040c9b880d5097e05dc0a0815102da00ec0e386b11ada07cc17f92d90b2a4ed20bbc5410b62166c00681410ade4dc406a84bf01a6040c0c2801d0262159c6cb872b2c0605dc23083b504fa36ec39b8e570de2077a0c2c1c727860fbc2fc94431fae04d46db4103801a16c404181410ade06140568103261a020c2d8800d028215bc9b88185015a035425f818d006e2bb46b5418d8d62020c2d881410ade06140568105026200ec0f98e5708c206b433d418581060546012899882831504a0c400d838e15043588c95013604c42d88cfd1886050404186b1038e15042b78c85001a06120a0c6b1038e0bfa006c5410262050400e824706aa1c3c0a8823d0c46003204dc541160a1ac480a96030d62071c79d91bb010616c4098854119323dd417d809b048e08f40b68141031908f62d88541007608f479442679ac631bc1e0424fa1d20c0a0efca4516ca36cc5298223151900e601c86a70c42077a11fc2350009077e16381de8437525c58241859ce20fb20b9ce81179212144a4413182624b640b985b11b9d04c6946870b0d6218a49cc81312af216c4021867b08c234d40668dda8263061467681c71e760d2c09896231b725c1464c41858e564d12098c185069a0d3c10d8131011200ec215957882630614353870b0d3a021c6428c4f0696417416e928d026218a210dc1511909077e34c97190d3906fe35396228263010c33d81310da25bf20c9c359014d061696c81730b620ae2093c2570133431c00940738bf238fc48f404394fe3c5c0b3807316be010c0f58127086207cc39c85f90e6e077c78b8a7f02ce01cc04c8193060e1aa41d8801d244a188ca6181bf036a338c02b805313d62d4c2e395790bd24b0411a83da824f02640c98f1714fe059c039804303d61aa400e83f307fa316c96092250df2188c39983f10bd215048b08e5c81333c5c53f816700e6026433c922481333c5c53f8167024e077c0218173123e59140f58f1714fe059c039819316be12fc0f98307244a188c0c29121013206fc1f98266830b00740c981df060e3c5c53f816700e605cc5af818504364de4aed421b8d523c5c0ef8a7f02ce01cc37c9225076259141148b52830b1aa40e38cf9013a06120f9c6152a49064e0b986a91e2e29fc0b388df0c5d059e13d92812a51049e1a583fd28cd01ce0b981df03d6010c039838d05ce0c1c08581090d521c34385834f11e218bc3788737067e458452a84771b22062a039c3070216041408480eb14fe1aa478b86dd0ae2016c94480730cfa450430983811e165c1c362876d23ae4584000805b06e2059c0938e011c6e3c6c6c58f2503e618dc7c2412787460a341848bab1722302460a807d024d059e1d183e71eba245403d830d051a2e440938c0880e727ac67c8d4f1971010e0ef830714fe1aa4b22801d08ca307401c80250c2a4674478862f069609a40e380430de230ac34b8c40808700740ef8a7f2c8a119401c80250d5218543178269038e4c8c8ce834b01260ec416c88f10cf23c5c13d803703d6307418380eb0dba1be45af95f12c064484693809d036639142f4903f0aaa1194210857106e2) (ReplayFast.packedGroup 6 0x3d3c10292e502960dc405740a5a242061c668926b03ba350a051c0a72942064a04fc6a31d2a170c398409da0f63bc40a140959536088c5324093803a385a040c01d04d60074005802f803a080ca0087390e4e00bc2d98e3080fb01f41ce839503e101f602d9663001500be03e80931b8200bc03c8235045a027404a8fa1010102760c4872700fd020603c807d045a37040178235012a024c02d80811aba1cdc209816517ed020603c807d045a370401782351b4900be02d802f0066035c06d817508c601e4066801f1fe6036402d803104f2036c017808100fa0074118967902b614d46ae83771712229c46a813311e5024e040801d0e4a29146e085b728a2024c0428087118259dc711891281271c9400e8a4500fa08b411a8093012b2bdc67480e8812700743928a451b82447c52187390bfa00743928a4500fa08d40408dc10b6e1cdc0e293c501863572040c07d00b6007473e92a30bba060c5228235045a020439b86d92b520e6a040c22d046a4a8c03fc737038a1b6433d407d883a01e600e8202809f142c457402d836e06d401082668023264c7b1400f801e1cfc040804f1262003c38e807d04b63c4c00888e712f61c4453187230b42514431680788023013c040800f00fa3c4c498819f04b60044049897511d235dc9a888bb0b4200b4182896680fb094c040893100fa01fc00e80a7275e0a12040c00f04b60202049c09300222612049c093003a0254040c00f073a020204ac01d00f324c403e807f02ba065c464807904b24ebc0094093801e0e2c02d804f126253ccb6e82f701fa42cc4bd4081801e016c1d088d2809f24c4008962d009d01ee47a81d080f3003c38e82e50d524b741e3808100fe0fbc33489d712b203f403c89570b6e01ec39c8c591e2101ee35486692dea27aa03cc00f033e502c2188ef122860eec1218b6d0b8a148a027c88d009e01e448d8093012a235c3de807b00fe489c45f409584b6003a03cc00f04b622343ee8873014d013e00e886d0fba020403f80790c0e184c343804e80f31f7403e807f00f2234c09788d680f31f74439906b001e23b4a03825303b5013e5358873122d004639e800f82ee24c4008800f119100463a08011003a013c12c88e8809f478c4c54011803a23844c5804f1cfa1c9c2d0818c801f262c73e801d014e013c4c5800f00f2016c0088077026600b40d6890c80f3013c007817700ee00b403c8929072623da03cc07d00f647b4016879d11ee1f2cad3402d80fa020403d884880234a3407a400f801e262c00e80f6801f262c007804f02ee01f403d8931005a1f3c3cf91ed00ee00440e4402d87264e74ad3801100ed003e016800f002623f41e592a923d60ff41a58e6527f201e42e680f10582086c57783890ca236ea03cd2a90b8a4fe2027c00f116900b600788b5005a262c027807d003a029c00881ad20b2016c47e404f80fa01ec00e80a70f3601da016c98b001e05dc03e807b115a007446c88730fc61e7c8f681c9124e0046096822a801f262c0bb809512e2003c027809d005a01f404088c911fa03dc3428885002201da027c00f005a07b404f804f077201e4349873680f3016c040807b1996003c0278685079a5292027c05b00fa0204707805b00fa01ec63b80a5001e0d2c9708b55012a00b40f6809f0d2a29642a982cd00f200ec051804f2bf1029600783cd03524aa2051c00f012a016c051807d010201ec7078ccb034a1b92051c02d001e07b404f82cd00f20d2c9708695296633ea04fc819001d0276830800e812b003c3428c64802347740c8884a801f00b40de80b5018202f403c807d00fe007404a944d0022003c39c8735017637f404e8b710d361bac6e9809f098616e408a85f2813f01f403f86c51bda24c446483311309027602d807d00fe37ba007c011012a00b403e807f013a003c39b8df1013e0294051409f80fe01f46f895bf0d12027a051c01d0d3601f403f95bf2d96027e8708dd31bda103c498400f802200b404a809d2b7e513400e80790432003c05185f9289e4f04801809f07f259ca051c07d00fe00440168095013a56fc00786c31bf21ccc6ff8219289a007403c86050bc2028cacd809f09be01a46f686e71309028e5f0807d00fe1c3c05180a580b637ba051c07f00fa37fcb39952d1bc64e8c4bd95ad0c6e37d2007c095005a004404e873300fe01f46ff800f01461a1434c40a380fa01fc30c862112f656b46fa863729d6378a007c09d2b7e51340de800f017a01e403e807f0bf237cc34290e10d3238f46e986210bce449c05284db02c207846fc812b19fe421c2c68dfa813b513403e807b12fe397c34a86930e6e0864ae68d2d2742172c04f860518e6320c2c8895c8023025401680111cbe1a4c39a873722d65732008c095013a51340de80b500f601fc05185cf18b2084c0dd8c5724a233ac3ec857118c6046c2f391270022073c6439567213e1e9493f40a38e725594108816d080d02560168095013a020403e807f1bee00b40519031048637844bf80a91bd1028e016807d010201fc39b80a31bee25fc18e8de904863784054c2831c0d028e0168095013b075c0ec81be812b020403d807f196231f472f80950e721cdc3cb868b179a1d0a04ac07b010201fc6588c7d2476016c665402d810201ec03f809d015200b404a80a3196231f439c87352aca)) (q (ReplayFast.packedGroup 6 0x74011802106aa1aa44978011249a4b64178826f0df1044e13580ff854e08da008c011003a196c47a82e70c264b0c65986c7075e439453d84bb01fe0b2c6b34011822604541738613002219a46a58cb2822b1b14b1b85b68023007443186c52c6e0b9c53f8fcf148a000432d95ad022a2d94a288010822b1b14b1b945105ce29fc4318fcf003a205c00086c50c263c8439d828d181d044e00e865b11ea4b0c36282e72282565c18d8d6682030fd4a4940ff803a0b9c49b926d2dea0f6a07cd07b1de2154a07ac0f32c5a29fca5340f3820618440ed80f1111a41ac129805b013103c607980430716016c078873f15d61c4c7e5872281e7529c078c38b00b603c49a88131157103c61c5805b29e65b7402180fd13e61c8a077c00d296d037e9c982d912d24fac1c280d301be19a453840dfa7d6007452e82d9168e00b455e847b01be1f7c3f087cb10d603bc1f99411152903be39b90770d6a52445b240df803a297419e8969070a034406996452a1658f41ee8dc10dc22cea016c3c7278625641f78ae303da3f5c30181b513ba00b206ecae320b5003e007914a81b3003c89f40d7801e424a065c00f12a5030e00780ca8183037c13d4095812a2d9205ec7db208a066456691e481774df40b740b58c665b9404a40af84b23cf2048c133254a0d7200dc01b020500be67c81691475006e1d0801a80170e84005401b80b60e7c1ca800b14fa0e5402d928d152e39f41ab801b251a00bc1f787250cf24e1c6ab865f0e4e16841ca805b29422a9403b877b092a2a2c6bb8bcb135e28f44fb400b86ae002a036c259027d006e135801b0e4e002a00dc091015e02a433c85b50cbe1684053800f1aba4e1c946840900da016c03b877b152e50d455088ff11f21c5c01784131f420fdc1f783dd043e528405a85eb0bda17bc39a86b522121834305860915460f3c1b080eb0176161405e80f9105e531482993fb022e006a05ec19d08ae3d241388e2c8177003c38b8839107a20ec416886701f25314629819d0876066a05ac7171162409c41c84390fba2a2c8648d77033226ba057c7250153016c052c09104d62a9a048c395014d01b60368395020501b602d8a9c8073591400e8e851f4a00e47cb4065a33631c416b405d8d9e1bda02ad3390d5257c437b4051911a41ac051404f8826088a024c69b0975011e34984e6807b3a3cab682df1d2100268908cd1007a034c06880eb0212041c7b98f23008e013c0c3817900120b641708cd51d4e460c8ef4009801e393c6d181f500c2334402481bd02d649ec06e85b91eda13cc26480090f4620843b7933f06521492004c80d0ec6127c004970e809307d48d580491eb5013e01e8075008e041c727810901a64484668926b1a86013c0f491c50eca1df484f80511b46063c0889567026e15c42aa824a80a333446a191c50ece1e9c7b981811ef256d40fc8f7d0c863d6c2408dd6808f3d9c01e81091ee613d40838e4f1e4603ac069912100ea011c7bc847500a205e46d1857b063207d402e811c80a3393c7918cd11a86013c0f491c50ece1dac3d3882904420ccc87a4047801e00f403a81091ee613d403281071c9e3c8c07580d3224233440c081871b46350c0fa80471efa013c05291c5081e1d847a7880b0e660c347bf404f9e46334416c82e119aa3a9c121826920be49b2023c1f5035500f68908cd11fe642b40288ea71eb6350c0278f7d007a3d9c0578765008e3de40c48e4f1a3e3c8a023c423020100f60278f7d1fe6014401e8021215a448402a80471eb6350c7bc855719a201b40be8da32af61e144069085228a385410381b501ba16e47b684cb084a13f424f406d9eb6350c7bc855719a2393c0f481f9170e46ac03684c503a60b647b68fef0e5224d44ec4055809e3df47f980511a863d6c0128023224233440c081891b460af472781e900aa118c8028fe901523db47b98be71c29015607785711cb1011e7f990ad004a011c23281a32bd9013e7f990ad004a024485691211fe6007c010802500a202d402794bb1a863d6c75380551ee602ec7bc818923ce07942f3947d2756084c39690790b9e13b205dc5a10aae11bc22c8a4904b24c1450740b59a863d6c66881bd03d2070c0c4817d041a38547bc8da3036606d493385b9126a17147b684cb016a3d9c237857b100d02d610681890e5205f428a915729ce03a42fd81a328360fac0d39532809f3fcc8568025009e02467b3904729cd013e7f980511a863d6c01e8021003e008c8908cd1084601547b9804f1c9e03bc0488e15042606d493385b91eda13ec2658cc9093d0246007912119a23fcc011801f1eb601446a180551ee6013c72780ef084642b4753803d022602d47bc818123ce368c26292fd01220dc43b081fd04763d3caf98000816b16842ab846f0e5219ac0e989cc809f062415a8f790ade577a023cff300a2350c7ad9121037a011c70a81e5022606240be8f7908b2368c89e87790f0657542b8872928a1011e0de80e71fe601446a18f5b215a3a9c00f8023224233440548f6700aa3dcc02785071efa3db426580af0eca011c79140afa162427cab98f7903020c9c6d140559eb6108c7f9803d22423344266914d08da0152054c00f09e2039c7ad8cd10a1e145c28a85091eda3dfc7be8f7317c61094079914d0ec21f9c3f784a10cfa377c16b83b9074a) (q (ReplayFast.packedGroup 6 0x4c6097812b00b619cc33c819f16ca1ac4a9494510b6e53ac7d08169298e4484b508ad2825f010c095c67319f209f40959121104d04ae3588cf902d25a8417c830307961be425a82d6815b3dd4af88023015a093a08bc01d01b20572080c88d20d6026206ccced00550316a3694328187180c6d48e84817f006c82840318d5200c453f802b017d023e6a986f680af226c58886f711ca1ad402b405f83ee0a3c227805f066a0c4c06c405f83ee0c2c16a87a70185015e4d389cb133e006c1398717067650743e687c710ce1f4c32040318d5200c2025c0a716d228ac89280128063007431886290e12576a015d1e3011e3c5c02180190d520074a288a7f00be00ac095805700620314098862325023bc483d870f1642154c08080d5002214ac81a804a82030064021812b00be04c4311870f003a41ec778855314fe3c5c9408b2104a61aa402b8011022e397c7d0805b0df20404097413180860064a28805700b6047a018c01d00620c3c13d87ac80af4614890802b00be004408b8e5f00860064a2886a9018a035408480570c2a188ca8e88c3033e28aa02bc6a90056031408480d5224204ac00e804300320044387862f1ad241ec07c951d2a1a015a095c01d0e1a1c2c09595db196504ae0218a7f0e1a0064a288f172bb22c2a062cf171ae100ae0218a7f0032514478b80d1080a1ce42ff820d042e39841c8802b0e1602d43d68113298102d68568cb280bf1aa405a950500be101464f405f82561aa40128f1701d2031400e81170262017c12986a90dee54140218a7f1f420064a28805b00222b5c0978b111e261c4c07f405f8022007408b95ff033e017a098cd69025702d400e801f019a0c3c7f98286822f010c008801d03da2b0403d967d27f20ff41fd87371aa61b340dc80e100ad02d635483bf14fe39da047c043003216da02bc01d009629fc016801900221aa47d092110b6e514404780b5033e3c4c2a381152bb63ec47dc8c391e2e015c21492cd01d23e8c67780eb0996237205ac6a9009600640168a7f1f4216dc78a86fb0212241c58e408f81a23c52025ca7f005a006400886a9003a19e47d08a450b6e5144025852f00d217fc39c8405042a151c6d08b651eee02d2025c019005a19e42db8a7f1f42004435480d301a2012c12986232502477c0478101022e04ac69b412f8d6a19740ac412b96ca4a04a2885b7003a29147d08229032a07845a98ad2822f007400c86a90966065444d8aaa8203006433c9451003a291432f80110a8e03c4446906b020203fc1a593f907fa1c3c2e685c6811f007483d825328a2291432f953d0866014c899812f0d6a34d41c483fd011e03c4446906b01fe0406380835914c1023ea2885b7148a2d940ac825f13be0132025c0d3003219e4a2885b714fe0044a94819f04f60b44025953d22dd012ea2885b7003a2914a63402d8d52010c2a4917f1b82360c19f8e4514fe1b3c10887b301d2101ca88941903620a04477802d0c4601d4413402d80ea02fa00cc011004200640218547011e2634354802d29f600b402595291b19023e2d792988097006490985b1003100b600c8541003a091c83d8998803300b4354804b1e2a033400c810112690066354804b0df600b478a81090dee1b2c35a808f109a1c2400c408f8d52012c00e95051de2103401086fb005a3c54084810501a20334012889b1cae118c00886290e12185c0a28d6d0226296c0da872f191e2b6c61a940900bd012e206802d00420044354801d0ce629141778a850252012c48082930df2371c36789eb191e045c122812b185a54f4b90812f185a54f46d9838d1a9e05e40dd8459049a023c64580fd199e265a095c30f025654f45b9812f8a8e077a095ca4507c5045e00e8a4504d2014c1f1404b8d5219cc01082ef003a00440168a85025210340cf862f2a52045c08e829300962c7208ed2a31351012e37c8f8d009654f40c088df03bd045e38489ed245e159c2b5872f04a224646c641019cae363430b8628804b1b34012402d989e178c354802d09ca2f942958101207a27b482741018a521c242a196710de228ba016c01d12ae0084008807b07b627b42a1969d232e543a012cfb30de90086354892f0022007401092a30bba150c49a92dd1ca223d472989a9048e3242010c01100421b3401680250086009c08085410d52044c31795290c2a2662089c059022904066428025822600743548021004a1bc431886cd0022040401681e32a1e0fdc08b8d5b0c521c2430b951b252215b2012c0210d9a044c4638025046a4a42025c1730b020a0c5c6402582260fcc53f80210d9a00443548101005a078c1fb92250cf20abc32f801d2a1e012c0948117125e38ec960933d023a0092094c5452259009688c82532816009400d808e823b044c35483f314fe00843668011005a078c9128679055e197c0ab801d1b1a54a412980250036046e0af8000822f39ac81641139b5a1072016c02d1b3900869c28020804b03f4089402180424e0c01381010d521cdc39a83f7037235c2010c0212706009c53f80110d52007439a854102c61be409c81f3022a00943174115803a4e5a012c617133100869c18027004600944cc8011003a008439a81630e6e00949c180272c6e040453f81670d5224bc23381b906e61bec816862319ca067c5b2801b1b6604ec0004021a706) (ReplayFast.packedGroup 6 0x15a4034407f95be03e4934407d80fa07b405b86130d461c74172867b0c5101f61f7873727860f1c02a871d055640744ac8c05016e124a039c005079e12ac171405f803a1a6c26140578e6e36c46b040558e3a015402b85b700ae0bdc571833f1b820fdc039805f0bbe35dc66d861125a5017e02f819e80e756247228073131e193ca88405f803a1a6c28984bd130e193435186d12a22124414a891e80af007402b82f715c60cfc57085f91c7e017c0cf8987052a544202fcd7701b9015e02b807d00be09d438e808f07de249439c85ff026a01fa047c0fd0cbe015400e808f022e00ac001c00300ee09ac03786470ab2266c4e4889313b5023e02a865f01fa00740499351111a023c7db4091803a03f40284057812201f402f871d00ae3624526867a8123045c0084057a5861c746b48056811f20b438e970127d63ed4a25407d80aa1c74a288f13011e045c38e801d00fa3de2047c31100be09d402a801d006201c6b31873d28963edc1cb80c9163501a6789801d0dfa03fa02fc6a31e2603f4357819f0c4e0c4435484b71ef1017638e802b00af03d433d405594c617746698a7b0a860452028c9ab003a01449a840478e2e2652020c025022e205c2a380f1033e223412980708067009401c8069000e005c99c86b125b6010c39c9197197239dc5b2801f07ba10149ec808f1d6200cc0848105260a580c1298cd7021e2d44228828e8067005c912401f808200e4003801f019a3fcc01980db08d6033400b95b90e122544329848d0a5e241490a4039822e001c96d8039022e151c03480172672239c13e811a80834b6c003c017004a1ac402a800705fe4b0400b86b117061bea003c0170d6218c400380170d621bdc39986fb0a160bd4397805d008210c49ed85ff1d59010600b86b10df6142c0238611267239dc0e38091119e045c30a86070e121bdc39983d9206e0bd4129872f004a0b648db94c912662d1407581090bb246e4b08839100ae30640ff81f7051223945ba804103ba017c4dc83df1359001e00b86b10dee1ccc08b83d90df640dc17a802500aa02144608081000d024600b870b2b7100e62a3803880d3045c52240258796005c99c81170d6201746e28aef0a8e01a4023870b0c2a1844a8996b9004a1bdc0488739080234a491281e71ab6041418182ff19c648ec0908099290a046a04cc13d0bd102461e5951315de1ac400b805d26722fa43998605244a079c0068b830bd20c0c1328d5080d3011c577870b00d224e497b40698d62005c1e5870b2a261bdc30a87090e66248c0d88ce32609011eadc80178cf2011c0348dc5002e19cc9be8263022e151c522811a80d319e408b801704c629141298069008e151c078888d00e341ac0934069808e19e43398b65022e005c1318a4504a6197c358803900863e849f28c8f27fe18245a8871708a2004c034833d0f9a1f1c3a7880910ce14ec29f821d0c7a01dc5ad86b5245e10cc37c85a10a3606bc24b4039948a00e2023c047012201c467b40918122011c08b86b105ce196c362843105863f845af94750a5e101c39a8043013e06e2048c01705d60b9a034c099014d011e0348047079602443649200808f01a400b86b101860bb40238e9515ba1be2023c6f1008d030e03480170c46089c8af903909ba43c2048cfe3002e01a429b86230d621cbc916901f05ea1b1c257825524c101a60488679022e005c1318a4504a601a4078888d20d6049c6e28068812301a46e28091002e098c05340918cf22b2c33c8117002e098c5228253218e1f1c3398b6500d23f8c311825d04ca1ac45b4860900862d4438b8091105614fc5ad40918bbe4154aa58d350aa101a633c8117002e098c522867326fa0004034854702bd01a60488069022e19cc39f8af880d3045c00b8069012219e41318a4504a6197c38880510e461cfc0778fca81233f8c00b8537022e098c034867326fa19e4522800104a62d944b780a10186024419d81fa8187005c961897280d33f8c03492c30c3501a6034833901c20f2c00b867326fa19e408b8263148a00047f182530a8e2d944b780a112ae024611189b52a66024454a40a184e628d2034c3cb002e19cc33c811704c629147f195130c36151c01cd37d0235005e00b82610d62005c1e59147023a19e43398117148a33e4659866d0e16371431d80c324a63cec01c854728a25a845698b64802f03b401c8679023a030c62680ed002e514408b801d148a19cc15d954c807319e408e80c3189a005ca288117003a29147f18673014244845e280e304fe531a00bc0c3023a19cc35881c70072005c18080a100d1030e08e86790d62047c0e38301002e028465987090c9e030c034d1a100d103b608e867903d603b408fcc910b6d03b608e80ed0d6204ac397811f224213ba08fc11d0cf207ac6269451022e0074522811e81db1bc468480ec825704740f58c4d1e2e2cac49b806521b5047633c8673022e04ac097811d07b2422426985b71f420a4c0988c8f00b639e2098d12119850476097812b003a19cc33c819f16ca197c08b811d1e2e1cdc6e28fa122821ad45a8871704ae2c740098b6908a20cf4304814d22120acc29c82f92bb244843a5411d82560ff409786730d6204c4a7d846700b633e40b48cb3005e04743848293026e04e488c82fa8273061c0e58d8c826f159c2b5872f07d9)))) (q (q (ReplayFast.packedGroup 6 0x1bca5080f100961c643839629015e0cb4192803d0815037608f80f301ea037c1398fa1023616dca288eec812700740138039020609640784091803a009c01c8a7f023e291400080a104b2019611180dc809b114402040439fc606f4026801d27ce260c0489393000614f401380d90126043401c80431e2e10140328054803f007cb214093803e024a048c01f0121028600f80a08097007c0254095803e025206fc01f01bd00ce00f80328163007c0584127803e057a090c01f03e1047e00f8b64823b007c4fa411b803e2ce208bc01f17f9045600f83aa8227007c475410f803e240a086c01f1319041e00f8b508203007c54640ff803e294a07ec01f166903e600f89e881ef007c54140f5803e2a52079c01f143903c600f8a2a81df007c5b540ed803e2a9a070c01f14f1037600f89fa81b3007c5b440c98d5e53ea061c01516e502e62a18002815b02b45168333140d02b6195832f160102ae52d8114814709d4001409f8ba6000a04ec66f0081026621c8040812741dc39c873716ca17ac35a8e6681230eac3568d36811f3d647aa85bb1c15022e616804080ff03a4696943080fb05a436d40738e562682038c74115d501a67fa80aa80cf30946df40518bbe000e033801b000601a454e400380a2000c1e98069270e0434000827316ad01a60338ce10005019e57a8ae923c60146001805116b5017e01381ec80bb1474020400380ba478c0018af50e7e2d6a02ecb590e822bd4001c05d00062d6a02ec01d014e0104946805d2c5a016c02f89e100262d2409989c12ab90176001805d16b5017e73e807680bb39f49468041003a03dc4f08a9d00ee2d2419d8133028e20d43e8801b06b5013e0848ff680530424014404988f201060208049270e2c5a024c0410c66007407b8049009e2a1a024c04100ba478c58d801d01ee1c9c6ae8633009258b4676938325aa0fcc67080131422272419782591a66534458c87cd0c261b543df8e39175e0ba4ae1817f02f6022c680405d8082478ca3d404980921cb439592c128f5012635880490b4a1cb4395804100ba4b043518b1b1512284c1679387163d017602480cf0d4629aa024c04100ba0124067872b19a6029c36e8d5d1a662842024c041009201768f18b1a80931694067872d0e564c8c35780492c5a29d451b89fd156226dc04684d080931cb439593230cfa07b40094041963a010464b802b163a01740244041963a010464b405d804e31aa02bc0270071010608b8c8e803f015c38e800327ce012438e801d0056010c78b8017000e010400f8739080a079a02bc71d0006009c9f3405180061c749f38051004e012202ac6ad07b22b946b8405180a21c7400193e701e22234835805b003a3714a978d47024d0146001871d00564f9a024c0030a8d00f635d8b80804f004400b8b8e800b58b43938189270e1c9c0bf800507e64e0c05c8bae800b08c411a938723aa01440738d9907a254ac1fa911f01024a34393803d1e5a104c15a924123c6001400e8049013a2fdcb4e802680a34e1c8ea803d1cfa08d4118872523c6082c0028dbb01d210542fe85e90e62189c024c413104d00f639a9387000a478c1458517289a035439c87250e4e0624ab292d504fe059420a801d007a1cc43138826807b1cac11880ad2a56006c5fb80279b66082458d40219d1e00f40338cb6800b0d849c18e950e6e1cd4a2683ef082a027c02440038042000c1e8800504a604c2002c0511e26001402b80270006045c00e89ab02024d42028c003022e282a002c003022e2ae402892c30042000c1e88005020e107a028c02100060f44098802100ae000c669825d19724484b01402f8c4612ca010c02100ae000c1e88051033e00bc86d405180060f44028841e809300740244051800609741e886b1170a00841fb83f500ae334c02881a104662eecb0189c313a232e2028cf1300ae000c1298027022e015400e805080ab0084001825d07a21ac45c283f700ae009c00e85a100ba184c11f8055197a1c3c7ff8ef906a90156309800319a601542f4823500e501762d0800304ca09741e886b1170a0fdc1fa8057004e03f451d82ff1a4e0734300872080af015c1f780551b5a4c2a02bc3ef00064a7c0c2402787e60086b5e80038042000c01383f327061abc3254027800601f4010802700be017401896450de2015a02ec0211aee000c627805c80bf008403e806900aa01fc02f902d011e00740108f131aee01c2047c05500fa01a403f805f00421abc2728003004e0e14359929080ff00840018d77003a3c4cb22933b0a2640b4038405d803a3c4c038400380d203f403e80211aee0074789807f1922023c001805d1a15023e308808f004235dc034807f192201f400e8f1301fa000a047c06900aa00ac047407f80d200846bb807f05e2044c2b180aa80ff094c03e80691e260154049809100fe188c018409380fa01a402a80f301b2023e1ba8e4080d3184c01080b700221c7434f40218a3e015403e802100d2036400d8f13033e094c00e80a7002601dc05187cf1066023c06489e11132273a047c01d014e2c4c14e89c880d3008403e819f04a6024c25b808e8043015403e819f1a96007483d8ad504a600840498099135601a204cc5a101fa1504089856a812701540cf807d1a96007483d8ad504a6016c0a8806880ff0074778807e811f) (q (ReplayFast.packedGroup 6 0x1a428f8077000e1c9c2d093870072266c5148a27144a04cc00d860900564c24aae89f70f8e4b54023803d143d00e6001851f000e0034b16801300d24e1c72f833d00ee1c9c2d0803913ca2d9c5b08133059e006c12c8aa32612386c96a803d169900e6006962d002601a428f8077000e033c15b803913ce04cc00d82591a4a5a7c743406ba24252fa034c0cf014d019e02e8a2880af50bc29640118022023a02acff7247e00c2025c7250005007e13f827d01c600d40ba4017a70e000a008ca9f0162022a006ce7d0005002e39380038022000c0058017001a007c2f193311aee03dcb6482f1019224146c8856300d1007e00680030bc64cc405b80178006001c00686af0d3e178c17e870901564282005c45f00070484068800b012e0e9400b8357001a03e400f806b053a1f1c3e780510fb620cc00181070a7651442ad4017801a35dc0084003807a005c001401980a21abc309808702d2024427682ed22bd005e65f8738801b001c07780110096334c068801d014e0cf400c80d901fa005c08f86b70c12003403b8055020e015c24d853d0b7a03ac2f592d501d9015e358801d014e0364051803d003e4b5401580ec80ab334c35b8609001a01dc358801d014e0cf429d8717008e21943e3886f256a02a4051955d01f1003600688cd00ae041c34080f8802f03f4008804b19a61ac4068801d014e0cf41e8801901b202a400b800d119a015c08380f9093614fc0cc8dc30b820acc42582fb0f96387200bc0fd00ee005c003852d022e02642db94511f39005e025801107a2034400e80a719a603f403b96d10152006406c80071b5e14b408b8099002e007c02f849b01423e6200bc33d074a00742af8945007a015400b85a10b320a544bc404b80320364068801d014e00e40784019803a02a4008804b0d4e03441d280670da258548e180190282565a033c04b07a25b4408f801d014e09dc076404b8022040c08680f10c261a8c05b811f0096028c03680670172015c6338d6f017901b607880fd01f2023400f80b28097004408180f101a201b4083800d01be03ec07c8ce1009501b60088103016e047c07880fd01a214fc03680f919c202f616780ec80db03c405e87bb00d902ce00e86130d4602cc6ee40d181c2004a033c00d1cae01ec0338128815f0144998408b9eca38342dd8f5e8093022c60380491ea5022e05a80af1811005e02a9462801b32149a280f30a821cac3978565001a005c61994fb0e16185c045837d1b19022ea898998802f003408c872f0e5603cc02c80170c521c2cb208d6c802f179402b872f021e040407f800d0bca04642b285e300ae41d400b81790a5a05c404595cf1892165400d80d0821f188c0899075000e19ea006c5650e5641d46e7862f0c52001c006810f0cf6044e0798541214652cc123836306a9043e39785e500ae1cac2b28dcf0c5e040408780cf2a35043e83a8010820300d41a890250486307cae740ff82a6546a07bcef12d9103d67ab8c0d01623d82079ce7d000e16c431693e681d718249df92c6819341ec06440e1ac5a004206ec0d51731034629681171ed63dc42dd8e10818f142c5cc4091810e01446008091013e00d4ae140658da6019439a400380aa00f4001404188960102062c44f008102fe2248040816b11b402040b188e60102057c485008102962dc8552814316e425f40958b7241e2001c5d50005024e2eb80028123176400140878962000a040c5d1000501fe2e5800280f712e4001406f895a000a032c5fd000501862e7800280bf178400140578bba000a02ac5490005012e36e80b08087001c6dd403f810e01fa01cc01b1a6500b6003828a801f0184007402b8036216a013c01b151d00961a7812480332aa45574011a7ce001e0038011004a017a008d1e30096001c021802b0021001e8f18041003600e400880070096009453f801d023e009c00c807b292a5b6413f802d012a3e842db94512abd001e8f180390022001c1ff8a7f02ce00fc03240078e72450402a80390022001c00e87370dde4cdc02b80d12da6083403784b3016a062a037c0250031015e02a8039280229fc30280570e1a55fc946803914fe0204032c1270001015e01c8011292a00941e291df2a520b4202ac003009600e40088025000e29fc04293cb17f6084c0da927b006a00dc1a991412006525439b957f0e1e0b446a991e30122188c07580d901023a8474e8d19074e3a1c6ba849d1e05012e01c962d002100e6012802a8067010400d83e280630f8c0204025802e001e3928b8f0062000c012801100b6007401580070e720f740198039022500ce0128011171e00ac00e80070e72101478b86a927ae079c02a8032807310646848913044a0452018c6a9004a0044b6c801d20661bec8f1802b000e134c01987390a56177c2cf82a4804b00745c78025006100468f18a7f0826007402b8011003a29fc08f80390142006c000403981b229fc08f803900c900f62fc80028073006c53f811f0c1200e4355803d021e038415f815501ee1ad4063403d94fe047c38c94110f9a1f1c43387d3006202fc32f80c4807329fc08f801d007203fc080822314fe104a01cca7f0d52423c00e80270072010400c8e5f14fe047c06e8439007a028408e8eb8807b007401380390062010453f801901ba10e4049865f023e036430480a501da) (ReplayFast.packedGroup 5 0x11c02180870006031a000c00b004e002400181870312001c89081e5001a034c084827f001e006c000802327563fe4023872d1a1a316439c402380460dec597402380ba026a006d12103ca38648569121001a039c017802307b201cc0f7402380460082017cc291ff10086296800f003600e40108a16804705a4169400d83ca02140748535001e0c5400d800d03de0f6401c8a17007e0082006c05f17325592004c00b004e005c00380090036003404d8000801b007413e800d004500260058003000e007400b8009030e5c542338045001e14b4357802f029e09fa017c01d073600bc413404580360122004c01b013a011400b800b0006168400e80230012000400780a700ee56cc7d08d3d016a3ebc3bd4045802e04b400d801d004600040538077026656ca004c01b000e00140c580290011008e13f827d01a60114011938e805300a402787348073006c02e8067009a00e41958f18809b026403b4005800a308a023c00516e101160028db880830014882403d800a0f6a001c5b3000500e60028afc802b090402c94b30181003e0028079001e00540e68f60802b00e400780d5215a30340588f56801f000c00585b3002e11a407a8003001616cc00a801708d23d8400080630302061c89081891b3e34fc666829f1c963c7c088804503ea0c2401e800f017e0104065403d801606046cf81891c96061c69f9121199a00e402980150002007411c826905b209b48e4400f81ae031400740158072002c00b8003002a16cc94080e708d200c201ccf1f0006001401c938723c63a8c14d8283053200f47b98001181a02b4124804d1ec100f600193871d460a0c14c8001181a4a24ab04039800600e400585b323c62d3a01cc003001616cc0028070804f16d40014019816a34f2009c01101250036011803502b50016001851f0032001494689da800b000c28f801900d2006c9c389e3000a1a8c2b88dbf009a003474f8259004e266c00083d119da02ea006c0030a3e0034b168013003600640348077270e278c02687170a76001430986a3067a1c9c2d082531d5e0d6400087c72b6620dc2c192d48033000c006807700d204cc39385a1003658b4009955d0f9e20cc2ad85391896147c14e8005013200e49c3816919da1a8c30980191d5e2a2c1118b2e8073000c006807700d204cc39385a1003658b4009955d0f9e20cc2ad85390f8e1f6c28f829d000a0cf43928007019e05a435186130032576c83d852d217a4cac018402b80ca015a002c00300560f4428f801b000a4e1c67684172dca56cc0004005800600ac1e8800d2c5a004c0348077053a02bc002841e8057000c006962d0026))) (q (ReplayFast.packedGroup 4 0x444a006c01700160604000802907fa101400186352242007c39a800f215a0374006400f8016009c0038169188e18bc72f8020801b007c39a91210016012c006800f030e00640c481810006001c000805b23b6030c1c6847700de31640358022803f002c0c080010c6a0094003912100960034007818700320624014840307fa101402d801d00564de41c6834d003e035403a86db007605a423b95db095e4dcc03d9603012a58fc011401fa24200041fe90ad003d00ae00391db248a01f2014c00b0006012c000805b0e6e2c0c00b8029006206041c7953f20e64402014c7390016000c003814f2d76031c00480428033000402d80191a75009601a800114e653ac01240138002016c01891350a5a35cc2f3809f012a004a010c6af0041004e000805b0025008e6458c78803f002c01380070c5e05a462386af1476008200dc001063e4a049bc4015800218d46c8801526f10006003800b0006008c0008017003600cc011804b0002007cb5d95c702ea048c3878623104d007e00b801f0001008e00081810015006e2338469006e03940ba400d800e00a2004c0070a5a014435280870055000600b8001000e006c296800f0046083a000c0070012179c000801b003a3f8c35780c9001a551c018400da756179c00596bb1f66010429a805701a6) (q (ReplayFast.packedGroup 3 0x2b74037807f00c200f40f2814902f634d4b46401180a2000420183fd236e0be403f919a800b000402d800d0062003c0828004801f005c000805b001a00c4014800b0006001c15280552aa50016014800d002e00140258623000e000402d80310a5a1abc20192811c3e0ff420280131fc6003c0d98b7f212e2b7474a80090e660042009c00108064a0470f800b003a41ec00c817b0029001600084032502387c02d803107fa1014003800b02fe0014117801b0025006600083fd0016000c013801d0316458405280510e6213b401e808103c9003e0258623000e14b40058003004e0074a988ce31fc6580c0ad8d49000a) (ReplayFast.packedGroup 2 0xe000402d80030106022406680db094e14d46d9895a8007002c0018005002e3e82002c00100521014005800300b600340188017001e03540028009018e05a40164009800a000402d800d0062003c082810b01aa005c003852d00520ff40048051005a004400986af09d9004e000800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36105 : (runProg 6 (evenMask 217) (s36105,get4 s36105 0) p36105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h76 h84 h88 h92 h98 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),Z5233,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),(R Z6837 u88 88),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2444 127),(R (R Z7343 u88 88) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z5439,Z969,Z969⟩,⟨Z1829,Z6928,Z1829,Z1829⟩,⟨(R (R Z2740 u54 54) u61 61),Z7495,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,Z5644,Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z7058 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7639 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4660 u48 48) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,Z6733,Z1378,Z1378⟩,⟨Z2209,Z7222,Z2209,Z2209⟩,⟨Z3420,(R Z7769 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z781 u12 12) u48 48),(R (R Z5285 u48 48) u112 112),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1659,(R Z6856 u98 98),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z7388,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,(R Z3927 u100 100),Z289,Z289⟩,⟨(R u20 Z986 20),(R (R Z5489 u48 48) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1894,(R Z6961 u92 92),Z1894,Z1894⟩,⟨(R u126 Z2800 126),(R Z7525 u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4423 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5699 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u48 48),Z7105,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z3090 64),(R (R Z7693 u88 88) u92 92),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z621,Z4942,Z621,Z621⟩,⟨(R u20 Z1409 20),Z6759,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2242,(R Z7253 u92 92),Z2242,Z2242⟩,⟨Z3469,(R Z7811 u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z5348,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u50 50),Z6885,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2639,(R Z7442 u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z310 7),Z4204,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1051,(R (R Z5559 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1922,(R Z6990 u88 88),Z1922,Z1922⟩,⟨(R Z2850 u63 63),(R Z7582 u88 88),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4472 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),(R (R Z5771 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),(R Z7133 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7726 u88 88),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z654,Z4986,Z654,Z654⟩,⟨(R Z1497 u125 125),Z6791,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7274,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3533,Z7845,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z5385,Z907,Z907⟩,⟨Z1805,Z6902,Z1805,Z1805⟩,⟨Z2672,(R Z7465 u98 98),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4287 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5601 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1965,Z7018,Z1965,Z1965⟩,⟨Z2885,Z7601,Z2885,Z2885⟩⟩,⟨⟨(R Z514 u12 12),Z4548,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1319,(R (R Z5843 u48 48) u112 112),Z1319,Z1319⟩,⟨(R (R Z2162 u46 46) u58 58),Z7183,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,(R Z7749 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z695,(R (R Z5029 u48 48) u112 112),Z695,Z695⟩,⟨Z1558,Z6812,Z1558,Z1558⟩,⟨(R u126 Z2384 126),Z7314,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z5244,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z6841 u92 92),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z7353 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z974 20),(R Z5450 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1833,(R Z6935 u88 88),Z1833,Z1833⟩,⟨Z2748,Z7505,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z367 71),(R Z4376 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5659 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z7064,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7668,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4666 u48 48) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6740 u98 98),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2219,Z7237,Z2219,Z2219⟩,⟨Z3427,Z7780,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),(R (R Z5295 u48 48) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),(R Z6861 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),(R Z7413 u92 92),(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩⟩,⟨⟨Z293,Z4065,Z293,Z293⟩,⟨(R u20 Z990 20),Z5501,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1899,(R Z6971 u88 88),Z1899,Z1899⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7530 u92 92),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4439,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,(R (R Z5710 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2059,Z7117,Z2059,Z2059⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7698 u88 88),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z631,Z4955,Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6768 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z7258,Z2256,Z2256⟩,⟨Z3475,Z7822,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z5353 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z6889,Z1766,Z1766⟩,⟨Z2645,(R Z7446 u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4227 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,(R (R Z5569 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1928,(R Z6994 u92 92),Z1928,Z1928⟩,⟨Z2855,(R Z7587 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z477 76),(R Z4484 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R (R Z5789 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z7147 u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R Z7734 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4995 u48 48) u100 100) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z6798 u98 98),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2330,Z7283,Z2330,Z2330⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z911 u84 84),(R (R Z5398 u48 48) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1816 u100 100),Z6910,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2676 20),Z7470,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4303,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5612,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1973 u98 98),Z7027,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2897,(R Z7608 u98 98),Z2897,Z2897⟩⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5848 u48 48) u112 112),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2185 u122 122),Z7195,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3378,(R Z7753 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z701,(R (R Z5040 u48 48) u112 112),Z701,Z701⟩,⟨Z1580,Z6816,Z1580,Z1580⟩,⟨(R Z2396 u112 112),Z7326,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1616 64),(R Z6845 u92 92),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7357 u92 92),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨(R u20 Z978 20),(R (R Z5466 u48 48) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1837,Z6941,Z1837,Z1837⟩,⟨Z2758,(R (R Z7512 u88 88) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4395 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5673 u48 48) u100 100) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z7075,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7674,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4716,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1393 u123 123),Z6748,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2226,(R Z7241 u88 88),Z2226,Z2226⟩,⟨Z3443,(R Z7798 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z796 76),Z5317,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),Z6870,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),Z7421,(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩⟩,⟨⟨Z297,(R Z4074 u100 100),Z297,Z297⟩,⟨(R u20 Z996 20),(R Z5521 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1905,Z6976,Z1905,Z1905⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7562,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z457,(R (R Z4443 u48 48) u112 112),Z457,Z457⟩,⟨Z1197,(R (R Z5734 u48 48) u112 112),Z1197,Z1197⟩,⟨(R Z2079 u100 100),(R Z7121 u88 88),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R Z7707 u88 88) u98 98),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z644,Z4961,Z644,Z644⟩,⟨Z1476,Z6780,Z1476,Z1476⟩,⟨(R u76 Z2272 76),Z7264,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3517,Z7828,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z5366 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z6893 u98 98),Z1773,Z1773⟩,⟨Z2652,(R Z7453 u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R Z5587 u100 100),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6999 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),(R Z7591 u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R (R Z5800 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z7154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7740 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨(R u126 Z1541 126),Z6802,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z7294,Z2339,Z2339⟩,Z3570⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3806,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z924 20),Z5409,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1821,Z6916,Z1821,Z1821⟩,⟨(R u20 Z2686 20),Z7479,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4322 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1110,Z5622,Z1110,Z1110⟩,⟨Z1977,Z7033,Z1977,Z1977⟩,⟨Z2910,Z7619,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4623 u48 48) u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,Z6715,Z1341,Z1341⟩,⟨Z2189,Z7201,Z2189,Z2189⟩,⟨Z3385,(R Z7760 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R Z5201 u48 48) u112 112),Z705,Z705⟩,⟨Z1585,Z6824,Z1585,Z1585⟩,⟨(R Z2423 u48 48),Z7334,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1655 u92 92) u128 128),Z6849,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u121 Z2544 121),Z7377,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨(R u20 Z982 20),Z5476,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6952,Z1871,Z1871⟩,⟨(R Z2767 u125 125),(R Z7520 u88 88),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z7085 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z7689 u88 88) u92 92) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R u20 Z1399 20),(R Z6754 u92 92),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2238 u123 123),(R Z7247 u88 88),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3449,(R Z7803 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R (R Z5333 u48 48) u112 112),Z811,Z811⟩,⟨Z1723,Z6879,Z1723,Z1723⟩,⟨Z2634,(R Z7435 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z4108,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,Z5540,Z1044,Z1044⟩,⟨Z1914,(R Z6983 u88 88),Z1914,Z1914⟩,⟨Z2832,(R Z7570 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R Z464 u12 12),Z4459,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,Z5759,Z1235,Z1235⟩,⟨Z2083,(R Z7127 u88 88),Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7716 u88 88),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,Z4970,Z650,Z650⟩,⟨Z1487,Z6786,Z1487,Z1487⟩,⟨Z2295,(R Z7268 u98 98),Z2295,Z2295⟩,⟨Z3525,Z7838,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z875 20),Z5377,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1790,Z6897,Z1790,Z1790⟩,⟨(R Z2661 u123 123),Z7460,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z4263,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5593 u100 100),Z1076,Z1076⟩,⟨Z1953,(R Z7012 u98 98),Z1953,Z1953⟩,⟨(R u127 Z2869 127),(R Z7595 u92 92),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z486,(R Z4504 u100 100),Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5820 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7166,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,(R (R Z7745 u92 92) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z687,Z5019,Z687,Z687⟩,⟨(R u126 Z1546 126),(R Z6807 u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),(R Z7299 u98 98),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3579⟩⟩,⟨⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R Z964 u84 84),Z5429,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R Z6924 u98 98),Z1825,Z1825⟩,⟨(R u114 Z2703 114),(R Z7490 u88 88),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4341 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u88 88),(R (R Z5633 u48 48) u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1987 7),Z7048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7634 u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4654 u48 48) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,(R Z6721 u92 92),Z1358,Z1358⟩,⟨Z2196,(R Z7217 u92 92),Z2196,Z2196⟩,⟨Z3412,(R Z7764 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),Z5219,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R Z6832 u88 88),Z1590,Z1590⟩,⟨(R u127 Z2439 127),Z7338,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z5235 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),(R Z6838 u88 88),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2446 127),(R (R Z7345 u88 88) u98 98),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z971 20),Z5441,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,Z6931,Z1830,Z1830⟩,⟨(R (R Z2741 u54 54) u61 61),Z7497,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u88 88),Z5645,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1996 7),(R Z7060 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7647 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4662 u48 48) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z6735,Z1379,Z1379⟩,⟨Z2210,Z7225,Z2210,Z2210⟩,⟨Z3422,(R Z7774 u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z782 u48 48),Z5290,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1663 1),(R Z6858 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2590 114),Z7393,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z290,(R (R Z3946 u48 48) u112 112),Z290,Z290⟩,⟨(R u20 Z987 20),(R (R Z5490 u48 48) u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1895,(R Z6963 u98 98),Z1895,Z1895⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7526 u92 92),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4427,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5700 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,(R Z7107 u88 88),Z2053,Z2053⟩,⟨(R Z3095 u58 58),(R (R Z7695 u88 88) u92 92),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z625,(R (R Z4945 u48 48) u112 112),Z625,Z625⟩,⟨(R u20 Z1412 20),Z6760,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2244,(R Z7255 u92 92),Z2244,Z2244⟩,⟨Z3470,(R Z7813 u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5349,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1737 u50 50),Z6886,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2640,(R Z7443 u88 88),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z312 7),(R Z4207 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1053,Z5564,Z1053,Z1053⟩,⟨Z1923,(R Z6991 u88 88),Z1923,Z1923⟩,⟨(R Z2851 u63 63),(R Z7583 u88 88),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z472,(R Z4473 u100 100),Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R Z5772 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z7135 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),(R Z7728 u88 88),(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨Z657,Z4987,Z657,Z657⟩,⟨(R Z1498 u125 125),Z6793,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,Z7277,Z2323,Z2323⟩,⟨Z3534,Z7847,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z908 114),Z5387,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1813 u100 100),Z6905,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2673 20),(R Z7466 u98 98),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4288 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5606,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,Z7021,Z1966,Z1966⟩,⟨(R u64 Z2886 64),Z7603,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4562 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,(R (R Z5844 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2166,(R Z7191 u88 88),Z2166,Z2166⟩,⟨Z3373,(R Z7750 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z696,(R (R Z5037 u48 48) u112 112),Z696,Z696⟩,⟨Z1564,Z6813,Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z7320,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),Z5245,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1611,(R Z6842 u92 92),Z1611,Z1611⟩,⟨(R u57 Z2521 57),(R (R Z7354 u92 92) u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u20 Z975 20),(R (R Z5457 u48 48) u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1834,(R Z6936 u92 92),Z1834,Z1834⟩,⟨Z2749,Z7506,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z369 71),Z4379,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5660 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z7069,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7669,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4667 u48 48) u112 112),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6741,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2220,(R (R Z7238 u88 88) u92 92),Z2220,Z2220⟩,⟨Z3428,Z7790,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R (R Z5296 u48 48) u112 112),Z787,Z787⟩,⟨(R u65 Z1698 65),Z6864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7415 u98 98),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z294,Z4069,Z294,Z294⟩,⟨(R u20 Z992 20),Z5504,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1900,(R Z6972 u92 92),Z1900,Z1900⟩,⟨(R u126 Z2812 126),(R Z7539 u98 98),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z436,Z4440,Z436,Z436⟩,⟨(R u20 Z1193 20),Z5715,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2072,(R (R Z7118 u88 88) u92 92),Z2072,Z2072⟩,⟨(R u126 Z3207 126),(R Z7701 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,Z4956,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6769 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7260,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3501,Z7823,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5356 u48 48) u100 100) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R Z6890 u88 88),Z1767,Z1767⟩,⟨Z2646,(R Z7448 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4228 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R (R Z5570 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1931,(R Z6995 u92 92),Z1931,Z1931⟩,⟨(R u127 Z2856 127),(R Z7588 u92 92),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z4485 u48 48) u100 100) u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R (R Z5797 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),(R Z7148 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R Z7736 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z679,(R Z4997 u100 100),Z679,Z679⟩,⟨(R u126 Z1535 126),Z6799,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z7284,Z2332,Z2332⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z5399 u48 48) u112 112),Z917,Z917⟩,⟨Z1817,Z6911,Z1817,Z1817⟩,⟨Z2683,Z7471,Z2683,Z2683⟩⟩,⟨⟨Z334,Z4308,Z334,Z334⟩,⟨Z1107,(R (R Z5618 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1974,Z7028,Z1974,Z1974⟩,⟨(R u64 Z2898 64),Z7613,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4594 u48 48) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5850 u48 48) u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7197,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3380,(R Z7754 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z702,Z5047,Z702,Z702⟩,⟨Z1581,Z6817,Z1581,Z1581⟩,⟨Z2401,Z7327,Z2401,Z2401⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z5254 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1623,(R Z6846 u92 92),Z1623,Z1623⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7358 u92 92),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R u20 Z979 20),Z5468,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1838,Z6942,Z1838,Z1838⟩,⟨Z2761,(R Z7515 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4396 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z7077,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7681,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4723,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1395,Z6749,Z1395,Z1395⟩,⟨Z2228,(R Z7242 u88 88),Z2228,Z2228⟩,⟨Z3445,(R Z7799 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,(R (R Z5320 u48 48) u112 112),Z798,Z798⟩,⟨(R u65 Z1704 65),Z6874,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7423 u88 88),Z2613,Z2613⟩⟩,⟨⟨Z298,(R Z4076 u100 100),Z298,Z298⟩,⟨Z1023,(R (R (R Z5525 u48 48) u100 100) u112 112),Z1023,Z1023⟩,⟨Z1908,Z6978,Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z7566,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,(R (R Z4444 u48 48) u112 112),Z459,Z459⟩,⟨(R u20 Z1200 20),(R (R Z5735 u48 48) u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2080 u112 112),(R Z7123 u88 88),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u127 Z3257 127),(R (R Z7708 u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z646,Z4962,Z646,Z646⟩,⟨Z1481,(R Z6782 u88 88),Z1481,Z1481⟩,⟨(R u76 Z2278 76),(R Z7265 u98 98),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,Z7829,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z5371,Z864,Z864⟩,⟨Z1787,Z6894,Z1787,Z1787⟩,⟨Z2655,Z7454,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z4255,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,(R Z5588 u100 100),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7009 u98 98),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),(R Z7592 u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4494 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),Z5809,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2131,Z7157,Z2131,Z2131⟩,⟨Z3335,(R (R Z7741 u92 92) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z684,(R (R Z5014 u48 48) u112 112),Z684,Z684⟩,⟨(R u126 Z1542 126),Z6804,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),Z7295,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3808,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z926 20),Z5413,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1822,Z6919,Z1822,Z1822⟩,⟨(R u114 Z2693 114),Z7480,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z338 7),Z4332,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1112,Z5623,Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z7042 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z7623,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4624 u48 48) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1346,Z6716,Z1346,Z1346⟩,⟨Z2191,Z7202,Z2191,Z2191⟩,⟨Z3386,(R Z7761 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z5205,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1586 127),(R (R Z6829 u88 88) u92 92),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7335 u98 98),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z5270 u48 48) u112 112),Z758,Z758⟩,⟨(R (R Z1656 u88 88) u128 128),Z6851,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2547 121),Z7378,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨(R u20 Z983 20),Z5479,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1879,Z6953,Z1879,Z1879⟩,⟨(R Z2769 u125 125),(R Z7521 u88 88),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4411,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5690 u48 48) u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z7096 u88 88),Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R (R Z7690 u88 88) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,(R (R Z4930 u48 48) u112 112),Z615,Z615⟩,⟨Z1401,(R Z6756 u98 98),Z1401,Z1401⟩,⟨(R Z2239 u123 123),(R (R Z7249 u92 92) u98 98),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3451,(R Z7804 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1727,Z6880,Z1727,Z1727⟩,⟨Z2635,(R (R Z7436 u88 88) u98 98),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z4111,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5544 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1919,(R (R Z6984 u88 88) u98 98),Z1919,Z1919⟩,⟨Z2837,(R (R Z7578 u88 88) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R Z466 u12 12),Z4460,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1239 57),Z5766,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z7129 u92 92) u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7717 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z651,(R (R Z4972 u48 48) u112 112),Z651,Z651⟩,⟨Z1490,Z6788,Z1490,Z1490⟩,⟨Z2310,(R Z7271 u98 98),Z2310,Z2310⟩,⟨Z3527,Z7839,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3757,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z895,Z5378,Z895,Z895⟩,⟨Z1791,Z6898,Z1791,Z1791⟩,⟨(R Z2663 u123 123),(R Z7461 u98 98),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4264,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5594 u100 100),Z1077,Z1077⟩,⟨Z1954,(R Z7015 u98 98),Z1954,Z1954⟩,⟨Z2874,(R Z7596 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z491,(R (R Z4528 u48 48) u112 112),Z491,Z491⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5821 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7169,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3353,(R (R Z7746 u92 92) u98 98),Z3353,Z3353⟩⟩,⟨⟨Z689,(R (R Z5022 u48 48) u112 112),Z689,Z689⟩,⟨Z1547,(R Z6808 u92 92),Z1547,Z1547⟩,⟨(R Z2347 u125 125),Z7300,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z5434,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,Z6925,Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7491 u92 92),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4342 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u88 88),(R (R Z5634 u48 48) u112 112),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1990 7),Z7052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u88 88) u128 128),(R (R Z7635 u88 88) u98 98),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4655 u48 48) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1363,(R Z6723 u98 98),Z1363,Z1363⟩,⟨Z2198,(R Z7219 u98 98),Z2198,Z2198⟩,⟨Z3413,(R Z7765 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z5220,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R Z6833 u88 88),Z1591,Z1591⟩,⟨Z2440,Z7339,Z2440,Z2440⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R (R Z5240 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),(R Z6839 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2449 u112 112),(R Z7346 u88 88),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z972 20),(R Z5444 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1831,Z6933,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z7499,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4372,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5648,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z7061,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7648 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4663 u48 48) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,(R Z6737 u88 88),Z1381,Z1381⟩,⟨Z2213,(R Z7227 u88 88),Z2213,Z2213⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R Z5293 u48 48) u112 112),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z6859 u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2593 114),Z7398,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨Z291,Z4061,Z291,Z291⟩,⟨(R u20 Z988 20),(R (R Z5491 u48 48) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1897,Z6965,Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z7527 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4428,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1183 20),(R Z5703 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2054 u48 48),(R Z7108 u92 92),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R Z7696 u88 88) u92 92),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z628,Z4953,Z628,Z628⟩,⟨Z1447,Z6764,Z1447,Z1447⟩,⟨Z2245,(R Z7256 u92 92),Z2245,Z2245⟩,⟨Z3471,(R Z7814 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5350,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u50 50),Z6887,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2642,(R Z7444 u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),(R Z4208 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R (R Z5567 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1924,(R Z6992 u92 92),Z1924,Z1924⟩,⟨(R u127 Z2853 127),(R Z7584 u88 88),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z473,(R Z4474 u100 100),Z473,Z473⟩,⟨(R u121 Z1268 121),Z5781,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R Z7136 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7729 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z663,Z4989,Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z6795 u88 88),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,Z7278,Z2325,Z2325⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z909 114),Z5388,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1814 u100 100),(R Z6906 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,(R Z7467 u98 98),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),Z4296,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5608,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1971 u98 98),Z7022,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u64 Z2887 64),(R Z7605 u98 98),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4564 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1331,(R (R Z5845 u48 48) u112 112),Z1331,Z1331⟩,⟨Z2175,Z7193,Z2175,Z2175⟩,⟨Z3375,(R Z7751 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z699,(R (R Z5038 u48 48) u112 112),Z699,Z699⟩,⟨(R Z1577 u63 63),Z6814,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),(R Z7322 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z740 71),(R Z5247 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1612,(R Z6843 u92 92),Z1612,Z1612⟩,⟨(R u57 Z2522 57),(R Z7355 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u20 Z976 20),Z5462,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1835,(R Z6938 u98 98),Z1835,Z1835⟩,⟨Z2755,Z7507,Z2755,Z2755⟩⟩,⟨⟨(R Z386 u88 88),Z4391,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1139 7),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z7072 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7672,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4668 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6743,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2222,(R Z7239 u88 88),Z2222,Z2222⟩,⟨Z3430,Z7792,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z790 76),Z5304,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z6865,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),Z7416,(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩⟩,⟨⟨Z295,Z4071,Z295,Z295⟩,⟨(R u20 Z993 20),(R (R Z5514 u48 48) u112 112),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1902,(R Z6974 u98 98),Z1902,Z1902⟩,⟨(R u126 Z2813 126),(R Z7541 u98 98),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,(R (R Z4441 u48 48) u112 112),Z440,Z440⟩,⟨(R u20 Z1194 20),(R (R Z5718 u48 48) u112 112),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z7119 u88 88),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u126 Z3208 126),(R Z7704 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,Z4957,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),Z6774,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7261,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3503,Z7825,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z5360 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z6891 u92 92),Z1768,Z1768⟩,⟨Z2649,(R Z7449 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z4236,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,Z5579,Z1067,Z1067⟩,⟨Z1937,(R Z6996 u92 92),Z1937,Z1937⟩,⟨(R u127 Z2859 127),(R (R Z7589 u92 92) u98 98),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R Z5798 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z7151 u98 98),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,(R Z7737 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z680,(R Z5000 u100 100),Z680,Z680⟩,⟨(R u126 Z1536 126),Z6800,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z7286,Z2334,Z2334⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z919 20),(R (R Z5400 u48 48) u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,⟨(R u20 Z2684 20),Z7472,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4315,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5620,Z1108,Z1108⟩,⟨(R Z1975 u98 98),Z7030,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2901 u54 54),Z7614,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4595 u48 48) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1339 u122 122),Z5864,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7198,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3382,(R Z7757 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z703,Z5049,Z703,Z703⟩,⟨Z1582,(R Z6818 u88 88),Z1582,Z1582⟩,⟨Z2412,(R Z7332 u88 88),Z2412,Z2412⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z5256 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,(R Z6847 u92 92),Z1635,Z1635⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7360 u92 92),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z271,Z3864,Z271,Z271⟩,⟨(R u20 Z980 20),Z5471,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1839,Z6945,Z1839,Z1839⟩,⟨Z2764,(R Z7516 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),Z4404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5685 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z7078,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7683,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4922,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u20 Z1396 20),Z6751,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2233,(R Z7243 u88 88),Z2233,Z2233⟩,⟨Z3446,(R Z7801 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),Z5325,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1706 u98 98),Z6876,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2625,Z7433,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4095 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1025,(R Z5530 u100 100),Z1025,Z1025⟩,⟨Z1909,Z6981,Z1909,Z1909⟩,⟨Z2825,(R Z7567 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R Z461 u12 12),Z4452,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u20 Z1201 20),(R (R Z5736 u48 48) u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7124 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7713 u88 88),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,Z4964,Z647,Z647⟩,⟨Z1484,(R Z6783 u92 92),Z1484,Z1484⟩,⟨(R u76 Z2284 76),(R Z7266 u98 98),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3521,Z7831,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z866 20),Z5373,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1788,Z6895,Z1788,Z1788⟩,⟨Z2658,Z7456,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4256,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R Z5589 u100 100),Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7010 u98 98),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R Z7593 u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z483,(R Z4500 u100 100),Z483,Z483⟩,⟨Z1282,Z5812,Z1282,Z1282⟩,⟨Z2136,Z7158,Z2136,Z2136⟩,⟨Z3339,(R (R Z7742 u92 92) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z685,Z5016,Z685,Z685⟩,⟨(R u126 Z1544 126),Z6805,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),(R Z7297 u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3574⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3809,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z935,(R Z5419 u100 100),Z935,Z935⟩,⟨Z1823,Z6920,Z1823,Z1823⟩,⟨(R u114 Z2694 114),Z7482,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z339 7),Z4334,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1119,(R (R Z5625 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z7045 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2925 u128 128),Z7624,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z545,Z4639,Z545,Z545⟩,⟨Z1347,Z6718,Z1347,Z1347⟩,⟨Z2193,(R Z7205 u92 92),Z2193,Z2193⟩,⟨Z3388,(R Z7762 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z5206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1588 127),(R Z6830 u88 88),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7336,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),Z5275,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z6852,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u121 Z2548 121),Z7379,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R u20 Z984 20),(R (R Z5481 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1885,Z6955,Z1885,Z1885⟩,⟨(R Z2770 u125 125),(R Z7522 u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5691 u48 48) u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R Z7097 u92 92),Z2042,Z2042⟩,⟨Z3071,(R (R Z7691 u88 88) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u20 Z1403 20),Z6757,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2240 u123 123),(R Z7250 u92 92),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3454,(R Z7808 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R u1 Z817 1),(R Z5340 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z6883,Z1734,Z1734⟩,⟨Z2637,(R Z7437 u88 88),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z308 7),Z4116,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,Z5549,Z1047,Z1047⟩,⟨Z1920,(R Z6985 u88 88),Z1920,Z1920⟩,⟨Z2838,(R (R Z7580 u88 88) u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z467 76),Z4464,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),(R (R Z5769 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z7130 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7719 u88 88),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z652,Z4982,Z652,Z652⟩,⟨(R Z1495 u125 125),Z6789,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,Z7843,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u114 Z897 114),Z5380,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1802,Z6899,Z1802,Z1802⟩,⟨(R Z2665 u123 123),(R Z7463 u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z5595 u100 100),Z1079,Z1079⟩,⟨Z1959,Z7016,Z1959,Z1959⟩,⟨Z2878,Z7598,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4539,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5830,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z7173,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3355,(R (R Z7747 u92 92) u98 98),Z3355,Z3355⟩⟩,⟨⟨Z692,Z5025,Z692,Z692⟩,⟨Z1553,(R Z6810 u98 98),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z7302,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5436 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z6926,Z1827,Z1827⟩,⟨Z2719,Z7492,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4343 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1125 u88 88),(R (R Z5635 u48 48) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1992 7),Z7055,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7636 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4656 u48 48) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1364,Z6729,Z1364,Z1364⟩,⟨Z2204,Z7220,Z2204,Z2204⟩,⟨Z3415,(R Z7766 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z5223 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),(R Z6834 u88 88),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2441 127),Z7340,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z5242,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R (R Z6840 u92 92) u98 98),Z1600,Z1600⟩,⟨Z2507,(R Z7347 u88 88),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z973 20),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1832,Z6934,Z1832,Z1832⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7502 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4374 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z7063,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7650 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4664 u48 48) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1384,(R Z6738 u92 92),Z1384,Z1384⟩,⟨Z2217,Z7231,Z2217,Z2217⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R Z5294 u48 48) u112 112),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1669 1),(R Z6860 u98 98),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2599 114),(R Z7412 u88 88),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z292,Z4064,Z292,Z292⟩,⟨(R u20 Z989 20),(R (R Z5492 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1898,Z6969,Z1898,Z1898⟩,⟨(R u126 Z2807 126),(R Z7529 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1187 20),(R Z5705 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2055 u48 48),Z7111,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R Z7697 u88 88) u98 98),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z629,(R Z4954 u100 100),Z629,Z629⟩,⟨Z1461,Z6766,Z1461,Z1461⟩,⟨Z2250,(R Z7257 u98 98),Z2250,Z2250⟩,⟨Z3472,Z7818,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5352 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,⟨Z2643,(R (R Z7445 u92 92) u98 98),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R (R Z5568 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1925,(R (R Z6993 u92 92) u98 98),Z1925,Z1925⟩,⟨Z2854,(R Z7586 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z476,(R Z4478 u100 100),Z476,Z476⟩,⟨(R u121 Z1270 121),Z5784,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R Z7145 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7732 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4992 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R Z6796 u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2326,Z7282,Z2326,Z2326⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z910 114),(R (R Z5390 u48 48) u112 112),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1815 u100 100),(R Z6909 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2675 20),Z7469,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4298,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5610 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1972 u98 98),Z7026,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2888,(R Z7607 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R Z518 u12 12),Z4579,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5847 u48 48) u112 112),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7194 u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3376,(R Z7752 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z700,(R (R Z5039 u48 48) u112 112),Z700,Z700⟩,⟨(R Z1579 u63 63),Z6815,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2394 126),(R Z7324 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R Z5248 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z6844 u92 92),Z1614,Z1614⟩,⟨(R Z2530 u50 50),(R Z7356 u92 92),(R Z2530 u50 50),(R Z2530 u50 50)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R u20 Z977 20),Z5464,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1836,Z6939,Z1836,Z1836⟩,⟨Z2757,Z7508,Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z4393 u48 48) u112 112),Z387,Z387⟩,⟨(R u7 Z1143 7),(R Z5670 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z7074 u98 98),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7673,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4696,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6746,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2224,(R (R Z7240 u88 88) u98 98),Z2224,Z2224⟩,⟨Z3441,Z7793,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z795 76),Z5305,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),Z6867,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),Z7418,(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩⟩,⟨⟨Z296,Z4072,Z296,Z296⟩,⟨(R u20 Z994 20),Z5519,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1903,Z6975,Z1903,Z1903⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7547,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z446,(R (R Z4442 u48 48) u112 112),Z446,Z446⟩,⟨(R u20 Z1195 20),(R (R Z5733 u48 48) u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z7120 u88 88) u98 98),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3209 126),(R (R Z7705 u88 88) u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z637,(R (R Z4959 u48 48) u112 112),Z637,Z637⟩,⟨Z1475,Z6779,Z1475,Z1475⟩,⟨Z2271,Z7263,Z2271,Z2271⟩,⟨Z3512,Z7826,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z5361 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6892,Z1770,Z1770⟩,⟨Z2651,(R Z7451 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z5582,Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6997 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),(R Z7590 u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4487 u48 48) u100 100) u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R (R Z5799 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z7153,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z7739 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z681,(R (R Z5005 u48 48) u112 112),Z681,Z681⟩,⟨(R u126 Z1539 126),Z6801,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z7289,Z2336,Z2336⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨(R u20 Z921 20),(R (R Z5401 u48 48) u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1820,Z6913,Z1820,Z1820⟩,⟨(R u20 Z2685 20),Z7473,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4320,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,Z5621,Z1109,Z1109⟩,⟨(R Z1976 u98 98),Z7032,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2905,Z7616,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4596 u48 48) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1340 u92 92) u122 122),Z6713,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7200,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3384,(R Z7759 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z704,Z5052,Z704,Z704⟩,⟨(R u127 Z1583 127),(R Z6819 u92 92),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2414,(R Z7333 u92 92),Z2414,Z2414⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R Z5261 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z6848 u98 98),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7373 u98 98),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z272,Z3866,Z272,Z272⟩,⟨(R u20 Z981 20),(R (R Z5474 u48 48) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1843,(R Z6949 u92 92),Z1843,Z1843⟩,⟨(R Z2766 u125 125),(R Z7518 u88 88),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4407,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7081,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7684,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1398,(R Z6753 u88 88),Z1398,Z1398⟩,⟨(R Z2236 u123 123),(R Z7244 u88 88),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3447,(R Z7802 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z808 u112 112),(R Z5328 u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1714,Z6878,Z1714,Z1714⟩,⟨Z2632,(R (R Z7434 u88 88) u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4096 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R Z5535 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1911,(R (R Z6982 u88 88) u92 92),Z1911,Z1911⟩,⟨Z2826,(R Z7568 u92 92),Z2826,Z2826⟩⟩,⟨⟨(R Z462 u12 12),Z4456,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1206,(R (R Z5754 u48 48) u112 112),Z1206,Z1206⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z7126 u88 88),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7714 u88 88),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,(R Z4967 u100 100),Z649,Z649⟩,⟨Z1485,(R Z6785 u98 98),Z1485,Z1485⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7267 u98 98),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3524,Z7836,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z869,(R (R Z5375 u48 48) u112 112),Z869,Z869⟩,⟨Z1789,Z6896,Z1789,Z1789⟩,⟨(R Z2660 u123 123),Z7457,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4259,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1075,Z1075⟩,⟨Z1952,(R Z7011 u98 98),Z1952,Z1952⟩,⟨(R u127 Z2868 127),(R Z7594 u92 92),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z484,(R Z4501 u100 100),Z484,Z484⟩,⟨Z1288,(R (R Z5818 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2151,Z7164,Z2151,Z2151⟩,⟨Z3351,(R (R Z7743 u92 92) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z686,Z5017,Z686,Z686⟩,⟨(R u126 Z1545 126),Z6806,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2345 u125 125),Z7298,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,(R (R Z5424 u48 48) u112 112),Z943,Z943⟩,⟨Z1824,(R Z6922 u92 92),Z1824,Z1824⟩,⟨Z2697,Z7485,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z340 7),Z4339,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z5630,Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z7046,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2926 u88 88) u128 128),(R (R Z7633 u88 88) u92 92),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4644,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1349,(R Z6720 u88 88),Z1349,Z1349⟩,⟨Z2194,Z7206,Z2194,Z2194⟩,⟨Z3390,(R Z7763 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5215 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1589 127),(R (R Z6831 u88 88) u98 98),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2438,Z7337,Z2438,Z2438⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R Z5278 u48 48) u112 112),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R Z1658 u88 88) u92 92) u128 128),Z6854,(R (R (R Z1658 u88 88) u92 92) u128 128),(R (R (R Z1658 u88 88) u92 92) u128 128)⟩,⟨(R u121 Z2550 121),Z7382,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z3887,Z288,Z288⟩,⟨(R u20 Z985 20),Z5486,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1893,(R Z6960 u88 88),Z1893,Z1893⟩,⟨(R Z2771 u125 125),(R Z7524 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4422 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5698 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2043,Z7100,Z2043,Z2043⟩,⟨(R u64 Z3077 64),(R (R Z7692 u88 88) u92 92),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z620,(R Z4940 u100 100),Z620,Z620⟩,⟨(R u20 Z1405 20),Z6758,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2241 u123 123),(R Z7252 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3456,(R Z7810 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5345 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u50 50),Z6884,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2638,(R Z7440 u88 88),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R (R Z5552 u48 48) u112 112),Z1049,Z1049⟩,⟨Z1921,(R Z6988 u88 88),Z1921,Z1921⟩,⟨Z2848,(R Z7581 u88 88),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z469 76),(R Z4469 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1245 57),(R (R Z5770 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),(R Z7132 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7723 u88 88),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z653,(R (R Z4984 u48 48) u112 112),Z653,Z653⟩,⟨(R Z1496 u125 125),Z6790,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7273,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3773,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z899 114),(R (R Z5383 u48 48) u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1803,Z6900,Z1803,Z1803⟩,⟨Z2666,(R Z7464 u98 98),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4286 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z5596 u100 100),Z1082,Z1082⟩,⟨Z1960,Z7017,Z1960,Z1960⟩,⟨Z2884,Z7600,Z2884,Z2884⟩⟩,⟨⟨Z512,Z4543,Z512,Z512⟩,⟨(R (R Z1314 u30 30) u58 58),Z5833,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7179,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,(R Z7748 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z693,Z5027,Z693,Z693⟩,⟨Z1554,Z6811,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z7303,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z5438,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z6927,Z1828,Z1828⟩,⟨Z2735,Z7494,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4344 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u88 88),(R (R Z5636 u48 48) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1993 7),Z7056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7638 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4659 u48 48) u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1365,Z6732,Z1365,Z1365⟩,⟨Z2207,Z7221,Z2207,Z2207⟩,⟨Z3417,(R Z7768 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5228 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),(R Z6835 u88 88),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2443 127),Z7342,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36105 ok36105)
