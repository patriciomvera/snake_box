import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900883591462956) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 8634085142770878251080) (lf 15637733513) (lf 15637733513)) (node (lf 8634058123378647646346) (lf 7674539163777948139528) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826572574827)) (node (node (lf 112711552966797) (lf 136348502573176) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 6051198665889813790732) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712016057)) (node (node (lf 152837887811602) (lf 7379517383576880857140) (lf 152837887811602) (lf 152837887811602)) (node (lf 136902151184565) (lf 1103463281961631756) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 7674611227969055965204) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277083)) (node (node (lf 1297089473536073756) (lf 8265042165009354391606) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55530505183301) (lf 1103496269726875696) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 8781695102167609573408) (lf 1892455) (lf 1892455)) (lf 3342673))) (node (node (node (lf 1335435) (lf 100064618856502) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 1117002667207360584) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 121509793849485) (lf 6789140484234552836104) (lf 121509793849485) (lf 121509793849485)) (lf 62129856716849)) (node (node (lf 1433735) (lf 918820094346887196) (lf 1433735) (lf 1433735)) (node (lf 1387139475112869908) (lf 1117012562409291866) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 6125012663782550487052) (lf 1744981) (lf 1744981)) (lf 991329)) (node (node (lf 12416458901) (lf 864790092018352180) (lf 12416458901) (lf 12416458901)) (node (lf 104465551409306) (lf 1103478675661520916) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357932668993614) (lf 7674566193072293806102) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195179)) (node (node (lf 8265006124671624773776) (lf 1008906380545622070) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5839069251) (lf 1103509465611436106) (lf 5839069251) (lf 5839069251)) (node (lf 1108016365787996326) (lf 7674728331454972461094) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1035940073541779532) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 9150639015030982262860) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8560054936911655288840) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 7674638256168252833928) (lf 1035913684658733084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1035953266137808996) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 7674674273965792755724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3482023)) (node (node (lf 1286173) (lf 963869284760207412) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1103496268653133856) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 7674755344256643710998) (lf 15101321425) (lf 15101321425)) (lf 3522871)) (node (node (lf 55528894341157) (lf 9150485886046581620800) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028745) (lf 8190984947447971807240) (lf 7047028745) (lf 7047028745)) (node (lf 136904835916005) (lf 8560172056890246201400) (lf 136904835916005) (lf 136904835916005)) (lf 3285391))) (node (node (node (lf 145140366778372) (lf 1008926172358901850) (lf 145140366778372) (lf 145140366778372)) (node (lf 11745452199) (lf 8634112170965712289876) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 7453367386077380771848) (lf 53331750395977) (lf 53331750395977)) (lf 8523800679)) (node (node (lf 1220629) (lf 9150548925446248644652) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1103458883646619656) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 7010456383720266088468) (lf 1745097) (lf 1745097)) (lf 3260687)) (node (node (lf 8117414155484147122316) (lf 1116991671688364084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1103489671985922086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442787) (lf 7674593220167616217120) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 161635054829607) (lf 7822338331533634011208) (lf 161635054829607) (lf 161635054829607)) (node (lf 1663051) (lf 5682272789415183171592) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 8560226109981379395658) (lf 131407411765419) (lf 131407411765419)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 1116987274648551468) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 8486529204579442917448) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 6272613635771236352008) (lf 44535388921869) (lf 44535388921869)) (lf 13503521126143666995278)) (node (node (lf 7527046286980976582794) (lf 9150359765465805717532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 1026938371241181270) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 6789068428839538032652) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007229)) (node (node (lf 12282159251) (lf 8043600170231632674868) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 1103475376589717516) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 8560117993903508357140) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 123705863954589) (lf 918834387998048310) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 1103489673193881656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024039) (lf 7674674287159932289060) (lf 6913024039) (lf 6913024039)) (lf 3473749))) (node (node (node (lf 1597603) (lf 105562176995392) (lf 1597603) (lf 1597603)) (node (lf 163834346430498) (lf 9150548943038434689100) (lf 163834346430498) (lf 163834346430498)) (node (lf 114912724033677) (lf 8781388844198808289288) (lf 114912724033677) (lf 114912724033677)) (lf 7583965233)) (node (node (lf 1695919) (lf 963856089681149980) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 8634103170363527299168) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 6125039685380314759180) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 794689)) (node (node (lf 1319049) (lf 8412616116499787612212) (lf 1319049) (lf 1319049)) (node (lf 1548445) (lf 1103509461987557396) (lf 1548445) (lf 1548445)) (node (lf 8265145767599913156766) (lf 6789149499130388987926) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457325)) (node (node (lf 6644080675) (lf 1035927977370370102) (lf 6644080675) (lf 6644080675)) (node (lf 6912925769) (lf 1103509466953613406) (lf 6912925769) (lf 6912925769)) (node (lf 66527500755045) (lf 8560226090190170095654) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 1026937272333533268) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 8265105231896812109908) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7674638242969750470664) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 1812127763) (lf 8412526040109193527340) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1117018059967430756) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 7674728317161321299980) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 18143888187405) (lf 8486511179185817124916) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1103478676735262756) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 6125039693076896153626) (lf 15101206689) (lf 15101206689)) (lf 3277113)) (node (node (lf 12148056227) (lf 963875880890449984) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 5903624711100845686792) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 8781560007372927746104) (lf 136904835899593) (lf 136904835899593)) (lf 3482023))) (node (node (node (lf 1646729) (lf 123154362925152) (lf 1646729) (lf 1646729)) (node (lf 16040452263) (lf 9150639019429028773972) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292552) (lf 7674755336560062316552) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7986798647)) (node (node (lf 10182836931262867980292) (lf 9150593961442522431532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 1103472077786349576) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040009) (lf 6051252713483388846100) (lf 2040009) (lf 2040009)) (lf 3178773)) (node (node (lf 12819112095) (lf 7527136373262611120182) (lf 12819112095) (lf 12819112095)) (node (lf 869298094524989600) (lf 1103512761730449446) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648727339076) (lf 8191183119025716002848) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457353)) (node (node (lf 12282355879) (lf 8265096218100487585864) (lf 12282355879) (lf 12282355879)) (node (lf 12175328519692063694914) (lf 6493929528659879837704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1071986469458493610) (lf 8781695136252470034526) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1035926879670681652) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 8634112164368642523208) (lf 15637881009) (lf 15637881009)) (node (lf 1495239061920055308) (lf 7231844327605877866504) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 131407344877742)) (node (node (lf 1187975) (lf 819740901605031964) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 1117010363386036310) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (lf 134156258083004)) (node (node (lf 10805764245) (lf 9150404814656219037748) (lf 10805764245) (lf 10805764245)) (node (lf 12819341467) (lf 1103489670241091596) (lf 12819341467) (lf 12819341467)) (node (lf 14832803997) (lf 8560172037099036901396) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 12953329821) (lf 8265105215404137693238) (lf 12953329821) (lf 12953329821)) (node (lf 125908377247941) (lf 1103509464403476536) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 6789194543922755797030) (lf 135805726957799) (lf 135805726957799)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 1026930675263766600) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1008918474234003532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 7231871349203642138632) (lf 130305886822541) (lf 130305886822541)) (lf 974899)) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1035951067114553440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 7674566187574735667212) (lf 14295802005) (lf 14295802005)) (lf 3219847)) (node (node (lf 1269787) (lf 9150503893848021368884) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1103486372377247766) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 7674638250666331865110) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260721)) (node (node (lf 11476967587) (lf 1116992771199991862) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387799624) (lf 5534653800828964536328) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 66527500755017) (lf 8560081977201117233194) (lf 66527500755017) (lf 66527500755017)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 8634085149367948017748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 7674674271766769500168) (lf 14027448523) (lf 14027448523)) (lf 2040053)) (node (node (lf 12013707411) (lf 8412535047308448284716) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 9150639029324633423974) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711868629) (lf 6124994653782087483412) (lf 16711868629) (lf 16711868629)) (lf 3326217)) (node (node (lf 121506572230805) (lf 8486529193584326639668) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953509409) (lf 1103492970386636836) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181492323) (lf 7674674281662374150170) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 12148121765) (lf 9150593972437638709312) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 6789068426640514777096) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 8781650079365475319864) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506547))) (node (node (node (lf 1663115) (lf 1117018060974129252) (lf 1663115) (lf 1663115)) (node (lf 167130062790700) (lf 1117009264277127252) (lf 167130062790700) (lf 167130062790700)) (node (lf 12396716473473078755400) (lf 8191291192222633558024) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16712130743)) (node (node (lf 12147925139) (lf 9150611975841031946284) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 1103483072902791176) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275530) (lf 7231844334202947633172) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211543)) (node (node (lf 14966579355) (lf 8265006136212335362102) (lf 14966579355) (lf 14966579355)) (node (lf 614467) (lf 1103496269324222506) (lf 614467) (lf 614467)) (node (lf 128108474425541) (lf 7453367399271520305184) (lf 128108474425541) (lf 128108474425541)) (lf 3260747)) (node (node (lf 12416508069) (lf 8265105225299742343240) (lf 12416508069) (lf 12416508069)) (node (lf 129206375243971) (lf 7674521149379438624776) (lf 129206375243971) (lf 129206375243971)) (lf 15906726093) (lf 954848891969896476)))) (node (node (node (node (lf 1204359) (lf 900819990092513334) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230564) (lf 1053952271484534856) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912724082829) (lf 8560009900915381501960) (lf 114912724082829) (lf 114912724082829)) (lf 1076488969238724782)) (node (node (lf 1302667) (lf 7527172387765978988572) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 1008926170815397978) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7674521151578461880332) (lf 14430134419) (lf 14430134419)) (lf 1040497)) (node (node (lf 12416376969) (lf 7896071253637961613364) (lf 12416376969) (lf 12416376969)) (node (lf 104466222563498) (lf 1103512759985618956) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701915) (lf 8781587009179482718228) (lf 69825498701915) (lf 69825498701915)) (lf 3260711)) (node (node (lf 123708011454621) (lf 8412724203990356328502) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 1103509465208782916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996386) (lf 7674674288259443916838) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 954875280248963148) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1026932872743518284) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 8560036922513145774088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1666396739890462770)) (node (node (lf 14026940553) (lf 9150611967044938924060) (lf 14026940553) (lf 14026940553)) (node (lf 31339772796967) (lf 1117015860944175200) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 8560027917512914272268) (lf 5839151127) (lf 5839151127)) (lf 3293443)) (node (node (lf 10537361555) (lf 8265105214304626065460) (lf 10537361555) (lf 10537361555)) (node (lf 174826644299830) (lf 1103478676064174106) (lf 174826644299830) (lf 174826644299830)) (node (lf 6510338081) (lf 8560117995003019984918) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 15235080355) (lf 8265042170506912530496) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 6124949611188743929864) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 7453340390867895566392) (lf 66528037642313) (lf 66528037642313)) (lf 3441003))) (node (node (node (lf 1122313) (lf 1026938371845161046) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 8486529211176512684116) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 7231979435594699227144) (lf 16040714443) (lf 16040714443)) (lf 2023543)) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1117021358502314090) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040023) (lf 7674521155976508391444) (lf 2040023) (lf 2040023)) (lf 3260685)) (node (node (lf 6936696433977169445004) (lf 8634112153373526245428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421873) (lf 1103512761596231716) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 8560226083593100328986) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 125906229502117) (lf 9150620994035402981440) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 7674512142180183867400) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098538) (lf 8191291225207982391364) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 1207006483456303108) (lf 136348502524016) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12953460911) (lf 8412724221582542372950) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 8781695088973470040072) (lf 123709085556937) (lf 123709085556937)) (lf 2039929)) (node (node (lf 12147925125) (lf 1116987273641852972) (lf 12147925125) (lf 12147925125)) (node (lf 1515703) (lf 1103496267042521096) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 7674584206371291693076) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 1318945) (lf 864791191529979958) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103483075587145776) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 8560199065293870940192) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178833)) (node (node (lf 11879637129) (lf 8265123239698251857992) (lf 11879637129) (lf 11879637129)) (node (lf 129207314768067) (lf 6125012661583527231496) (lf 129207314768067) (lf 129207314768067)) (lf 15906480301) (lf 954857688062918700))))) (node (node (node (node (node (lf 286725) (lf 1026915282100977708) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 1008916275210747976) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478159274122) (lf 8559982879317617229832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574823)) (node (node (lf 6346382602072256233604) (lf 136348771008632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1008923972731666518) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 6124985642184786214924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1121531563521933496)) (node (node (lf 1252047979033059346) (lf 7527091336166825705524) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1515701) (lf 1103469879031496716) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 7674638249566820237332) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 158336117375009) (lf 9150485880549023481910) (lf 158336117375009) (lf 158336117375009)) (node (lf 55531042054213) (lf 1103503966308384816) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944167) (lf 6789149506826970382372) (lf 7449944167) (lf 7449944167)) (lf 3375445))) (node (node (node (lf 1597579) (lf 900825487650652224) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 954875278705459276) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 7010501413119470108680) (lf 130305886871693) (lf 130305886871693)) (lf 7584161873)) (node (node (lf 1695879) (lf 954848890426392604) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 119855224062042) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647172) (lf 7010456379322219577356) (lf 186922681647172) (lf 186922681647172)) (lf 991297)) (node (node (lf 1319061) (lf 9150449850652492824628) (lf 1319061) (lf 1319061)) (node (lf 1581245) (lf 1103486372243030036) (lf 1581245) (lf 1581245)) (node (lf 123710025195727) (lf 8191075027137100775446) (lf 123710025195727) (lf 123710025195727)) (lf 3244331)) (node (node (lf 1335331) (lf 8486529194683838267446) (lf 1335331) (lf 1335331)) (node (lf 6912811075) (lf 1103512764146368586) (lf 6912811075) (lf 6912811075)) (node (lf 1108016365720846502) (lf 8560199068592405823526) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 112159515197516) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 1117004865827897420) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 7010555456314998652936) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 1204243) (lf 1116978477548830748) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9150621013826612281444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038163) (lf 8191183108030599725068) (lf 14967038163) (lf 14967038163)) (lf 3514795)) (node (node (lf 18143888236565) (lf 8265123228703135580212) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 1103509462792863776) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321377) (lf 8191291199919214952470) (lf 15101321377) (lf 15101321377)) (lf 3178809)) (node (node (lf 10773132750418740527108) (lf 9150503900445091135552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 8559919828922833928200) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 7674755362948341383224) (lf 15638257893) (lf 15638257893)) (lf 3309935))) (node (node (node (lf 17717329929) (lf 1035947770123173978) (lf 17717329929) (lf 17717329929)) (node (lf 12819226795) (lf 1035944470044786772) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 7674728314962298044424) (lf 62127843418185) (lf 62127843418185)) (lf 8523800663)) (node (node (lf 46732801122323) (lf 9150566939844758159404) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 1103463281693196296) (lf 35737953558581) (lf 35737953558581)) (node (lf 2040021) (lf 7231817312605183361044) (lf 2040021) (lf 2040021)) (lf 3293455)) (node (node (lf 8117414157133615890572) (lf 98964503134260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 1103496269055787046) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 8560036935707285307424) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 1324114369164140578) (lf 8265060189303468556360) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 58829979623499) (lf 5903633718300100444168) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 8781695125257353756746) (lf 129207851638955) (lf 129207851638955)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 900818890580885556) (lf 548899) (lf 548899)) (node (lf 15637880997) (lf 1026930673720262728) (lf 15637880997) (lf 15637880997)) (node (lf 42336231399437) (lf 6493974564656153624584) (lf 42336231399437) (lf 42336231399437)) (lf 13503584177088541540430)) (node (node (lf 7527046286980775231620) (lf 8486313007608072929308) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 1035945569556414550) (lf 1482931) (lf 1482931)) (node (lf 1008921229187940496) (lf 7010429357724455305228) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1941725)) (node (node (lf 12282224791) (lf 8264961099116549947444) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 1103478675124649996) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 7674701299961603538964) (lf 15101305037) (lf 15101305037)) (lf 3326241)) (node (node (lf 15100813471) (lf 7896161326730020814902) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342723) (lf 1103492971728814136) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 918844284206678088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 963882478899740748) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 6494001586253917896712) (lf 121510062301325) (lf 121510062301325)) (lf 13577312605488242360368)) (node (node (lf 7600842271574581133446) (lf 9150548916650155622428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916265447573) (lf 1026943867859796064) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681532436) (lf 7010483400919983849484) (lf 186922681532436) (lf 186922681532436)) (lf 3162371)) (node (node (lf 1515681) (lf 8486403092794760036404) (lf 1515681) (lf 1515681)) (node (lf 12953559221) (lf 1103472078725873686) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973726) (lf 7674593214670058078230) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178801)) (node (node (lf 2886000675) (lf 9150620988537844842550) (lf 2886000675) (lf 2886000675)) (node (lf 1468220762757857346) (lf 1103512765488545886) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 57731273498697) (lf 8781587019075087368230) (lf 57731273498697) (lf 57731273498697)) (lf 3506533))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 963886876006727764) (lf 130304007577765) (lf 130304007577765)) (node (lf 778319) (lf 8560081958509419560968) (lf 778319) (lf 778319)) (lf 1859763)) (node (node (lf 82814444134824463330082835) (lf 9150395803058917769260) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841239) (lf 125352782200932) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951382) (lf 8560172032700990390284) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227913)) (node (node (lf 88521223397517) (lf 1008905280094470196) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356228145) (lf 1103483074781839396) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 7010483408616565243930) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309881)) (node (node (lf 15369281699) (lf 9150548936441364922432) (lf 15369281699) (lf 15369281699)) (node (lf 12101532530700077006856) (lf 6051198663690790535176) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016101) (lf 8191291218610912624696) (lf 16712016101) (lf 16712016101)) (lf 3359091))) (node (node (node (lf 1155211) (lf 1117015861950873696) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1053958869493825620) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220488) (lf 8191264170624869285896) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7986667575)) (node (node (lf 10182981046450943836164) (lf 1008900882987483180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331252) (lf 1103473177297993736) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1117015867253227720) (lf 6125039689778361270292) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3195157)) (node (node (lf 14966595743) (lf 7822284278442500816950) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1103478677137915946) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 8560118000500578123808) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162443)) (node (node (lf 15503646887) (lf 954873079682203720) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 6789077433839769534472) (lf 120410416455883) (lf 120410416455883)) (lf 1062978719843958954) (lf 864776899690758172)))) (node (node (node (node (lf 1204357) (lf 1116991672695062580) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 1035937872975020104) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082885) (lf 7453205256490795139080) (lf 114912724082885) (lf 114912724082885)) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 9150404801462079504412) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 117656200806486) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 1237141) (lf 819754096684089396) (lf 1237141) (lf 1237141)) (node (lf 12684976283) (lf 1103496267310956556) (lf 12684976283) (lf 12684976283)) (node (lf 14832738461) (lf 8191264177221939052564) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 15100813469) (lf 963870383332311094) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 1103512762938409016) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 7010591501604692099110) (lf 131407277777063) (lf 131407277777063)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 1035937874518523976) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9150593979034708475980) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7453232278088559411208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091)) (node (node (lf 14026940557) (lf 1008892086894460956) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1035951068054077536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 8560009903114404757516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 155033018785810) (lf 954862084565925940) (lf 155033018785810) (lf 155033018785810)) (node (lf 12685058205) (lf 1103489670912180246) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 7231952421693516349462) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 12013838499) (lf 100064014762038) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387799618) (lf 5682227753418909384712) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 66528037642341) (lf 7674674290458467172394) (lf 66528037642341) (lf 66528037642341)) (lf 3309929))) (node (node (node (lf 1122439) (lf 116557561708628) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 1008922872280514644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 8191183105831576469512) (lf 14966989007) (lf 14966989007)) (lf 2007269)) (node (node (lf 14161191059) (lf 819749697698054188) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 1117019159479058534) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761493) (lf 6493929535256949604372) (lf 1761493) (lf 1761493)) (lf 3178765)) (node (node (lf 103914386186381) (lf 1026919678603984948) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543153) (lf 1103496268921569316) (lf 4362543153) (lf 4362543153)) (node (lf 7181459491) (lf 8191183115727181119514) (lf 7181459491) (lf 7181459491)) (lf 3309887)) (node (node (lf 15369347237) (lf 1008911878103760960) (lf 15369347237) (lf 15369347237)) (node (lf 15638012101) (lf 7010429355525432049672) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 8781695115361749106744) (lf 1925227) (lf 1925227)) (lf 3539315))) (node (node (node (lf 1155085) (lf 1053968765702455398) (lf 1155085) (lf 1155085)) (node (lf 167133284016172) (lf 8486484176279750525014) (lf 167133284016172) (lf 167133284016172)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (lf 16577781975)) (node (node (lf 10537312389) (lf 1035922479812231212) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 1103486371437723656) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 7674566191972782178324) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227927)) (node (node (lf 12819095703) (lf 8412580088802280210486) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1103503965905731626) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 7674728328156437577760) (lf 130307766132933) (lf 130307766132933)) (lf 3293515)) (node (node (lf 11208532105) (lf 963880278936961096) (lf 11208532105) (lf 11208532105)) (node (lf 129207314784459) (lf 8191029983444245594120) (lf 129207314784459) (lf 129207314784459)) (lf 15906726061) (lf 1008892087498440732)))) (node (node (node (node (lf 1335431) (lf 963870384875814966) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 1053952272424058952) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121509793849541) (lf 8781370829800298774536) (lf 121509793849541) (lf 121509793849541)) (lf 7584211049)) (node (node (lf 1433739) (lf 8486403079600620503068) (lf 1433739) (lf 1433739)) (node (lf 31339638579237) (lf 1008926171754922074) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 8191029985643268849676) (lf 14698569923) (lf 14698569923)) (lf 1040481)) (node (node (lf 1237129) (lf 8043645206227906461748) (lf 1237129) (lf 1237129)) (node (lf 104466222563482) (lf 1103464382010146836) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701911) (lf 8560289130689348747284) (lf 69825498701911) (lf 69825498701911)) (lf 3309863)) (node (node (lf 12953329809) (lf 8486511180285328752694) (lf 12953329809) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 1103512763743715396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 8191183122324250886182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 963882479503720524) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9150611993433217990732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7231889363602151653384) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 11879587985) (lf 1026906485403975708) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 123153758945376) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986733143) (lf 6789149493632830849036) (lf 7986733143) (lf 7986733143)) (lf 3318163)) (node (node (lf 120407060603027) (lf 8412679166894570913844) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432213955031851062) (lf 1103472079396962336) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 6510223393) (lf 7453367393773962166294) (lf 6510223393) (lf 6510223393)) (lf 3473717)) (node (node (lf 12013887651) (lf 8412616123096857378880) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 7231754255613330292744) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 7674701319752812838968) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457387))) (node (node (node (lf 17716813828) (lf 1035945571099918422) (lf 17716813828) (lf 17716813828)) (node (lf 11879702695) (lf 1026937270790029396) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7453340364479616499720) (lf 16040845519) (lf 16040845519)) (lf 8523817079)) (node (node (lf 12013756563) (lf 9150485875051465343020) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 128651317084266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101239497) (lf 8559964871516177481748) (lf 15101239497) (lf 15101239497)) (lf 3162383)) (node (node (lf 8117288054694580748428) (lf 1035926877858742324) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 1103478676869480486) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 7674584212968361459744) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 1116998268758130752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 8191020976244990836744) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630361895557480490) (lf 8560226106682844512324) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 1207006484530044932) (lf 136348770959472) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12953460909) (lf 8486511197877514797142) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 5534689831825006821388) (lf 114912724066449) (lf 114912724066449)) (lf 8121032761)) (node (node (lf 7822230220957683957892) (lf 94566456623148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 1103503963624030216) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 8191093040436098662420) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162395)) (node (node (lf 53330676293661) (lf 9150449851752004452406) (lf 53330676293661) (lf 53330676293661)) (node (lf 1017928978064244931) (lf 1103486374122078256) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003056068993060733092) (lf 8781559994178788212768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211601)) (node (node (lf 15637815463) (lf 981894678385999944) (lf 15637815463) (lf 15637815463)) (node (lf 8043708269824413548682) (lf 6789095448238279049224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1067481769849749676) (lf 954857688331354156))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 9150593976835685220424) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 6051252706886319079432) (lf 1679437) (lf 1679437)) (lf 69826438324327)) (node (node (lf 7526974222789667537028) (lf 7895981168451274506268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187619) (lf 1026938370301657174) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 6272559594774731063308) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007277)) (node (node (lf 152837888065559) (lf 7822239241346715402292) (lf 152837888065559) (lf 152837888065559)) (node (lf 16711622837) (lf 1103472078054785036) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 7674674278363839266836) (lf 14832853197) (lf 14832853197)) (lf 3211553)) (node (node (lf 1297089473536073756) (lf 918834387058524214) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55531042086981) (lf 1103509463866605616) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 8560054952304818077732) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1008911878707740736) (lf 1335443) (lf 1335443)) (node (lf 163830185680930) (lf 9150539935839179931724) (lf 163830185680930) (lf 163830185680930)) (node (lf 121510062301381) (lf 7231862342004387381256) (lf 121510062301381) (lf 121510062301381)) (lf 7584161841)) (node (node (lf 1433759) (lf 8265105201110486532124) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 1117012562812010586) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922681647124) (lf 7231817308207136849932) (lf 186922681647124) (lf 186922681647124)) (lf 925793)) (node (node (lf 1220745) (lf 864790092957876276) (lf 1220745) (lf 1220745)) (node (lf 1548469) (lf 1103489670777962516) (lf 1548469) (lf 1548469)) (node (lf 123710025162959) (lf 8560009908611962896406) (lf 123710025162959) (lf 123710025162959)) (lf 3309867)) (node (node (lf 2617548835) (lf 1026920778115612726) (lf 2617548835) (lf 2617548835)) (node (lf 5839118409) (lf 1103509466014089296) (lf 5839118409) (lf 5839118409)) (node (lf 1908841) (lf 8781559997477323096102) (lf 1908841) (lf 1908841)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 963886877550231636) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 112158642667596) (lf 97318390292621) (lf 97318390292621)) (node (lf 647243) (lf 7231916385199915925512) (lf 647243) (lf 647243)) (lf 2023635)) (node (node (lf 1543675923) (lf 85770363600924) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 1035953267077333092) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716439) (lf 8560117989505461846028) (lf 16577716439) (lf 16577716439)) (lf 3547567)) (node (node (lf 18143888236557) (lf 9150566944242804670516) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 1103473179177041956) (lf 12819292335) (lf 12819292335)) (node (lf 123710025113761) (lf 8560226081394077073430) (lf 123710025113761) (lf 123710025113761)) (lf 3211577)) (node (node (lf 10773348923200854310916) (lf 954868681635692608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 5534689829625983565832) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 8191264197013148352568) (lf 16712016103) (lf 16712016103)) (lf 3408241))) (node (node (node (lf 1122437) (lf 1026943869403299936) (lf 1122437) (lf 1122437)) (node (lf 16040452267) (lf 1035944470984310868) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 8191237149027105013768) (lf 62128917192781) (lf 62128917192781)) (lf 8523800631)) (node (node (lf 46732801187861) (lf 8486511174787770613804) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 1103464381204840456) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843401) (lf 7674539170375017906196) (lf 1843401) (lf 1843401)) (lf 3326223)) (node (node (lf 10805829787) (lf 1116991672091082804) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305052832) (lf 1103503965637296166) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731139264581) (lf 7453313356075991760928) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 11745419427) (lf 918844282663174216) (lf 11745419427) (lf 11745419427)) (node (lf 12175256455500821782594) (lf 6051207670890045292552) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1071986469458690250) (lf 8560289163674697580624) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3416479)))) (node (node (node (node (lf 1161964990027153412) (lf 963869285364187188) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15637717129) (lf 9150611991234194735176) (lf 15637717129) (lf 15637717129)) (node (lf 44535388872717) (lf 6789122469836043321352) (lf 44535388872717) (lf 44535388872717)) (lf 13503584176538450182222)) (node (node (lf 2211918) (lf 7379517370382741323804) (lf 2211918) (lf 2211918)) (node (lf 12148170915) (lf 1053959968065929302) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 1941693)) (node (node (lf 14429905047) (lf 8486322028001467220020) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1103483073171226636) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 7674728321559367811092) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 123708011454623) (lf 954863184077553718) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 1103496270263746616) (lf 125907840311491) (lf 125907840311491)) (node (lf 7986798631) (lf 7674728330355460833316) (lf 7986798631) (lf 7986798631)) (lf 3539285))) (node (node (node (lf 1089541) (lf 954873081225707592) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 9150566957436944203852) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 6789149491433807593480) (lf 130306155323533) (lf 130306155323533)) (lf 974947)) (node (node (lf 9731940489) (lf 8486511165991677591580) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 1026943868799320160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (lf 3187075)) (node (node (lf 1515657) (lf 9150485879449511854132) (lf 1515657) (lf 1515657)) (node (lf 12953559213) (lf 1103473178237517846) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 8560036930209727168534) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 6644097059) (lf 1035927978309894198) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558850879554) (lf 1103512766159634536) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 66528037642343) (lf 8560289140584953397286) (lf 66528037642343) (lf 66528037642343)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 1035944471856726100) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 9150548947436481200212) (lf 130304007577741) (lf 130304007577741)) (node (lf 909391) (lf 7231952413996934955016) (lf 909391) (lf 909391)) (lf 1728691)) (node (node (lf 10134659219) (lf 7084369473998944649260) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1117018060370149476) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 8560226075896518934540) (lf 15101255893) (lf 15101255893)) (lf 3260681)) (node (node (lf 86322065875085) (lf 9150593965840568942644) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356228129) (lf 1103486373316771876) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913040483) (lf 7231844337501482516506) (lf 6913040483) (lf 6913040483)) (lf 3162431)) (node (node (lf 125905692565667) (lf 9150566950839874437184) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 6124985639985762959368) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 8560226100085774745656) (lf 15638241481) (lf 15638241481)) (lf 3424627))) (node (node (node (lf 1269899) (lf 123154363039840) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1117009263874408532) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771788) (lf 8560199052099731406856) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16712130791)) (node (node (lf 10182981059645083369476) (lf 8486529189186280128556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405189058732695606) (lf 1103475376321282056) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1794139) (lf 6789122476433113088020) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 10671579287) (lf 7896071254737473241142) (lf 10671579287) (lf 10671579287)) (node (lf 565315) (lf 1103483075184492586) (lf 565315) (lf 565315)) (node (lf 1603336999258325028) (lf 8781478929385495396384) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211)) (node (node (lf 8486322024707295297670) (lf 9150539933640156676168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 7231799291609604079624) (lf 129206509478091) (lf 129206509478091)) (lf 1071985919098699946) (lf 900805696441352220)))) (node (node (node (node (lf 1335429) (lf 1116991672963498036) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 9150620998433449492552) (lf 15637880969) (lf 15637880969)) (node (lf 121510062301387) (lf 7674566185375712411656) (lf 121510062301387) (lf 121510062301387)) (lf 131407344681134)) (node (node (lf 1433745) (lf 864776897878818844) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 1117010363788755030) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 8559955859918876213260) (lf 14698586323) (lf 14698586323)) (lf 14093884494345342271550)) (node (node (lf 12416458903) (lf 7527136372163099492404) (lf 12416458903) (lf 12416458903)) (node (lf 12819259547) (lf 1103503963892465676) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 106113677893777) (lf 9150548930943806783542) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 1103509464806129726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 7231952430489609371686) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 109960223391816) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1008918475173527628) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059)) (node (node (lf 10805715081) (lf 8486529180390187106332) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424645268) (lf 1053965465624068192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8781370831999322030092) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 1270064574820999186) (lf 9150539922645040398388) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12684992669) (lf 1103496267982045206) (lf 12684992669) (lf 12684992669)) (node (lf 6510338129) (lf 7453313350578433622038) (lf 6510338129) (lf 6510338129)) (lf 3326257)) (node (node (lf 11476983971) (lf 1116992771602710582) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 5903588682303826657288) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 8191183124523274141738) (lf 62129454227529) (lf 62129454227529)) (lf 3342697))) (node (node (node (lf 1237127) (lf 981902375571374166) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 9150593983432754987092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 8560117987306438590472) (lf 16040730831) (lf 16040730831)) (lf 2007253)) (node (node (lf 10403111059) (lf 9150404810258172526636) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 126452293828710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 6789077440436839301140) (lf 1843415) (lf 1843415)) (lf 3195149)) (node (node (lf 88521223348365) (lf 9150611980239078457396) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 1103503965503078436) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 7674728324857902694426) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 12148056197) (lf 1026926275673751616) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 7231790284410349322248) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 7674755369545411149892) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 167133284139057) (lf 981902374027870294) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (lf 16577781943)) (node (node (lf 12147990677) (lf 9150620983040286703660) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 1103489669972656136) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 8191075026037589147668) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079)) (node (node (lf 14966579351) (lf 8486367065097252634678) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1103509463463952426) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 8560172043696106668064) (lf 128108474179749) (lf 128108474179749)) (lf 3342667)) (node (node (lf 15637733541) (lf 9150548940839411433544) (lf 15637733541) (lf 15637733541)) (node (lf 120410416439491) (lf 8559964864919107715080) (lf 120410416439491) (lf 120410416439491)) (lf 15906676941) (lf 1035913685531148316)))) (node (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 1044936279761125512) (lf 1117002666804641864) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130305886871749) (lf 6125057697579801018376) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913489)) (node (node (lf 1695883) (lf 900805694897848348) (lf 1695883) (lf 1695883)) (node (lf 31339638464533) (lf 9150612001129799385178) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 8559964867118130970636) (lf 14698569875) (lf 14698569875)) (lf 1040449)) (node (node (lf 1515671) (lf 8265006135112823734324) (lf 1515671) (lf 1515671)) (node (lf 104466222497946) (lf 1103473178103300116) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825364451415) (lf 6789095455934860443670) (lf 69825364451415) (lf 69825364451415)) (lf 3326247)) (node (node (lf 15101075617) (lf 1008906379606097974) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 1103496271471706186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999206) (lf 8560118003799113007142) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 1008918475777507404) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458404) (lf 1035940071998275660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7453250292487068925960) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 14027071633) (lf 1035913683719208988) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 1117015861346893920) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376054807) (lf 8560054939110678544396) (lf 6376054807) (lf 6376054807)) (lf 3326211)) (node (node (lf 14698127515) (lf 963869283820683316) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 1103473178908606496) (lf 12953575607) (lf 12953575607)) (node (lf 15101321437) (lf 7674728322658879438870) (lf 15101321437) (lf 15101321437)) (lf 3506485)) (node (node (lf 8338730055520019054755) (lf 8486403099391829803072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 7453115184498247565320) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757368004680) (lf 7674728341350577111096) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162479))) (node (node (node (lf 145140366778372) (lf 1117010364392734806) (lf 145140366778372) (lf 145140366778372)) (node (lf 12819243183) (lf 9150611997831264501844) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7674701293364533772296) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 14161240211) (lf 9150539918246993887276) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1117021358905032810) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950549) (lf 6051225691885624573972) (lf 16711950549) (lf 16711950549)) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 9150620987438333214772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 1103483074916057126) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 8560027928508030550048) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 161631833481250) (lf 105561572900928) (lf 161631833481250) (lf 161631833481250)) (node (lf 15638012041) (lf 8559955857719852957704) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962059) (lf 8560289157077627813956) (lf 131407411962059) (lf 131407411962059)) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 9060728944) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460881) (lf 8634085150467459645526) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 5682263784414951669772) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264484920)) (node (node (lf 1237015) (lf 1116987274044571692) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1103509461182251016) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 6789149498030877360148) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195163)) (node (node (lf 158333969637404) (lf 864791192469504054) (lf 158333969637404) (lf 158333969637404)) (node (lf 1613893) (lf 1103489672657010736) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8560226086891635212320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 12416508041) (lf 8412724213885960978504) (lf 12416508041) (lf 12416508041)) (node (lf 8634004080183119200394) (lf 7231817306008113594376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 963864887317676076))))) (node (node (node (node (node (lf 286739) (lf 1053936880133685292) (lf 286739) (lf 286739)) (node (lf 15637815461) (lf 1008916276150272072) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921925) (lf 6125039683181291503624) (lf 44535388921925) (lf 44535388921925)) (lf 110621361578709332567834702)) (node (node (lf 7527046280383705464964) (lf 8486276978811053899804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 9150611998930776129622) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322190992) (lf 6493920523659648335884) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007261)) (node (node (lf 1252047979033059346) (lf 7896026217641687826484) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622837) (lf 1103473177566429196) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 8191183112428646236180) (lf 14832853149) (lf 14832853149)) (lf 3244321)) (node (node (lf 10805829789) (lf 9150503894947532996662) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 1103512762401538096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 8560081973902582349860) (lf 7047274535) (lf 7047274535)) (lf 3424597))) (node (node (node (lf 1597587) (lf 105562176880704) (lf 1597587) (lf 1597587)) (node (lf 1342130966025822242) (lf 963882477960216652) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 130306155323589) (lf 7674584199774221926408) (lf 130306155323589) (lf 130306155323589)) (lf 62129454063665)) (node (node (lf 1695903) (lf 8412679153700431380508) (lf 1695903) (lf 1695903)) (node (lf 103915996995733) (lf 8486529217773582450784) (lf 103915996995733) (lf 103915996995733)) (node (lf 1531270608053633044) (lf 6051252709085342334988) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 925761)) (node (node (lf 1515669) (lf 8265042163909842763828) (lf 1515669) (lf 1515669)) (node (lf 1548461) (lf 1103496267847827476) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973774) (lf 7674584207470803320854) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440941)) (node (node (lf 2885984291) (lf 9150611981338590085174) (lf 2885984291) (lf 2885984291)) (node (lf 6912860233) (lf 1103512764549021776) (lf 6912860233) (lf 6912860233)) (node (lf 62129454243941) (lf 8191291208715307974694) (lf 62129454243941) (lf 62129454243941)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1117004866230616140) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 7453277314084833198088) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1812111379) (lf 1116978477951549468) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1053967664647323748) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038103) (lf 8781478918390379118604) (lf 14967038103) (lf 14967038103)) (lf 3178761)) (node (node (lf 15944730714125) (lf 981883683269722164) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1103475378200330276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305041) (lf 6051252716781923729434) (lf 15101305041) (lf 15101305041)) (lf 3227961)) (node (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 5682263782215928414216) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8560199078488010473528) (lf 15638257865) (lf 15638257865)) (lf 3457393))) (node (node (node (lf 1187977) (lf 1035951068658057312) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 1053958868554301524) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 8560172030501967134728) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679)) (node (node (lf 46732801122309) (lf 1008900882047959084) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524816023607) (lf 1103469878763061256) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040033) (lf 8191048004439824875540) (lf 2040033) (lf 2040033)) (lf 3522835)) (node (node (lf 10805829783) (lf 7379562420672666271798) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 1103509463195516966) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139018789) (lf 7674674284960909033504) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 15503515811) (lf 9150503904843137646664) (lf 15503515811) (lf 15503515811)) (node (lf 12175328513094859710530) (lf 6124994647185017716744) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1071986469458690218) (lf 8781695128555888640080) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 1035926879402246196) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 1026930674659786824) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104516) (lf 7010483398720960593928) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407344877774)) (node (node (lf 1187979) (lf 7896026204447548293148) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 9150639020528540401750) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (lf 1810621)) (node (node (lf 7896026205551422750854) (lf 819754095744565300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 1103486371706159116) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 8191237155624174780436) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 10805813393) (lf 9150539923744552026166) (lf 10805813393) (lf 10805813393)) (node (lf 125907840344261) (lf 1103503966845255736) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777123) (lf 6789167522324991524902) (lf 131407277777123) (lf 131407277777123)) (lf 3359063))) (node (node (node (lf 872488965) (lf 1008916276754251848) (lf 872488965) (lf 872488965)) (node (lf 15771984035) (lf 8486511192379956658252) (lf 15771984035) (lf 15771984035)) (node (lf 121509793800333) (lf 7010510420318724866056) (lf 121509793800333) (lf 121509793800333)) (lf 974931)) (node (node (lf 10805715085) (lf 1008892085954936860) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 8634112177562782056544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 7453205258689818394636) (lf 14832804037) (lf 14832804037)) (lf 3195139)) (node (node (lf 828750302433935496) (lf 918833287546896436) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 1103478675795738646) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926440472734) (lf 7674611229068567592982) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244337)) (node (node (lf 11208532131) (lf 1053942375879884854) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387750466) (lf 5460866824533992112136) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 62129454243913) (lf 8781650069469870669862) (lf 62129454243913) (lf 62129454243913)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 116557293158484) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9150566961834990714964) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 7453313342881852227592) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450)) (node (node (lf 10403094675) (lf 8264961094718503436332) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1053968764158951526) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150857) (lf 6051207677487115059220) (lf 14430150857) (lf 14430150857)) (lf 3293449)) (node (node (lf 103914386186389) (lf 1008905281033994292) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 6789149501329412243482) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 125906229436579) (lf 1008911877164236864) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035269) (lf 6493920521460625080328) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 8560289150480558047288) (lf 16712016073) (lf 16712016073)) (lf 3473779))) (node (node (node (lf 1400971) (lf 1035953267681312868) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 116556689178708) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 8781559980984648679432) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16712130775)) (node (node (lf 10537312403) (lf 1026915280557473836) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058732695604) (lf 1103478674856214536) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 52232909840411) (lf 7010483405318030360596) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 12819095707) (lf 8043645207327418089526) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1103489672254357546) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 8560145022098342395936) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244363)) (node (node (lf 11879637157) (lf 8043744296414825070664) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 7453160220494521352200) (lf 120410282221763) (lf 120410282221763)) (lf 15906726117) (lf 918820094950866972)))) (node (node (node (node (lf 1597573) (lf 98965107228724) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 1035937873914544200) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323595) (lf 8191075019440519381000) (lf 130306155323595) (lf 130306155323595)) (lf 131407076245678)) (node (node (lf 1695889) (lf 9150449837458353291292) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 8486511200076538052698) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 8781316788803793485836) (lf 14698602707) (lf 14698602707)) (lf 1040505)) (node (node (lf 1319063) (lf 7822284277342989189172) (lf 1319063) (lf 1319063)) (node (lf 12819194011) (lf 1103509461450686476) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034775) (lf 8560226080294565445652) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 123705863938193) (lf 9150566945342316298294) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 1103496271069052996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 7453313359374526644262) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 109960223506504) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8486529206778466173004) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8191102041038283653128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 11879456905) (lf 1026906484464451612) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1053965466563592288) (lf 1499191) (lf 1499191)) (node (lf 6376054867) (lf 7231862344203410636812) (lf 6376054867) (lf 6376054867)) (lf 3260675)) (node (node (lf 155037179535378) (lf 8043744285419708792884) (lf 155037179535378) (lf 155037179535378)) (node (lf 1564735) (lf 1103509462121775126) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7674674279463350894614) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 12013854883) (lf 7527172407557188288576) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 6051162634893771505672) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 8560118005998136262698) (lf 66527500738633) (lf 66527500738633)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1008922873220038740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 8781478916191355863048) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 12013723795) (lf 819749698637578284) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1117019159881777254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761481) (lf 7231799298206673846292) (lf 1761481) (lf 1761481)) (lf 3244301)) (node (node (lf 103914386137229) (lf 1026919679543509044) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 1103509463061299236) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772459235) (lf 8560172040397571784730) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 15369412773) (lf 9150611986836148224064) (lf 15369412773) (lf 15369412773)) (node (lf 15638077641) (lf 7453151213295266594824) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 8560199085085080240196) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 1206988891270258692) (lf 126452897923174) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1369155863667154988) (lf 9150566962934502342742) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085573321) (lf 8560289124092278980616) (lf 123709085573321) (lf 123709085573321)) (lf 16577650871)) (node (node (lf 14295474325) (lf 1035922480751755308) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 1103492968507588616) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 8560009907512451268628) (lf 121510733373595) (lf 121510733373595)) (lf 3293463)) (node (node (lf 14966841503) (lf 8633941017687197483062) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1103512761998884906) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 7674755349754201849888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 12416589991) (lf 963880279876485192) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 5903651732698609958920) (lf 129206509461699) (lf 129206509461699)) (lf 15906676909) (lf 1116978478823964700)))) (node (node (node (node (lf 1204363) (lf 1035927978913873974) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 109959619412040) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 1302663) (lf 9150485866255372320796) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869924) (lf 9150639022727563657306) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 6051225687487578062860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991345)) (node (node (lf 10805747849) (lf 8486367063997741006900) (lf 10805747849) (lf 10805747849)) (node (lf 103366039781530) (lf 1103475377126588436) (lf 103366039781530) (lf 103366039781530)) (node (lf 12913288357932669026382) (lf 7674539171474529533974) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3162411)) (node (node (lf 123708011454609) (lf 9150593966940080570422) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 1103503968053215306) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108013067185963174) (lf 8781478932684030279718) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 1026932874287022156) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 9150621000632472748108) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 663631) (lf 7674611221371986198536) (lf 663631) (lf 663631)) (lf 2007251)) (node (node (lf 14027202705) (lf 9150620974244193681436) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 8634112179761805312100) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 8560081960708442816524) (lf 7986667543) (lf 7986667543)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 9150548929844295155764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 1103489671583268896) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 8191237156723686408214) (lf 123710025212113) (lf 123710025212113)) (lf 3522869)) (node (node (lf 1351717) (lf 900825486107148352) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 7674476113383164837896) (lf 5436416009) (lf 5436416009)) (node (lf 13282196226605860044872) (lf 8191237175415384080440) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3244399))) (node (node (node (lf 145140366778372) (lf 117656804900950) (lf 145140366778372) (lf 145140366778372)) (node (lf 16040468655) (lf 1026937271729553492) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 8560145008904202862600) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 8412679162496524402732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 136347898544240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 6125012668180596998164) (lf 1843413) (lf 1843413)) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 1053941276368257076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 1103486373450989606) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 6789149504627947126816) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 161635054706722) (lf 1116998269160849472) (lf 161635054706722) (lf 161635054706722)) (node (lf 1044949476249731208) (lf 8781316786604770230280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 8781695121958818873412) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 112710479093893) (lf 9329164400) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1008923971792142422) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 5903624713299868942348) (lf 123709085524113) (lf 123709085524113)) (lf 16712130793)) (node (node (lf 152835740327954) (lf 7084369478396991160372) (lf 152835740327954) (lf 152835740327954)) (node (lf 12953526453) (lf 1103512759717183496) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 7674593213570546450452) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244315)) (node (node (lf 158336117121052) (lf 7822320307239519846454) (lf 158336117121052) (lf 158336117121052)) (node (lf 46734412161093) (lf 1103492971191943216) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 8781587015776552484896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260753)) (node (node (lf 15637880999) (lf 8486511190180933402696) (lf 15637880999) (lf 15637880999)) (node (lf 8634058124478226456714) (lf 7453178234893030866952) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856929895) (lf 963864887586111532))))))
set_option maxRecDepth 524288 in
private def p27654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e11d803900ed1ae600686b90e353db606280fe9ed7009c1ce4f698d4e060a175c0c505d53d9e014839c9c731ac4114408d811a188471c4ef9814e3be27b2c69f15453d8e05f8f6188a602aa7afcea900f53d7626a85309eb706940ee4f5984f202aa76aced50e9d3d5e310846a9eab0d3c0be4f53897a1d827a8c2c11c7d3d3e0188e729e9b0b043994f4b80621f927a4c2c101fd3d1e05580b10176058a7a2ce650d8d3d0e25a85309e831a9413a45358a6a11ba79fc6a515453ace75981829e0f0dc47834f3d81923b8a79dc00303b93ce629b81828ebf1d7c3b6c7e30ed91b6e037825901550ffe03883fe80bf023436d87e10d8e017c0018e409cef03240804761811a39dc08046df811a1b6c36f87e10faa1b1c3b08f379e1e0eaa201c07108053cd602b825b01553cce1e284689e57116c7954f3183be3cbe001805a9e5b114c2984f2b84d21852794c34902f93c9e017807a9e4b162c030472380be1b2c3914f23888a3c0a707c2751c1e38fa790c43d06e23c7e1df83ac9e3b112c78dc5871e053c663bc846a9e2f0eec0304ec180020172379c2b70de51b7604686dd0fc61abc7604f1584d61852789c2650c293c462a484889e1f001402e46e58dca0232786c03300b93c2e1df805c9e1310142344f078baa0fa26f9c5371be53c16365877c9e070f040304f018d8e393a77fc08d069e38e671c82749dfb051403c4efb8b163a5277cc0a50c293bde1608e549deb00cc138805b1de71b2c3974ef1889a1f1a777c12702b9396e354817e8ebb396c3ae4eed869e09d2775c53708dd3956741879d0e36077400380031ca93a0e36786f71d053ba60a0817e8ea31f043a84e5d811a39740c14ee7889639ca772c0c51dc712f40804ee19cf21bfa392c79d0e491d6e3ea875a8ecf1d543b34ea99d520232731c08d1cc604ca6f9c08d08de37cc36d4edf9d7605f276ec69715953b6e03b805d1db31b2c36b4ed7819203fa759ce790e0d38de03580b104923aca35fc6bf0f011ae63ce86b89c1b045c26547e5811a38dc02e46c38d861e2a3c9c7e50f251e163f287848e3f1c7c70682709dab1f5438b8e3e9da706441b44ed18d3e2b6a73dce7b02091b86370808c9d9f112c73a4ecd889e39d2371c6e301193b2e1e38ec9806a017a763c4550c293b1622a80aa9d87116c2964ec186e20032445c0ad11153afe3f0871e9d7b1f5438b4ebb8e0e1b2e3ea86ca820f023473b81069c8339040ef4eb1846a3ac275cc1a503bd3ade3908e7f04e51b563f186d49d2f0efc356ce970d5a3ad636380629c9718e472587a29d6701240414eb183563a5411387151d5f1f8c3904ead83320da2755c145011a01e4754c6db0fc21b4a445c06b0086020a443c8871116070445a4ea79c823a52752c7670d7f023435f86e49d470adc35ace4103c1018604686db0dbe1ab435a86c70ec20182750c7d50ec13a7e71d82749d3b1c6c3ce87649d1f3a3c74a4e9b9c7609ca74cc6ad1d2f1b6c0464e958356077a749c371097a0eca748ce8d1d1f11347204e8d8b16077a745c02f00b53a2627783e89d0f00bc7394e85897a0412379c08d0db61b7c35686b50d8e1bcc741c05b000203fa740c07704e21b5473fc7e30e5939f60388451015539ee73b808c8e671ccc0464e798faa1bca73bc6f30faa1b7a399c6e11c0e03fa35dc6bb0e650186030800507590bae14e82eb01fe1d0c377c7e10ddd39d60198e7380b639c60468e379c6e1b1a737c4bd020d39b615b80fe8e031f0438046b18d621c82727c03300b51c4e72787129cd700c402d4e6986a209c2733c7e10e251bf63f186fc9ccb1f843ae4e638dfa1f8c36e4771826a0f9438087c10ee13986381817e9cbf10ec0be808d1cbb38dc3814e5b8d5a1b1c02d4e598002016a72bc1dd0deb1bd43e087189cab03fc729c05b1ca31bbc727c7e10d8d393638286eb8fc61baa725c7e70f9539260d58e479c820772722c6df0119390e35d871a9c831c6c04686bb0dc538fe0d581dc9c7b09c471dc08d1c731cac71bc7e10db538d635686db087e0232719c20706d11ac635887c78dba0232360c6c10f8d386e70d87418d2e1d0270dc8fd0d3223e23a0c69f11f51b1636287408fbb0cbc2898e1a8d871b0c3ee4e31821a0b6a39cc7e50e7138be19480f51c5b19441458307055d38ae24884a48f9b1f3431c47878fb61e1a714c0bd06d1389e3c187918fce1e423c7c7e70f1d389618d831d052a08c2711c2a11c431cf4361878b0949387e24984f29c3b144c03e819702bd386e0ca807d02bd386619786909c2f0984118448b8be214141f984328903120404b848a9c2b123c2514e138026009c1cb41b3836606c418f4a3f86360c7c51ec06f0362098c1184a398cae0bf419582ac946f28dc51c85a70b6628fa51cca430b5228f251bca3b147216b451b4e118006077c1398e0f8e2638363f0872a8e9b1f843a64e0b865a1a42704c7631c0f1f0437a4e05864a0a2c1564e03813a028c0154e0188b602aa6ffc50b086937f62298dfb82d614a23cdc7e10f350686048809f034137e62a28df788a612226fac75d1be71f843bc4df184be185a29fc53f0d2114ae03883731be1149e29580a70a4d37c6209845107f537be28986908f4b1f943d24ded8a161a4223fc3e309e911de23b847f015537ae0da826103d928ce23184671465) (q (ReplayFast.packedGroup 6 0x38425250898cda1a0a843c49709fd21fe34b869f10fd42160ce8368a0f701c40378f9700d6008c00885f120f5420e3e590818f16128a83fc78b0f9541f62898434a0f710dc21a8479073541e62b5873b8f521cea83bc283054141b6197806b00da41b283acce9028a3202839c54f0ad541b6286819902bd3fb639f878c9a9714542794cef8f5215a2655c4451fd9328e651906d19de051c6554ca39946352a809c65720251f363e68706a0e3122421a506f9db23c9a670c32f03220d8a651cce10292328a836c143028a322a835c04b010d41a622d8616a0cf409419a8084a0cb150c2975063817e121a830c1a50d55112622483710b160eca82fc0c90ec141762238e98838706940e1424581620914043505b8ba608c282cc1690155415634b9054a0af16dc2d98a12a0ab1a7c56a4a0b8b5a16c42d48a0aa0a71a7c34b8a1ea0a3413c82886990d3a276a828cadf0d4e277a827c69f0d2e1a8c4ee483f8a9e15b2415d04f10560e0c41f504f870a0dfc418504d9fc60eaa825c0bd015e3242824c43f077e3f8c1d85047805e41162048078a08713bc1f24133819204ca820c06f04c602aa81fc5f10bcd40f606280c918f940ee35786c88e4309c43908224844f069c11a8226a07311342c183aca06f188413a503582da0354087424d849a40ce0588086a0630cf41488318a05f116c6f84307860e0aba816c54d0ad540ae07a82aea053098c1a350278166121a3d3c5690f4e1ee21cfc6350ad90e561ca8017073d40960598086a047012c20f8373072d40863218578a03f1cfc14f501d85160c7a80dc7850f4a15a431984a2892b1254259501985fe0ad280bc10d202b19dc265501386561a42808c3910af9403e33b810d05b140362ab85e4a01706641b150098a0a0fcc27d50078a0e401609e84fca007156c01550018f2a1e1c2524fff8ab615640154197864e1a420c4c197031202aa7fec5570af13fee0d882309ff309ec1b045db8a9e176a7fbc30b0d0513d624884f49feb112474c4ff38a261f7419780ab00d6057a7f8c5050a013e860be8fa100ed3fbe02580849fdb0dc41e08fe49fd705ac05e8f609fd30d3c19c4fe78a1a058a7f2c3ad1fc73d1402e4fe1808602127efc25f08aa184a304c61d0b0618227eec2bd01fd3f6e03b8fa102fd3f661a78ede9faf15d41e983989fab131c0874f978bde3e5a75bc235034e3ada7e9c6c700b91ae635c81de9dfb00bc77e4f798ac23de2288c5110d213f460ae8513010d395e1608e571eed3f3e2a484809f9b1f541cb4fcb87b212227e4c79509e13f1e0ad823c9f8b0694727871303b90a2614482ac9f8705140be4fc188823a621afc35f0d213efe01783c5081a3ef602e8ed900f13eee12f827e9f7317c42f54e618dde39827dbc5570aed3ec61a383291f613b5615d8ed49f6b02a42414fb384ba02c4124827e9f630a4418f4faf868202aa7d6c25d02ee3d8a7d5c1771c013ea630b86150aba17aa7d3c36d07553e96066810e9efb05cc02a8f7c9f4705fc03c8fa18daa1c127cfc7d507353e7601781451dbd3e6e15f8ed69f33116c7c34e0184d638027cbc5570bd53e5637686d69f2715742cf4f918dea07827a0c6cd0d9e1c2435d8f4103053aee75d817e9f1f103403c4f8d8d5205f272dce5b02f91ade0808e070d6d3e2e32886909f133a647304f199d323c627c3c26b0c2d3e162a084889f0717ac2ab856103b53e0611980869d7f06ac75f82289e3f1b2c02e4eeb86da0eb275bceb7044d3a7613583469d2715d41cd4e8180ee1f9e3e686d68fc71b2c03147e1816610a4043471f846a069c38f47db84e61a9c13847d586ee0dd432747d38092093c21880868fa3016c7288ed68f9f10c434847cd8d96016a3e4c02f1dbd0b7601c823b1d010b5616a864705b91f0e74e83ac8f83110477547bd888e3a4a3ddc43f1e3d1ec63ed87cc8f4f1f6c3d346b38faa1aca3d0c7d50f611d1e3ea87468ddb1f5437646ab8fc21aaa3b5c7e10f791d5e3f0876a81971d5c065473f8eae1cfa3ccc7a10f311e2e3d0878a8f6f1f243dd47778f921dda3b4c7c90ed11ea63e487a88d7b1f9c35e47b58fce1eda3aac7550f691e7e3aa879e8f031d543c0479d8f3a1f0a3d9c79d0f651d2e3ce874a8e231e7438847498f821d22384c7c10e111abe3f186ae8eb31f8c3ac470f8fc61c3a31cc7d30c711f2e3e886388dcf1f3c31c46bd8f9618e2065c6e70195003635e800c8d6f1adc00646b38d660032357c6af00191aae355800c9eff0c947164e1780de385a6fcc0bd1bf10fee03883fa811701ac045408780d6021a2bcc6530af10ac632b82b08567195c15943fd80e20ff2200c071080107b602b81ec846301bc118410f80aa043a042c06b0109020e0358082811301ac04445778ca615da2bfc6530afd15ee329857a8afb194c2be44b38caa12ca157c657055d0ad632b82b4855b195c15646838ca21a0a09fc06d027d381632b8e049bd7015c6f54f7d84d63b1238fc71f044d3b7e76f805a9ef7031c0a181329ef3157c01547298be21a420adc7c90e5105660ad868f02b139fe1a782708e4339fc39044338bf210ca7bbc2c11dad37f62a28dfc9eeb1a940c144978a5a14bc24b85009ee702f424247538f3a1d4a76aced506713dc615f8e548e2f1c5c3ea874e8eeb1d543ba46fb8fc21bea7b7c4550869) (ReplayFast.packedGroup 6 0x194c3488bb3077e34dc6a88d99078203246e68e7b1b1200cc0d28e4f0d8e1bbc35583a1020133961df8dbc99870074007839b0bea0e5a5edc3bf1acd2f4e1df8d72898b131409381231ad113161da83bf17a6151c26f84c5024e36fa262c01d001e0e6c1cb86530bea10142148691024e2ecc6a984c519852f4e0938dca978f3aec72748759b7a15046df4801866a20022d0c5a110e7122c434c86b0d3e21a2437c83d10bf118c434483589be0e5a253c3b50146024425383bf078220d468b8f851a3520d625383b5106a42b41df8d051a160c246814835876a129c1dd8f95077e16840488057003a003c41a854119fe34342a1853d19e6137c73d90bf073633e434885630066069472786c90d9a1c3c38481c502fe08cc0a080831922051411c8ce50626340241acf951a2a343c2a4854719ea216c2028427082620d46898ce7088a0dc442784ed09f60f94256876f1cf61b2c7278cfa90b7028c0488484906b10142148c93098b051443944a7894e014c1da80a3012213542628835217113160298bdb094e135425a8057179a01545e28ae3076a007400790ad17b2430c21f84d30736130c26285710c9e21bc82f8bd3062a2f1a405c12b1791129e0298bdb1016014c02a854117b2430c26f83b5106a0074007839b076e0ef42738bc50d860ea42e184a68d87217434b885e894f21d4425885b097212fc25386c30cf9202e029880b17b516861da80a30122014c29988250b4236ec85cc48917b136ee2998dbaa16b0ee463150af8416309a6ddc5a1076a028c04884891b7540ee2aa85789fcb08ec7af4dbb80a62094409c12718a1202634d88808b4316840938dba8b4320941da80a3012220241e084891a2d16762d086430b3920266dd8825076a007400783bb1f2a42b46868fe5095e20241cc88131a17082c67c48138916340c68586a105fa204a685c5f91c15340e02b8cff034a015466c809f1caa393c77b82b70d8e342c7338e9d03be162c68c480980ae33fc2458563072215d467c8033034a202411981c50e1e1b2402d48098122003c0438c91101208ec1088d0290131a844044fe5876a0eec8568d0d00ae33fc02a8cd90916007400784eb073639ec25a856319f200cc72781a50d8e1b24377870f0422041408081c51a060b0406482351a16339418b8d009f2b007400786550ca60e6c5924dbb904a0ed405180911b7612246824dbb9b760ed424584eb09623e526e0c3bb078237027cac3b5104a42b4749c3bb1b7936ee41283b500ae015400e800f096a134c1dd83c11c5a2e346e58d991a6e36f46e684c509860e6c73d85711b12193c72786c70dde040408280c90582354418a8dba9cf700740078e929c5b0ed48564bb38032003c0a7832501f521ce01787e700f1207e0a4881e90e30fcc2f2486f858239ea436c5f9010210e2412c46709162092432c1a51c8121661b883e4909f027c00c8def027d204e4048813038221c2414c829176a051c5fb48298292050c5d94827838215ba412c6a110f1207e03c8f9501d5122e26c88290b8a207c245885710370ea4433448b9036122c40f86a9104a119c4134847a076017241ac0531069210617d90b2906b0ef45ee48318016000c7f2482d80aa014c1de8bf49047014c1de8c18903f122c274881e8cdf0ca4857448b8616138c40d848b0d0619b433790b910da13a4419448b8b96122a3f6c03500ba0e243ac86c88917171426c85cf091620c443783a910b1122e2e78823106a1fb426c80e10b9e208c434801d001e0e6c2d2884f103611841c184ab0f121ea4245854d0ad1122e42d884107520e0c40d845d0146027c029909b10e60efc245852918c9208e40d85cf0d4a20bc423886509b20e0c1df90c88fdb173c3f6881b003a003c85a882321851fb63f684e910360efc85a480b8146027c29747ed8b9e015402990c5105a04bc0c887ed01ca202c1958e2ca18b136486290c98146027c029801d001e14bc4118c64a18f141480950c5876e206a861c3bf00a60edc5ea50c18d4a21f285fc01d001e15cc1cd50bd88d21a9423550bb8ce20bdc34150b980a637a61df83bd18ed36be2fb86909b5b407c8164d439de609ca337c0a3013e19bc29748778eb20e1a436c0a30142015c2c0861710da36b42c18dae90db161c2c58de8903720a433f86810146027c02b805509d213642978d4310360a4416d482990ee0c3485c886d0d5220a285cc69b0d3a209243bc4d90d0619b485b90b9075221da85cc4e9216942de42f869b10ad21de43b869b10cd42d641b869b105d42ce3388682a163003c00d85f50bf2076a857c507027a05726d3c5550b3d208e2e5839a903f20bc35488229037206440d83a90b8a207a6a1c05700aa42b46d38dcb057e350a856c0a30122122279bc6cd0ec60efc79b45e38bc2178c2cc50ab864e0c6a854c097012a1862853c41f06e60fea852c34b04e9428e04180871bdf0ca46f750a189de04da0a5c0af0296020a84fc0c51fb940c602784b1073906260c490968e6f0c8c81845658e6e1cfc35e87df0aca19f284ec3230d21426e1c1854f0ad1426631786311c45425e286854aa08305a482050958d1a1a2c849c15f02ba011c04347a78a9e1e9c2eb4f6b80263daa848c04b0115423e61683bb1b29407e80f87ac902b01ac036819102b11fde40a80e50fed423619582aca117))) (q (q (ReplayFast.packedGroup 6 0x3ac076814105323114858843490c7218c66b4cfb9ba237142ea8db490eb1b1c37783bf07760aac02a8d33018a33ec771887499f70eec1df8e2d1b7901de11d807690c70ed44314cf989420e5a667c533199d33ce00e800f0a0a33b6257839699b7333c3f94cd78556038402a8053025d334e048800f02a60c9c0414cd19db239aa401c5471005333e29b88249893052403c4c458122003c1238082985306ac3574839806e01e2284c01d001e142441c4c2182923e8a40fc037103d12ce32484b2983b122c41288689017161c3fecea507661b0e0058e408557028c1558091076a122440586c300a61ff462683b718a12f7e0298bd598220edc60a4bd180a62f364308c67076e31ca3fec80b0d861ff25e4c3b71869204e5df83b717750e8662283b718910aae40586c305560e8402987fd0a92049c5e444c580a601545f1844b0a2a204c262858117a2304a1d0c2ab10161b0c0298c4d181a0edc2a48c5085572f3440586c30742014c1558c4d08960db4372805300aa2fac25e844b014602843b383b30b02162c30b8c5690071a44266c0a3012210b424242ab874214540bc86c31016200c155854b00a6049c5ea83b910b610b42668bae97bb015c339859e979f112c0bc8515014602840298767076616042c588130c2e31e242dc3b510b5200e2a387fd824e200a155c3a10d86202c15587fd0d212f2e02a805317da2f161db8bf090c30ef485a482b876a20aa401c05321862f623fec0530a43049c57144cd89ce1b0c40580530ffa0e84361880b179a014c290805310c20aac3fc84bd00a60844401836d089605e428a83b50146028402986e50ece0ecc2c0858b1026095c266823b0c2e30a2409c0a301221a2c2a584850bea17423fcc3b50146024402a805317da2ec41db83b900762fc45fa8485041608442028be510262fa2155c05500a61fe4155812717891fe602983b90ff90aae02982ab0a43082c43042ab897a1454225853317ba1fe41088c1d0a420aac0ab8bde8a43014c5e58bcf0a423a6a60ec6890d1a0244007823321452f760298861824e2f723fcc7f90422014c401c127179d1fe60298c1d0ff21ff60938bd48ff31a3419384cd8ffa2184266857d0ff20e0c4014c1d80a60c941948bdf179608ec5d74bcd9016015c0298c2d024e2f325fdc05300ae2bac05180910d2212141058211080a10b460e8c2b177201047f24bdf8032003c26f80fa97af3aec02d4bb3847601ea431c5492159202e1d086c3077633d402a8d33024e335a361c3b5003a003c405839709621b0c1d080a30122015402984df09a604ac2418863178a2f246108bd890c701541df8cf519b1202e36181270742112c361880b176612f44318ce70896015c0298bd9179a2f74209858717ae2f4675287bc90c70e84361880b10c62ecc25e853308960ed4029868117a233e443c885d0a42133473d8bca97a31b0c1d0880b089633cc5d9c053080a01545e28cd9078210a466d8c7b176608446694bb380aa014c5e2802f0782336c02b8cd11026082c667486390160ed41d0805510c612f48568cd890c7202c1d0844b076a015443190ad19ce3362431c053215a2f62405c3a108961b0c02a8053077e0ef45e28bdd097a218c5d9853710152ece029857517961014290879f8d7e11b2290c05300ae2f340d286e50f3e148472080a30142014c2c086030c2e2f7a431c3bf0d860ef40298bdd0d020e8402b8bcd08960ed42e88581041621945e5486180aa192432184ca90ab027c00c8329027d1b0e67d83b5003a003c6768397082621244308053094e0e8428a80550d862f445f58c4f097a42b43488bb309aa2fec27f84ef10a91b0e1d08cfb076a028c04880550782218c69c84bd0d861222431cd0319f60ed400e800f19da0e5c209839b1092218425383a10a2a015485686c30d220ea425e8bb31a6a347427f84ef0b86218a361c4d509ce1b0a681ccfb076a014c051809100aa12242a4812e99db33ec1da80a3012212c46818f1119d9340e02a805302f204ba67dc05319f612c45e883bf1a0933ee02983a1076a112c67d8c510782373473d8e751b1133ee1d083b510c2014c28a83bf17a2048c60685370a96014c02a8beb097a112c66184a710ae1a445d984d917f621ac06481010d2e1be43cf852099f31a5c34f887c90c30ed41d08cf900a61a2c00e800f095e0e5c2538505109e106c212850b18a22f446278bfb09de048c4308537181933e634583b5003a003c2578397094e1414427841b0a26109434783a10a2a015400c83bf0782341469b8dc31aa2373407d84bd09de39ec15688550c9a191c2654cf5889633ce25e8ce79d321d843638e5899cb10147934c218a6e12f442b42a583820a9439d856e9093028c0488427090920e628583969027069411d8f5f00f60e9c36b8ebd03bd168635d8270894f007400786550ca60e6a1d0c5a1094e014c1d088130a8220e2409c3a1094e014c4098839824e314a409c4a70b420e8467283b500aa014c29e8813076e049c26f8beb15e23134661869117662fec06483b700a631341da8057185a315473d8c21034a01545f5843f0ec20ea47204813894e0e840298812905720ac41c83811091339602983bd10250e861dd83a0898b028c048841709090e862d084a7076a015c02a801d001e13142a0853d024e137c672839b1986) (ReplayFast.packedGroup 6 0xb141d08ccf10e50e861da8053003a003c20e839b0732137c2698405095a31a40628371088a028c04f80530ec20e8425e876d092a31c2256c3b50256107400e800f0736137c26984ad0732101406280a3013e014c20d8bbd088a0dc43b083a1097a1db45e08495892a0f92256c00f076a00741cc840501460244029858f0912305220ec12b076a014c00e800f083a00dc2568c69182a11140a4858f080a0e5c26f84e3098512b620e83b5025620d4202803700ae014c2568c07186631242228ea8895b014c2c78c13088a0dc42c7803700e60314029873307420b0436a8c29181e01e460483171051107606283b50146027c029841d083620d45de8405088a0dc43b083a1096a12f43b68bc107ca150424ac4ed0a5110760958053182a2efc1da81a100a631a42228057186a129c062876117d61ccc25a84bd058231c462e841d0a66137c0bf8cc302861a441888c00883b068425380a3013e02440078529091613ac25683910a02021c6698dae858b04cc42280ed02560aac06280e1076a028c0488053003a003c1628495072e0fec25084af09be134c3f786b1177e021c042833502ba13e420e8c708fdf1ba441e883b097a2092374c46110bd1ac601b84ed018a30540a480eb0dd21bbc37d8ee3026a31c427c8c00892b0ed409982c5108a03b409582ab018a014c202841f0d621fbc3f8849518291fc61558037108a03b409582111046333c61047ef908a03b40298bbf077a08445e146b18266107c20283b5058a2114076812b0556014c3588c1518162ed421f8823098b00dc0298f5f04761312358c133083e10141da82c5108a03b409582ab018a027c02980190b222efc21f8ccf0ec22fac25e817f17820504414868189f204fa2c8c2ab0b1f031424ac14910721b541d042c5882620d2099c84501da0aac16281331c5a04ac24a80c50a6615042c7803f10b6014c20284190b22112c6108bc08b2303140298c211ea62f022c7c053083a319224ac0c5076a014c8568541182e10762258f5286bf151c3484133908a0b141af80ed02560aac062805700a604cc20e844506e212546188f4d18b11256062805700a600fc1dc8495180e30646078f490de21abc0d284c58416301224ac3b9007e031402b8053092a310c6158c4b1e921bc435781a50416307a24ac3b9007e031407083b50146027c048805700a6131461c8c2f0d020d3c3b08beb096a12f40c1817d186e14cc0a4848309d614a45dc842b0929131606280531c8a1ccc35982c1034a317c1058c22883b0ed40298c13188e316c1a78beb030614cc8564133908a03b409582ab018a015c029841d182630cc630836d007e0e8437e8c29187a0c5c5ff8143026510760768845058a0aac222841d098a1a243468091001e0c9c85144c58d1e1a3409580c5076a028c0488053086e120c2a084df098a3d4c63244c58d1a1a3c21b831101c2014c41481590fe20dfc3f7441d81da211416282ab076a163c856812b0a8e150426f84e70b221a4422283b500a6216c20286b10772107460c84c5182d1076222805700a610745fd8c38883b0dc42228053083a1b945e084bd179d1ac60298c11083a2eea2c8c0530d0a194c57a84371055163e22280c5076a014c716854110063d4c57d42c5908a218c0768bd1055603145f583a10b1e03b4095884517be10fc66782c50305163e0298c6306da00fc35781a5215d0e863788bc90f8d0b16029884506be0e84076812b17be0d3c162881310c60aac048800f0b1e0edc6678c590b2205fc0a0814301062ff41198317187606ac112c6b1044916460628bea8b1f04ac5ef834f10c62f4434080c5076a014c6318c5d06da00fc5f587c7185230fc2c7817f0a66130a2c7c05302860c5c60044c3818a1d8474c84b50dd2203a162c84500a60d7c1d080ed02562f7c5e882ab018a00dc0a48beb02fe05f42998ccf06920d3c6318c5d058a3a6420e86e906fe03aa162c05315f2028c050809f089a112c63a8c7120d23a742c8858f058a14bc261864e97d71c1c3818e791d322f261d2810086bf2114076835f04222f4243ac6970c15218e02b805310972f24618435f80a6084443183b50146024424284891096151c2fc835e90c72bf41dc8af490970284048830904fd0d7e050809106be1a44193827e906b028c048801d001e20d4241441b894e106a407c80f01d5211615580c51cd61b1c36586ef02020e94722480f894213aa406c8450752212a375c80d0752203a24fc3a903bd10be24f864e81db014c07682ab00aa2fac062886318a210fc21784bd00a601543b08bea885f335c076805310c6314462985431839107601b8ea91891106e42480a30122003c214848320ce142434841a1803a003c2178cec81db0aac018805b07820efc1558031076a028c050809100ae015400d86c70d921d5c36a80ed1b82367469c8dcd19ae15240628483080a104c2148dc7198a11141b883e700f630a42e98233046236da076c6c70dde1b241df82ab00aa21d466b88631a6e031407681a10a863b8c6e541a185560efc02a8d37018a0ed425386eb0daa00c400e800f08360e5c1cc84a1095e15cc0d080ea8837101420e841b083e330403c81a1828242740d040ed85560efc02a8d37018a015c6cc86c90dd61b1c01883b5003a003c6e1837120c230a46c48db31cf615d425084af0732)) (q (ReplayFast.packedGroup 6 0x141c401446d887a11b2155c17105551a060b8868086670ccc8154835806e3122416c51310d920ae285907a9053169c816482582ee3a72411c0b320cd1dc61458770902717bc80647f98ff22034043480f8092076a1bcc3ff07fa0de4802480d802a005c405c23101520ff229cc53902fd200e09e84fe900304f427e864d063d1fe604a8097046200a41fe47f388b6099405547f18332425a3f7c29105ad1dc619283188e1b192c2cf46eb8aae17bc2bc46e9857e031407f80311ca51b76366805a8d8b0db41d746b981660222358c2351cfd184622c82650bc2184a307c45b02ee14b22c8c04d01f5163e6e38dd30baa36da284c385107d13362da85af0b722b0a262c4c3142e17fc50d44c38c0618045084241863e090451f44bb8b4e16d42d98a14895f28345058a08895b00bc74044a780a602b47004495815a3f82236c36f080e0f9220dc34706460c7a1d1c1b51c2d0b0e15d86b48557115c27c852c835b17c42af83f10bc906860b9834681db06bc0f640e38c1e02a430840a19dc204da04fc04b0105003602a8053001a03b404f80a101c604ac5f140e3876a028c0488489077e01540958d208143028404f8055001a03b415583b501c600c41df82c3080a06848568c9919a231220d0c2c3076a06b40d0842b089106b61da80a3012212241da83bb035a1f3c22442c3876a0f041df803100aa028c0488057003a003c24184491a5635141cc85630aea08446938d31034a393c36486d50e1e01dc0e28f811931038e0bc80a1013e003415580e1076a028c048805500a6007400780e317620524161848308922fc41cb8cdb095e058a161c2ab001a015402980e3176205240bc80a1013e03841da818119b642b45f841818a26058a071c053001a015457280a1013e0ed4716844917e2068466787cf10dd028604f800d076a028c04880a106fa0eec2448bca814303b404f812b00aa014c00682ab076a028c04880a117c62fb40718bf10906106c202841317622fbc01b844506e23124369875707ca13b442a8eab17c1038e029800d00aa015c5f380ed055610fc4168ccf04162f9401e81a504222fa40c08bb119a6038c5f0833502861fca0c0cccf0556052411d880119b50286095805500620efc1e08e2d1a8a082c6938d211c9e1b1c36486d5092a399c02a80571a5606940ef83a300ee32646698d1f018e418203bc14900ed027e00682ab013e060405041ad80aa129c5994181806215042a4805503023b9c6914181877615041da805503020b0c0d68d3e8587015420d8c9b035b112c7a74181806214cc0a48bd68143027c2a0854900aa014c00680ed05560ed45728be317e602841af81ad03022ec20d6c44b00aa014c048800f0836419c6698bed080a10645f0836d17de031c0a184ef0ee1060602a8053001a027c07685490a822fcc2258be30a660aac01b814908da2fd4029800d00aa015c5f38587089606044328be48303014c006805500ae2f9c2c3844b01da080c5f4880b1c8212ec25b86e10d6a0a1c0d686390e121b140c0834f058511b6029805504222fa43e386d500ee082c5f240a180aa014c02b8be7076a212426687f8813f0154029800d01da0aac22480a1013e2fc2071c09100aa014c0078cd3010e2f8420f80c70dba2fba04fc82d076a14cc02a8053003a003c09584df09aa2f8c1cd83971cf6158c2028be5013e08445f4409f80a6015402b8be7034a00f421f846d1cce027c071446d80a6015402b8be7034a00f4048800f0da61c0c3868779189207142368bb1046609bc04181410309038e73381df0b022034355830301c61baa050c3b5001a112402a80ed0556028402b801d001e006c01883bf07823514695812b1a42137c1cd83971cf6158c2028d27034a393c36386c90eae1b543878c49038a32641198211204634c46a08235088a0dc41f3905b1a5d12561088d30889301545e583bb077e34f21d0c63f0c76132a188c49109450b1601b8c2082671c540ef409f8746077a006c2ab018a03b41da805700a60074007812b108a04cc25382c5074200340398037013e0c443458509095e33cc1cb8e7b109e1014289882919b601e46038c13180a1b4c1b8906086230aac076812b108a0b1409983a1001a027c039843f08ba0ed402982110622137c3748591098a302a188c01d001e0e5c6618434813f0ef4029882318da10242c7400d855603b44228133058a0e841de812b00ae014c0068c07177230e4667809f042230aa04fc3b50342014c02b812b180e0ed425380c50122015c029800f17d6060c0bf834f0282050c617808517f20c443e7400d855603b44228133058a0e841da812b018a014c04f84df0892304c411800d06e239ec1d48c05007a069435c4449876a04cc00e800f013e137c1cb84050a660aac076884502660b141d0843f018a2fac7b4879e883b1a7c34c8880813f0aac076884502660b141d0843f025603141da801d001e027c25a84d309b20e5c202800d199e040443586f90f021a7c236400d876a00740078397080a10fc06280a30142014c609882306e239ec602803d034a00343b3877508920ecc1f38c1b0b02174c30c409f855603b44228133058a0e8421f80c5083a027c7a98824813f03b4095884500a6028c04f8857097a14bc60b441d855603b44228133058a0e846678857097a0aac07688450266) (ReplayFast.packedGroup 6 0x36ce1bf8e151a82104239dc73b107d2f9628e8be48f571eac2844d458bf61a421c9c07d072534ce328807d0a0e17ec84e4c99a0fe12a2623c5b519ad2f963d88fc8957b26845418abd129d01fe03f8180979f0e0c841438f979e0e3c55d4abd89261ec6141866b0f6129d6098815c83770c2c0dd49ad8a32146c53a45d98a9e17622b7c13d06523fc480383eb135a14ba27ac42302bd11ee22b852888e711cc23d440f87c6103a188c3e3070a0c4427a878902621edc64c831e87270a2c3288329060a0ab415785fb147e0544348429797ca15ba03ecc09157a302c623813d026213a44e7807d1a360c344bb8d330f2a1e5c3c387b70b96347c341866d06220e4c14b4c4789d2273c68d8abd0652172c62386471fed34ce68f8db31a621a6451843938d320e4a68fca9b0d322a6248bc2830922388a03ecabd1816346c03e8c0909d21a9434d8a4515462fe46a28a1e8b93123c8414161812e14ba03ecc09065204f4283807d135a347c0b089170c9a140422b84d90a5d05862e481609a3f01f460484d90a0e0ca47c5813d135a14bc04b81912129347605384828ff3116c294433385fe0cca1ffc45707fd06ce232846113d5058609e83291812141c03e8515091606cc148867119e6347c00a87f902c204843414c479a3a33cc51f801500520e5c2bd4b338c8e1a0a48bc31f20520c6a2e4c329027a2af403e8507181217241488b330ae61fe40918d328baf04ac7774393953228c455883e30bad0e3e2ff8ab28367144c2fa8329188e0e3c1c98917036536ce51a8d3115351fe619489ad02be42540358095012e38947d887f9092d36b622b83fc96670c7c18d8263166536261bf8e1480fb04f4283807d09fd35a62aa857a9a670ca46994d53861233826a8c7d90cf93516248837f08c20f8c251840f1a831ddc3c44d339a3a28fc679857d002a1a2c0b0c15d02c202bc0434d31892211fa599cb33046234be00a8029072d347e68e8a3f0af10a5e51a837f140d06ce1948d1d0bea15dc2bc838d03660a5a4b5c2e912d5247648e82e712151c5e38b83389a3b192c2ad8cf2935b026468e491780d601c4047809d20e1241649a891705ce2412435cd1f10d508b600d81bd045a02aa4a3c06d004233ca32ec65b0cbe19744d64937926e251c28b8940926f146c28c89369a570ca4679815d02c200540ca8086852f0ca414a802b027233ca14ac295052e00aa693c06d00d60582435c99f05c6274241bc259046103ae0758e4d02fd2086410886b106d348e1b983fc957b348c2718abc9a471a6434d869709c62ae22cdc67503d615542e1859a8fdf0cf417a87ee988f15dc623857e9a3f0b9417489709a3b02940bb8e249a37194c2fa8dee90030f5c24441bb8b8a422203ec507100206ec2fa807c9a2b0dcc2004d138c62407a687c0470105342e39d902c9a07011c058808299e70c7c18d8263046133b617188d4868b0a441a2831896672ccc1184cdb891e335e1c1909b0f5742043d54cd38d1e143409f831e99a3123c53b4b338ab62cca405c80b1845333e028839a998b0e1480d4cc3815e020a64dc63b0c7a166264cc2230bb531d63d9876498bf0394617883e98bb0a4439b833d0ce20bdc1d182d698b719c417b82d698b30a0c33486bc989715fc2bc839320053126141829e80fb0ca428283eb027a200427e86490c9a28fc18d857d04c6107c118815f00fa006c8204c478c9628fa61dc1bf0af130ae33a8c3a80fb01f40c7815e90c7194484e480d85060b8c14f48018a0e0ca440042a1854230ac39e45d78aa218142eb480b8d42218a1bcc69712ad06ee405880d0ff20e8c0388379065204f40af80a9014e0fd470184fd02c238940dd8645022204840c882db068d31161918291067a0c6a405c025004e202a621c049010930be3d587ad0e7e1e2c61782a291030ba44404c3b83d6167a61bc1d304a130be31b84a898571e2c2554c2392ca1a6c4a64c218cda168a60fc2e5134930761968f8a982f303c34c869714d9303e537869f14e1302e60586990d36294a605ca6f0d4a295a604cbfb17ff2af434c869715712af65fd8abb0d3e2af25fdc69b0d4a1a8456f497792ee2fe634d86a515b52fbe5f78bf392961a644a74bef8d361a944b14beb8d522ae234ec69d13a71a84351869713a51a765f5869d0d522af25f5c9df0d362742430c6a310c12fa65f486a10d4624725f4c94d0d52248a23dc47b0155061e0c380aa97cb1e2c3d54be182da035409f4bdf8fb21ce43c282a10c6e1292530ca670c0629825e8c6010c0a284a5e7c6010c0a2ac25e5c6010c0a298a5e4c6010c0a256a5dec02b052e2ece24c864e89eb124427a8e270945282628e8a7a93bb17fc53249cf939e1a9c3548a08939f277434d8699139d27764ee86a513a52cce0d8857c95870e0c70a44c38986286255bc8c301ca29b243cc8790d321a5c56c48799da22b7220ec41d10fa1a5c43c4a178d2e1a7c4b14a1590e61a6434f896494232ab434c8aaa94132aec34e89ce92ef2adc34c8ab491030b944bb487392c61a5c4b0486f819e03ea436cb43175214dc5d2486b85ca0032431c697129d218634b892490bf169c6d6485b80a23f5a42ac1751fa918262268608894f01ac253484f80722eca424c3c110c1070e01981c2908b16a482b483d82d6419241dc4451e0d20e60178eda9007)))) (q (q (ReplayFast.packedGroup 6 0x219e139846b0f021cd242bc0b900a605dc7b0482f80de09840554829888a0dc41d5481d81aa1a0240dc3d9017215044a348098bc23c4a3e1c0b308a21064042801707f517362f785cd1ff9175e2ab85e68893003c35090b7001e1124007851b21811716283813d0652175a268c44d034a1f0a245c3bb1bb511262458808801f003c43442fb897a366a00ec03320c23f4a007c4e9105e003c00e84d910ad003e007805700aa014c5f383c109a234b200ec4bd0915003e245851500ae0154007881d0ce20bec42082db0b8a173c3268867105e40541d48856801f003c15f800d09d220ba007c4e901460244244882f003a003c22484e309b20e6c42b88291035134605180910b9e122441785c510ce172c00e800f08920ea41cd84d110ad34ae25e8bfa9053155402b88288fdb0db43f64077806e01da68ec43f1e6d344e2fa9010894f05dc253413b8a0e04ea0e6c5f7039928b61928a2c99e70aec7ad4cd18dc61aec85247c38b161f0c7464c5d878a3b225ffc7190d9a3cc25fdcf37077e381c0808009000241325fcc33103a20ab24bec04f072d25be0358071086d249603680710a01246e22384ef10b1244e489897d05ca2492484c90912de246a5f9c1f305b525be172896e92130ba4173890893bf191432380de92cb26d44ef82e312c92fb6056808697cb04a40b1491d90d62472489c2e705d2244a3d8c7b112092f6e0ac9035025d2ece325864305b1165e2cb864e957b0cbc0cc8fe6839b156c0e68578953f0ca440b4a8f87522a523efc73f0fbe19f253bc673176529a6036806f063d28a60388a289043114c297413b82762082527c25904be179a520c0931a3928fe01d8f8e945b0a2c157433385160cca514c3730055284606281008fd3024c3f4461984d618624f9c4bd20bd27365ed8c0c88fb11f46688a4e934300c402e499790aa04ba4b5cde91bc9054e0a98690851f0a34147802a8fc3012c3f0494788a6120a33bc6771c610206040907c926b405c27548eb81a2034c32748e38be61a42414c5c10cda167a0c3c18f030d208624e84fc902f143434847cb9042205a3dcc33f1f5d1ec64b5867905ca24123d5c4170d211e664f9869913ed1e5e7fd87708d7b34f41df8bec8cb7196c32f89b28ccb40d40ae45db8b5216cc4ad447f847612b2122c09501260d1a00dc01b09be01f211ec5ab15a5006e00d82450cf221e200dc2450d3e1a5c332801b0bb626ca00dc2450cf2305c34f869700fa19940cc850d0652006c326864105161a444b185fb047a11fc2488aa28037091433c8c170d3e1a5c33287970036258c35e8aa28f2f0ccc33245db80fa066419485da803704f400d89cc8e7709741a346bd892208f62a7823c8ccb413c12245098a120ab227ac3850f71091612288290c8201f428683291a8a01f426a82910c820a04326807d0a1a0ca482881990d22305c23f887900fa066428683290a9e23ac332894708fa1af43e587830f321294070818102ba10b40988d4b0fe111fe194813d09ea1402122c47f04891cde47c81c112c111fe26a807c8727288434c8a1c8623111478b4245932e1cec828847f048a0c445478a4115ba2a7c24783850a3a128c3c1879109e604c44e6431180fa066428683290a9e0e4c199873706220e144718a770f56251239bc329145a28a4498847d0a3a198c4d089870bb70cf417a836287270e4c552424580fa265c39d905103320ca4286813d048911fe4cb873b20a229345348a250a9e2734098813d149e11f41f1847f0f2a1e5c3db85db04461cdc4c787b1066624d24e6c07d03321434194824599e60c7c695815f002a091409383688f57123c0e087aa932f20a443c905111d6265c23e89cd0d322a424e6c54f00fa066428683290cc6147460b869911f20ccc50a81c1134226c439b8c45067a088c098836509e609b47e3879693431ec414187950f9613cc3c581311b69265e00d89478d322a82475c07d152a29c456f848f188e139451046658cc619944ca482989ce01f23f4c0970a61006e194813d06360cfc1a08329128e01f409e8cf31c3a006c05583eb0a46200a3eece4b10511f5e0c990968f730e0c4f3473b80fa0ca428685fb1f15124e093836288fb12442498a4c88eb11f423a80aa8e4f1cec14f470b87a6086a34acd130ad508f632f823c8adf1e043854565939a0b8c4cb450983920754015448d8a762d4a03ec07d17fe01f45fd43938622291a186c7570da508f614182e50d7a420c2b287d7053e159c33e422d847a284203ec22d00fa2844116807d047b1a6c3528aca845b138c26c8bf9139e3174116823d1a662fcc4bb8c0b1a3e153c248830d0d3228c453f899d07c62f92186c54f150623ac4d08a350cd607041418e4b0a1108f61c9822d97f2273c62e83290a2625dc605854f045a347c2488e2f17de0c340c8836306d20cdc136848d0d32239c53f899d038219ac28e87b10e4e1e543f4823d09e2175434a448d950623ac4d08abd0cd6070414187270c7208fc39f8073054603840b1422d8652144c605897717f2273c09e856f0fba123432286490c9a251c18d8a3f063e33cc1a08223074608b41f5880308b6168c1c785d90f721e1c0c88db5a11605725fcc4e309b22fe24f2c385070627925fcc9cf18ba38bc352869b17de2fe45498a6f13660a0c2a7866b091e420c1c184e9143d) (q (ReplayFast.packedGroup 6 0xba41a1818f014627220c7c2e905ca25e2051c0e106860ba407284cb0d3e0b8431d86411c62403c133818f0145132e34386891a4e1faa0c7c18f1129125e31d864112a20b6a1a1c93b114a1a240f082e106c20d24329863b0c8206740cd8191099638c41a184970b4a282c3e589410b52214407288ac8f97194c50581eb0fe9125e0b486870ca2195431f80a300da01c404e84971269028e31d864105c238c402b816903c202ac05189511305132e09481e10d120b841b088a51276066c3e5897f0996194c3288349130617442c0887517022bbc018904890eb160443a8af91cd61b3c35d869f04e921d62218621206e1cac3b5887493072e145d2812915fa39ac779903692ff194c2d289410b520b944c149418c7a18ec5ee897f1281260e505884513452546329865103d617424a0c63b0c7e38323e5c6410d1229a2265c93b114a1a240f082e106c205a432086570d2e1f2c265806d00de026c20d44cb83c21a24170836103361ee4051c6530ca2045c09480a315fe2eb45d380310ba2160482440a3814618ec31f8fab099524ee45289298ca21954480c19d09d522960ce819109ae1a84452488d8d2e25020f0c93b09ae24a414e81e1022e0adc7af890103de2cac15e8b4c83c322340f08929053a0b8431d8641022e04a4495895103de0b6c49e497f9f5616624a8cae9165639ac0628e51020524f632986511306269c2da89b092572e9459b8afd018a040c7038d1c911b078449d8929053a0b94174892b040a07e44468b56925724a417281e112562bf473586c70dde3c9c08b8b36925724a417482e512760a7444681ef15d239ac36386ef1e4e045c595488d85c2190432a8657125619dc4bf896703222232495c6530c7619042db85b91c6226922edc5db12a216b44a94929966219ec49e45a98ca6195c78a89290b5224aa78ac6530cae16dc2d88950927b078408b812912792cc60f0893b0ca2195c4b08b31174a135c4968be988ce13544a64b318ca2194c32b89550b6a135c496498b89aa2fa249dc98b03c2045c094893b127b2cdc57e803100b61b1c3778a109277195c328893f0ca624ec2d9893c931719444c58a8191562cc40c98a8093170ba4170865513163c541ae8f618d3e272278ac63b0c82045c16c4b31832222aa0f0c1e116620d7408b8f15053a0b8431d86410ca2195410381fb16560b6c5a2898b057e265278ac2e10c7619043288657127e246417381fb05b6241a598c1e1022e0b8431d86410cae0b6478a8b31120d3c5632082e10c760b64328865513162654598c1fb1201262e17282e9131625b40728191111d0bae2d185d083c307ec32082e10cee081c10986530ca2135c08b8f5f12023d841a485d10b022cc40f08b4505d62cb20f0c1e10e32399c70386c7213e2b947278b2a96632d7c59886e915e5240678a8b5f057e2cc2446c90101ca22327b0c4d513553d7e0b4835d0e753d1e1098ae89e2b0af415d8b2c95033c545404f3789f237ea793c0c502053c960d281e29e2b1aa44e54f138c6a0a7a529c69914a5392e7a288289c4b10640598e2494e3392c2b448b38d3229c2457c8af11653c1e3288c089ddf271c34f89c49dcf107c1ce4ee188523fba62cc54d18b13b6e36a80789173194c328865712aa039445c49ab8ca21a72482c6510cae26aa455c6510cae22aa3d8c7b1120a263c17189c69db3194432a865713da24b4072889e915724fc3288655149a03944554a639162039452a4a598d322b32426c6530ca2195452e8a6d0b6a27b2408c6a713ad1fd607086870d12349c32a8657109a1fd4072881090a3194c32a88510b5a16cc52c48518ca6195452d85a914c51fde07086870d12194432a86571a4e1fdc4284ed18d522a02524c6870d123d1a492c6870c7e02744928528914b195432b88a512720394524471785821c5c0f04ec986163fe2288c655066a1442759c0470115136e1ce84db07310b761a782dc9d3b1a2c346815e915b230434d88ac81d703140754e818a06143409f4bed80862fb273dc0492049396622d8f149ca71aa423747db84763af439787da9bc70aec0f0447988f21a726d2c6890d0e0572650c149028632826d1c5870d8535362f0823099e311347924cad995a368c2c58de2995b161c2c18da4994b32940a381431959329665281491a99337e66f8c8299d718547c9861699c7338c0a28cf099bf337c0a28cea9c9b1c2439843a7874e3a6271ec6970d3e2312717c0c9026938b6197815e9c4b11442424e2386e211141d64e1d8126029c2424e1788a2348a390c2cf05920d9a0d3c1a7046a1c8238fcc8719021c7c6424e019d6603fa6edc2351c79374634c88c69b970514699c03900f11f3e0258083010e0cbc3e7489b913616d445e46c39d4a1b0c1d645d78bde175a614c5551a6525a6227860c826730a4099491587e63fc23b8c3230f721dc436d8360920724544b482e91205245617382e51229370607290768d2b18b434a4dbf9a860172076c26901d936ee0288f6703b536de21e846a9a8b01440ed4305860a075c59982ad0d1a35126dac28f005603c415742b3864a0aca6a5c45707f53516810868285e30cac1784d338b8615e21fcc3f909f522be34c88ae9a5b06ec18585cb217637ac10c42f185e20a225f3c0511451276620c9026935726c4171896090d326ac4ec82e312b9) (ReplayFast.packedGroup 6 0x9ca5f4cc750b752f760b28c7e969b1b94720877500160fa259dc4c70a5d2cce74c8e4116631b1c7974a818b1611341048c89023631ec15f86b494d3162c2268ea11d7a0eb4531c00b1d1929561068bae949b104c70b4a49888a10fc6478c9100e2215a505c413191927467338eb49393018c5d746098c1240dc3108583077a10fc4e4877d0f7e11bc34d860a939318842c183bd0f421a8c2df46098b060ef4310843f0e5e1cac39a8ea10ed61e0481c83b10c12182c7ab846f06d60dc428d85d3080a323c6d68c92938f321c310843f077e33c464189c7192a27240f889f50d7609cc11989d093eb1d943678f0f207127466788c83035e160c3d985bb0ac63c5c6468a2d1a89272664389c7192a160c1df8621087e3204019805d0d9e1b443d987810b7e1a8423749c7877e33c46418621087e07d4640803300ba1b3c36886bb0f02394c13a49a39346269e08d8bae934705cc1df8c91098e267e22988ad8a8214ba30cc26b115a18624ccc4c71925262e577834f15e5225e4e3889701ca248a4c1c36d207125fe5d6858b16cd25c672787131d712506028839c927b011c07d49358096194c32a89349277013c07d493586e63b9a496c4071b6d24ae2c3858316d1242e07d8ae2920b0ef424b48cf8ec23a9445fc009075522c648588cf03822662456c64b0bbe106a278c491200213c2455c3bf076e319a452c4e709b2149a44fc01500520e6a44ac491111b3884151430f90fe0c3a43ac09d013201c4036908690170c8c5344411833a0d8a190c6470c96166218ec07508210c3e187880a81370c2404e809b00e201ac037806d20da0cbc0c88e9d06d209ec03e8fa90bd10c3e2d2831d061e026c04c806f00da42cc1a38b3306410c7604d809900de01b485d8ff7063a191c20d486da0ea337242ecca71a8e051c6744851828e32a2426c5a50aaa30aa405c87b0d32220a3fbc12d04311c36323870c8feb32042b38c8c8fdf14bc28185008fd70ee461847cb828a05fa3dec4b107351ba63ba86e48cef112c72245a9819212f43de87631c0e040218ec06f00da0c8c18e450f8a8237da259c06f00da0c9480e448d8bea312a1c8c5f50aed0b5e28783910966344a0f0c3eb0a4613ea0c2c06f00e23e5a073c6510caa305a051c18503c2039c17482e501460b5c7b080a303c2039c172818505ae123434f8992891b0b8434480a3067a0d8a16bc2e101c213543e5818f8d421a7c4ce418581461a24170836903c2039c17482e5053a03847b0868905c20da4329864109aa135c0c286770dd2202c0f58b5716922d4c313884513a90616350897081cf078414e80a305c2038434386530d12194432a86850cae063c07383691396275c4e384d501ca274444b816309ae27041c1818500920b5c5cb9023073600a4407808107290b5e344865106d2270423389da830b123459d40e783c20a74328865501ce293432a865109aa295426b89ed14da21342338ba5040e2d4a073c18f03c2028c17080e10c76194407280e703de081409781851156272c6d287ef2069061617080e1040a04bc10381ef0d0e194c31e863b0d12194432a865709aa135c263859f030a058c1248049101e00a41cd82d710da125c50242d78ca6194416b8a0d099a2b2216bc6510976212450e41858ca222e4458889f117e16ac43640e783c20a7407280e7031e028c17080e10d0e1a240c2815d115616a416b418596760b8432887eb056e1f2c17687470e0e2a5434d81848fd7194416b8995206a1faa16bcb531676135416b87eb02363b7c57447eb85c204bc59581f9057e2d1216bc6510a76267a0c7c0a301c20b840f087eb031e1fd42d48da505ae0a7459d834d169a05bc12e86890d0e058c05880e70fee19443e5885d149210ec42883b500d21f9457448518ca221743298a870d0e18f432a868513ea13ac1c1854b169e3eac22b83950bca020400d42d7831e1a2405180e10d0e0b843f585a902c60d2431d864103de3ecc16b47f585c2194432a87cb149916a607087cb1155063e3f581e1053a028c32885a90fea063c26b84e51da1063e17080e10ca2202c4fa8851077e063a428c63b0c82046c5f9480b8c761904718810d03e604ba3facb4906a22cea3f5c1e105c619444ca84d50d52267a0f0c6510cae078449f84d50cae194461147cb8c761904718810d03f204ba374c63b0c8238c40868201025d16a65a083511701132e329863d0c7619442e881fb0b45125e57e83bf174907860f084d50ca2195c4054343857e38020f0c6571119063e573835115dd028e1a181e10146194432a8497099629b407288c30322276c48284d7031d132e05181e10686125c14e84d70252045c26a84cb0b5206444d545a98ca2195476c846714c5132e57c8b53166a07d43748b62892f195c3288961092e1a9c49144978ca2195c4b0819d0d4a25321a1c0a30ca22a020f0c0a30ca22a0426b81e1014619441a18497174a04a408b8afd12560efc1718ed90322270224bc3430252125c1e082e10ca6194450e8a0d1db212ec0c8821f03d62704171893c892f194457c8aef0c4e0ef450e43438ca6194432b8955125a25842da8be91749028e051865706861a8c48c86570ca2262a0c7c2e1022e125a051c34305d21a7c05184d71391028e34f82e90686194c05189d50b6e26fa051c69f05d20d0c32a89c50d3e))) (q (q (ReplayFast.packedGroup 6 0x5d40b38c9318fe1fd46438bb30fda1c0c4004bb3869a25a61088c888feb1dac63d816718fe1a4c64a80a701260d3c3fa8801830614cc40047f58ed631ec0ba8c930e061fb62258e988ed7042c77b8c828d271a4c0858f1b19051cc61e086c28def104c24246938d26112c64946938216320c0ba817702cb078c63d410b9c8e1bbc0858c8703f607e40f781f7192a2ebc3498c891dce1f446458c930d9a1c240b28c7f069a060c79c85331922029c0498489090e0ed41e68405191a1fd43f6416582ce3d9c37b410b9c8e02940858c8903fa07fc0f88baf192a32043e88ee70d9e324c35d869319164174647816518f6059c63f834f0d6239fc5988c850466325c0da8d4c82cb042c64481fd0d2607fc64a8ee71926391c3778bb318fe059481e8ee28d27391c3778e828217042c1a8834b18fe05a4645410b9c8e1bbc085872f0e621b2c38487d1175e04a463f81830a6604a463f80a701263a0c6458677192614dc5ee467782ea05c463d903d1fb9042e7348baf0fa21b2c72386ef1d06322c138810b03ea325477386771925042e11982e104da391c3b5874d021602946408221067208d415e8c8518f606d46f5823102ea16042c985d31926325c34989689cd3391c37780a5025208040f98c7f192a32045988c971cd232140da8e83191639fc11982310bc2323c788c4451d313a0e0b9816f02ee31ec81e8ee31925391e36387030e561f445d7812903fa07e463f8c89190e0d440c185331c8d39a611a8e689c8f080464a81f9190e07f4644812918fe0d4413a80a70126189c5eecfcb19211f463a98c95067707d4723410b86762ebc3e881f5192a042c36387538782018a085c33b0fa207d464a82b70dde1d4c08547d186762ebc15b8c810066016c36386ef0ea60cec64087d1190e07ec64a82b70dde042e37b8c7f1766042c63d46f782ce059437b47d186762ebc01982b700b61b1c3a686ef0ea6322c19c8c8903fe0b2464a8c7b0fa22ecc5ee8c7c8ea705cc0b786f79d0631ea19cc34b06710cee15b812903fa07e40f9810b18fe32246408c7b06761bdc76b8c7d02de06e4645433b8676325c64381eb056e1d4c7888fe919153c460538f869ddb07d46404ee782ea05dc0b58c7b176631fa4f9c4bd076126ee1eb8f10867727cc64589bb025208040fc81fd18fe32546438c89069e187c15e82750e5e1cac73c874d1dae0cec63e86931dcd26ee5d78c8b1dda31fc0b2816b18fa324c22789ba9ddb03f40bc8bb3192a07fc0974e9f889e08040fc81fd19bb32546438c890c3e0d4474f49f382ee324c227816f13e631f25d9cbb3191633745d789bd190200cc3e8805b18fa1b1c0b886ef1d0b3a146494e839dae31f25d9cbb3192e2ebc64580a5190e395c15b8e830ea63fa2773c1711925395e5d78c8b069e26f464080331dea08cc11a8c85036a37ac11885810bc232ac6474bb3975e322c5d98c870c3e3bb439789bd0d96391e7278c8097672ebc5d98c7d02e2322c7238cdd857a3372723cc8b19261a4c741875306760d3466ec1f719112ece6458baf137a320401987d100b60af43678c890d7607dc643834f1663187c13a49bd82f203f40f8812e937703243998e73057a00cc773499f9d322cc24b9c173021d182e36880628a6b10fc01983c900ba1b443c086c70ed6399429a8c970c3a160c23790491e42323c22b8c930a36182a29ac43f00660f2402e86d10f02116c64986230a6923fe10081ff03f607d42c98baf1912321c6408033077e0174366870911fe337422d8c7f19260d4479c48ff84d2185a466c43d06de0f9a3a8c1f90402321c3048c948e9f12f42878c92837306e46488671825231fc21f834d0dc204a463f87090a76060a158c2bd03bb069472341b9857a0f640dc8c83034a077472b871918fa381c08284b5097a324c0b8899e837302e415e812918fe0d3419b81bf01fa0b844dd8c8d03f2080464383670e9e19c432581b917660ac446688ff046a0704642897304c21bac118474f857a0d341198e7f0e561d3419c4671992a0af41a68f810ce225cc4b385b50b6e3bb417687490e6119c615e834d066e03f417081eb05223fa416c874f0ea219c43a3873105da3bb42d684cd13793e060df86eb0af20e8c2138c85090a10ec6ed49bb857a04a463f834d066e03f41708f81176608041be812918fe0d3419b81bf05c232542bd83b90ace26ec0fc83669f030b8409481f906ce259c10083b919293d9e15e8c7a98eb31d42df4f619f2204120f1cef71915001e1608e45020e3af400381e29ebf188478c4f2f8a66060a793c71300b93c567cc8c9686b70d6c4124c4b896a12f46254df3888237ca779c1770bc21fbc2984ee7991207c46404ed980a602dc0554ed1877e15046484eb587820eb4729cf4500c5394630981f50ba61c7a70bce17087e324270bc43b021a042c70b4e318d6a38862c08616915b11544564e17889622b46494e0d889a3806524826b192d27464e881dc9b6f015c5808e4f00b6320401681af006a00ac3ea8c8c98470ef464a8213190e308c63f843f0a6e3a643818da5825a32246a3c351030533a608d8c7a99bb308c019805d0d8e39944e38c9708b611646498c8f105212f408b8c7a994f08d46424c4b821e31ea524c44b1492324a618c00703b92fa65f483ac9857189c2374c23877e04a45d74bf3846a) (ReplayFast.packedGroup 6 0x4dc225843f09da324c64885411d850456226806119061b8c72182d11d1a267c5d7406182620454114800b18f60c8464b806104ce322c12282bd191207fc0fe8c95175e160c78140618642325c0058c7b0262045411486e11c0e030c012800703da0adc1498061020e39bc06f8c91096a324c24e8f2c8643002c63d8131022a08a43708e07018600941348e6d03d908a60058019003e0094003843b089a112c64b8c9304d207b4055829301be12740d3c4990fd10456098800b034e325c08a8c23089a07d45d78e991e0232020d3c2291922069c133800b18f6030c00c801f000e164c22a8c9501561d4c05c86c70dde2eca114c1eb0452321c0d38581001631ec21f80610dc61b9464b86bb0ece164c64a83bd0c4e27cc13a8c9306922092114c229192207bc0fb81f9190202ec5d742298262002c00c801f000e02fc34981fb0229069e64581a7192a164c64b8229089a09160058c7b01861cca114c00b18f60af40ff8c88834f322c098800b18f6006400f80070b4a045413481a7087610fc0558c9120961d4c05f80b918fe1b1c64386ef1dae0adc72b41a78016160463d80c30dc2381c07f800b18f60af464481fd1e062eba08ac9df0642166432480de82133cec02e40d98dfe3af47a8400b8016036464b8269190609ac6458265190a045471f82bb0211045600580d9192e09a464180d518fa099464281ab0152030c01387151d7a3abc37e8e45045204dc22285d30229036677880d518fa002c06c8c8704b2321412d8c83035602a406180271d5e1bf411481370ba6175408ac4ed0806323a06cc0d91906002c1338c8b04c2321422686e30d76069c1a7834b18fe045464441a7834e2cc412242d18b1621945408c8081b3113400586e31c86036466e8c8a8213047464440d984c63bec642400b8bba323c1688c9709920cdc64581091906035463e80d90186009c2c5844d0dc21b8c3398ea51c821c043ce8c931bc6002c2e983b30c1a147409b45dd85a2325c0848c830b16177a168c4c90c2e2c0400380d501ae036419b8c8b0c2a0b4464785810bbd0b462ee85e105a2193a30ac4c90c29177e19b8c8b0212320c06a8c7d018611142ef8c930ce7268c36142d185a2106a2efc6e10e024282264c43b0212320c06a8c7d0dc21b8c72287011c863a842648c970bbe1144648858b14c61eec4d345df81aa31f421d810919061b8438084c9192e391475083371916030c64790a11926162c1b889a30759132606184c8866f035463e80c319d2369438083370993116c22c8b3b19250cde6d2870119d2035463e83370212320c06c80d7004a001c5808e210b02177c6428bdd0992174c2f08c93191e112c2778b4c8bbf030c01381ab1d4e3a5409b84450e2a13b46478eaf0806174c11444c997ba177c2f0864f0ce61fbc26485309c43185c6744de388060ff428284fc9b4b035c67480d50212320c370843b0e320cdc0128445191e185c2c08e95190a17845ee4ce9992e0424641844d19bb162c08e82c319112f768558230821304245ee4061889a1d445d789c7077e07ec030858319292f7606c80d7004a07b4580859518462ebc64b844d0b022f72611cc97089a04a433b81fd0402337463f4bdd80c239cc1e0803304892ece0038ee30202324c25a852f0a86150406081f717651d4e64880b90ea62eba59dd0a1191d040e0818e091051165e1df8c23175d16562ca8596869b3bcc24e8530848b32040fa8c94817700cc02c800703f6325418783c90a6a017479a86cd017609f43848245176631ea122cc8918fe001c1228c8b069a3ce40c18c930a662cea122c2cf04892ece07e812e900316043dd47f783f632523fac11d18f51dae64181a51d211a4e12f8ec48cef084c0fc859c8b5b16b40fd8c828b5b084c5d78581087e001c2c58c9708b6097c30985d30b5a1b6c64281ab1c7116b602a8c7b1ee225a21a1c45301723e12158c2c11ec104b635387c082171e0423440078216320c0968c91000e2ebc1df843f00be162c64b80a7014a3882003c00719d1059e1db8fa6800f04b4648843f0216320c00384bd192605dc0b88c8b207a3d32003c12d192210fc0038c8b02de417c63e4007825a324421f8bfb175e042c64180070b0e32541068c8103721a4a096c2b1025a321c0b38baf0216320c1078205191232046798c8b02e631ec15f8f5a856304b46438167175e042c64187191c0e0ac463d820f191219dc15f8e848563059c4d3412d82ce2ebc1ec8167175e04a463f82b1192a042c64180a701261224299876b0fea04b4645834f03061c1c3a383431912082408c8c8118f60b047ad43438576378c2d682ec825b14cc0948c7f0216320c0b9816f18f640f40968c8906a20d0a3fac12918fe1c643848da48ed7042c0b38baf05621dac13687f68ed704a463f810b19060824644835104ea1cbc73c8ebd023631ec15f8c3101fd19de0bb867719150ac63b58c9308960ac23b5c76b02ea31ea3b5c17118fa05dc645810b19060b047bb86f50216320c0b38baf041a3d6c64042b182ce2ebc1068c810dc21b8c7038e430ed60ac463d476b8216320c0b98c8b042a33cc64442b182ce2ebc1068c810216320c3b5903d02de322c15886928ed7059c5d7810b190603fc15f8693842a32220b3c167191605dc649817319ea31ea0b3c693192a029c049876b18f6)) (q (ReplayFast.packedGroup 6 0x9a41da86c31905078e05c81a7192a0c3c7be8c970c3e113471d81188373069c64a812918fe06e410481fd1902320c0d2858703c6322c7068e4083c70d3c38b41b984da04a463f8c8906a2078c6458367040207cc0dc8c808403322464582bd01fa069c64a8c8305aa161c16182b100d20e944b341e399120774648826d034e32540f18c830432161c15f8a811c021ad20f1c00700a602e40d38c95061e04a463f826710ae02ac64984551d3e325a0eec1dd190607f40948c7f19120d440d38c95061e014c3048671192e322c0f185371926019c7d541e3877a10fc0c1856f185504660948c7f04ea0d4408c8c8883bb069c64a843f036b0ef46d141a7825231fc08d8c7b034e32441098201041a08546438c83190232241a882bf1eb61c6475e8e430e121cbc6a3827508be1b8a0d3c5a501ba325c1ed811b18f60d0c649844f041a320410082151906322415f81dc830b10fc1db8eea826f068c21d81af036a32046428235044904260038f35017702fc64881f703de02ec64041058aae15f206ecc9501ba041410580b9175e320406f8e750896324c00687f4820b325406e821504162ebc640845507ae12242a08ecf1925037e05e84551375037664a83d71912037c6438c9508aa117406e8091012a412c05c8c7f175e04146418109190a04dc1a88185191a00d47a0805a830b0adc7e28c810362002c0288a29191e1114718413799122ebc6418f7118f6002c0038855021e324c25a84d908962ccc36f8581077617446468575042d042606f8c871912117464a80dd209631fc05c8baf08aa04146418f7118f60d44005800702120adc42a810f192613642258ddb1ce62ccc64080350b0232342ba85d08213037c64383511c7e383c38c87490d3e0bb2082c0950b26185a06ecc8908aa12242428c87000e15042a48c9318fe112c1a88109190604142c0813701ba09ac1328c8b190a0aec72440dd8c260374055413780a601545d78f7118f50426003805704d2164c4178e50820b001c7538b33190a2ebc037826500a602aa06fcc9508aa02fc06f85810426164c5d78c830b8e12242a08c9308962cca06fcc9512d2001c64a8455017e07ec6418fdf07ae12142448213175e3dc463d8055003203760c2882b09ba174206dc3c10ec61d9c70386d11d823b8a06cc34b166102861e0903880c30d3c0c14019817e1a4a006cc7f175e003403080070032097c7b1406180e20362006c00b000e015c6418f711caa3bdc222800d056e322c6478063104a1b341a480610e1240f463e81830a66037200ccc7f175e321c06d8c8301be00642a082b70876001c297852d021212d4276903d18fa0284082401999160d3c5d780191cae26f464a8c810b263bd46f58ca681bf150406f81098556036206fc007207a037463e40db800e395477b82b7191620941a480db207a31f406e853303063e64384858117fd037621d852f0c1e12d427680a10201036e005806101b31114647406185562af4340401984d209ac0f18c828017018463e800b0896111421f8c93191e32442a082aa8017036400c8c830016322c06f8c9301b60064641806118fa3a9c18b8c8481b716042c58f148017002c63d801919060b0472286cb1d7a036c2c383a9192a3d6c0848a551901036e00c86b51905007e27c85308033037c649801904c232141348c9704b6321c0058c7b04ce322c372877501b63a6438180a90186001c00f8c7f069e1d8425a8f2f0a51036e0308c7d09da13e441d8c8e803f00641308c850dca1dd41348c970152037c649806118fa036425a8543022a37ec64784ed1075006600c806118fa037406d800b18f6030c0128b01003e2ebc3a88c970b2a07b415b8732803f002c63d80190186009400f411588ae3cda00fc7330dca39cc15b8767000a20040f6401981be324c0308c7d004e006400f80071922114c05580b9175e036425a85410a5213b427c8c8f06e21f1c74c8e730eda1b1c01a803307ca1d4c6468c81080a216c64a40d98016036463d41078b161ff206fc00b18f612f406cc0c30ec101860058c7b00c2320c083858101b2324c25e844b0ff903661148c8b003e036400c800705a2045464b80611906002c0988c7b004e004c06f84451492323c5d78e55056e202412240df803e036400c800705a202ac00581310186009c00987c70dfa0a5409b80df09da069a114c0611906002c63d82c104510b4608a8c97001631ec21d845908b611543728c8f192632443b38320820f045464b800b18f60b443728767020e116422d8455191e324c648832186e212f42cb83aa820f002c63d80611906041c1608c8b056e036409880270026006400f8007048a002c63d8b01000e04c44ef8115192e036408382b700c2320c1608c8b057e32241908c93003e006405582d10f8e1bf406190a90bc22cea190c01f003202ac0138013004a42a4412861906ae0a545de834d063d0b460058c7b00c2320c08382c119160adc06c8115192e04c401380130032007c003843b088a02ac64790a90bc2091614a841a820f03640308c83001631ec1148c8b020e292472a8bae820f08a46458115192e002c63d80c3020e12f47cc8c92845303640308c83048a002c63d8019003e001c21d843f0156324405c8ef7175d036608a8c9700c2320c0058c7b0186001c13582651916321416080d9048a) (ReplayFast.packedGroup 6 0x2c6414003800e31ec0298baf1d3239147398ce70d8e3af4001849f00c500b61df80628017015c0298baf1d321b1c05d8c8d018200b40198c81035e007404a809100a62ebc00581ed0b0228a464781f51e463252060c0531ce62eba05dc053175e00d4029805b175d017e2a1811480af001c63d80530de62eba003c0571906001c25a89990896014c5d787fd019632441df86de80af014c5d780570d8e1f4202bc007021a015c3f68c9280af002c42a4007803a023c0298baf0016001c0878057190e017c64182cf05920b4c1668c8b191236dc363874d056e0ce202fc057003a014c02f80cb022e030202fc00b000e043c70b8ea280af002c003810f1c2e0adc0298baf00ae320c7e28c810d6a161c1038c9480af007402980bb175d01562c08ea6803b002c003801d00be015425a8e17021d007600e8c8300ae3244065800b000e017c02a84b51d46043a065c58b01b1015602f805501b611142258c8f0196324a06dc0571922007464187fd020e03662c380dd192d032e02b8c9108a6014c5d780071cfa032c1da83bb1da2282c24140cb80ae324400e8c8300a62ebc6788c9701ba09942c38c851d2a1c7473387670d8e3c3c1d7405f80ae324400e8c8300a62ebc63d8f711912017c2c080cb192e0374398844b192604ac00640cb80a62ebc00e8c8318f6015c6488cf1089a041c1da874e80bf00746418053175e017c64b858b089a2cca02fcc7b00ae324400e8c8300a62ebc06e84550b0e0f0402f8f231e3a323c649800d0a8a18446428e951cce1b1c7658c8d079a104c2414057887e014c74b8bae803b00741368053175e015c1348c970196271c64840cb80ae032c1da8053175e1ab4134844d192d032e02b8261190a09a464b801d00a62ebc0658c950c3e03646408eb717e6174c2ea872f191e1b2c5268ecb1919036600e8057019632540298baf04ce322c1348c9703e2322406c83c10d7627d2065c05704c232141348c97003a113406580db191e29341b984130ba6175c1cc80510dc63204392822681b7015c1338c8b04c232141348c97003a09b42ea81ff03ea32241a5871e8197015c1338c8b04c2321400e8053175e323401a83bb00a62ebc0ff81f500ba322464086cf069608d42d0405780ae001c0658c911cfa323c0658c9100a62ebc06d83c1192a037464b8053175e3fd4363833a81b711140658c9100ae014c5d780db192a1f940198eec81b70dc40298baf000e0c3c0558455192e394c05040cb80ae00740298baf000e032c64a830f0c4e0f24055843b01b6182464b813708b611640f68c93191e0adc0818c7b05920b3c6448cd11915040e25e8103105200043b386d11e15036e64a858100a62ebc1e4801d0c12069c64b40cb803a09b40298baf138e23fc64b401d990e007406d8c9500a62ebc10381fb190225c4641401d81b632540298baf0016001c0848c830422081c6448c81006605942c5858d0b12046464b80dd1f76324411983bf087e16b40da805d19261b1c3648e651cce1d5c38781c3053606e422c8c8f06e220a400e84b7097a312c3738639056e1edc0658e3f03b906e62c58c9704be160458086130ba617cc75f8691048632120b2c1b90233036c0848c8302ca32441a48053175e32541038c810066084464483bf0b5a017464986c70d9a399c3848cf31e72046464541b98d1e1a2c0298baf01b632541038c81006608446448109190606e4054843b02ca324413f823304aa088c2c5858d0b120efc2d68c9700ba06d464984590d8e1b246478e650eae1c3c1b888290386007425b84bd05361b9c31c87b7019607762ec8e88837306e4648868f0d16014c5d780db192a081c64080330212320c2c080070b160efc2d68c9700ba324c7dd86c704aa399436d861100aa323c63d84bd105106e60848c8301b605920dac1a5006601740e287110d9d059606e858b192d04263fb80db80a62ebc003830f01b605946418057021207bc6408583192e00640dc41658b0e036e0da8053175e0f0406d81651065036e0298baf036a0f0402b8c8300aa169438680db056e19d416d820319023c940198f2681b706d402b8053175e0f04641805518f6036c64482bf1032059627284d70891036e0da816500ae16942ce8053175e0f0402a8c7b06b6324c22580db13e505960298baf00ae320c02a8164836b0c3c0298baf036a320c08481ef1902014c5d780331956323c22881b98a6a32420dac1b5192e014c5d7844d0e6106d61878053175e001c00c825f192202ac1e481a788b2323c79087670da2014c4e4411986ba31fa029c1a7192a0c3c0038119190e06e476c843b03f2320c02981dd192e00640da8c9083bb069c64a830f000e046464381b91db210ec0fc8c83040a32042c288648373046464381f91906069c64a825f04b2325c64285851d1d04660ee8c910172069c64a830f025231fc02980070402046464b8455015609a4132826b190632146458e95069e3af439786b11902082476a8c888233078c0d38c95025231fc30f81f319021dac0dc81fd18f6322408c8e4d1a8d07ce0f98a811905078e0ee8c91040214cc0f142018172069c64a830f00a6001c2c385831906325c1348ec483c706e463d81dd1922078c2258c9300d20d0a0f1c12918fe078c645834f0172069c64a830f00a6001c74c872b1662325c22a80ab0912))))) (q (q (q (ReplayFast.packedGroup 6 0x116c12f80aa826f0cf409b48458d3e1a8c4ea483b8d3e3b72159c48f01ca22320cfc19f056506ce0d989e090670c2484247b5899a146428e89f08f471a6c50142bd8d2e0af21c9d05307250af650782bd143d0b7e5f082de8bb31e8c3da85d88fd31e742f641898b5a41aa04cc099014a029c0b781690fd206242168e9c8e23123c333470d8e221c3240cc27d10311a060588088801f003c34040bb801e02ea121c00f048506260078188905f003c73e400d801e0032415c00f17cd006600780189033003c7ac4771801e1dc2404c00f1b69061e00781869003003c51447b9801e1ee2147c00f051d11d6007847488e7003c239448d801e123236dc00f0db51ff60078ff28fef003c7f547f5801e3eaa3f9c00f1f5902ae00780aa88ef003c23b402b801e00aa3f7c28b06062fe23eec197059a006a333c54d0cce1f723f6c00f0fe2006439947e9801e029c70e81888e231a7c38847d1998a35422fcc5f918391ede35287b686630bf4195827b03a20cc23dec19d0a9506ce0d989e886630cc4110811f823e0da23dbc6a7137119266ee8dd709de355a045c08b21220124082455d8aba0c5c48a455d8be20fcc06585e90aba3e6227ad0090c9213d23d2c1c110bd13d628283f301960c5c27f449b93da13d450643f9801e126c1fc802a8f3b003c7bc4509801e14220e5c00f03951dd601a88468c7304e431c476b877636823b1c0331dbd1d4e1b683868ea30bfc19584108e9b17d43a6474f8be21d3628590128e670cbc756441d891e1302007c41d001e1a9434d887c8e630e0c2a683ae8b9315342e4423f80ea08fa20ec4e708391cae21f83aa87f713b41fd45118bee1442393c15d10460562392c2830e4d1c7e3c485a70a9a33ba38eccd5097a341a2b4c54d0b4e15a238bc59f00391c463508a028e1b281434d8a208b5b0c2413e870c891716b42458c728e1b066c1b4470183ea0baa2bdc6430af51bfe6e7844b1b9a34e46958c548c9f193c4364433892a222c28584328c9f21740a48143193d110e49b864f12850236221808c8def1a241b446f580ea000a379c39b072e17d481d46e78d3e284a2efc35701ca177a371c6e3137e1a7c4e046e38d461a9c50e46df8dbe1a6443f887a8dbf21fc44146c3959a1a6456446b589ca1a7224ec6970d3e291224dc49d093600aa237c4430c4211ba356c5cb10811a4e5558a850a362b2a347c5410901137626e854a8d0301bc3f946739a863b2a338c98113360ea44c846658126029c244464f929e147449c45178a32145c4fb463981de056230ccdd30b16367230bc8c70d32230a30ac6991529183e2218f5e8c1b23d447c85a711e118262268e9886630cc40e882b4868702fc244433b86860ce219bc33b066d1816013801701f51806709893a8be7240c49889c305c6261a2efcfed0545035e06b89728bbb138c224c4df181102ee05e80ba85270b3422440d5852603522ebc177115916b61de88aa8b430cb4764459988863d5a00dc5630035165e22288588b2b101c466458d87923c32194c0bf0651059e21f81668b1302fc7dd41e18a0607822c2c099124915be017805c8ad711444ec456588b2202229ac5ef1f6d0c162e583048a5b02cc77044dd8a06334a266c9ef13f6146c4fc44c9815e3fba25dc9090aca251208ac4f9022912de2699022895f39e475e8c311e91127e0258373083e0e6224cc4510ded0d661ac869084cb09942f08ffa88f70ee44c1444980fa17e46f74195865e09f40ca8368880715546d38f2b0b310ebe1d78ac287b7038453a41dd8aaa344a0cbc5f9032d02ee22a80ba8397072c0ee43af99de1e221d2c5f7065a09ec61b435b835637ac18c435781ca12aa1a6c3950736012c6ff434b869624844b082e7121d0d2e1a5897905d226c21a5c2e305ca276a1a1c33b06861804301888112b10d0e1a18bc90c0a0b944d443439102257a19dc33b15a6181456c433b8c02180c56843399226259219bcad715be17fc56e432988aa1222190c2bf213e1bd47ad42dd8bd6179416cc2650c2d0b5602787bc85a7172c85d42d1842e06ae13381ec826706ac09942cd8be237ba082c5ef02090b2621f846a858707043d287391e2615aa15ec5b50b66288215bc9e513d60e0451142b384fa0da214dc67918110a560bb8295053604f4307845b1eb90ac621f8bfa85370ca40af42958a0e14343074245805e00e401d8c24848700940148d2f091a0e6a11ec04f1f3d08a62239042844b057c023815c8433033c09f42159aee102c6584209808e0212101cf3f153507f648e81fc8403116485341e38d3228d200ec01d099a078c2db85b11581078e26681e3159107f6435894c83e717c443841e38ac6133411e41dd9ffe15ea06ac33d188a035417982d883870cac80c41b9866a0572029c053197e32e411a8cbc836b145c54941a794e6146c54b4165953226b4551413786460d8a08cc0e509e104560b8847a8213194c6d74107865e402a081d0bb18b607ec1b040dd817e37da06dcfd102b10366332812e81970fcc7dc40818bf20202060c5f703a630a205dc26b20b102460a482dc80af0b047c88f6c80a7014c6d882391b0d014e11d82371b090076257884509762872006c04b1451001e071861708b217aa001c003000e31ec00e8053087e11342258c912096325c0068c9280170a2c15940038006) (q (ReplayFast.packedGroup 6 0x3b1c77c8e5909b9133600584ea87eb0d2406e83f505c238121fac00b040e0cac41984ea871f23e435288e8839f20ac1b981cf07350cc661383b718490c563da84cd0a2e281a156c6990d4a281a144c2af01ae04ba120c3bf0ed5047e018802f0005002e1a480dd05c20cac14486830c8e0ab4157800b040a047a0adc4c502b5075610f81ab06c1002e195834901ba0b8414483310d06191c15681d5055e07243218645217612cc182800b037616b4091828f092606ac1a4829901ba0bbc3a486cd00c60d2414c80dd05de1d0c73387450eda0cac17082ad147a0da415780e304821e5c3b88219087613b41fa836b06f60e5420283e5195a30cc74a8c3c85130d2406e82e11082002c1a480dd05120d2414c82ef0e921b3403142898376002c1a480dd05c20cac14c82ef0e8e1c1c280908d05120ad414681230226124c0d58315071d140619582e1040e14021c7c38f1165002e273800a8917212424548f5857e301a36ec2ef0e921b72459c2ef0e861bbc0c1883e82cb0b441b0400b80160d2406e82e106560a640e185ad05de1d2436681650d060cc425986450c8e190c041828f055e048c092849306d209744598665105e0dea459cbcd1d1622cc1e283c9199522ce66683c719912106195820d0fdf049415a416585c2059419582e10a030da420bc1231efd05961038e0480170c141ca834901ba0b841958299038616b43f782ef01060e6c3a2874900520dac1ba83730eda1b3400587ef06560c140dd88410d06038c32382af02460494249836904ba06ac1188417080a23d445985010a0a059247ace8b07820efc666450191660594276850109f605bc297843b07ca32b46198ea71879059629388f502ca37a463848f58b5e16d4553869b158922ce6368c410baa31e2005c3050cfe002a41fcbe3180e3e6c5fb47db8d32291a3e6ca87153a147456641b595222a8428e8ade831306240da474d91ea3a4c62846ff834a1f6c0ef41b598aa0efc6e64165836a059230aca7f09ef1a6c54943038d4a29ea11fc6991369076634c8a8882b72f4450f40dd81ba139c1c980dd0606139c27b8dd109ce0cac17f908504da28b4070874d1166076430a848f094a1e240ad8e05037e1a64523823f11f913de60b84f7188e296227bc48f0c290c0e27382ff143a2a445368a2d091e038425287890f522b7c33184f706062b220ecc2ff03b2381227bc38309ee20fc14081bf14711a4e5488a1d07522b4a06ec0dd09d5163e2308a4289ef153c5e74417884e10947c540dd837603720b2ca7f157614740b2438f8d4a23c20dac9ad036a059206ec0e301ba0e3c20b82ff06561a0c3238a39055e048c09283691ada315c71b8cc7030600bc3e6441785fe0cac7bf8e05024638ca145c699140d092e5588a7f0752280a06ec2ff06563dfc1458e0501e2048c092811309260da41a08241062e04fc10386a5065623c4182836901c6037427b82ab1f16092c2fd84170dfd03762c780dd19f61a4c2d588ff8d362b5206ec0dd031123d61df83b7189923c634d8a1e913b1a6c565487b913a22a41d488bc8dff062437f482d905a16d42d78abe90d30bfc0dd84e70b4a1364195812306d2081c8468289050220b44d78a8d159e2b1c533866b0a9a0e0c2478a70905b1a9453e8a51155e1cc4554429787060a5c56147dd94021a9450c4631956a1a6c56d44c38986286a2acc2e912d90956037806b04a912362729052853f0a7c318867c810320b4400808084b7096c0f642f78a261f72121c02104850b2e246855910f5035e16580d682070bdc081477189661dc2121c0150485217642e8868919b170c6b448ad8bea15e2446cddd077631da284c04f073908f611e830383ae223211ec5dd0d3e0a6c26a80c10cf2139434b905310f2305c5498cdb1595002e14586571f3e08f40ea800a851f0c0c14785088c73064431c480981b2144c40440d9865e0c240c880d8901306441978bdb0b5a021a284c809004a1422124c2492065070e0ea80f903850306060829a915738544544851865a09ec419451999be32844288d48834f069c28c8a0881831394060485d90ba0b94173891e90bb25d4174890c90af05dc1b1456d8c6615b22d8c28305ca16c22dcc85d04a116c607282a08183414c2d885b90182215a057c0af04a5220634b89b281830a6c26f80c083130ef41e08c50818322040608871031222040eb8189111b0c0c702467b85fa38120c4d04f20a606240df88810aaa213433c85a50b72285434b8c090cf626cc624873d0f16223470a84d5152522361be837f072229120c4d053110216946b4903b0bea16e444685a5207617d43468d6906fa213433c8a150d2e302433d89b305060a840708189157922362dc8601212219e450a869711f62914462807501ca000a441c28305651e5e05283410f2d220634b8881141e16e456548818b6616dc50f487f9c0e284243ecc1f12a5124e091849282130cd4084487b871a0e420c3c18702c50b1e11082c70435213634f884c90e319e460b48558a1a3862426c84d05361a5c56a85b109ca287a426c84d10a921b613d873290d707ac6d34403a0761a2c37584030a95217e8318e29090d217662182528a07140c3484161844a021c71640938126058242dc12b022e0b6a42cc1770155215e34b8ad490ab0a6c15ec83b0b6e19e427282bc908f) (ReplayFast.packedGroup 6 0xc8c0cf81e10f720d8c17e836085eb17c4191819d0a060d8c31f82f481f3127407c85b30d2e1a8455d44c38382220a24ec0f90b6e123207cc2ff0cf2302426f80f885e3070434a42e78fbe312215ec38509510ade15b82e50ab10ade48c82e7120d0a96827829b0656139441d82a509be0af41788851056d0bc6428868105e10ade19583950d2e1a7c24e8741118a0adc0e08075196d0bc64288eb3092a132215ec2a505e2285a152c32b057a137c17f82a50656130c152837905ca214434f898d130a2244469838501ca0704617882689871a7c43e437985fe285a152c32b06f20a9434f84c2854b0cac1bc88510d3e1a5c5378a45118a23ec1c282a486f30bfc1bc869f0cb624cc3e8892e8987296c26188b68a2f0bfc07c41cb802a072a257c2c1095d0ad62af82b489eb0c2440441879a4e061a259d06d0fd9126e2da873085eb157427a41cb8042072a09bc2f5026d100e17a83db833a04da152c0e505490cae827829b09ca02920b0c1990a1a0cbc0b040a58cf2029460442258cea170c43540a5814a0caa07cc6970cf203e2052c3db044a19d4052819d0b86166c13c8ec708050cae14d84d50d2e1a7c56a8a930752287a07cc69f142a305c26188c4814b126c05240d5824a0caa052c29b044a145c11285a909660f6c11286530afe15f432586430ab60c8c19e80d5014a140c07c81ff06c112ce11284b30a2f0cbc29844b3844a145c2fb84b28a2f089428b85a98d1a14c617a90848a2f08941ed86531a5e384c052c2910646427462280a51d0113260ce82f3042e1c8409743db8536137c1ed44b385e60cb412b84c906d10f6e2f78653020a08942e682f31c2642746228137031a3a02112c2ff044a093612682e5142d0896112824d8d3e2202112c679181212cc2868653044a17dc705904e844b137c259824d209e0664060865f0cfa1f643c987850a1a089434f904f065e19e4438869710f212741ed8aa2844b0934259904f044a145a126c5ef0966194c42a904e844b01f40cc850d065e04f474e8225049a171439943db9a620f6c71545178ca62152261c0e521322f7c33e44b38536139424d82ff0d3e1a5c5378a45118a26cc4b18a1f06fe16c224dc6790891063e350869f031e0b944a54493a0de3a2a16fc171015505ee0bd89b681f30b7c85540f181e203e4015448b8bb241ca124c049049110be353897a882f2a3c5104305860a126a14cc29914850fe66528ce300050fde3ea842e87e32f541dd8bd2814b0294118831f863205bc18f438188b614c2192c657064a0d7a120c24117962982195cbed17c9090653789dd14d5070e3a681c304810c5627389ce83af075c1104305862a0cac52e42ff85fe0c141bdc4e720a1096e110825b04390cae1bf838314750c561c08383144908fe519823e860b273c17fc00109ca0bfa180c8370746087a17fc00109d2302217ec279031a02aa177cc090b9e42ea15ac3f11f710abe1ea83d3043d0a661c28a6c851f115c2f64289876e377a000c28909aa0002144cc0909b2000211ec4ef18d903d61df8d7c804f009c1cd400181ea0bf411e800106560ad41028ed281eb03d4000409982ee026211ec23d000108fe50e89e708ca281205dc36901760d8211ec19101ea0a22000c5dd0001086670e800a83af164c10b41d1847e26c20e7c5011859070e15f86bd07762f120adc15b0985000619582fd0002070c3f741c984f60da20e1c001040a0bf4195823d03a106262c385831b3d000633d81c905fa0cac1808001210a13ac85d81bb03a9002e2428455105e02743f4400183ae00040f7827d060207240e1800b065613ac480874f05120e54078811309660a3c1c98349031200742458e37090a1a3c2a38e1d08aa0fdc44683f904320bfc1dd830517ea31b463c8c030b1616a20c4c48b090a11542ce400184fa0c040eb81c305fa002c2e9832b06920a6433c81bb09ce1a0c25986450c8e190c14782af06d6124c000841706f60e5420285f1035a431c16e87f5062a10ec28b80630c61000600584e70656070c18084b3051e1b7417e86830c8e0abc089849302460dac0138643037619e40f78e3704fa075c2e983490532122c1ca81cf080a17c40d68fb905ba06243fa83170876000417787450e861d1c3b686ef0e0e0f9c41f88b318d614dc63446dd89020ca40d6430185fa0cac1039085060213aa318cc6b18a60f9c177874b0ee5145e36386cd0eae1d241f382ef1b89105e1fb87b88603081c20b83008a030efc6cc44dd800e179a266c3f51be2001c2af8e0287eb179c2f480710f390c06195830106d10c1e027839a85ff35d46ab8ccb1f3a319a144c2ff06560a241b140018dba0bbc000802f0e861bbc1e0896b1dc63272182c7eb18710aa66c18cbb0472363a11ec2ff0656210434181250c8e0c1a005c00b09ce0aa2005c4eb07ea0bf40059089060a08f2120c24110950fd600583f509ce21e21fac32b07ea0bf415a800b09d60c1443487dc87eb002c195820705fa42144bb42a9801621e211ec7dd105a18c20e8d08509d50376138872f0d963af4798400b847a0d2406e82e11c0a075c1a480dd05c20cac0e884cd210a1d440ce820503de0a2451e82a9069203740ce853305320bbc3a3870707ea002c26e801d066e038c0c18d8089bb0cac1a480dd05c206743a8828901e2421413c83f50b3a))) (q (q (ReplayFast.packedGroup 6 0x294019858b080a144c2ae87cf1961036e184803d0426064413d832f06c605dc0f98215025e03dc05083b504f209f40ba84af0996026c1f885f703f6081c0a08c1b180a301c05281a51d1a1014289871506b21b542188d33176900f604d81910612036c01e8d6a81b709e413e8309032202841da8175013604cc19780db07820ef460a403d84f209f4184819101420ed40ba809b026603d460c81f9040a046c092803d1ac635746928cf7064235ba099c27d0612185a06dc363007b09e4050827d061206441da817500ca084c14a820504f617dc33b81f901b60d0c09c82cb065e04940c08513023619bc18b88a5003a0a243488b2917422cdc5ab8b6716ea2eb41b8858b018a00f40994289876a007434284310be20bdc144883b066d0a261448de6827309ec032827d0272036a1a1c191065e0354345850d06c601f418b85e881b70644197812501b50a560928814814b0e542e5857318520294409833681370d240a08d53013605dc72f881882eb114c0ba8107068502860c88309065e09f413c80a106c605d60bb87f320da1762050c5f703220c2413e80a102ea0a540f982ad00d23054609843d06e2185c60d864b1832081c0fd8c0509a2301a325c61d2072160c5f4876500fe1ecc2df429582ea02840c88309181a359c03482130b8a35ac30e8d6d19c2129c14a46318c62084c0fc82050312362c6ce84d11ba518c662b85830b1631540fd8c2c8c2f064467084af8fea01ac14a417582ea192c7888702842b131c318417582ea135c1564175814217dc184814104fa0d240ba82151a6a313c6e18069042607e40be85c51b8e365c383830f0c3a12bc6e487f51b71085605085f70612050413e834903e60ab404d806918d205f4383821518de1fd467042158f420bfc5348c3303f619ec6364175814217dc184827b02ea08540f982ad00d218c210ac11b189d02860a0834900c61b34384817d061206442fb8617042a016413d80a10cbe3592050c61700c61b1c732821500b2028433a845b0136206233ac191061209ec6b681f30c6212d441440a18c2e028410a465f83e60ab426b86308143018c3638e6500b20644184827b06e233c441480a1096a18c40f98d5f03f635aa318c10f1f4a004c27a421583220c2402c812f0bee050413e82ff00c61b1c36486cf1cca1b543d98d530cbe19d4036814d0fea18c410a8d651aee32bc0f982ad1f7e35c41e98d790cf7160c30e85bf001616ea10ac67b005e411c03c8215055a0dc46b980a107a635f233dc37119e2028465481fb196519d633a832f0322057c283850d055a135c29346758cbe018c368878103220c2402c812f01e6185c2fb827b04fa01ac0438819080a10ec33a90bd1aed19d603186cb0b61197e03186cd0e12192e0a08f288c6335ec65a802f208a35fa30bc19106120cbc42b45f783220c24197807108ae215c40c45ef9362002c4d245ed89da149a2ecc06d013a1ff424345cf86460cf4179841102063022148c29111950e4e29a81b0855b0e4c2e284e7055917161c985bd943e139c3d145b98b963fda2dbc2830bbd16ce1df811f823e01722d8c4451c8915fe0f9885c8abf0ee42bf41b183620bfc0ed424f8382093a29fc6530abd093e17f8910809301244118e7b049e14fa2d4c3c10b79169e21e84071e650b261db82c88b433a6c78c8233080a2fb22cdc6ef1cca12f422588bf1dc5163e26b9034882b10543d5457f87823042013c013004d15f604a8fb48abf17d46f6455d9e4a3b6c38a45038bde140a2adce3d0c2d1566012801303b5155e2258d9a815f0cb41ae80af0b71126e428905085d30ba4422881087b7115416e42e985d22b220f9c3db209e07ca1edc49b05c20f6a298c0830026012416541f3893613540f942258fb6290a0f9c1f309ca126a0f9c49b044a07ca1c0c5ef10a9089627382250d261a641c041f38936139c0f986c285d3254c17489d48a07155c26e449b89363022259caab08c627f2246c8bb091a255a24dc1f30d5a08b2246c0e514bd105e400843485232374072888883930cb40e4410385220cf41918102875f1a341b442978f52209a0f9c1f308060a5a1bdccd710f10bbe4b085a712b90a5e1bd81f3939e0bbc0f984d918110a2e34c8ab283e7273c0f98c09067a168211fc69b14dd07ce4e785dd05fe0ebc60584eb2176169414b81f3047e0a2c24d8699150507ce4738a7f129607cc50142978d4a105c4788383052d105e4798a8b142607cc4ad43af939e06ec60442978d4a1a6c2a68a1f075e2a4a11fc9ff129229ec47281f383820a5a065cd8d077e0cc2049c23f1572163c50e400fa01207cc0658915012605c40074381882e2b5a17ac01100460e6c4b742f183b606c47c1428f80fe413a0d6c4e500fe274a0c7c75f1c4501fe17f800b801616dc246829a801703e417882e1001621b40c7400b81f2063c286832f00fe0bc417080d509aa1394083873304ba41b40cf80d902c203bc079816f10320c5c00d800b0f3a1fc43fa828e80ff063c17882e101f2041c83681990a260cbc03f84d50036140c1a082f50f3a06b41c084b28a0704e4077815c831f063c17841ad835a40fc117802a80ff03cc03f42f18cf230244288a1705e21f64161874085e31a5c33e865f05e2235a264c27b093b0cbc1848ed285fb19e417f833881f30bfc12680f883c3) (ReplayFast.packedGroup 6 0x39e42b781cf000215046cd81131e7a34a2034c125000215246cc8e35185a1b1c0e7856e80770004092837d028214cc6168fbf1b3215246af817f0e0e1b2c847856e800300041da80c301a2365406980690282033c2028419197600ec7de8512819f030c25780d280d3034c061807700d210641044069819e30b40348000819f000406183d71976030c069845100ee036c0678d4f090e00041da856f0d921b540688d950076101403c814502b5036e07b80db05fe164206dc0590439034e6cb8001088a03446ca8125185a00d41da8e7100ba30b2068c0c3079a0002004ce650dde0eac004810081931f8c3be40c3824a366400083b5087e02de722804f8fc630b2007c077080a10341048cba8003056c09280db001e013c000400f801e365403b8405041232ec20680d31b31000606d80b70002044c69480d109b21e6406189e302f62262061c00f1b2a0db425a8125185a003c6ca803500ba1b1c3ab80b701a2166c6cd88a509da14142cb88751b2e04541f78d4f01e203240d18774816f01dc0928c2d001e365401a80d109b2044c69480b7211e01743cc86c7097a1bec3ab8d9b128e101441088a502e213b46a78e2f0b2e05146cb8419197502de07b80db022634a406884d900ee0494616800f1b2a00d40708d990aba31743cc86c70d921b4437787590f0202dc6878209127a101406180ff0cd605346cb84210bf21edc164414d8eae0dbc2ca846d07120e1c355854f092238ac143907e816f36546cc8c5d0da21e0405b8cba81b7003c6ca80db1b3215740a085c5024a30b462e86c70d9a1c240bf845f1d31036e03b814d1a9e036c0d486c70eae37dc240856b1b36365c202891a8353003c6ca8125185a00d4027805c81b7003c6ca8125185a00d40a080da829b003c6ca8125185a00d40a0814d01b732ec06980790dae1b2c027856e81a701dc202840b148215f44178d9681a30494386804fa11e003e03b800f1bee06a406d838d001e109c2128413085203dc06981131a5201dc0928c2d09d60344027837d01c22d746cd84bd0f320f046ce85750b8219fc2b88691091211541658e031b3e09040d983f7037a0c4c27f41b38c9a0a0414684fb0542110a06dc1a9001e104c6cb8371085232ec2138425080a03dc06981131a52049461684eb01a2013c5ae83070366366c25e87990782367433f86910faa0a9c07d8141029e036c6a741b3801e01dc6fb400f8352101407b80d30246357c0898d29024a30b42758d99039e10fc15884bd1b3606cc183837506ee0dcc4528d9709da3fc4007859702e21d5c297877908b611ac6cf8c21098906ce6cc84eb0b7a0c842ba8d831e1a1b2436586d50b62365c81181151976372c6a741a9824a30b407b80d3022634a4275804f06fa03845ae897d06d60dcc6cb8445090236640e782b1097a12fc25c8d9b0b7a06cc25587830f220c840c0867f1b063f340198f0d05021b1c36490831cca1d5c0d487bb0d5e154406484f307d10c866ce86270c3a36446cf825f08b640bc3368cea81a712d40928c2d01a6044c69482b109023662069c4b5185a034c0178d9882b7048c6af402f985a10a465d84131b2e0fc42228371005e0ecc74583a70d8d00be616802f0eb9034e25a82b1064103460668d29019e353c06884b51cee1bc436a80f71c26101409181251abe30b41588d9908523bf465d40d181ee009c0688e13019a34a406780d316ba13ac0928c2d02b623ac2b8868282b719fc6ce83c10f3212f46cd8527122a056c0718d9e81a3034407b8b5d0aaa29dc475866d09d50ec67278d8281ef0ec420280f687630fb46cc84b11b2a15742508125185a00d41d88c5c8abb0f14289c1251859134629d817e81ef12c46ca83ed1b32128403b83b706da03dc0928209185a32ec01a8c5d081a21dc36443ed87da138424044af80ee114424344318476124a1f8ce4b0add0fb620284b11b2a049461684a1211e00d402e83b18d921d643a9420190520ec46cb820103110e6608b8d288703367c0c490390c3a31d205cc34f1cb901de03b8067185901de02c80b91b3210fc74c86c7185a01dc0314343887a365a16acd9f0c42171205bc43f081a42f205ac76f0d9615ba056c1491cc2284203bc3b5017236640e780b7015a02d421f83b7077a364465d8d5f1b2a36747548076817b046c6944077808a02f420284091b2e0dcc03b8397096233f205ec84f041a360a03bc2d500ee15d46c140b9816602e465d8c2d017a3a2a186c1b11b1d0aae82e86c6817b1b3438486c70dde0c346cf80bd1abe02cc65d80bf1b2239c422285571b2e15041a184b5098e34a473b82ab1a9d0d667aa8d92868715042eb81151b26353c1a78fc2865b166c190c1131a510c3622680b9185a02cc7438cba85ab0e6416a8405106a33f217bcb290d210bbe19686e285970fb47b78812856f2adc4b042958d4e225a144c653070108a656b869915a5085607182691bd613720c0c575072905d60f987b08273224c072898e826707cc15b893f132a0b8c4e540f589f2352a06dc02f04520c3403c40a588a62162050c2ef12a9026e0f9887d159100f60c8830904fa09e405083b502ea026c01e8213139a0c2401e8213032209ec197836302ee07cc10a812f01ee02841da827904fa05d425784cb01360fc42fb81fb040e050406d83bf1a4235fc6ad8d61057e)) (q (ReplayFast.packedGroup 6 0x353c0948c2d039e047c36381171a52166c02f8d9a806f11441e6814e801b0dcc20f804b01260034270839c801b024c1e9804b00ee107c042906b039a003403c90a70a0e00da03cc0bd01260f4c1da83cd1b3201e40aa804f0f7e10fc6ce804b00ee107c042845708b2366c09d8d9f0312167468a861d034e174c303403780ee107c835804b010a0dcc01b83fc817b012c03b841f010a41ac1b9850d0212136a049c04b00ee107c042906b06e60e5c288849e80f3012c03b841f20d60dcc1ea8129072e127c6af84df09c6074c069832b0126366201bc33516ba238a007c0bd001e087c0078d91017a30b40d4807900a215d40e78839046608dc186400f817a30b403c8d99001e0f241038d9c801f02f461681a9000233f400780c71a9e366401b8fbd0ade101420486cb1b2e0dcc07a8d9b0882391203cc079017b000467e80bd001d01e603c84ad185901e60ab8c2d000233f400780c51a52031c6a7816d0352366401b807300ee0aa436d805b0d921b548238d9702f2115c6cd815b022e357a007cd99000233f401b8079185a003c6cb87e7208d003e03c8c2d035236640008cfd006e01cc0e785b31f7a1b1c36886ef0f02030c6af80e9001e366c7718398801f000403980090b661b443c0843f06e6150c0078115026903a66af800908ca05ec6cd84571079030e6cc853b018501e60d4837d1b32000467e804507aa04a46af811b1a5210fc03c8d9706e603ac00480e881d700dc16280eb080a33e2074cd990a6614dc6cd81151a9e03a40d9c46108ca1712074c00119fa00dc7554079887e00dc204837100f2207c36b86d30dda39e4359875701d2284414283e7097212fc2a99082835336646ca8fbf147e30b436c8709025213446af40bd818a02f209ac4ed026a353a0bdc7c10b360e646af4179876a01dc24c81ce82af30b46c1847f1b21055625b804b083e01dc7f7906b06e612d40008cfd076a0f541e683d3099e30b46cc8d9d073a00c421f81cd00ba00343638e6502aa080469484c70275002625a8009076a0f541e68c2d02ae3662004c0091b3211440a7c41301a63dcc6af4009829e30b42698008829f053c25a815782aa34a42638d9b02b6055c6af415b800233f40a485370185055e25a839902ab34747038001142233f2004d0231976053c1b9843f096a01141cb8405000233f4094811b1abe34a441a80090da5053e1b9845d096a000467e83b5039e011425b812909a60e5c65d8d5f0236101441a8d290dae39e45084135800233f40a380c70d8e1bec09a414d800233f46a78147185a01dc6ca8fbf1b3211440a2c549090d042e0008cfd0292042c2028835058a1b643848f8c821734a405680f79a52206c17d40ad800233f40a48077142202b43788e790a661b543838835080a102c6ca83d1128e14e46cd40db883203dc65d86d70db21b5473c87090216036c6a7410b800233f40a48f8d0f95036e0008cfd01b605c427c8f2d096a040626380ff942234a206dc5570f8d034e228807701a630b41ec848481a7034c228800119fa01dc02c80db0d8e1b34732870901fe05040a48cbb010a1f0c29686b9002e13e46ca908f07fa366c2ab836d0b360eac69484b502da40d4417822b064e0d1207fc45100ee121c299817e81b700047358cfc81a705e40008cfd1a9e031c0a180d3185a00c407f87070e0a1b2c37e805d026a036c84740ff800233f46a781431cb5034e6a78451000201dc1ec881b0906366c2a380d31976010c393808481ef000467e8405083220d465d40f184be09ac1ac8d9081b713b429540d3800233f42258533028e15247c48d5e819f3b9469440499b320124109820d008a10fc299879901a2366c06780d301b616042e18395073610141b584691bea0eb206dc53305b236446c1843f1b1e08d435f8469080a0e5419585cb0ae6236c177825081a7364416a8d98819f36446cc845b05a901266cc8d9d077a1e64024836b019e03446cd845b03121674373838081a312f405e40cf9b3236741de804906e6365c187807709ce14cc2e2861d0c4e367c6c8825f040a02ac06786eb1df1033e1de843f072a0074202858108d237d47114049808a0e6c6ce8d990b8a18743138d9f1b22081437986eb01c500ee0008cfd02d605c46af8d4f028605fa017cc5d1e0a169a007cf091a9500060008125185a14cc024802f1b32073c21f800f1b2a12c401d840508d2013c3be403b801e365401d80010a6601dc7f7897d19760dcc2b78d970da21024085402f8092000401d8125185a15046cd80cf1b2a12c408984d51a5212f43cc802f07820e543008d9d0ae60c92067c0010a82366c0928c2d077600d402e832d0d8d01262728000801f00ec0008533001e31747828f32807701246ca803b197605546af8001028214cc0928c2d006a05fc38386cb211e0172024c03b197605546af81410002033c289853302fe1c1c38486cb076210a45ae80490aae1b82067c513007632ec0aa8d5f000214cc0a0817f0e0e1b2c0ab807716ba14047868d830fa6205a034c405083e0d0c234403b800205042998125185a01a46af803b039e030e75d856e8077030c6a7814f00d2357c0928c2d0076365400081410a6601dc5ae84b1079a0d7c213839502fe158c2b98707090a367406087a108aa06242d440c380d2357c0928c2d000214cc3e587070d96) (ReplayFast.packedGroup 6 0x150c0b5800119fa00c40048d9706e211140178d9900ba1b1c3688e650eae1e04711859707ce00fc235402f801e357c0048d971bfa00bc27684290b2e02d465d400d800233f46168031003e34a406280091b2e11140078d5f1b2a423c006803b1b3612d42a180491b3237f427685971e3e1dba024c00f1abe05ac0048d97088a317436386d11e2e1d5c3c0859508da24b401fc5ff09da1fe46cf402f801e357c2a1807708a6121a00fc00119fa34a406280091b2e11140078d5f00ee101400f8d99005e365401b908f001a366c2298545090d00ee01f8fe31f4d00de00781291abd00be00f8d99080a003c6af83cd1f9d007e22e800119fa00246cb8445001e357c0948c2d039e3d2a007c00119fa01dc00f803b1b32003c29b8cbb005e365402484051fde05040bf87071cf200dc0674049803e00ec6cc85370012365c2238fc10f3e1c0c7b44037807600dc08d81ce806f00246cb83710d963a8401d8d99000233f43958049134230b2017c0370076003c65d801f1b3214dc0048d97088e000467e836f080e00bc61683b705fe00fc1be84690efa1dfc3ad8709070e05fc07281410866249a01bc3b5009e00dc6ca404f8012365c1b8801f0076366429b8447080e00bc2348c2d0efa0124750872a806f0ed401d800f1976007c6cc853700ee0f5402787070efa00dc0bf403b8076007c0048d97000233f42d880691cf2017a034c00119fa00ec6ca803f0012365c2d88ea10d96017441480491859017e847811b01a203fa024c0d1003d00ee00f800119fa017c69484bd1422381c366803b1cd630b201dc05f1a52000467e801f097a284473c8707007605fc2998049076a00246cb80ad197610a4240405f8012365c00f8447000233f408d8f4f18590126024805f023630b202fc0091b2e007c0008cfd00620aac02e4049803e000467e8d29009230b4018805d0b361b1a024c3cd0012365c0858cbb085203dc3cc84d5090100ee0008cfd028205242968cba806f05040348fee803f366c0048d97088a00dc00f8d99001e073c1de8cbb1b3a084c6c8803b1b26129c6cf8355011900ee05c84671dfd007e6cd801f00ee143a01bcd9b000233f401b8c2d0062017436380091e22365a01bc0370076007c0008cfd00ee016402f8d99001e32ec02480850282050c7f78d4f080a05c40048d970a4e14bc276845b0b2e01e40c7404989be0122042c05f001e32ec6cc8059007600246cb8371088a02146a781710126116c6cf80ab1b2218c47118ea10b6102ae31085a0812701ac02c80091b2e0dc422280770a5202ac27687c70dca1b847c4876d0ece1c241f283ad01e2119431885a11b21021608d800119fa34a406280091b2e111473140798012365c1b88d9f0c62183c6c8400f800233f40a4800e80bf01dc01b811b003e00246cb84530a82120c214810b197500de0048d97088a0dc400f803b1b2a017c01b87c680bf36540048d97088a000467e85330a823664203802f08d230b43bd877f0daa1c2441a8cbb1dd210ca01bc76d0012365c03b80371b32114c24184050bda0f9201bc76d006d00ee0048d97000200ec67e401f8012365c0008cfd076a017c272801f007712d42638829007634a202fc3b50012365c22283d5016d007e0048d97088a365400f83d907ae30b46ce8e711d95007e6ca80091b2e366400f83dd185a31743638757006f17b4236401f9b2a00246cb8d99080e367400f8d4f02e200dc164877d0ef63a843b6818508da062427687f8806f0c3c03b86270c3a36444238d9e803f00246cb800119fa111406381431cc500260048cbb006e357c0008cfd0292003c06d80d2801300dc6af801f08323664202800119fa00246ca805f1a9e050c1db843f1e321a947c4405f803e108c2108b5d02a6017c03c817109f2007c20c8d99001236541db843f103a34a47a188ce80f3007c20c8d99001236541db843f006e357c2028d9b0a6e11a43be80c91d4201e4616405f803e10646cc80091b2a0edc21f80371abe10140008cfd08ae0fac6cd80930a6e05fc234814102861de46a7859b17c234a200fc0371abe00246ca800119fa01dc02f8d99003e029c21d845708b2366c0498d9f076e14dc0bf8141028612540428d4f185a004c62e8f17019204fc36387c109da1e6c301851e803f017c6cc80091b2a000467e80bd003e12d42638d29087e0edc7d3803b9c12284200fc0bd006e00045ae801f185a12545f68335007614f40dc88e309f20ffa01dc01f185a12540a0805f1b3210fc05e800119fa04546a780c71cc5007e02f8d990012365405e80371abe000467e8c5d0d8e1bec00f8533022a3dec6a7401f80be36640048d9518ba1b34384843f017a00dc6af800119fa00ec061801f1a9d030e0a18f88817b00dc6af805f1b3200246ca8d9b0a6e024c0bf81830282125461683c5019204b2049c0091b2a1c1c3658c5d185a3a846cd807981a2059a02fc03701a6357a01bc077006e32ec02f84510832051202fcd99087e00246ca8129185a39c462e4037825200dc0398c2d096a00246ca800119fa423c08f86c71cca1bbc7d381010aad00de0048129211e00040048cfd006e353c0a38129185a365401f8fbd080a053201bc00119fa045c69480c500be366c2ab8f52801b3b8c25e86f90ece3e9a004c00119fa003465d8009006e003c0a481471abe)))) (q (q (q (ReplayFast.packedGroup 6 0x740bc816b0d0e1a2432886550d0a2d5c58b8b6717421f840d2837117320104062407380e6020c10981f9174a025e0bc86530c7a18ec3288716810701cc0bc82ad15f20f045d2821103f6020c5c640738042008c1198179055a01cc48282330042008c03981790ca6194410881fb010605b42e840838caa05ac0bc865109d608cc010802301620ab434386530cae07cc04b8d030106027c00980cb01ce1ef42a582e9022e03e40e1824e81cf150c4cb40978466008401180b102f20ab40b586530c7a18ec32886570fae00f47dd82e90266168c1d480d080e7222c0fc82130c7a18ec2cf820f042605e4156816b0d0e1a2432886550d0a195c1de8b9109d604943eb82f7007a028c022c3a90afd008e0bc82ad0d0e194c32a86851626008c5888395086a0dcc1df839b008a2b82011c179055a0f0c1e28b1704262b82010c02304660082037c7bd09d5008612c807302f20ab434386530caa1a14010805907820eec1df806f092e2e5c5a981fb072a10d472783730d8e0e6c73380151a9a055a037c259002205e434480bf02f601bc5cc402180e605e40b586870d12194432a8685012e039c010803902fe2bf403781f917322d9c1b681a5018b13ac092854102360bdc5d48b37018a12f435b417f817e096400881790d1205ee108827f0996006419483410821039e12c8179055a1a1c32986550d0a039c1098af9076e2bd41ca843506e60e6c00a82310bc2132a073c2ad0d0e194c32a8685174a2bf41db80e71731025e0398179055a1a1c32986550d0a16941dc83bd012e2e5c57c80e7872a009c1218045082d025e0bc82ad07721694039816b0d0e194c31e863b0d12194432a865700de2bd45a781f909d604942a4859f16c22c940b18b3f0b0e0524443406f817e096400881790ca618f431d86890caa1a141ca8243082608c42f280970032162419487b9031a0d8c0fb8cea804705e415686530c7a18ec32880230b4a0f0403781f90e2d01be576823915d1008e039802300de027432886530cae039c56686990135039e17081f3013a05ec0bc816b0ca619541ca80110c821a24328863f01ce0c7c18c873b03c213aa073c6510caa05ac23e8179055a19441bd80e682f71a1c0bc816b0d0a194c32a839506fa18f434486510cae293c2f382b50bd60fcc22c830707c211f40c3817b01ce128c3c48297142905ee32986510caa297454e87cd117213c204ec1f30ca6023a011c179055a05ec1dc8022811f0a3c41d406f80de08e45ba821116d901be5ab82111695008e0bd8179055a0eec010823916ea084c57640219e8e2d5a008c1790ca6195432b802100de0044011806b0736023c0ed809d02fe05ec588417f82f2195432986850d0e0bd41568651060a1a5c429837f108505ee5a7823916dd0276047865502f2194c342806f0c7a01c42f5830f055a05ac40288070ffe336c3fd408f813a05e432a86530d0a1a1c17a830f011e0ab43448255090a081c102849682af2d8c0ab8eb882b7194435a40a78d0e1a243428afd16862c5c5c88839024e052417b4097814e025c054863d0d0a00640ad417989ca3c1a0b8c6510cae232c67688d882db1604578800112e22d2a0b5c65102cf1354604415f8ca2195c0f9800b00fe180c05e415b905e17920abcb630b162e9a0aacaeb0b162bfa0a9c23b04e1053e56488c30e6e0aca006c71f1c290026004800c807b00f424e40098b0600220a6c14f029a08a20a7c4e706062a2a0a6c69f1515032677780c91389051e31e865305d505160f68deb036e106a0a1c0e5112904fe4b9812e82771a6c09641398d3204b209ac1c120f22032098c2ff09ce2fba096cf65154a139c101411f823e08e411d8b6a823f2d1c11b8b4882170e4c7fd40c989ce0322084c45305bd04063f88199065e143426f833309aa1394536887302122a442e28101154211f40708fe702ba042c098909d0ca606d456484f31c4e2b0a085c07308ba10b46d98a42820329b408084d515221fc40cc832f02122a84715878702161e544d88c45036a04c470f410b820e0b8448b4109827a0422080c4d51522123c3f8906d06820cfc23a8477148617146c487830f1a1e4439f810105c21ccc05f886d105e05844018131154206d42794101867a0402084c50d02be13fc2728e24820341dc4d840ff88324092049c67905fe1a8404940f78d420bfc33c8bef012607044e9807f109a0b0c3ec884d03e619f414f862d20f1032e06583bb066103d6470807f11bd03c668582a281d7109c24040e98d3623040728a6481b71a6c53f40d384f623b2068c22903e601fc2bf40cf91a201fc46a40c98d4a003a063c2830f4901a62af8068818707cc2f940bd83e60ce205cc1f305f902de01281ca816b07cc25d40ad83e60cea055c27b074a074c69640a183e607f2049c1f300fe07f2046c08d113622d2046c5ab0b5e22da042c3d70ba101e657e807787762e62034cd750776306202fc50b032d013e0128836809304e4488403f8312186201dc663091e326201bc2ff1429002e33c81f300160d2a018c1f30695005e014801703b500be2ed80a0803f089c0198722801f294c52b400d9b52162c6f340098b0e36aa000c00f1abe045c01b800d000233f469480c50012365c2228760801b0034616801f1a52003c6af84b5097a366c01783b51bf2073a017c00f1abe) (ReplayFast.packedGroup 6 0x12042758405025e12d40ff803900b637dc1d0405b80660044059805b0d8e1b243778e670daa02ec5088b2e81773ae44278b06815b194432a8df90a920e84275409182460044156812703ae0eec0088091170e02762268e748123393c36380910c122e6a048c6530caa195c1ca8027085224ec0a08e4f0d921b54019871b161e3f645814083823a1a2400883610045011600c86530caa2d5c1eb82ad07762d3c1ca841308522d4458284451d0d008600c8f07008a2bf45ab8033172a15245a18021010502160088b85172a0d3c32086890d62054c5ba8b1704c202cc084831a810700445c2807300ba1f94367844d088a1aec5d68ba10d6218445ba406f8382248a022c6510ca60212020c0bf15ea0104574402195fa00cc0088b850d0e194c34486550d0a2d0c0108445174224d41b98413162e142404882f6804339cc57e40198c7a18ec3288685003200840288045041607c42cf806f045201e422a82dd003207c431d820b0c7a167c328806f0452038c03cc92b12fd01be00c802103e218ec105863d00a2167c022806f0182038c5b38bad0b164152037c63d0d0a0f6c2f240218042006432883090d6900e6093811d15c62c745918ef71635008600c82ad041601e200cc0210072006457a806f055a00445be86570ca618f431d865100e607d42e8870116c2160406f8bff0dee2cfc384803106a23dd2037c021003200e403783d703e6004431e86890ca21a1432b821f035e03b46f581d51736179c056406f8ca2171c64d8b99061e139404e869c80330f34037808300a2011457b8371088a004401c81bf0d0e194c31e863b0d12194432a86850cae0ab41ca8ccf080a0bd4214801704a6088c00c85a50e0217f404e82e909161ba41f340198ca6194432b8afd1936027400c40838ca619441e685d1003a2bf2037c6530caa01bc1e6839480df194c32b803900de005c11980110c7a18ec328840508520e2c24982ad1616020c0fa85d10e02037c583858116060d4406e406f80a2194c32a83cd07350116329865506e6104c1ce403980422bc45c4803903ea2e441e083cd055900e60108b8915e2004432986550cae087c1e78181199e101407f80170466124a010c6530ca2195432b806f0042011401c402180422bc45c980bb17223b2c3638e6508f502ee578802103ea00045c986530c7a18ec3288701076a33c2037c0110d124214783402186fa1a1c34284550042025c037896f013900860088021043e2bc41dd83d7055901be32986510caa195c04b804585d205d41c184790559008622a837d0ca618f432886850cae07d40d78269004201ac407809d048e01bc2f586130b02011406280ba80df3894272856a804309a40d781f508aa0044010806f00e2099404e80c316f22bc45c88b0d16da08dc31286728187194c32886550cae0ba40ba838301771ad4156409d80221a2405d409780221a2401c908510bd01be00886890d0a159412940398ca6194432a865700dd00861be86870ca61a2432886550d0a195c21b802103da160402280c500720ab4272885f00df0ba40ba83850185011657e8311174100e65788b8b006a32aa010c37d0d0e1a1421b86530ca207cc0f58b91161a2e2c2058a36803300c42da82e88023006400885a5012d0066008809d003200840bc82ad0ca6195432b81f903de031457483bd072a009c57c840508520ca42a48ae10a662b9c01c8fdb058a050449d8ae2802300440fd8011003207e457e4011803200840bc82ad02d6194c3288657002201bc57e820f172207cc022827b01ea0ea406888ec808b05e4156816b0ca2195c022813280df05e432986510ba1004604e8019004200440bc816b0d0e194c3288655019608441098af115d607cc069827b04fa033c15f82bb15ca2bcc7be87f500dd034e0f9801902f20ab432986510caa195c01882e902ea0e0c57a80270d3e10bc0f9801902d60afc15d8ae512e62bca065c63d0c76167a04ec0cb003205e41568655013a07ec0f781f903ee2bf457880c503e6090c12d409d819605e43298651003a027410782130196008432986510cae2eb45b38b910b1615fc06880d2813b039c00c809d01822bc41088afc81cf032c00c865102aa08a2065c1790c76194464d81fb028d010e17288c8804719448284019819607ec1088207004205e4156816b0ca6194432a86850cae0efc1dd801916a62e5c5c68b6300660e5401381f309d610142498533004624d41a680e7021e2cd415f80431252048c0c982e9164e03e4024404380b2195432b8b41025e010c5eb40e78a66195c5c681f300b21a1c32a818b1682152c5e380e700870504302401982f20ab41dd83bf0196084410385a50042004413686530ca2195432b84cb0bfa006470e84050926010c13d80ff05d200c40ba862b20361f1207fcb8908522c32065c059004205e415686530caa01cc1ca84050196125c2148493162d032e0bc807787820ab2039c059018a01da010c179055a194c32a86570466008400b8205199e081c03c4021846600840218072817f00d40198b4e8087010c05f801102f20ab434480cb0422132c00c858908aa0ca40c687b906c5032e04187e100f301e4062c3b907822bd2041cb1707822b82021c1790ca618f431d8651042607e42cf80830086007458b4043808603fa041c63b0c7a167c0bc86530ca2)) (q (ReplayFast.packedGroup 6 0x2e4406081e9035e189c029863d0d0a012c11584dc80a719443298ac90d0e195434286571a8a203c5c484390531012e32880e3066e2e4a022c1af000a1904344835a8017001400c80110d12194432b8aef15f2002c57e8627008a06bc0f88af103e607540184045800a002c57e80c10ca2194c0088aef00322be43138ac90cae00bc344868515d2011439b81c104ae24d457b843d1d35002e00c8af900222bbc002863d0d121a140ff81f515e22ba40f98deb15da094411a800b15fe008613480068017194c328862111f223bc0af88f2800b006400886530d12194432a86850cae0084039800b000a2bf457c85930b8e07fc0fa8aff055a2bc412b8ae9076e188457a88730062009c025829d093a242a002c00b046601cc00c80050b8e07fc0fa82ad012a0efc5c683531de900160088019001600842c086890d0a2e9424b8085000a07c403c40058b02018c36386c91cca1b5471187bb17420dac002893500b62c5a019c0330ca2195c31088730ca636fc02e81c10da22b243c086a108dd002e00880190016079c03980210b02194c32b8091174a326c24b8085087e17f41be8d4510622d5c019805d0d8e1b24732870f1c462e8449a808316ea014c00f87a7038902462c985c703ea0ab404a8091077e2e9a04ac3bf16a5024615686530c7a195434283bf089a0eec5cb8e4f072a1b1c36484050eae1b544278b13126a17945ce83a306e20f9c2ea8b70801701cc01080190ca6194432b8afd15f2164c0ff81f515fe2bc457486210136002c39b4085892e0f7c156407984ae2d5c49a803300ba2e847a28f2080e7008400c8011170a2e0457783bf0b8e0ab2010c02103e201ca010c08500220084577801917020f2415685811692163436781eb0f6601e2042c011004200643118b80810717841d1407380321694008802115de2e041e482ad07be10fc2c08eb500c60dac00283710d922dfc36a89351616016e00886530caa195c0f382211a8a2504119840500f500862d285810032004432986550cae016c039861f0c4e2e9c1e082ad07be079c01082211a8a08cc03186c70d92399436a8e23173a0dcc49a894119ca2c4a010c2e1003216941e082ad07be004432986890d0a07c403880331e1a32ac3648b9d0daa11641b989351626095c427871b080a050481880211a4501ce2c0805b00ee07ac1da807300f316fc0d685ba80e71d54305407196a607c45c6405b80322be402d8061877a0ab202dc1eb0b02194c02d81ad1075016e1da801915f2189c00886530d12194434286570b7e2b244d887af0f423994397805b15e207c457480450e6e095c49a8e2315ed016e328865710e60a0c32a8a6d0022194c01882e309ae127413b8a910466053a010c2a50ba61694329863b0ca2195432b801f04760a4430685e3163d006601085a50032004411080578612008a022cae90ace2bd2020c011023e2c2c5828235161100e619b8b8716b208d45bb40218032008401c83b5079a0f5c0208b9915fa01743638e65008a12d43628fa70b02112c2268ba91f322eb2022c039076a0f5c57e8019079a01040088b8516ae01743638e651732008402b845302ee15042eb8585175a33c45b382670fee029423980b3008a029c11d8b1680af0f5c1e68b9906da0ed45d4844b075a0eac2c084bd166e015c22a8f8680af05cc2c0864100f2099c167858f1bd6106a022c2e1012d00e601c82ad0042006400886530ca2195402285d1058e086c0d5824300e5011602d8045004200e402b80190b0201840388b4b013a2e4a038c01103fe01c45a48ecd170d01c60388b59168a113c59940719cea113c2238b6917461bfc7128b1880c32d5c7668bac80b7011401080390032004422a8f8703ae016c22a8f870b26047422a8f870b02112c67a8b2b10ca2cb202dc2ad0022194c32a8b8516ae01cc1ca8429080a10c458b4045804200e402b801900b6011401080190022194c3288095015209ac13182670912086c2a085d116aa2e0c5b28bab16e6160437f8eb1162a17547128b9e80b7006400882c712a20be410b4045808a194c328805b00c22ea45aa85d103fe16044b88b6480c305dc184834680b7004437b8b8f02ee0d1a02bc0450032004432986510cae0b8411086f7042e1744018859304ce015c35280a10a822d5404e8baa80af07cc34386510cae18fc28a81a1068e02f41d0816f026613f428e80b480730114010801915fa00e42a08afb00ae254413381ff15e2004434486510cae13544198133034212f457240578ca6194457e85d10b020064574801115de2bac37f886515c2111c7128af68073194c32885d10b022ba4008865509d612d401c8ae500ae085c57581271d722b8c43f871880af0044328865703fe1bdc57880310d4a028201cc011023a043437b821704ce0682010c02115fa0f5c01c8045822e02b201cc0110d120d9401140218042160431e863b008a00e41da83cd07ae167c64d8b9904d20db478686c70d9e399435d83ad1c46112c5d08ba900e21fdc0428b42807300e40228019002208840958011170a2e5401986870d12194432a86850cae0d945a1834f024e3b7c06482f70282039443088968073011401085810032020c04880ad00b614cc09781ff0072015c72786c70d9a399c3848eb9167a01845af405780222dec5ad8057165d016e05686510caa) (ReplayFast.packedGroup 6 0x1ccc08384d50a1a067c01e80d504ba1ef40b080d9062e03cc0778855043217ea00fc5af0559007623182ac80330e0c15640118002017a002c1390009002e1c2856d0579001600580051541002e273813b1a3d001634b812c8003015c00081290045000600f800106120082000c00100220064005801f055a00740028217043e16942e382ad00c600b4008868910663c1a016c6cd0e9206fc32986510cae1a9c01682e90afe40b43d6873f005e0104176828305460a0c32b86510ca60ba432a80c90e22028a017c6570ca2248c34c80b8805b18a45c64001800200b4011c0110dee008a016c309003e00860ad82ac800304ac328865710e6004400c800b003e0ab400e80050ca6085c10f81bf0b4a171c01080310002018c36786bb04ea09cc11986a3159208a4029854d034604d44e8402180220ab41a48021171a09d439786cb18ba0abc5c440218ca2195c43980110ca619540f9809b0bde01fc24e80d105062adc078400b800a194c31d86410ca2195c575803900162b8c016812102222bc457282db004100b601c80110ca2195c0168af10dee00c2016c5210017002c01c800515d6194c31d86410ca2195c095885b022e2bc4572802180620afc2f7400b8042038400f803900322be400e8ae71be62bec0168af5080e2bdc328865710e60ab434386890caa135c2728115087e057455b800b01ee3a6a016c01f0072006457c800515d600745738df315f60044016821f05f20c2408e8ae50c1e2bfc4128af313160b044bc402d803e2b9c15685c7003e00e400c8af9000a2bac00e8df315f6008457a843f05923bfc3be8af314d23e6457f402180322be400e80210c4e00bc57e4021803a0084028802d15c200cc00c8af9003e194c32a82730e6a1e0402181c7008a10142048f6b10562bda022c68900221a14016801f00322be400e802115c20144019800515d609cc39686d50e6a1e04021825310ce01ec2cc843d1c222bfc57b85810c21010e32886570ca619546dd88f9080a1a8423840338ca608cc11b81b115d900be00f83d3055900b6016802f15f900b6016801915f224d457b801d000a2bac00f862704e61cbc75085871c4500be016801915f224d457b843d0042014400e801f055a004434486510d0a195c1058af1005e091c01c8867006210140194039803200743148af8806712741b080af0ded00be0f9807300dd00b649a802100a2006457c801d0ca61944342865704660bc4016820b15e201cc3148030805b00840df837d00322be400e80050022194c328865715fa087c31380c105c20be44398ad915921c944d84021800a007c15680110e15007e00e80050022194c32883b5003e2bac0108af5005a086c57485d1034a16040ef86ff1d7a2b8449a85b115ed00b61da86530caa007c0108af5072a006457c800515d61a1c32886850cae333c1b98017086a091c21f83bd15da2bf402a85d08043006400f83b715f1007e00c83bf003e0eec5cb401f803200141df8b63076a1a1c32986510caa1a1432b8395004e0f045d285d10b020084667805100520dcc00b84350102091c49d8b71003e2c9a010c6530ca200645d285d10b0200145b1897116a5007e74a87131cd5007600c801117022bbc1df8021003a00640088b8115de00145ad802d0d8e1bbc32a8657003e0b8410b804d0b2221bc0668b391f362cba00fc011024e2de200ec0111642194432a8657003e008415b801d005e2de418488970d520ab432a84e5001d00be00c801117021a2432886550cae00bc0ba845f1066003a00ec0330caa007432b865100920adc00c8011000a2d6c156803905c2028c15c8217043e123c0df85c70cce08a201cc6550cae19440088b7906120a52019c6530ca2195445c8a5c805f004457780191d2e2e02010c01100420ab200fc011055a007c010c4e5093a26aa00fc655003a194c32b869701f2123200ec01103e60be45bc400b8ca6194432a865710e6296c07288b6800b001400c80110ca6194432b800b003a2e0400f8ba5005e030401082e100e200cc0e0823515922dc41378deb05e6275a019c0110032002c002801d003e2e9401081f10d121a14019803904a1008600c80050016007400f801104422e340f98044803f00445c086530d12194434285d103fe07d41da8b8d16a63c340f986cf1bd61aec5b88251046a09c41a4806e803b0014025801f004200e40ff80110ca61944021801d0182016c5a486270612276c2728bea80b7030432886530cae00bc0e08ac906121a9c02d404380222e145ab823516e9008600f8005004200e617c8dea8043007c0ff804b0022006400286890d0a09440198497003e07fc00880050d121a1402582510066008400540338ca61944060860c8043004431e8685170a2d5c01980211759007e0258011001600143298651044217441da805d1bd600e40218b7916962db4019801f1726174c071404380221a2434282510ca6194411085d100de42141c786510ca6033c32b807f008501be32986510cae0ba40b8804189ca024a01cc04b000a01746f5804100de00e2039c0110dee127466140399bd6004431e86510d0a08542f3803880df00443448685000a37ac128904f02ca0d8437b801503ca05a40a5814480bb19442e7905080b7194c328865700de275a025c005003200440f8804503e62de40f881f503e6))) (q (q (ReplayFast.packedGroup 6 0xf6015812500c2342401ac213005f0c8c1b4402b8016019c08d812509b200e4020802b06460da46fb821303f20ca401f814d0e3a17740208005006e03a400b402b800a0724445811b024a01041a48d051ace34dc6608017029205f43838e7914221a6c05188c08053029434d8025800a00dc2ee8a6f01ca231200bc0c9000a00dc2ee800f01ca22ba00ac64f1946146467982bb0e321d2403f401385fe177400a802501f500460e088f318b2234a002c1910009001e330866302990016017804300721204005832f06d2010c0148205005e092401c80350026136417f81f306c609740a085dd069206ec0ca827b040e00f427a868301de1914321800521260c5c03e85031b7601a4010804d18c602a4639400582820bfc345808902a200ac08585770022001c2f38017000900ae2ee83491a5e20ac062802b009b02d403b87c9199900ae0638061005500d619783690052010c1028207013500a6197836904f6002c017832f06c60da412e803517da04947f3816302b206ec345808900da019418b863900fa00a42664047801615ec34140358016010c2ee81bb006a172c169804584b6090c05b40358026010c017803909020cbc1b18369008a17741ca8033001600f426c80390376050401b834903e613d40898047009a013c01a8edf1962356c25681c10459013e0f98bbf184e2fc460a824502fa3e8438382390e8e30fc03f8deb057e30d2026c1f300720bfc1a480b3015a013451f8bb5176e2f0c5e08bb103f614dc5dc82bf1161013636b86d90e8e1c2403f817d18322f8c0fd88f4808f00dc1a48047016a2eec6128c651822091429b8fa11f460704259404798c635cc3b18d8c8027002c009832f06c61364079812f020625ca022c0b1010e41ac00980470072120402281f30065011600584d9027d010e274800a805f002c273802e808306ec005403b801616e42e58643072100e6273800a806f04c40054031804a156412d402385a20d9a010c061016a02ec633401b817231ca008c0110036008401180a7005701c460040239baa13bc6aa4021815e02b4026401b803602bc0568c64803731c40538dd88023031c32480b30125002e22480371812126c005869920a2004460b855b1c360c8c00d805f0a7e011401181c1009d006e0058c170d32126c0b3805d091e386c008855b20a20324272801d094a350404a4011a0a20cbc0108c0901920a244198055007a16b43eb887909ca09e422e80430a7e02644178c17011a014425587890eee103c037400b9812002c82880110bea00c2008c00b05fe21cc2859051182e008c0088073006200e42f88085009d0046008801a80170bfc8288c0910a24144604803b0c6a18cc439800b0192305c03c802b037e0a8c39e878b017e12a2015c87320a20104047855110f20a2408285cd011600aa020d051061221cc61488cd0d1a067c02a805720d61394048802b8c0200aa01dc87320a230240ce804120a2018c03c8c1709aa032403d84e500a200ea020c283026e016a005d0511812032460b80790046020402082ff10e602140058c2f073d010682888511811006e020801a8067025c019409b813601dc0308c508137030462a4097817602d4626400b870a0a8c617873d0f16002a04ac0510639024e6ac8de509de3782041cbd900ee345a038cc6909de31c2019cdbd01723142015c07900e6020c37a8070800b02846d68089000900a601280290ac200aa010cc090066024c82885cf004100ae015822f07ea17ac22c83fa8127024c2f8801a81271324828406f812e022404e402190a21394010405789ce0c8c20186df0fea1ee404d84570a4a139c17f84df142a015c141809480af139c01e8515012601bc02b8c0f028604640e080cb0045024e17f84e7007a145434c855b182e01ec0498119019714fc409808d07c621e2064c4e705fe285406480cb01ca156a065c4df182d032626a85cf01c22af42868199007a152c2648043085a2fb406c40c798ee08f460140c5818a35f403b8c14818b02d40308c18818702d45f140c1816a373205fc4e500a102f61e582ac81770edc15640b987760ab205ac3bf055902ce1e282ac815f0f2415640ad87860ab2054c3b90559029e1e382ac814b119c15640a387520ab2050c4ed0801001627e8004813b13fc002409b8a46001204bc13d00090226283800480d701ac298808880d301a4156402380461b0a04ac02303a1024e011814e8123008c080408f804608a2046c0230449021601187368107008c55b408180460a6203fc02305d901ee0118a9080f3008c52140738046230a038c02311f101be01188fc80c7008c56f405f8046291a02ec0231529016e01189b080af008c463401b8046006c68d86c280ab0c24208404f90f2317c1c184e5055900b681a80d712e605cc027841a80470a6c34b80c106f2008c33c869f20a2100c01689b30cb606fc17340458a160112018c50b0061014e45588a2804707cc011405186fe0ab2026cbfd09de3182025c08d05590126453888f018e2212000c0010829011600087288087000442a404180020b3201cc001032d00ce0008a9e8063000484e402f80020a4a016c08f005a346c195402d811e0cac060802305fe19e401682d703ba038432e867d0fb21ce434b869f142a41dc4d9402d8182145c011c2ff04990086000832f0612) (ReplayFast.packedGroup 5 0x13642e78041000a0bfc2ee8349004e227c49d8023025e09f40fd903512e6027c00a401f801600dc07281bf039200e402085dd01fa007c01486830c86004c09280210af2011c37583af01d6090c071883703f2002468c8d011d1e33fa010c00b006e0d5c3c487a9001a072426c8041004200ba009c5cf00820014097801304b500be0a684f70ad20762014c00b01fa00dc1ab87890d821da43d481bf001a072426c85cf008200142d285cb017a01640978013004609b4010814d09ee15a43158603151100863c185cf0072010401b848f045a1a94008401f801600dc0df800d0392173c0208005003a0294097801304b6172c34d88fb03822b2a00dc00b006e0d5c3c1878f001a1364010801b003a02940618537083a13da00dc00b006e03940df8039000a0bfc2ee801f0d06190c00d8579008e17d4075860119b1006e005803706ae1e0c3c7800d0392136400d401f801600dc1ab87830f1e00340e484d9003d0086005803706ae1e0c3c780e5037e00340e484d9001e007e2e5801b80361a9427b401b808200dc24784c10146146c47b81c11589003e089811b0b9e01042ee825b005e090c010400d8016072426c85cf0bba00e40208005006e003c457800d0b96006c00e801f0052177c0df80448053173c01c8041006200da00fc37d0041006e00581c9001a172c01c85dd001e005c2e78041000a00a4017801304b606fc01a837d00a200ec2408a2f1462007c00d40358016001401c88af0bba003c26c85cf008200dc2ef8031850619c2006c00b0072177400784d900820032017c12f010600b600585cf03921a0c323880b09b240d401c804105fe1994240832306360cfc08780010b5a0da40168f7d102600c2014c00b09b2049400580390bba003c0e480410052172c006c00d007d00a602c8039008200bc014824a805f00e42ee800f002e12ac252837d0032123c0268a78805300e42ee800f002e01043c487690516007c68b80bd09020df400c80a3007629e200ec00b024a136401c8029006a1a0c321803d0086029400e80550af2081401740558bea078a021c00b09b2049402080350072092c0058029007a01341be86830c86173c00280370bba06cc02189931152292c513804f850617d461d85de809b002c3418643008e15dc10283ae8087010405188fe807b0724020803d008600fc1be84f7009a028c560404d8b9e001401b85dd0d3623ec4d98a6f118a07042db4043839200f401f889d0bba08fc00c80611a2100fe2e78039000a00dc2ee800f115e26745558a7f0986239a01ec5dd00720104052800f001b1a645598aad15060064006402b805600f4014c029002d)) (q (ReplayFast.packedGroup 4 0x1014697825b037e00243528034801300e420284810002048c0948abb004a06cc0414007801616e432186470156172c00081290b9e010405b85350aee0c0434681d506ba0c62000c00b09b20034000837d000e014400c800f0d360024565400f8d4a0032004c00b0b9e001401b85cb0076011c4508a2b131206fc44140078bba00e460540018bba00e4605800b001a1364020800500021a9443d40018016003400084d90b9e010401b85df05061a944d480a31325000600581c909b2173c2ee8041000a00dc17f8001000e172c443800909563854029829d009100263c487a9014622a42b488a6800f002c00081bf0072010400280370d06190c003829d0956003c3c480130ed20164092801d017a012c2bc80470dd60ebc07580e303f2002468c861b1179001e2e780410bba00ac009825b005a090c0194001837e00dc07280010056001c0078012800f002c01b80e500020a8431b83570f1a1cfc6e08783001a07242e780410b961a9400889a48003002c01b83570f121da43c180e5001a072426c85cf0082007c00d862f0cb2001c34185b9000202940088aca8003002c2d281bf09b200e405e8059002a008469e8e4f0cca120436383231042000469f905d1a75008600584d90b9e00e408990351a1a0fe4240842d0856218a00ac00b0392) (ReplayFast.packedGroup 3 0x1062a002a000c00b0616002c27480390bba302c0038699001600242dc86430b9602ac000819b000a01ac003812309b2173c01c8037001a1a6c00b88af133a239c001828300ea0acc51881bf1159003601c80da8013002c26c8039001218540048007091e1a6c2e78039008200dc00b8aab133a2ac42528c590f05002634c800780161364006800b000e13642e78041006e26cc56a8acb15260a0c33480190b91001e00585cf000a00dc2e585b90c86001c1be8009001e23144d9804f1489003e00584d9001b010401c86a51566028c541400980160104003837d0b96000409485cf0bba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27654 : (runProg 6 (evenMask 217) (s27654,get4 s27654 0) p27654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h35 h64 h76 h84 h93 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4226,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1006 84),Z5689,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1922,Z6774,Z1922,Z1922⟩,Z2827⟩,⟨⟨Z293,(R Z4730 u127 127),Z293,Z293⟩,⟨Z1235,Z5800,Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6887,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u108 Z3117 108)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5315,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1433,Z6030,Z1433,Z1433⟩,⟨(R Z2346 u125 125),Z7113,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3446⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5447,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1724,Z6514,Z1724,Z1724⟩,⟨Z2613,Z7488,Z2613,Z2613⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4366 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1022 84),(R Z5707 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1959,Z6796,Z1959,Z1959⟩,Z2888⟩,⟨⟨(R u71 Z328 71),(R Z5011 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5835 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,Z6919,Z2136,Z2136⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z584 76),(R Z5349 u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6126,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2426 u15 15),Z7197,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3519⟩,⟨⟨Z808,(R Z5493 u127 127),Z808,Z808⟩,⟨(R u35 Z1767 35),Z6666,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R Z2664 u99 99),Z7607,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5748,Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6827,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z386,(R Z5050 u127 127),Z386,Z386⟩,⟨Z1358,(R Z5854 u120 120),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3335⟩,⟨⟨Z652,(R Z5389 u127 127),Z652,Z652⟩,⟨(R u93 Z1582 93),Z6330,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2485 108),Z7278,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3579⟩,⟨⟨Z882,Z5596,Z882,Z882⟩,⟨(R u35 Z1828 35),Z6728,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2694,Z7746,Z2694,Z2694⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4622,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1167 71),Z5779,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6857,Z2041,Z2041⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,Z5283,Z440,Z440⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7059,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3386⟩,⟨⟨Z703,(R Z5415 u120 120),Z703,Z703⟩,⟨(R Z1654 u128 128),Z6418,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2551 121),Z7418,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5653,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨Z2761,Z7835,Z2761,Z2761⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),Z5693,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z6781,Z1928,Z1928⟩,(R Z2848 u23 23)⟩,⟨⟨Z297,Z4935,Z297,Z297⟩,⟨(R u121 Z1265 121),(R Z5806 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2081 u120 120),Z6891,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z522 76),Z5319,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6054,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2386 126),Z7135,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨Z788,(R Z5463 u127 127),Z788,Z788⟩,⟨Z1735,Z6538,Z1735,Z1735⟩,⟨(R u35 Z2629 35),Z7526,(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4466 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),Z5723,(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨Z1963,Z6805,Z1963,Z1963⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z332 71),(R Z5026 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,Z5839,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6933,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5357,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6162,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2449,Z7217,Z2449,Z2449⟩,Z3531⟩,⟨⟨(R u1 Z821 1),(R Z5500 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 Z1773 35),Z6702,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2668,Z7625,Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5754,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6834,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),Z5202,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5860 u120 120),Z1375,Z1375⟩,⟨Z2234,Z7011,Z2234,Z2234⟩,Z3352⟩,⟨⟨Z663,Z5398,Z663,Z663⟩,⟨Z1606,Z6358,Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z7294,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3585⟩,⟨⟨(R u84 Z892 84),(R Z5622 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1837,Z6733,Z1837,Z1837⟩,⟨Z2706,Z7758,Z2706,Z2706⟩,Z3830⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4662 u120 120),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u71 Z1174 71),Z5784,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u8 8),Z6869,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z461 u12 12),Z5296,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7068,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3412⟩,⟨⟨(R u71 Z739 71),Z5432,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u128 128),Z6446,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7450,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u84 Z948 84),Z5665,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1897 u5 5),Z6753,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R Z2769 u125 125),Z7852,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4296,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1014 84),Z5698,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6785,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z319 71),(R Z4963 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5814 u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z573 76),Z5325,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1476 93),Z6070,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2393 126),Z7150,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3495⟩,⟨⟨(R u76 Z796 76),Z5474,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1755,Z6562,Z1755,Z1755⟩,⟨Z2644,Z7578,Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4490,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R Z5735 u120 120),Z1072,Z1072⟩,⟨Z1969,Z6810,Z1969,Z1969⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1338,(R Z5844 u120 120),Z1338,Z1338⟩,⟨(R u108 Z2177 108),Z6941,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3320⟩,⟨⟨Z599,Z5371,Z599,Z599⟩,⟨(R u126 Z1544 126),Z6198,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u127 127),Z7243,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3548⟩,⟨⟨(R u65 Z843 65),(R Z5506 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6714,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2674,Z7641,Z2674,Z2674⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5770,Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z6843,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z421 65),Z5216,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5864,Z1386,Z1386⟩,⟨(R u108 Z2271 108),Z7040,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3359⟩,⟨⟨Z685,Z5403,Z685,Z685⟩,⟨Z1623,Z6378,Z1623,Z1623⟩,⟨(R u57 Z2518 57),Z7357,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u84 Z901 84),Z5636,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,Z6738,Z1857,Z1857⟩,⟨(R Z2713 u120 120),Z7767,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4686,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5788 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2056 u8 8),Z6875,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z469 76),Z5301,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1421,Z5990,Z1421,Z1421⟩,⟨(R (R Z2316 u46 46) u61 61),Z7074,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u71 Z746 71),Z5436,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6474,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2589,Z7462,Z2589,Z2589⟩,Z3666⟩,⟨⟨(R u84 Z998 84),Z5673,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1903,Z6759,Z1903,Z1903⟩,(R u126 Z2806 126),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R Z5702 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1954,Z6791,Z1954,Z1954⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z324 71),Z4991,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R Z5820 u120 120),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z580 76),Z5343,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6098,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2404,Z7166,Z2404,Z2404⟩,Z3503⟩,⟨⟨Z800,Z5488,Z800,Z800⟩,⟨Z1761,Z6622,Z1761,Z1761⟩,⟨(R Z2660 u99 99),Z7592,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5740 u120 120),Z1082,Z1082⟩,⟨Z1976,Z6816,Z1976,Z1976⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z367 71),Z5045,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1343,(R Z5850 u120 120),Z1343,Z1343⟩,⟨(R u35 Z2204 35),Z6957,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3325⟩,⟨⟨(R u93 Z631 93),Z5383,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u29 29),Z6250,(R (R (R Z1574 u15 15) u23 23) u29 29),(R (R (R Z1574 u15 15) u23 23) u29 29)⟩,⟨(R u64 Z2464 64),Z7255,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3564⟩,⟨⟨(R u65 Z853 65),Z5591,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 Z1821 35),Z6718,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2683,Z7735,Z2683,Z2683⟩,Z3805⟩⟩,⟨⟨⟨Z141,Z4598,Z141,Z141⟩,⟨(R u71 Z1158 71),Z5774,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6848,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),Z5245,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5869 u120 120),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7048,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3376⟩,⟨⟨Z699,Z5408,Z699,Z699⟩,⟨Z1634,Z6398,Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z7390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨Z908,Z5645,Z908,Z908⟩,⟨(R u108 Z1862 108),Z6743,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7809,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4722 u120 120),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1213 84),Z5796,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2067,Z6883,Z2067,Z2067⟩,Z3071⟩,⟨⟨(R u76 Z480 76),(R Z5310 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6010,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2336,Z7090,Z2336,Z2336⟩,Z3430⟩,⟨⟨Z758,(R Z5440 u120 120),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z7477,Z2608,Z2608⟩,Z3689⟩,⟨⟨(R u84 Z1002 84),Z5680,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1914,Z6766,Z1914,Z1914⟩,(R u126 Z2818 126),Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5690 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1923,Z6777,Z1923,Z1923⟩,Z2830⟩,⟨⟨Z294,(R Z4732 u127 127),Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z5801 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z6888,Z2078,Z2078⟩,(R Z3119 u128 128)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5316,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6042,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2377 126),Z7123,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5452,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1726,Z6522,Z1726,Z1726⟩,⟨(R u35 Z2619 35),Z7491,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5714 u120 120),Z1023,Z1023⟩,⟨Z1960,Z6797,Z1960,Z1960⟩,(R u64 Z2895 64)⟩,⟨⟨(R u71 Z329 71),(R Z5018 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5836 u120 120) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6923,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5350,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6134,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2429,Z7199,Z2429,Z2429⟩,Z3521⟩,⟨⟨Z811,Z5494,Z811,Z811⟩,⟨(R u35 Z1768 35),Z6670,(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R Z2665 u99 99),Z7621,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4552 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,(R Z5750 u120 120),Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z6830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z387,(R Z5054 u120 120),Z387,Z387⟩,⟨Z1364,Z5855,Z1364,Z1364⟩,⟨(R u108 Z2216 108),Z6998,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3337⟩,⟨⟨Z653,Z5390,Z653,Z653⟩,⟨Z1584,Z6342,Z1584,Z1584⟩,⟨(R u108 Z2487 108),Z7284,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3581⟩,⟨⟨(R Z885 u20 20),Z5606,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1830,Z6729,Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z7754,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4630,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u71 Z1169 71),(R Z5780 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6858,Z2042,Z2042⟩,(R u57 Z3030 57)⟩,⟨⟨Z450,Z5290,Z450,Z450⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7060,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3388⟩,⟨⟨Z704,(R (R Z5416 u120 120) u127 127),Z704,Z704⟩,⟨(R Z1655 u128 128),Z6430,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2560,Z7421,Z2560,Z2560⟩,Z3647⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5656,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1879,Z6749,Z1879,Z1879⟩,⟨Z2764,Z7842,Z2764,Z2764⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4266,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1011 84),(R Z5695 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1931,Z6782,Z1931,Z1931⟩,(R Z2850 u23 23)⟩,⟨⟨Z298,Z4947,Z298,Z298⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5808 u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2082 u120 120),Z6892,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z525 76),Z5320,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1438 84),Z6058,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2388 126),Z7140,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3475⟩,⟨⟨(R u76 Z791 76),Z5464,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1739,Z6546,Z1739,Z1739⟩,⟨(R u35 Z2632 35),Z7529,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1058 93),(R Z5724 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1965,Z6807,Z1965,Z1965⟩,(R Z2901 u54 54)⟩,⟨⟨(R u71 Z333 71),Z5027,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1326,(R Z5840 u120 120),Z1326,Z1326⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6937,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5358,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1539 126),Z6178,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2450 u127 127),Z7222,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),Z5501,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6706,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2669,Z7626,Z2669,Z2669⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R Z5758 u120 120),Z1115,Z1115⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6837,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u121 Z2962 121)⟩,⟨⟨Z410,Z5206,Z410,Z410⟩,⟨Z1379,(R (R Z5861 u120 120) u127 127),Z1379,Z1379⟩,⟨(R Z2241 u99 99),Z7014,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3353⟩,⟨⟨Z680,(R Z5400 u120 120),Z680,Z680⟩,⟨Z1611,Z6362,Z1611,Z1611⟩,⟨(R Z2504 u128 128),Z7298,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3586⟩,⟨⟨(R u84 Z894 84),Z5623,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u44 44),Z6734,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2707 84),Z7760,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4666,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5785 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u8 8),Z6871,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z462 u12 12),(R Z5297 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5978,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2289 108),Z7069,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3413⟩,⟨⟨(R u71 Z740 71),Z5433,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z7451,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u84 Z952 84),(R Z5669 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,Z6754,Z1899,Z1899⟩,(R Z2770 u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1015 84),(R Z5699 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1951,Z6787,Z1951,Z1951⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4964,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5815 u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5326 u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u93 Z1481 93),Z6082,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2394 126),Z7160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3498⟩,⟨⟨(R u76 Z797 76),(R Z5478 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,Z6566,Z1757,Z1757⟩,⟨Z2646,Z7588,Z2646,Z2646⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4494,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5736,Z1076,Z1076⟩,⟨Z1971,Z6812,Z1971,Z1971⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),(R Z5041 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1339,(R Z5846 u127 127),Z1339,Z1339⟩,⟨Z2187,Z6944,Z2187,Z2187⟩,Z3321⟩,⟨⟨(R (R (R Z620 u5 5) u15 15) u29 29),(R Z5379 u120 120),(R (R (R Z620 u5 5) u15 15) u29 29),(R (R (R Z620 u5 5) u15 15) u29 29)⟩,⟨(R u126 Z1545 126),Z6202,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z7249,Z2454,Z2454⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R Z5507 u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6715,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2677,Z7647,Z2677,Z2677⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4588 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R Z5771 u120 120),Z1126,Z1126⟩,⟨(R u71 Z2012 71),Z6845,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5219 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z5866 u120 120),Z1387,Z1387⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7042,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3372⟩,⟨⟨Z686,(R Z5405 u120 120),Z686,Z686⟩,⟨(R u64 Z1624 64),Z6382,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2525 57),Z7359,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3611⟩,⟨⟨(R u84 Z903 84),(R Z5637 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1858 108),Z6739,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2719,Z7768,Z2719,Z2719⟩,Z3841⟩⟩,⟨⟨⟨Z247,Z4694,Z247,Z247⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5791,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2057,Z6876,Z2057,Z2057⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z477 76),(R Z5304 u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1425 84),Z5994,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7077,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u71 Z748 71),Z5437,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z7463,Z2598,Z2598⟩,Z3668⟩,⟨⟨(R u84 Z999 84),(R Z5677 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1905,Z6761,Z1905,Z1905⟩,(R u126 Z2807 126),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R Z5704 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1955,Z6792,Z1955,Z1955⟩,(R u64 Z2883 64)⟩,⟨⟨(R u71 Z325 71),Z4997,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1290,(R Z5822 u127 127),Z1290,Z1290⟩,⟨(R u121 Z2126 121),Z6914,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5344,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6102,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2407,Z7170,Z2407,Z2407⟩,Z3505⟩,⟨⟨(R u76 Z801 76),Z5489,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1762,Z6626,Z1762,Z1762⟩,⟨Z2661,Z7594,Z2661,Z2661⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5741,Z1088,Z1088⟩,⟨Z1977,Z6821,Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z368 71),(R Z5046 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1346,(R (R Z5851 u120 120) u127 127),Z1346,Z1346⟩,⟨(R u35 Z2206 35),Z6961,(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z3326⟩,⟨⟨Z632,Z5384,Z632,Z632⟩,⟨(R (R Z1578 u15 15) u23 23),Z6294,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u64 Z2474 64),Z7266,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3568⟩,⟨⟨(R u65 Z854 65),Z5592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u35 Z1822 35),Z6723,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2689 u20 20),Z7736,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3806⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4602,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u71 Z1161 71),(R Z5776 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6850,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z430 65),Z5256,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R (R Z5870 u120 120) u127 127),Z1391,Z1391⟩,⟨(R u108 Z2279 108),Z7051,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3382⟩,⟨⟨Z700,(R Z5409 u120 120),Z700,Z700⟩,⟨Z1637,Z6406,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z7406,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨Z915,(R Z5650 u120 120),Z915,Z915⟩,⟨Z1863,Z6745,Z1863,Z1863⟩,⟨(R (R Z2744 u54 54) u61 61),Z7810,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4724 u120 120),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1219 84),Z5797,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2069,Z6884,Z2069,Z2069⟩,(R u64 Z3089 64)⟩,⟨⟨Z491,(R (R Z5311 u120 120) u127 127),Z491,Z491⟩,⟨(R u84 Z1429 84),Z6018,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2342 u125 125),Z7092,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3441⟩,⟨⟨Z774,Z5441,Z774,Z774⟩,⟨(R Z1706 u99 99),Z6498,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2610,Z7478,Z2610,Z2610⟩,Z3690⟩,⟨⟨(R u84 Z1003 84),(R Z5686 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1919,Z6769,Z1919,Z1919⟩,(R Z2821 u120 120),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),Z5691,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,Z2836⟩,⟨⟨Z295,Z4928,Z295,Z295⟩,⟨(R u57 Z1244 57),(R Z5804 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z6889,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5317,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u84 Z1435 84),Z6046,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z7132,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3470⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5461 u120 120),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1729,Z6526,Z1729,Z1729⟩,⟨Z2620,Z7510,Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),Z5715,(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z1961,Z6798,Z1961,Z1961⟩,(R u64 Z2896 64)⟩,⟨⟨(R u71 Z330 71),Z5022,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5837 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6924,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5351 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6138,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2432,Z7200,Z2432,Z2432⟩,Z3524⟩,⟨⟨(R u1 Z814 1),(R Z5496 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1770 35),Z6682,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2666,Z7622,Z2666,Z2666⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4554,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5751 u120 120) u127 127),Z1105,Z1105⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6831,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5055 u120 120) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z5856 u127 127),Z1368,Z1368⟩,⟨(R u108 Z2221 108),Z6999,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3339⟩,⟨⟨Z654,Z5395,Z654,Z654⟩,⟨(R u93 Z1590 93),Z6350,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2489,Z7285,Z2489,Z2489⟩,Z3582⟩,⟨⟨(R Z887 u20 20),(R Z5614 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,Z6731,Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z7756,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4650,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u71 Z1171 71),(R Z5782 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6860,Z2044,Z2044⟩,(R u57 Z3031 57)⟩,⟨⟨Z459,Z5293,Z459,Z459⟩,⟨Z1398,Z5962,Z1398,Z1398⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7063,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R Z5417 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u128 128),Z6438,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2563,Z7447,Z2563,Z2563⟩,Z3649⟩,⟨⟨(R u84 Z944 84),(R Z5660 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1893 u5 5),Z6750,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2766 u125 125),Z7846,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4278,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1012 84),Z5696,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1937,Z6783,Z1937,Z1937⟩,(R Z2851 u23 23)⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4954,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R Z5811 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z529 76),Z5322,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1439 76),Z6062,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2390 126),Z7147,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3488⟩,⟨⟨Z794,(R Z5470 u120 120),Z794,Z794⟩,⟨Z1744,Z6550,Z1744,Z1744⟩,⟨(R u35 Z2633 35),Z7541,(R u35 Z2633 35),(R u35 Z2633 35)⟩,Z3715⟩⟩,⟨⟨⟨Z35,Z4474,Z35,Z35⟩,⟨(R u93 Z1060 93),Z5730,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1966,Z6808,Z1966,Z1966⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z361 71),Z5037,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1336,(R Z5842 u127 127),Z1336,Z1336⟩,⟨(R u108 Z2164 108),Z6938,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3318⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5361,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1541 126),Z6182,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z7225,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3546⟩,⟨⟨(R u1 Z827 1),(R Z5502 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6710,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2671,Z7630,Z2671,Z2671⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5759,Z1118,Z1118⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6840,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z415 65),Z5209,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5862 u127 127),Z1381,Z1381⟩,⟨(R u108 Z2269 108),Z7029,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3355⟩,⟨⟨Z683,Z5401,Z683,Z683⟩,⟨Z1612,Z6366,Z1612,Z1612⟩,⟨(R u57 Z2509 57),Z7299,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩,⟨⟨Z897,Z5630,Z897,Z897⟩,⟨(R u108 Z1855 108),Z6735,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2708 84),Z7761,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5786 u120 120),Z1182,Z1182⟩,⟨(R Z2054 u8 8),Z6872,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z464 u12 12),Z5298,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5982,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2295,Z7072,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u71 Z742 71),Z5434,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6454,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7452,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩,⟨⟨Z969,Z5670,Z969,Z969⟩,⟨Z1900,Z6756,Z1900,Z1900⟩,(R Z2771 u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1016 84),Z5700,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1952,Z6788,Z1952,Z1952⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z4988 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5816 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2115 121),Z6899,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z578 76),Z5341,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1485 93),Z6090,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,Z3500⟩,⟨⟨Z798,Z5479,Z798,Z798⟩,⟨Z1759,Z6594,Z1759,Z1759⟩,⟨Z2652,Z7589,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4502 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5737 u127 127),Z1077,Z1077⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),Z5042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1340,(R Z5847 u120 120),Z1340,Z1340⟩,⟨Z2189,Z6945,Z2189,Z2189⟩,Z3322⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5380,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1546 126),Z6214,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2462 64),Z7251,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3551⟩,⟨⟨(R u65 Z849 65),(R Z5508 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6716,Z1818,Z1818⟩,⟨Z2678,Z7649,Z2678,Z2678⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4590,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,Z5772,Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z6846,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z424 65),Z5220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R (R Z5867 u120 120) u127 127),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7043,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3373⟩,⟨⟨Z689,Z5406,Z689,Z689⟩,⟨(R u64 Z1626 64),Z6390,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),Z7372,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u84 Z904 84),(R Z5640 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1859 108),Z6740,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2735,Z7803,Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨Z267,Z4702,Z267,Z267⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5793 u120 120),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2058,Z6877,Z2058,Z2058⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z478 76),Z5305,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1426 76),Z5998,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7079,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u71 Z749 71),Z5438,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z7466,Z2602,Z2602⟩,Z3670⟩,⟨⟨(R u84 Z1000 84),Z5678,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1908,Z6762,Z1908,Z1908⟩,(R u126 Z2815 126),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),(R Z5705 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,Z2884⟩,⟨⟨(R u71 Z326 71),(R Z4999 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1302,Z5826,Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6915,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5345,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6118,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2413,Z7178,Z2413,Z2413⟩,Z3506⟩,⟨⟨(R u76 Z803 76),(R Z5491 u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1763,Z6654,Z1763,Z1763⟩,⟨(R Z2662 u99 99),Z7595,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5744 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z369 71),(R Z5048 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1347,(R Z5852 u127 127),Z1347,Z1347⟩,⟨(R u35 Z2207 35),Z6980,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3327⟩,⟨⟨(R u93 Z635 93),(R Z5387 u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),Z6298,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2481 108),Z7267,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3569⟩,⟨⟨Z859,Z5593,Z859,Z859⟩,⟨(R u35 Z1824 35),Z6725,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2690 u20 20),Z7743,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3818⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4614,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u71 Z1163 71),Z5777,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6851,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),Z5275,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5871 u127 127),Z1392,Z1392⟩,⟨(R u108 Z2280 108),Z7054,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3384⟩,⟨⟨Z701,Z5410,Z701,Z701⟩,⟨Z1640,Z6410,Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z7409,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5651 u120 120) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1864 108),Z6746,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2757,Z7815,Z2757,Z2757⟩,Z3863⟩⟩,⟨⟨⟨Z288,(R (R Z4726 u120 120) u127 127),Z288,Z288⟩,⟨(R u84 Z1225 84),Z5798,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,Z6885,Z2071,Z2071⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z493,(R Z5312 u127 127),Z493,Z493⟩,⟨(R u84 Z1431 84),Z6022,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u125 125),Z7097,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3443⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5442 u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,⟨Z2611,Z7481,Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u84 Z1004 84),Z5687,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1920,Z6771,Z1920,Z1920⟩,Z2825,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1009 84),(R Z5692 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,Z2846⟩,⟨⟨Z296,Z4932,Z296,Z296⟩,⟨(R u57 Z1250 57),Z5805,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u120 120),Z6890,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5318,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u76 Z1436 76),Z6050,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2384 126),Z7134,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩,⟨⟨(R u76 Z785 76),Z5462,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1734,Z6530,Z1734,Z1734⟩,⟨(R u35 Z2623 35),Z7520,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4458 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5722 u120 120),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1962,Z6801,Z1962,Z1962⟩,Z2897⟩,⟨⟨(R u71 Z331 71),Z5023,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1320,Z5838,Z1320,Z1320⟩,⟨(R (R Z2160 u44 44) u58 58),Z6932,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5356,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6150,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2448 u127 127),Z7210,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3530⟩,⟨⟨(R u1 Z817 1),Z5497,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1771 35),Z6686,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2667,Z7624,Z2667,Z2667⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5752 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6833,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),(R Z5056 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5857 u120 120),Z1372,Z1372⟩,⟨(R u108 Z2222 108),Z7000,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3351⟩,⟨⟨Z657,(R Z5396 u127 127),Z657,Z657⟩,⟨(R Z1604 u127 127),Z6354,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 Z2491 108),Z7293,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3583⟩,⟨⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,Z6732,Z1834,Z1834⟩,⟨(R u84 Z2702 84),Z7757,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4654,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u71 Z1172 71),(R Z5783 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6861,Z2047,Z2047⟩,(R u57 Z3032 57)⟩,⟨⟨Z460,(R Z5295 u120 120),Z460,Z460⟩,⟨Z1401,Z5970,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7065,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3410⟩,⟨⟨(R u71 Z736 71),Z5431,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),Z6442,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2576,Z7448,Z2576,Z2576⟩,Z3651⟩,⟨⟨(R u84 Z947 84),Z5661,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1894 u5 5),Z6751,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2767 u125 125),Z7848,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R Z5697 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6784,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z318 71),Z4957,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),Z5812,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3209 126)⟩,⟨⟨Z545,(R Z5324 u120 120),Z545,Z545⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6066,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2391 126),Z7149,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3489⟩,⟨⟨(R u76 Z795 76),Z5471,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1750,Z6558,Z1750,Z1750⟩,⟨Z2640,Z7568,Z2640,Z2640⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4486,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1067 93),Z5733,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z362 71),(R Z5039 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1337,Z5843,Z1337,Z1337⟩,⟨(R u108 Z2173 108),Z6940,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3319⟩,⟨⟨(R u76 Z593 76),(R Z5370 u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),Z6190,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2452 u127 127),Z7233,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3547⟩,⟨⟨(R u65 Z840 65),(R Z5503 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 (R Z1789 u3 3) 35),Z6713,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2672,Z7631,Z2672,Z2672⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4578 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5766,Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z6842,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z418 65),Z5215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5863 u120 120),Z1384,Z1384⟩,⟨(R u108 Z2270 108),Z7039,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3357⟩,⟨⟨Z684,(R Z5402 u127 127),Z684,Z684⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z7322,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨Z899,(R Z5635 u120 120),Z899,Z899⟩,⟨Z1856,Z6737,Z1856,Z1856⟩,⟨(R u84 Z2712 84),Z7766,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4674,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R Z5787 u120 120) u127 127),Z1197,Z1197⟩,⟨(R Z2055 u8 8),Z6873,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z467 76),(R Z5300 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5986,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2310,Z7073,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u71 Z745 71),Z5435,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7459,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u84 Z997 84),Z5672,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z6758,Z1902,Z1902⟩,(R u126 Z2803 126),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z5701 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1953,Z6790,Z1953,Z1953⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z322 71),Z4989,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5818,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2121 121),Z6900,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5342,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u93 Z1487 93),Z6094,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2402,Z7165,Z2402,Z2402⟩,Z3501⟩,⟨⟨Z799,Z5486,Z799,Z799⟩,⟨Z1760,Z6610,Z1760,Z1760⟩,⟨Z2657,Z7591,Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4510 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5738,Z1079,Z1079⟩,⟨Z1975,Z6815,Z1975,Z1975⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R Z5044 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5849 u127 127),Z1341,Z1341⟩,⟨(R u35 Z2200 35),Z6951,(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3323⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z5382,(R (R (R Z625 u5 5) u15 15) u29 29),(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨Z2463,Z7252,Z2463,Z2463⟩,Z3563⟩,⟨⟨(R u65 Z851 65),Z5587,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1819 35),Z6717,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2680,Z7650,Z2680,Z2680⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5773 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z6847,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z427 65),(R Z5221 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5868 u127 127),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7045,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3375⟩,⟨⟨Z695,(R Z5407 u127 127),Z695,Z695⟩,⟨Z1633,Z6394,Z1633,Z1633⟩,⟨(R u121 Z2538 121),Z7375,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R u84 Z905 84),Z5641,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1861 108),Z6742,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7806,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4706 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5794,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2061,Z6881,Z2061,Z2061⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z479 76),(R Z5306 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1427,Z6006,Z1427,Z1427⟩,⟨Z2330,Z7080,Z2330,Z2330⟩,Z3428⟩,⟨⟨(R u71 Z751 71),Z5439,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6490,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z7474,Z2607,Z2607⟩,Z3675⟩,⟨⟨(R u84 Z1001 84),(R Z5679 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,Z6764,Z1909,Z1909⟩,(R u126 Z2816 126),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1021 84),(R (R Z5706 u120 120) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,Z2885⟩,⟨⟨(R u71 Z327 71),Z5000,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5833,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,Z6918,Z2131,Z2131⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z583 76),Z5347,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6122,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2425 u15 15),Z7183,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3517⟩,⟨⟨Z804,Z5492,Z804,Z804⟩,⟨Z1764,Z6662,Z1764,Z1764⟩,⟨(R Z2663 u99 99),Z7596,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5745,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6824,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z370 71),Z5049,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1349,Z5853,Z1349,Z1349⟩,⟨(R u35 Z2209 35),Z6990,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3328⟩,⟨⟨Z647,Z5388,Z647,Z647⟩,⟨(R u93 Z1581 93),Z6318,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,Z7269,Z2482,Z2482⟩,Z3570⟩,⟨⟨Z864,(R Z5595 u120 120),Z864,Z864⟩,⟨(R u35 Z1825 35),Z6726,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2691 u20 20),Z7745,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3821⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4618 u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1165 71),(R Z5778 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z6854,Z2038,Z2038⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,Z5279,Z436,Z436⟩,⟨Z1393,(R (R Z5872 u120 120) u127 127),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7055,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3385⟩,⟨⟨Z702,(R Z5412 u120 120),Z702,Z702⟩,⟨Z1643,Z6414,Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z7413,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5652 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1867 u99 99),Z6747,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2758,Z7817,Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨Z291,(R (R Z4728 u120 120) u127 127),Z291,Z291⟩,⟨(R Z1232 u120 120),(R Z5799 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2074,Z6886,Z2074,Z2074⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5314,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1432 76),Z6026,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2345 u125 125),Z7102,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3445⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5444,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1723,Z6510,Z1723,Z1723⟩,⟨Z2612,Z7482,Z2612,Z2612⟩,Z3692⟩,⟨⟨(R u84 Z1005 84),Z5688,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1921,Z6773,Z1921,Z1921⟩,Z2826,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27654 ok27654)
