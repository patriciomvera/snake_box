import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35119 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 15944730714125) (lf 109963377180726) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 666609715228344332) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7674701315354766327856) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 110511187435657) (lf 1138800) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351717) (lf 15301738596) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 6493974571253223391252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 127558248611910) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 83570400608280) (lf 5436088337) (lf 5436088337)) (node (lf 3288702989) (lf 109959216758856) (lf 3288702989) (lf 3288702989)) (node (lf 114912791199888) (lf 127555698081814) (lf 114912791199888) (lf 114912791199888)) (lf 3326229)) (node (node (lf 819742003734659206) (lf 15435874344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 7674521149379438624776) (lf 105015642841255) (lf 105015642841255)) (node (lf 190221619118106) (lf 999917875270189088) (lf 190221619118106) (lf 190221619118106)) (lf 3391821))) (node (node (node (lf 1597573) (lf 83571944390680) (lf 1597573) (lf 1597573)) (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 6125039685380314759180) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 122058542874686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 116557293224020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88858040197222780681601030) (lf 7822320307239519846454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 828759098391920660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800663)) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 1026937271326900308) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 127558248218646) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 119307280507029) (lf 112157702848552) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 999889286356828168) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 909828290805055524) (lf 122610177917086) (lf 122610177917086)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 7969786150348663422988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 122059750834256) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7527046286980976582794) (lf 774702704563159064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 1026920779055136822) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7674737328758622568468) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 10182728842672787832836) (lf 7822320292945868685340) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450033) (lf 8456699990) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 999889287967440928) (lf 65426780905495) (lf 65426780905495)) (lf 3391789)) (node (node (lf 119309428007049) (lf 119858310889516) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705591) (lf 936849886690279432) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 855785095410728998) (lf 15772459235) (lf 15772459235)) (lf 3359079))) (node (node (node (lf 319495) (lf 1106006) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 14228111444) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 8781587004781436207116) (lf 119310502125705) (lf 119310502125705)) (node (lf 110621361578709332299202606) (lf 936857579513495620) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 8633895965198249279512) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 954865383100809274) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 7969714098252183502870) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 47830433718291) (lf 85770363600924) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824083) (lf 5903588682303826657288) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1071957877122252832) (lf 66526426865689) (lf 66526426865689)) (lf 3178821)) (node (node (lf 102814874558611) (lf 918828890439909420) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308705) (lf 999913475612999688) (lf 12819308705) (lf 12819308705)) (node (lf 127558718603428) (lf 1044953871946547238) (lf 127558718603428) (lf 127558718603428)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1946329101) (lf 119858981978166) (lf 1946329101) (lf 1946329101)) (node (lf 1017928978064261315) (lf 7969660049559096819724) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805726941383) (lf 972874282441408560) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900803497552822404) (lf 1032199) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125905692565637) (lf 15435956326) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 7674566191972782178324) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 999917878491414608) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 10469310492) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 8634058123372137234508) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 936831191234412566) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 48929945346069) (lf 1032232) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322647) (lf 5903651732698609958920) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1071978767843180576) (lf 122610245066907) (lf 122610245066907)) (lf 3211601))) (node (node (node (lf 1204363) (lf 10469212171) (lf 1204363) (lf 1204363)) (node (lf 4228112407) (lf 12483231802) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 111063023042628) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95117487743109) (lf 119855828107354) (lf 95117487743109) (lf 95117487743109)) (node (lf 88859811120685952352403462) (lf 8633995060882726027318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7969786154746709934100) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1053958868554301524) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 828750302701420570) (lf 48933972254741) (lf 48933972254741)) (lf 3227943)) (node (node (lf 101715094462601) (lf 1053968763756265512) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 7305658325498614562824) (lf 105015911211163) (lf 105015911211163)) (node (lf 23622975520) (lf 7674737337554715590692) (lf 23622975520) (lf 23622975520)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 2214830097) (lf 126457528238156) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 936849886958714892) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574827) (lf 127557845844056) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 112160387203096) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1053942376819408950) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7969930269934786052116) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 117108525670547) (lf 954848890426392604) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 1053967665184194660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 7674593220167616217120) (lf 1777753) (lf 1777753)) (lf 3359031)) (node (node (lf 7969822186296669536392) (lf 11543642156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732412989545260630046) (lf 1071957875511640072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 3391851))) (node (node (node (lf 1368199) (lf 14630871130) (lf 1368199) (lf 1368199)) (node (lf 3422871587) (lf 15704342614) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035209) (lf 6493929535256949604372) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877742) (lf 1071965570347876420) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695903) (lf 837753101628162072) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 1026922977138868282) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 828753600967917590) (lf 62127843418185) (lf 62127843418185)) (lf 3293453)) (node (node (lf 47830836371475) (lf 900814488306286632) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 5903624711100845686792) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 891800691847757856) (lf 66526426767385) (lf 66526426767385)) (lf 3293509)) (node (node (lf 120407194820755) (lf 954857687056285740) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 8781623031379431981064) (lf 1564833) (lf 1564833)) (node (lf 65428391780423) (lf 7305703380186586021930) (lf 65428391780423) (lf 65428391780423)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 1105931) (lf 286739) (lf 286739)) (node (lf 88521223348365) (lf 12214730806) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 5903633720499123699724) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 7969885249331675054128) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 221195) (lf 100064618528822) (lf 221195) (lf 221195)) (node (lf 125355399856260) (lf 15704457322) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314784459) (lf 6125057704176870785044) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 1071978771064406096) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470540) (lf 1026932873683042380) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 999907978994302998) (lf 6107619411) (lf 6107619411)) (lf 3490073)) (node (node (lf 18143619751945) (lf 918836583665713192) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 720650711733633032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 1044926384021225508) (lf 122060489244826) (lf 122060489244826)) (lf 3424597))) (node (node (node (lf 1597587) (lf 327691) (lf 1597587) (lf 1597587)) (node (lf 14966595743) (lf 13422477384) (lf 14966595743) (lf 14966595743)) (node (lf 113812943986883) (lf 7969732107153134878732) (lf 113812943986883) (lf 113812943986883)) (node (lf 1630363545429098538) (lf 15570763844) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 8486457137089800208438) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 122058139926548) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 25233924214)) (node (node (lf 12013756563) (lf 10469965852) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 116556689244244) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 828753601236353050) (lf 119311307530389) (lf 119311307530389)) (lf 3424553)) (node (node (lf 101715631349909) (lf 128651317035048) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155389082) (lf 1044926382142177288) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 999917875538624548) (lf 7181475939) (lf 7181475939)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 12483387450) (lf 11074084997) (lf 11074084997)) (node (lf 10805829789) (lf 13691240524) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 7305766414088694906892) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856897071) (lf 130857454469230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 126454038577176) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 7527172404258653405242) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 8781623037976501747732) (lf 14966989007) (lf 14966989007)) (lf 3547567)) (node (node (lf 117108525670533) (lf 1026906484464451612) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318457409680) (lf 1053968764695822438) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401673) (lf 792721499911225376) (lf 5973401673) (lf 5973401673)) (lf 3391803)) (node (node (lf 50031738724379) (lf 819749697698054188) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 972852292208853000) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 1071957877524906022) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 15436177510) (lf 22541666230281) (lf 22541666230281)) (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258696) (lf 1044917586854330388) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1076488969238724782) (lf 1071971067906097220) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 918817894920978456) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 954873077937373256) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 7305703369191469744150) (lf 5436416017) (lf 5436416017)) (lf 3244303)) (node (node (lf 84023517546408279848181766) (lf 12214255656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 7674512142180183867400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564360344) (lf 1071944679626932256) (lf 14564360344) (lf 14564360344)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 1026915281496997932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1450145) (lf 5682263784414951669772) (lf 1450145) (lf 1450145)) (node (lf 131407277777123) (lf 7674737340853250474026) (lf 131407277777123) (lf 131407277777123)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 83571943735320) (lf 1106053) (lf 1106053)) (node (lf 86321998758028) (lf 112162668904506) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042021381) (lf 828747003226963980) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 1044953872617635888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 109960223457352) (lf 1269899) (lf 1269899)) (node (lf 56627600613411) (lf 1032312) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043708269824413548682) (lf 1044925283435839508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 130857454780526) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 774704905868115996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 981901273039814740) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 8781587010278994346006) (lf 6107586579) (lf 6107586579)) (lf 3277083)) (node (node (lf 10330573015638421438472) (lf 102262098051112) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416639129) (lf 999887087333539848) (lf 12416639129) (lf 12416639129)) (node (lf 122610177917086) (lf 7305703376888051138596) (lf 122610177917086) (lf 122610177917086)) (lf 3408215))) (node (node (node (lf 872488965) (lf 128652189450280) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 7969759128750899150860) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 127556637884486) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 837753097467265048) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 1026920777310191670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 891794094777991188) (lf 114362968260748) (lf 114362968260748)) (lf 1720444884563640382)) (node (node (lf 46730922074131) (lf 8633895967397272535068) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 126451891093590) (lf 16040452267) (lf 16040452267)) (node (lf 14295908500) (lf 891797393312874522) (lf 14295908500) (lf 14295908500)) (lf 3244331)) (node (node (lf 119309428007061) (lf 109962706092076) (lf 119309428007061) (lf 119309428007061)) (node (lf 483357) (lf 7969786148149640167432) (lf 483357) (lf 483357)) (node (lf 6913024067) (lf 828759099599880230) (lf 6913024067) (lf 6913024067)) (lf 3391845))) (node (node (node (lf 738671712145571973) (lf 13690830859) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 126458065109076) (lf 10805813393) (lf 10805813393)) (node (lf 119311039013063) (lf 7969885229540465754124) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076833839) (lf 999917877283455038) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 10201579544) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 918836586081779770) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 6493974572352735019030) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 954846693886673028) (lf 1053928082228723740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550856883) (lf 128651317149802) (lf 12550856883) (lf 12550856883)) (node (lf 5973385289) (lf 891813892027105312) (lf 5973385289) (lf 5973385289)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 7527172396562072010796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 7969885227341442498568) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848296484) (lf 7674737338654227218470) (lf 195719848296484) (lf 195719848296484)) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 15704612970) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15235080355) (lf 14630715482) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 693635711039127572) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657386792661942320) (lf 999913479773749318) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731785) (lf 954846691940007960) (lf 2214731785) (lf 2214731785)) (node (lf 3020251173) (lf 954873080219074632) (lf 3020251173) (lf 3020251173)) (node (lf 114912724066449) (lf 8781442895090918227990) (lf 114912724066449) (lf 114912724066449)) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 14227767336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 6124994647185017716744) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 8781541979780278698016) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 1286173) (lf 94566053969964) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 6272559594774731063308) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 122058140155952) (lf 131407277777095) (lf 131407277777095)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 18143888187405) (lf 112162400469046) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969849220534656024624) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 1106040) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528088969251) (lf 15301804132) (lf 55528088969251) (lf 55528088969251)) (node (lf 99740291233317385855918090) (lf 828750302298767380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 1071978770393317446) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 83570937479192) (lf 5436219409) (lf 5436219409)) (node (lf 11068262641749675245580) (lf 109959619477576) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912791167120) (lf 1071957876451164182) (lf 114912791167120) (lf 114912791167120)) (lf 3162391)) (node (node (lf 1253401) (lf 15704342568) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 7969669054559328321544) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1044953871543894048) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457357))) (node (node (node (lf 1204359) (lf 83571944439832) (lf 1204359) (lf 1204359)) (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 6493974566855176880140) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249672) (lf 127556101013566) (lf 15638249672) (lf 15638249672))) (node (node (lf 81000833945388945089052676) (lf 116556688949255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811084653856798556166) (lf 900819989085880374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 7010555462912068419604) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8634112170965712289876) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1071978767172091926) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 88520954929289) (lf 116555749425192) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 1044925282630533128) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973352481) (lf 972878685588357156) (lf 5973352481) (lf 5973352481)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 981879282806915083) (lf 2483134469) (lf 2483134469)) (node (lf 2214846493) (lf 13690912844) (lf 2214846493) (lf 2214846493)) (node (lf 1646665) (lf 101164465553420) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 127557308973136) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 774702706844860440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1333091880732508196) (lf 1035927977907241014) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 999907978860085268) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 83418980732527781374738436) (lf 900805695434719260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 119854821408858) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1044925284241145888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 125355869110316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705567) (lf 972878683709308936) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 101166210383910) (lf 15369789635) (lf 15369789635)) (lf 3408231))) (node (node (node (lf 581639) (lf 704523) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 14630469718) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 999917873928011788) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411994831) (lf 972886377069330500) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 819738702581776408) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 1026922976333447226) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465225) (lf 1044923084546768918) (lf 5436465225) (lf 5436465225)) (lf 3195149)) (node (node (lf 30238650343447) (lf 85770363666460) (lf 30238650343447) (lf 30238650343447)) (node (lf 837769598262853778) (lf 999876092217098248) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901705) (lf 855771894694527008) (lf 8120901705) (lf 8120901705)) (lf 3195205)) (node (node (lf 120407060603027) (lf 954857684774584364) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 1044949471886704648) (lf 1564857) (lf 1564857)) (node (lf 15369781412) (lf 8781623047872106397734) (lf 15369781412) (lf 15369781412)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 88521223397525) (lf 125356540198966) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 999880490532110348) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 122057602400304) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803498022609030) (lf 1106046) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 94569074278532) (lf 15436021862) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509478091) (lf 7969714097152671875092) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 1044953874765119568) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 819740897712603164) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 981896877006602316) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1071939182068793366) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 18143619768329) (lf 1035927976698888232) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 7674539163777948139528) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 828753601907441700) (lf 122610245001371) (lf 122610245001371)) (lf 3244369))) (node (node (node (lf 1335435) (lf 85770967646236) (lf 1335435) (lf 1335435)) (node (lf 10805829787) (lf 12483280954) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 7674566187574735667212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 114361557975108) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112709673787525) (lf 9060679792) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617059360931) (lf 918834387058524214) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 101165002424340) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 1053958869493825620) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 720660607338283034) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260711)) (node (node (lf 119307280507017) (lf 126451354222632) (lf 119307280507017) (lf 119307280507017)) (node (lf 102816351084699) (lf 7674593206973476683784) (lf 102816351084699) (lf 102816351084699)) (node (lf 193519952724000) (lf 1044946175230820388) (lf 193519952724000) (lf 193519952724000)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 2214797329) (lf 128656551526476) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852103) (lf 972878683977744396) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929871) (lf 1071975470918910040) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 10201251864) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 100063612108854) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 8781587009179482718228) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 86321931657349) (lf 1026906483659030556) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124826914795094032) (lf 125352379547748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401685) (lf 828755800662294560) (lf 5973401685) (lf 5973401685)) (lf 3408183)) (node (node (lf 7969822190145161576584) (lf 11543707692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11732696719070832476190) (lf 7674701293364533772296) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3441003))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 917590) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906121) (lf 828744804740546580) (lf 128107668906121) (lf 128107668906121)) (node (lf 1076488969238724782) (lf 972891874627551300) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 7822320290746845429784) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 1026922978078392378) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965261) (lf 7305658333195195957270) (lf 7583965261) (lf 7583965261)) (lf 3326221)) (node (node (lf 47832446984211) (lf 954857684640038952) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 6051198663690790535176) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307448473) (lf 936836688792551456) (lf 119311307448473) (lf 119311307448473)) (lf 3342661)) (node (node (lf 120409073901723) (lf 954857687458938924) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 127558248103944) (lf 12416589985) (lf 12416589985)) (node (lf 61029808136231) (lf 7969786166841337839658) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 112159246352395) (lf 548883) (lf 548883)) (node (lf 720662262378037388) (lf 12214796342) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 7305586270103599759372) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 999907980739133488) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 352267) (lf 102263642062906) (lf 352267) (lf 352267)) (node (lf 125355869642884) (lf 15704506474) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206509461699) (lf 6493992585651732906004) (lf 129206509461699) (lf 129206509461699)) (node (lf 135255098540210) (lf 127558248759384) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 7527046286976412385308) (lf 11879587985) (lf 11879587985)) (node (lf 95119165653132) (lf 1035940072937799756) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151171) (lf 8781541974282720559126) (lf 5839151171) (lf 5839151171)) (lf 3162395)) (node (node (lf 48930482233365) (lf 954865381221548072) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 7305631303900850290696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 828755800930730020) (lf 122060489179290) (lf 122060489179290)) (lf 3473749))) (node (node (node (lf 1597603) (lf 1138728) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 1044925282898968588) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 936857586492899398) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583015338118) (lf 954863184077553718) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 127555698065428) (lf 114912724082829) (lf 114912724082829)) (lf 206716307161176)) (node (node (lf 14161240211) (lf 10470015004) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 119854821228630) (lf 16040468655) (lf 16040468655)) (node (lf 14497259730) (lf 122058139975706) (lf 14497259730) (lf 14497259730)) (lf 3457321)) (node (node (lf 119307817394325) (lf 8456634408) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816283967642) (lf 828759097586614280) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806339) (lf 1044953871812329508) (lf 6778806339) (lf 6778806339)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (node (lf 10805829785) (lf 14227783764) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 972854491232108556) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574799) (lf 7453376422963449479230) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 128653061865496) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 900822187572265018) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 127558248202260) (lf 16040730831) (lf 16040730831)) (lf 3383707)) (node (node (lf 702645114753925252) (lf 1026906485001322524) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466419) (lf 126451891175526) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 7305703374689027883040) (lf 8120901719) (lf 8120901719)) (lf 3178813)) (node (node (lf 50031738740763) (lf 819749698234925100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 122054918045704) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 891803990382641190) (lf 1876069) (lf 1876069)) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 15704342535) (lf 40134926082057) (lf 40134926082057)) (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766045320) (lf 6125012668180596998164) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 62129856716849) (lf 122060286918724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 954846689658306584) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 8412670170690432434248) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 7674638250666331865110) (lf 7583965201) (lf 7583965201)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 12482723880) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 7969660047360073564168) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311240331416) (lf 7453376406470775062560) (lf 119311240331416) (lf 119311240331416)) (lf 3260743)) (node (node (lf 8043618172539944263818) (lf 1035922479812231212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104465954111648) (lf 5903624713299868942348) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608643271) (lf 8781541985277836836906) (lf 128108608643271) (lf 128108608643271)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 10201653272) (lf 1138821) (lf 1138821)) (node (lf 87971467526284) (lf 116560715481146) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926090784102505085681668) (lf 693631312992616460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 8781623053369664536624) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 109960223506504) (lf 1400971) (lf 1400971)) (node (lf 56628003282983) (lf 7822257256844736544822) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 828753600833699860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147479)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1026937269984608340) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 999917874599100438) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 88520954929301) (lf 102263037575208) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416630936) (lf 1044923083607244808) (lf 12416630936) (lf 12416630936)) (node (lf 14967062686) (lf 7969786163542802956324) (lf 14967062686) (lf 14967062686)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 9060728872) (lf 1409359877) (lf 1409359877)) (node (lf 14966579351) (lf 13422690376) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 7010555458514021908492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 936859785516154954) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 900803493189976088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663461) (lf 100063611895862) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758972044) (lf 936830091722784788) (lf 13758972044) (lf 13758972044)) (lf 210015244697662)) (node (node (lf 46731190509587) (lf 819740902544556060) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 126452293746774) (lf 12819226791) (lf 12819226791)) (node (lf 14497259668) (lf 7674737332057157451802) (lf 14497259668) (lf 14497259668)) (lf 3260715)) (node (node (lf 101715631349897) (lf 112161729380396) (lf 101715631349897) (lf 101715631349897)) (node (lf 368669) (lf 1044931879700398088) (lf 368669) (lf 368669)) (node (lf 6913024035) (lf 7305703377987562766374) (lf 6913024035) (lf 6913024035)) (lf 3424613))) (node (node (node (lf 1105927) (lf 13691347020) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 128657088397396) (lf 10805780625) (lf 10805780625)) (node (lf 128107132035271) (lf 8781541968785162420236) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324271) (lf 1044953873557159998) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302667) (lf 7527091320773662916632) (lf 1302667) (lf 1302667)) (node (lf 129204227498147) (lf 918836587021303866) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 828750302432985110) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 954848892909928580) (lf 1053928082765594652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 8456700016) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 972878685319921696) (lf 8120901717) (lf 8120901717)) (lf 3309887)) (node (node (lf 87421711769747) (lf 918828887755554860) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 999907978054778888) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 999907980068044838) (lf 128108474425509) (lf 128108474425509)) (lf 3457393))) (node (node (node (lf 79791760605869320014209030) (lf 917511) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12013887651) (lf 14630764634) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 7305604288900155785236) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723467824) (lf 1044949476047454278) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473609) (lf 981868287690981400) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 954873080621727816) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199944) (lf 891813891356016662) (lf 114912791199944) (lf 114912791199944)) (lf 3195157)) (node (node (lf 711652314142883974) (lf 704552) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101717107859607) (lf 6493929528659879837704) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 7969930276531855818784) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 18143888236565) (lf 94566456623148) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 6493920523659648335884) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 127555698294832) (lf 131407277777063) (lf 131407277777063)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 2214830101) (lf 116560447045686) (lf 2214830101) (lf 2214830101)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 999903582692556848) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7379382255801213173892) (lf 983051) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 15301853284) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 720657308803399700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 999917878088761418) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 83571340132376) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 954875279242330188) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912656949392) (lf 999903580947726358) (lf 114912656949392) (lf 114912656949392)) (lf 3211543)) (node (node (lf 18143619768341) (lf 917544) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 999881589775319048) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 8781623044573571514400) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125))) (node (node (node (lf 1335431) (lf 10469212167) (lf 1335431) (lf 1335431)) (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 828750301761896460) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638233288) (lf 1071961177267748926) (lf 15638233288) (lf 15638233288))) (node (node (lf 81000834017446539126980612) (lf 9060679766) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120682653817520134) (lf 900819989488533558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 792714902841458708) (lf 44535388921925) (lf 44535388921925)) (lf 7986798679)) (node (node (lf 10403094675) (lf 10469687324) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1035944470044786772) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 6125039693076896153626) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162407)) (node (node (lf 101715631349911) (lf 8053768232) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 828753600028393480) (lf 105015911276715) (lf 105015911276715)) (node (lf 23623041104) (lf 127555698196516) (lf 23623041104) (lf 23623041104)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1026915279751708683) (lf 4630618117) (lf 4630618117)) (node (lf 2214846489) (lf 119860458373196) (lf 2214846489) (lf 2214846489)) (node (lf 44535120453701) (lf 891813890684928012) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 102264782405656) (lf 253969) (lf 253969)) (node (lf 1333091880732508168) (lf 1035927978309894198) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449747535) (lf 8781541973183208931348) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 86321931657363) (lf 954848888681562140) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 119855224062042) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419557713788950) (lf 828753601639006240) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244337)) (node (node (lf 7969714099905612644488) (lf 126455380754476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216672815) (lf 122058139828232) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 891813892429758502) (lf 15369789603) (lf 15369789603)) (lf 3424615))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (node (lf 3422855203) (lf 15301640278) (lf 3422855203) (lf 3422855203)) (node (lf 128107668971721) (lf 1044953870201716748) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411994799) (lf 122059078811716) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 7822257240352062128152) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 102262635151418) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 999889287296352278) (lf 7583965263) (lf 7583965263)) (lf 3244301)) (node (node (lf 47830836387863) (lf 11543085096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 5534689829625983565832) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 7305766425083811184672) (lf 5973286937) (lf 5973286937)) (lf 3227973)) (node (node (lf 120409073885339) (lf 8486457131592242069548) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819243169) (lf 999917873659576328) (lf 12819243169) (lf 12819243169)) (node (lf 15571132580) (lf 127558248349734) (lf 15571132580) (lf 15571132580)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 85771235328007) (lf 286731) (lf 286731)) (node (lf 88521223397517) (lf 126456051843126) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150531) (lf 1044916486805815308) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 7453376415266868084784) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 1032203) (lf 1138699) (lf 1138699)) (node (lf 125355869642914) (lf 15436071014) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 1044923084412551188) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 8781623070961850581072) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 837755296490520604) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 981896877409255500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 7674737329858134196246) (lf 5704933443) (lf 5704933443)) (lf 3326231)) (node (node (lf 48930482233367) (lf 100063611633704) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 6493974564656153624584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7305658340891777351716) (lf 120410684874907) (lf 120410684874907)) (lf 3342673))) (node (node (node (lf 1597579) (lf 327687) (lf 1597579) (lf 1597579)) (node (lf 10805829783) (lf 112163608428616) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 999887087601975308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 118759604551748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 9060728944) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 918834387595395126) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 936849887495585812) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16577773750)) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 116556286525524) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 7305631313796454940698) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309863)) (node (node (lf 119309428007063) (lf 126452293746728) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155454634) (lf 7969741112153366380552) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 999913477492047908) (lf 1859683) (lf 1859683)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 12483354682) (lf 9463472261) (lf 9463472261)) (node (lf 10625473221738958618640) (lf 13691125836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453641) (lf 122058139861004) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929839) (lf 15571075256) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 119856968712216) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 100064014762038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 999917874464882708) (lf 14027448523) (lf 14027448523)) (lf 3482023)) (node (node (lf 117108525703317) (lf 85770363387932) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 125352782200932) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 7305676353091263610912) (lf 48934106603593) (lf 48934106603593)) (lf 3424567)) (node (node (lf 7969822190145161560200) (lf 11543756844) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11732696719070564040734) (lf 891787497708224520) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 122058140074022) (lf 15772442819) (lf 15772442819)) (lf 3457387))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 983126) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819656) (lf 7969669061156398088212) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407344681134) (lf 122059749982276) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7600842271574581133446) (lf 900803494129762328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 7822338331533634011208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436448785) (lf 999890386807996438) (lf 5436448785) (lf 5436448785)) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 94563771711528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 6493920521460625080328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564360392) (lf 972865486348386336) (lf 14564360392) (lf 14564360392)) (lf 3162439)) (node (node (lf 120409073868947) (lf 1026915279752052780) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 1071978766232567816) (lf 1515697) (lf 1515697)) (node (lf 13208400242012121219142) (lf 127555698245674) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 9060614155) (lf 548899) (lf 548899)) (node (lf 87971467575444) (lf 12214845494) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 8781325796003048243212) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 8781541988576371720240) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 614411) (lf 918844284475113544) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 983152) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 7305649324896429572116) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 1071978771601277016) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 7822194192156302082076) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 112158240014412) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151123) (lf 8781559988681230073878) (lf 5839151123) (lf 5839151123)) (lf 3195163)) (node (node (lf 48929945329673) (lf 1035930175722176552) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 7674566185375712411656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 7969759141945038684196) (lf 120410617757850) (lf 120410617757850)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 100059182333963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 828753600296828940) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 972886383511928902) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479093893) (lf 702645112806801432) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981061849222) (lf 954863184614424630) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13960323274) (lf 7969849205141493235732) (lf 13960323274) (lf 13960323274)) (lf 25233924184)) (node (node (lf 7748434236364146507923) (lf 7527091322972686172188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 125352379449430) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708308) (lf 127555698114586) (lf 118761551708308) (lf 118761551708308)) (lf 3162411)) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 792708305771692040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806307) (lf 127558248333348) (lf 6778806307) (lf 6778806307)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 13422362635) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 119860995244116) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166948361) (lf 1071933684510654476) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 7674737351848366751806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 10201464856) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 8412634134196832010298) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1071978767037874196) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 7822122132367603810436) (lf 1026906485403975708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 126452293894246) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 7969786161343779700768) (lf 5973401625) (lf 5973401625)) (lf 3244349)) (node (node (lf 85231410240267290920763402) (lf 7527109346167288709164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 127552476184584) (lf 12819292335) (lf 12819292335)) (node (lf 195719848542276) (lf 936839987327434790) (lf 195719848542276) (lf 195719848542276)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 15704580202) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 6493947549655459119124) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 15571075140) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288473613) (lf 8486457120597125791768) (lf 3288473613) (lf 3288473613)) (node (lf 3288703019) (lf 8634031099575349706824) (lf 3288703019) (lf 3288703019)) (node (lf 101553901283135817486237712) (lf 7969786155846221561878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293455)) (node (node (lf 100615582834835) (lf 13422362664) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1044916486537379848) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564262040) (lf 7674737335355692335136) (lf 14564262040) (lf 14564262040)) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 1053936878858616876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 6051198665889813790732) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 1071978768514269226) (lf 128108608643239) (lf 128108608643239)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 83571944112152) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 12482953274) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 7305604284502109274124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 127558248431664) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1663115) (lf 116557292945492) (lf 1663115) (lf 1663115)) (node (lf 56628540153895) (lf 837769593765707830) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456714) (lf 7969741118750436147220) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147447)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 116555749441620) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1044953870872805398) (lf 14295916739) (lf 14295916739)) (lf 3178785)) (node (node (lf 84122774184073) (lf 109956934729768) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 828752500516749320) (lf 1531963) (lf 1531963)) (node (lf 122610177917086) (lf 1044931881579446308) (lf 122610177917086) (lf 122610177917086)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 2483101701) (lf 2483101701)) (node (lf 14966841503) (lf 13422755912) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 792710504794947596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857656139946) (lf 127556906319946) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7526974222789667537028) (lf 94568200896536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 981884781841825846) (lf 22542605918217) (lf 22542605918217)) (node (lf 13960323212) (lf 972858889278619668) (lf 13960323212) (lf 13960323212)) (lf 210015244632126)) (node (node (lf 46731190542357) (lf 837755298369716252) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 8053981270) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 999917874867535898) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 119307817394313) (lf 116559775957036) (lf 119307817394313) (lf 119307817394313)) (node (lf 173726729863196) (lf 101164197117960) (lf 173726729863196) (lf 173726729863196)) (node (lf 7181459523) (lf 7969786164642314584102) (lf 7181459523) (lf 7181459523)) (lf 3457381))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (node (lf 725166411895472272) (lf 14227996756) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912455614601) (lf 7969930265536739541004) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438291535) (lf 8781623061066245931070) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 8043600154838469885976) (lf 1433739) (lf 1433739)) (node (lf 129205167038635) (lf 954865381355978810) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 720658408315027478) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 954848893111279748) (lf 1053928083168247836) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12282388627) (lf 5460866824533992112136) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 122058140024864) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 102815008792731) (lf 8486421102795223040044) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 1044943974328483848) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132642) (lf 999913477626265638) (lf 15571132642) (lf 15571132642)) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 1106032) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 7674539170375017906196) (lf 58829174300739) (lf 58829174300739)) (node (lf 974947) (lf 999917877820325958) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1026904284635775000) (lf 5435957257) (lf 5435957257)) (node (lf 3288703013) (lf 109959216545864) (lf 3288703013) (lf 3288703013)) (node (lf 941365585509941392) (lf 972878684648833046) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227925)) (node (node (lf 819738705199775878) (lf 14630469672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 828744803935240200) (lf 135802102669479) (lf 135802102669479)) (node (lf 190221619183690) (lf 999913477223612448) (lf 190221619183690) (lf 190221619183690)) (lf 3244363)) (node (node (lf 18143888236557) (lf 94566456688684) (lf 18143888236557) (lf 18143888236557)) (node (lf 97322144410151951708749891) (lf 828743704692031500) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288199) (lf 1071957878195994672) (lf 135805324288199) (lf 135805324288199)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 2214830093) (lf 12214517814) (lf 2214830093) (lf 2214830093)) (node (lf 15235375299) (lf 7674512144379207122956) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 936845484885573680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 1138808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125905692565667) (lf 128658296356966) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 7305631310497920057364) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 1044953874362466378) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1035911485635477528) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 112158239801420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8781505945485701529622) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 13745439023113) (lf 983080) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1044917586049024008) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 127558248300576) (lf 122610245066955) (lf 122610245066955)) (lf 3178833))) (node (node (node (lf 1597575) (lf 10470088732) (lf 1597575) (lf 1597575)) (node (lf 4228112411) (lf 12483166266) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 720652910756888588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 108863999754308) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 9060728918) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120685952419553286) (lf 8412634131997808754742) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 7305703368091958116372) (lf 44535388921869) (lf 44535388921869)) (lf 7986798647)) (node (node (lf 12013707411) (lf 119857237147676) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1035944470984310868) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 6493974574551758274586) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 119307817394327) (lf 119854284357672) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276699) (lf 747672309497905160) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623041056) (lf 1071957877390688292) (lf 23623041056) (lf 23623041056)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 94567329103916) (lf 2483200005) (lf 2483200005)) (node (lf 2214830105) (lf 125358016593996) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964805) (lf 909828289194442764) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 122060287705176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 109961363914776) (lf 647185) (lf 647185)) (node (lf 1333091880732491784) (lf 1053942375879884854) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5302214727) (lf 7674755343157132083220) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 117108257235091) (lf 8486457122796149047324) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215841098488869093392) (lf 119855224127578) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 7305658338692754096160) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3309873)) (node (node (lf 7969822190145161576596) (lf 128654404042796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 127555697967112) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772475619) (lf 909828290939273254) (lf 15772475619) (lf 15772475619)) (lf 3457383))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 15435874390) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013001) (lf 5903633724897170210836) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407344877774) (lf 127556636950596) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433759) (lf 8486340027006813945880) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 102263037804602) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448841) (lf 1044925283570057238) (lf 5436448841) (lf 5436448841)) (lf 3260685)) (node (node (lf 47832447000599) (lf 837764092583575592) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 5682263782215928414216) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 7674701306558673305632) (lf 8120901657) (lf 8120901657)) (lf 3260741)) (node (node (lf 102815008776339) (lf 954857686519414828) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 1044953869933281288) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 1071978768245833766) (lf 1892455) (lf 1892455)) (lf 3473779)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 86322065875085) (lf 128655075131446) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 8781316788803793485836) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 7674737344151785357360) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 106507) (lf 1138814) (lf 106507) (lf 106507)) (node (lf 1026915284114751620) (lf 15704391786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 8781370836397368541204) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 127558248693840) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 85769960357916) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470564) (lf 1026932873280389196) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933395) (lf 7969885235038023893014) (lf 5704933395) (lf 5704933395)) (lf 3424537)) (node (node (lf 48929945346057) (lf 900822184887795752) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 828750301493461000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7969741127546529169444) (lf 122060489244874) (lf 122060489244874)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1105960) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 8781370831999322030092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 14899675204) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 9060728952) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 918834387998048310) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104460) (lf 972878684514615316) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 206716307161176)) (node (node (lf 14161207443) (lf 10469900316) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 116556689178708) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 7674566195271317061658) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326247)) (node (node (lf 88520954912905) (lf 128650377510952) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 999890385868472328) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 1044949473765752868) (lf 6913040483) (lf 6913040483)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 13691191372) (lf 88521357631641) (lf 88521357631641)) (node (lf 48933166964745) (lf 127555697999884) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 130856783380590) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 125354526933016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 100064014827574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 1044953870738587668) (lf 14027448519) (lf 14027448519)) (lf 3514795)) (node (node (lf 117108257235077) (lf 8634103132980131954716) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 125352782266468) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 7010555469509138186272) (lf 66526426882133) (lf 66526426882133)) (lf 3522871)) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 936823494653018120) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 127555698212902) (lf 15772442787) (lf 15772442787)) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 15435874315) (lf 22541666164741) (lf 22541666164741)) (node (lf 11476967587) (lf 1032278) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 999881590580625428) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407076245678) (lf 127557308121156) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 900803496411463704) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 918844283200045128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965257) (lf 7010555464011580047382) (lf 7583965257) (lf 7583965257)) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 981879282806915112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 828743704423596040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311240331416) (lf 122056528658464) (lf 119311240331416) (lf 119311240331416)) (lf 3211591)) (node (node (lf 6862900449933387776138) (lf 94566053756972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 5534689831825006821388) (lf 1515681) (lf 1515681)) (node (lf 13208400242012121219110) (lf 7453376411968333201450) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467575436) (lf 109963645616186) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505150469) (lf 6125012663782550487052) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870068535266164902) (lf 999917876343930928) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155211) (lf 954873077803057159) (lf 1155211) (lf 1155211)) (node (lf 30239321546787) (lf 1032304) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314768067) (lf 7674584206371291693076) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523817079) (lf 1071984269159415896) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 8412490002516081475612) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 112158642733132) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 999913476552523798) (lf 6107586627) (lf 6107586627)) (lf 3244315)) (node (node (lf 48930482233353) (lf 1053944574500093992) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 7969714090555602108424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062734) (lf 828759099465662500) (lf 14967062734) (lf 14967062734)) (lf 3359063))) (node (node (node (lf 1089541) (lf 109955994943499) (lf 1089541) (lf 1089541)) (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 7305676342096147333132) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411765419) (lf 122059079745606) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 10200875032) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 954863185017077814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968260748) (lf 8781505944386189901844) (lf 114362968260748) (lf 114362968260748)) (lf 210015244697710)) (node (node (lf 1220629) (lf 8486322014807327686684) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 125352782102614) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 999903581216161818) (lf 118761551708308) (lf 118761551708308)) (lf 3195179)) (node (node (lf 119307280490633) (lf 102266124582956) (lf 119307280490633) (lf 119307280490633)) (node (lf 483373) (lf 7674638242969750470664) (lf 483373) (lf 483373)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 13422911560) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 125358553464916) (lf 10805813401) (lf 10805813401)) (node (lf 48933703852041) (lf 7674737324360576057356) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 7969885257028256448574) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 10201530392) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 8486421110491804434490) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 999883789738131478) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 954848893111279762) (lf 1035913684658733084) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3691405347) (lf 128650914431082) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 855785095008075808) (lf 66526426882073) (lf 66526426882073)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 837764096207568940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 7674737322161552801800) (lf 12819292319) (lf 12819292319)) (node (lf 195719848542244) (lf 122056931311654) (lf 195719848542244) (lf 195719848542244)) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 15704342539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013854883) (lf 14630649946) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 828747003763834900) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713584) (lf 7969930297422576746566) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5435957261) (lf 954846691403137048) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 954873079682203720) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 999895884366217238) (lf 114912858317001) (lf 114912858317001)) (lf 3326223)) (node (node (lf 100615985504407) (lf 13690830888) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 5903633718300100444168) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311240331416) (lf 999907979665391648) (lf 119311240331416) (lf 119311240331416)) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 1053936879261270060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 6124985642184786214924) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 972878686393663536) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 83571944325144) (lf 1335429) (lf 1335429)) (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 7674539165976971395084) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 1071978768916922416) (lf 15638249700) (lf 15638249700))) (node (node (lf 1155085) (lf 116557293158484) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 837769594302578742) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 8781397857995132813332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800679)) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 116556286312532) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8781623039076013375510) (lf 14295916691) (lf 14295916691)) (lf 3211553)) (node (node (lf 101715094462613) (lf 1053954470104891432) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228341787) (lf 7969732104954111623176) (lf 4228341787) (lf 4228341787)) (node (lf 14966964382) (lf 891813892295540772) (lf 14966964382) (lf 14966964382)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 13422805064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177416278150) (lf 7305703363693911605260) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857655943338) (lf 972891881070067792) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046280383705464964) (lf 7822194189957278826520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26940786663433) (lf 1026920778115612726) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1071938082557165588) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 46731190509573) (lf 8486340029205837201436) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 8456634454) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 7305649331493499338784) (lf 47834326425623) (lf 47834326425623)) (lf 3326251)) (node (node (lf 119309428072601) (lf 11543429164) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 891813890416492552) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1044931881713664038) (lf 15504023779) (lf 15504023779)) (lf 3506533))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 14228062292) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 999913475881435148) (lf 128107668906183) (lf 128107668906183)) (node (lf 110620845065368920025317422) (lf 1071978769856446526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 8486322012608304431128) (lf 1695883) (lf 1695883)) (node (lf 102816082649251) (lf 8486457139288823463994) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 7305631311597431685142) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 1237015) (lf 85769960947740) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 5682227753418909384712) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 127555698163744) (lf 66526426865737) (lf 66526426865737)) (lf 3457347)) (node (node (lf 120407194837147) (lf 918828890037256236) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308721) (lf 7969930263337716285448) (lf 12819308721) (lf 12819308721)) (node (lf 127558718603428) (lf 999917875672842278) (lf 127558718603428) (lf 127558718603428)) (lf 3506545))) (node (node (node (lf 110511187370117) (lf 917515) (lf 110511187370117) (lf 110511187370117)) (node (lf 8338730055520019054755) (lf 128658162139236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 6125039689778361270292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8781623065464292442182) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1053925882802651160) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 1026930674257133640) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 122058139942934) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277077)) (node (node (lf 819742003801809030) (lf 15301640232) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802102669463) (lf 675614715459846152) (lf 135802102669463) (lf 135802102669463)) (node (lf 190221619183642) (lf 8781587015776552484896) (lf 190221619183642) (lf 190221619183642)) (lf 3342667)) (node (node (lf 2214830107) (lf 102266795671606) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 7010429357724455305228) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7305766433879904206896) (lf 135805324288167) (lf 135805324288167)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p35119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fee1fd84849ed33da40674f4186423d027fcc76f0ef71ff43bd4ff781360cb4076449d813a1272376c05d019e1bb43fd86d500f200147ee4ff5822609727b5c0cf1ed605ba250c09d094126ae4d589af0cae26ca7f9c069065e03b27f8c22701223fc2396c3690e593fc609083691f1d3f967f284a09fdf00e40524fed8db21ce27f4c4c100ba0fec7f44feb80ba3fa622684288de31bc40674fe78f0e13d27f2c02701d91bc637886d900f11bde37b80ce9fc701740c5816e9fc3048c0ad44858c5612127ddc18b1f753f7e37680ce9fbb0a4c15147e38ffe1f8c3424fdb80ae06e40a94f7580ba0af401e80749e9f062c07c82bf06361cb602e8f750f521cb41508011000a3d3a7bac05d0dba1c2c7ba4f699ed20a9a3acc7d10eb13d4600b80cf1ea21b0a7ecc067047605ea38dc22701221c6a3b2c7eb0ec93f5e1488fd584de0c423bbc75d0eed1c6e1e481d50eb61ea438d4f659eca033a7e9c05506123f46137828a8ddf1bbc0674fcf8076017407c81fb00ee1bec0a04fcd9f2a09327adc26d1eb53f2e02b8f989f93017407880a100ee3f1e36c86e49f8b04840b642cd87420b3279ac0691e693f0e285852a9f83024c1664fbf9f5a3ef616187330fe91d463ff87509f77017407c8221049a05b438387208e7b1e343ae86ea8dd31cf43d486e89f731a5c3a74f87812e04241858f869f6f095c10a4fb591a6296c09e892c9f670cbc15847338fba1cca7b8c0d501c23dc27d8c50b0ac23ca2367c6cf0f293cd61978f349f5f14142d34fad8d2e1ac27d5c30b04353ea640287a18ffe1e827d3c6450c213e962d385050d651fc63f987f08deb1bd4067478f8ffe1e3a7d1c6a10d753e8611a83dc9ec7041c7b148019006200479046fb8df61ff436b4f9f821a068c0414f9d89a603b27cdc4df0b391c9608287249f3309b41454f3b81aa036c79d472b80ce08e41bc81788cbb0184379872b019e197415447358ff61cd2774c0511dd13e5e13385eb05511ca63f587289f2b1c8436cc7eb0db13e4e0fd824c9f17018415f8f8a9f23062c1264f8f80be033c7b581729f1b03a41ee4f8b807601d2371c7fd0dc53e2675287b69f0f015405d4f858e4e1cde3fe87369ed33da43944f7780c23dda7c1c21f03fa033c0518f658dda1fec3704725812e013405d46cb809a013c10c46c98eee033c36586f68d831c9439686c10d921b543ba8f649f031bc40674f659eca01e27bfc3f71efb033c21486f10ee31fac3b84f7b8e5a1ea43ba4f7989ae16827bbc26705453dd603a800302d93dce0288ec49ee3013c0414f6f813a13340764f6d9ed6033a7b3cf67019d1c1e3f587069ed71c1c7b4c7eb0de13d9e3798edd02d91d1e36487469ecb001c2144f63812e084479d47038ff61c0a7b0c18301053d7e02f803d01f2062c7aec0751e7b033c79e86d49eb70cec034837705611c663e887189e973d2c3924f59844a05b27abc61b05213d563fd87249ea7019404147158ffa1c523b6c7fb0ed93d463fe86ee83e702640f947098e121f443954f4f82da01d47a6c7031e971fec36a4f49849a050438f8f478ffa1bea769c09d1da53d16364872c9e8720143e4c7ff0f910a4e39680cf0d921bd2146c28d003e0a4a0fbc09903ed3d0613382a083ef04ac0fb4f3f868e033c3a18f3d8ff61bb279dc05301753ce606a80d707b93cde034833b1e6b09b4158408980ca02223edc069067609b415946cd8d9a1f6a799c6970da61ae2798c02100660a2a797c10f06a13cb627084b49e5702640fb4ea78d2e3a9a3a7c56309de3bda368c6d10e9d09e613b82790d253ca629687950d661b3e36787f69e4f3c5c369c6d310013c9612385a69e4702bc25e4f218d2e1aea369c6d30fda1aca78fc6970d653c7676b80349e371e442964f1980aa0a3a78bc6a30d751d2640187489e2b1694789c78f0ffe1eb2788c255029a0852787c5110afd3c360a685349e17142c296436f82ce0dba3f2c7e50d091e463f987908e231b3c388479f90061e7a3cbc8030f2d3c261d783b106be0ba2783c02f00621742782c259015e085a781c6a90aaa3c060b385449dff0cdc1734efd866a0ba277dc49109693be635b86751002200c3ea4ef78d5e3bd62d285058fe21fcc3d744fb89f603642824ef38a9a3bc6284852a9ddf09c413783b29ddb0ebc1d9809b04de0cdc1744eeb80ca043c0414ee980ca11ac0444ee7824e054a75ec3ff1d793b9604e84d507fe1282771c12302a53b860a9802f05211d5e3fd87569dbf0364074825c887301ac21c4edd8fa21c2276dc43b0be717cc2fe86929db3037c07280349daf09c413986929dab01ac26a84389da7135c2504ed180ca04540de846701093b3e26f80ec9d9b04a42924cc389a23b2a637cccd18de14f46614ecb84621662764c10d045a068c12e4ec7821a01940dd80829d8b019423480869d8713442814ec180ca043c0434ebf866619ba75ec09d09aa12622cdc23104b9165e2cd80e90b2d3ae62678eb89d77133c22e84389d7311742814eb78d3a159c3594eb586720baa759c27505cd3ac635885d71d5f1fbc3dcc7ff0f713ab63488689046608d41c84eab88f6160a754c60b1d393a9e35886b90fda3a9640188008aaf1a6c2ab86b29d4704cc0f84b1d8aa6156c58e4ea18d3a1aca74fc51d0a3e00d274ec275066a0ae274dc5110af9) (ReplayFast.packedGroup 6 0x42e63f886b2a16f16c431a43a386aa0f041d150b58a16160a7d0c33707523e82859c0610eea1dc47a28f81001a0a8a858c09509921ed2857c01d0515416678280ed012e085a7fecffd0bdd34de12690590141341602b829099af335c1128d0499af34dc114822719ad34161138d04a15b1b8c3b74e059c0a08a467b50ab8852401403c4c3b863e0cac61d500f8462045480750a78082017c07990a70fd642a638186e0a14f080c05050a5863a0f22851c5c70c75428618e909f8dea1d6c1e4509d81ea12a402280a4a13700fc22484292133401403b5097809a02f284ac233025607ba849c5891d453f361118fcca12308a41b4816ca07f0c84133903ea11f0494115820b03dd1ba619082670dd1423607b804509560292845c1ef03e604cc2c7508980a211ac043508788ce022a815c5cf2055180e30186090d25100e20184010d2542167a582a2a107133c21d50818a1615f283fc2611eea3d2c150507d88c2021283dc4db088141e601c8453095641de03b90759f8e028a839c23b02f11cae0d4872b20e300747a9506f8b82177280ac04f202941b61998350a03b019c80e506b864a3e02834c3a106461c4c39a906900220b4a834c3a1044e0752833c359076541961e980eca0230cc411e9010a0c708f476750618cde19b482fc5c70c8141761fb8426a0b7048c0c050598dc61c7a3aac4df20510e261c483830d250ff61fe87549d9f0cfc76750578b82190282ac6fd0dc9414e26d8438a0a31c4c0eb504f8956028a762c1111d8941362678438a09717e422050498e120aa2823cedd002d411626784fca087041c28150418b2a168281ec7b50dee1b543bb903ca07f3e2c36a873505ea0b3a81ec079000e109a7f3c7b51fcd40a619f866ea04314a40a14eef9dde0a2a80ac1b51ea5404e36c8078a00701447a94ffb87ee10a27f8c4cf08813fbe373872304991ba605086e9059d3fae03a8f4d1eb106be08681af1fc7013c7a94fdf8f6616927eec45f087d3f3e0c58f58872b0844814438d871a1a2c1ca4f7b9ef610a27b2c08f1ec93f260308fdc9ed301847b4465d865219727c1c0f31f053b6e0358eda9f2f131c80146c180c61b027afc2211ebd0b3604982cc9e9f0c741a54485812a1212770c0951ff5200e1938ff08fff018c7cb47fd823e3f3a3fdc08f1f911fce02b8ee08fd7088481047e980d640523f3c06b20251f961108fe28fc308847a747dd89863faa3e9c08f1fdd1f4602b828a80f3017403c407580ba01d203bc05d00ed01ee02e807a83ab02440ea42a180c20a82052c08f01490b3e04982ce83af02440eb41d981220762215c063085510a603184288143023c0504481812a1202213c063084d10be031842e885b018c21642a580c20a92154c06105510a8e03082a2854f0184153417380be05ca0b7c05f02dd05c602f817082db017c0b6447f812a11fa241c0950905028e04780a28f9b13ac25642d381260b4a168c09305a1020e03380828f8f1fcc3f247c58fe61f123cdc7f30f351d363f9874c8e631fcc398470f8fe61c3a3ddc7f30f751e063ff87808e831ffc3a046c58fd61b1237ec7eb0df91ed63fd8fde8d7f1fec35f47798ff61de23d9c7b50f651e9e3da87a68f3b1ed43ce47958f6a1e523c2c7b50f090ff63ee83fc8f831f743e647bd8fba1f1a3c1c7dd0f051ea63ee87bc8ea7200c3a9478d90061f023aec75d0f191dae3ae876a8ec71ea43e947238fa21c8a361c7fd0d851d7e3fe87628d0b1fa434247558fce1a123a9c7e10d090ff63af83fc877b1d4c1de46c78eaa0ef200bc6c7002d1b1636280168d871b0c00b46bf8d7e005a7e6c0f900ba3f3281dc3a1044e0c8c1e44f4180c23d027acc12100be3d62816c21f205940e6082804d1ea53ffe2678ffe9f6701a47d94f9f80ca3e7a77ec09b1df93bfe04d8efe9dcf015c7734ebb80d63aea75cc1111d7140de08a8ec28933027424c40c3812e030a05fc097017d3aa60348ea8856301a4158449b813a126a24fc09d093d0ae603482b8856b01a415a42b380d20aca15bc069056d0bbe04d82ee85cf026c17342e981360ba2175c09b05d53ace04d8eb285db026c176443b80d610ea0bcc06702f105fe033817e8303019c0c0408580ca0212045c065011502f604b80bc8177025c05d40c1812e03020bec06702f905ee033817a810f01940434ea381323a8a0f8c09903e107be04c81ee83eb02640fa443d80d610f221fc06b087d3b561ff8ed49d8301447604f7382223dca74ec0691d3940d6390824ca067019c0268f9ea063019c11681a502f140be2e184089f9b3f3403a502d8122047c0fd81d4a057173401a4f8b81f63e2a814c10704b9409e033822d034605e2812c31d01fe0d1a805c067045a068c8054f61809a04140328f609f8b089c03083691f89110603584408eb71ea43ad477f8eba1dfa811c0511dd5020e02780828e271fec3895021823a06140b6501f813208dc808501d845a03b280dc26d051d3ad604d8eb4a0330ce433846f380ca014404340cf8de6033a80bc0511d8d40562318086a027045c26780eca023045c807c4d101d93d967b280a4a017402c0bc500d8346019c0bd900b803a3e7a041c19d01051bfe3e886fea01319cc27a500781263e3a802c76d0da9400e02e80950d923fa2800cee50c313ffe034845b0c0210fa7fec7e30f85)) (q (ReplayFast.packedGroup 6 0x184a65dc4f108860394069806b1976140c6604cbb89e2110c22492051975488e77a86b4a0ab1124715503589e2110c36484491c56307622192048d9301ac9028e3289e313c4364845300d648747324b898dfa40d25bcc20320a922b64568d2d040230a2456c20303f63072367c6b50d9e3bca455c70302d9227e035806719be061c643481f8d2e1ada40ac4910c751b26278806500d648745ed450f888615d2286c0b9097913c627184f109de112c226844511561ad43f787ed0fee1e3c75287b31712488c44f8ef30a5e14ac2d3867f0a1e14343648185244a207a364c81500d2019c032805b16f222b435d86b704460c9c2f586c9085d48960c18443044205bc3868777085e179c3115223a446112c222844d244a489c0dc80e501c201945e985390a361662913c06517a148962258445089a110c032857517a12e26222844d00ca2f525b3cfaf0d692d861fd847e96bf2d7c5b48b5d03fa2d9a5afcb5f16c208045c44b5f840607ec5af5223889a11140328bbca4431fdc12087b30b4d415605190550285487e6dd8bbea137005400290aa9b7711342298e269b1b0fdc84d4ba980d601a40328ba91b1a0b046dd4bb985760af45dc521d81ca03842cf521b8ebe106a5c2c06b00ce01945f28b850a7a2f6a90ccbc3031a2df2641cc83031606446354c839906061c66d470985521c240b952178316357290acbc519fe061c65852139bca3a042f58e98a42344243d5520f80d638da906c6bb1fbf3f7c4054bbb85762eea905c1e50429481e9038f029b2f0afc15e8d96a41301ac03485bf0c29481e3cb87aaa40b03940698502a40711ac0455201803e0ac28ffc6db0ee61134213800700ed429611190a4a3fb0c6c7e446c18d820a8a8fdc68d0d2209fa8fcc2ef06b20eba8fbc233035605ea8fac3f7088e109a8f9c26123e30ca415151ef8a660562809d0130f1547b60268105010947ae0108027005a00cc74f8536a3d31d943be51e79db210ea8f2c4dd0875478e3009170a3c3198c2e3860ea3bf09e415851dd880e1a4a0cdc19b02f5476e19082a8a3b3041404351d780ae178a8eac21723a7086c0928f2aa3a31f043d251cf80d20acc01580eca39b1fbc3dc85d4a3971a643574ff188e23fc423951c9809e02228e3c413238b16c42ea51c388221752888d1110d0219fc3178f430d6d4446888857ca383156420990e8a37f085c10a8053017d46f624884baa35716fc8d551bb8f0a1efa8dcc5c105ae18f28dbc6470b6e18ba8dac0b90621417e04e809b20bd46ce1a08676a3632e946e184491b8942166db8dc70c5637423ddc7bb0fb121468428078907f20fc42851af9bda313c17b8dfaa35b1e5c2a251ab8c3617728d4c2850bb1469e2748674a34b027404c8592a347059c67f483f876e20fa8d0c0970052006c04c81590431467e23d8e9aa337191435c4c77990631dc0fe8bfca32b46548cd883ea33b025c00d809b00560a44189519b87da466604b809b0621465e04b8099043146561db8850a3271a74358519187823a9a8c7c5b10bad463604e809923110dbe354836ea31711ec31a51898a3616528c3c09701360c4a8c2c5f10d25460e36686748ff3006c01582908da31b443fc51818a0612e27e3c03900ee3f1c3e9517f812e026410b4c1f840607ec60f517d81ba03441a8517b866a09d415951799e9a05b28bbc32f22e109ee13d827d0d2545d61af869304fa0eca8b9c09306321bd28b8c26d056545be03082610d7d45b60c78170a2d739cc2d18d6ea2d3042418380bea2cf08d41d481eea2cb1a7c35c51638226458611780eca2bf044c8aec23101d9456e71684531c7d456626e843ea2af0cb4182915584de0b9a8a9c10d2005454662780411965200640087eca29f16c4758514d8a1615fa8a5c5d922933abc3585147894e12946005145a18218c28a1c67722831b343fa5099a132109a89fcc09031e2fba89ecfa90afd44ee08a8107180d44e602b8158a26f18ac24046e78e321b9c05151359f8e0282810c049204144ce04d833701d944c631e8ee4a25f0cec15846fb88aa14a437d8076a25b04740908bf08df71bec0a14f6b80be3daa7f6cfed1f8144ae17b912984ce3f02893c5c9224b1aac349512381b2035c3365121869e02c4188511f8632098c17982cea23b03ac06c82b3003e021a88dc67306954466119812b0301445e26d843ea1df13548774f6d84423db40b8511587523bfa889c631077e0b241d651118f4e202c3d287c10c9218bc887c67d0d6d44361e7835907593c9e1e08f26a21702e410d51099d4a1ada883c4eb1df1441612085a6a20716bc2eb51018a12152c29650ff8f1a1eda87cc50921f143f63dc85d6a1f7152c7d185a70f66202a87cc54b1f4614b43c8c791100d057609281ee82af057400e8156a1ef192435c50f58a3614ca879c4df0cdd43c60858500a1df0ffc21d50ed8f761f2a875c51b0a6943a63c787b90baa1a0429550e78a121e3c29550e58a3614e2871c2dd076518ce3248632a1c3170431d50df8922163a86ec7ad0b49436e0f285909e37142c78d87a2a1b31fbc35950d782a214e286ac5c50b8600d2869c4e10b49434627085aaa19f146c2c750cd85ba18f2865c1b90429432616e83aca18f09bc17450c5812a023c85f50c3812a024c85b50c18fe21f2a85fc4eb095d42f678790bb8f46) (ReplayFast.packedGroup 6 0x1fa608787e88fa703c43e94bbd8bea2ef28ecc04d23b1424e11b90929d670cd475951db8bd61b028e6c1e50b2544d62c88691076544ae26f9129867203b284dc4eb0b49425e0f28d4ca0b709b4158503f86b20e3a3c2c7850fbd40d614291029fdb0cbc15b4f99805e00741484f8b86e60ad27bac26d05693d1e24c90569dfb43043594ecf8cf6450435a4e6781f61b0272ac6910725394e7a680769c1f01447cc442b87ee10aa706c17f20b607326f8c2f3204937be26c83390c6e19aa360d09b0d81376613391da9bab015c0ad4ae7929a0ee45734dd38776272a6d4c6a50d361a845aa436b889a0daa6ccc6ab0b7e183a675c03919d535ce03281051d9d35ae026846923b1245e13083270541245608290969227244c48b841512293566137828e9a9b146c2c84d47846e057269fc0f7098a3d9269dc5cb00692e0634b8b809a730fe4252847e9a6f0ecc1ee4d0d8bf24792684c11108d2021267dc2751df933ae078913500e931460869202986f135c7c14c1d8b9a123c31d4c139212244414289288cd30274033838b070a09e434984070069199e33380eb0cd12f2e16e830e8e9b193c35c88070e9a1f141b686830bdd2ef6343868d04f22eae19782b297531144255804509860fdc2aa91f50ede1d7c2ae841a974f043c9014b918116022406c8b8b804210e25bfc6990b5e473435845138ab6154c44e440b8bd647c2135c40b04d630740338b7f08921134684450f888a2f82205c40b0a1e144a5c0c6d30d6d1d4e13087528d9315e42cc46178b1607c22dec22101fe3daa278c28b0bc5102e60e840a884312ec27e440b84d6108403286c91702144c205861709e216f40df8b9101fe08840c1811d01c201940118ba721220da438587070eb61c84852824d073a07e40fd81ef17152e9e03283e31795227e101881381e634da364c3ed081516f6034806517562e9a210cc1d04d6113422486170a26102c0df818300d216f46ea822101f21124226811d00b60fb47038f8b057e0c6c36a86d9101e3e0438184210fc916f6224806b0d91144e22180e501a6140c289923704d5144e135922f0a7a158c452447d8d121a441cb440b80ca40d460e8bc104d60a5e2228bbc84d7492414b806b088609aa14bc3ef052d0ff60df857486d7399c2298e7a852f01ac14b8d5906d60fb46a9436b8c2e01ac033829719be04740348d47026e492444f80e100463e2c18d86d50e6a1c0c8488d6506d607e41fe8c29115a459c0f78d4d073a44aa1fec61724920a5c035836b03f204dc44f80691a8e3e2c36e874706360afc07d80d3003202ec178834686d701ac0338cdf023a04dc44f80691a8e3e2c36a86d71e8e1b8c07d803b00b6050c1b58d751ad2103c20580a3248a30a46a68fd31a7e45bc04a8813096635ca1b5c06b09c2114c3644297983a0a5c6b592490c2e0644221806b00d2019c2788dd91a1a383c08e8f8b0daa1c0c3f285511cee04740c8803b0dae3d1c0a185270ad90a5e60e92490c2e064407c80e101a601ac0348067004600640fc820303f60a5c6ec8d0d18ae34ec11080bb03de0bc41ce836b1f0e0c1c6d48df11eea09841908fec86d7008c07081ef073a019c0358d0d00d237647078ba91f160afc39686d51caa1cd48b391291be10a5e30b820303f249240c880f900d6034c03480670032114c69c829719f633ac60980bb05e20fb46788ba91f160afc1b3c6dd0e8e0d1a14bd24908a601ac0348dd30442185c08e81f9004649242298d390406064407c803b00d6016c14b8c4507da30fc5d48f8b057e1f8439686d50dae0dac1b38c510e06459c3f28c37012640fc92287b50a2611f42de83fc852f492430b82971ad70fb46b54297852e038401181f108a601ac2c58e64852f2ea40708023044207bc1ce819101f201ac6cc84e3052d366604980951bde38341d482bf0e5a394a5d4c06b00460c6c19383211bfe459c6f4429781a6006405d82f1044204740c880f9007601ac02d87b50dde3d9c36a873700ea3e2c5d48297248e3f046f44d3983f601ac69c4d6b983a01ac2788e32975335ac0358ba9057a3662924c06500d6110c90284f117ad490e1019242a48f034c00c83090175491604982670d85490e07980a2976f050c5dac6fd0e2d2de602080f316f12e562ee8b938d1a14e25c8c06b00ca2e445ca844517252eae2228baa97032ed42228bb696ff019c0328b7f088a2e02920d1410ce948fe1b487e0814b0bfc052523d8b7e177291dc7f50d69389e91d8bbf08aa389a91dc44f088e2ef291cc69b0d6548de224844f246b1134735523381f60afc18d87b51ed61b540018074a463099c7e44f7786423dda83fc2bd20fd35ae1a082bf17512eee4008fac8ea70aec8fe46c99ad211346b5426b9b761b22134c26b04d21d4a5b8c7530fd9185e22180e501a6019427886171776140c5b852258ee61dc476e8f81001605ba5ddd225177613c430b844301ca034c03285030aea2f7a5ddc4f10c2e110c07280d300ca2eec0dc8617245f019407280d3088613c42818bde9777140c5e04bb197762ec2916c6250c4648ae2df85e29f07162c2ce4cbb81223e0a30bccbb0c2e110c81a81b90ae948a63bd8726a44f0c9c39646178c2e113c22484f10886039406985031cd5185e30b92258ac6220a30bc4f108860394069806b0a0639da309c6170d0e))) (q (q (ReplayFast.packedGroup 6 0x11ec94b4a878bc6095c10d805526b202fc88c80d7020a070c93a9390893f4e4c543849f0bba179434785c31e65127e9c98a87239614cc2ba91ab02a2119425a84bd093e4d0410786ad0bc645d414551cb8d1a1a4428e85e31e673bb410792c6950f14ec29c85750a92141c34686910a3a46ac2f185dd1dda4b1c23281cf016a12d423a92d704de0eb41df8a87252e472c79987ef267e29ea9c9c14d04ae14ec29c821b042a1a3434880af0bc6177484493592232070c7e9939187c60eb29acc39926b1472e78f91caa71f0ebc1d8809b27054e36461855513dd4e2e04c809b076123b62b385530ac623b29c4d383006a4e1e0f0932ea70b03642cc538386be0d8401a538181d603641a84f11829a08649978f11003e02fa963d2c709754dfe0858502a6fb0cb4174537b881200d29bcc0eb0b314dde28d81e50b2a425c26b918d1e12167a9bac68f09e14dce324881ea6e30d7c2e28692a6df11ec888536da1ba3a6a9b5c64926a313ac9a85165a4823c7a889c5b70cae444c8b253698c9219d2985c67f077e18c42bf82c926154d9e2a98fdf103d4d960a693638ad614ea9b0c69726c14c5e0a69316a6c3193c77c535f879e0d641cb903f073205ea94fc68d0b8a170c94f8538a6bb073c755535b8fb21fc43585359a5da44341e7820d24ea0cb41f95357a2863eb29aac64f0ce94d4e30a861109ba10e2784c0e7047a3c229a8d2411f594cc62a98b80a61b3b5c145449fa21a4cc424e930d093d4d063469340a6634bb4886927501ae03ac2508405080e14cc99885dd269f1194281534d839e160a9a5c1372693090410a52f5a21a0f3c97a479b8f461e6c78153478f361e8a9a2c1cf25d92b2634b869d15914d0e27785a4a68314e434785c5080e4cbc250812501d2133499881f0a67f1e842c1533d80a602ea736ce6d1cf211245f052eba5d624b299dc14d0ae94ce635585cb0d254bfe97f89c4a66f27341dd8932a66b01cc0cc532b8d1a1a249955333816a12f2998c4bd041e14e2997c3b3075e0cdc174532d89ce1692995c2ad0c314ca607481f0a64f1a3c1d64dd39ba624c2992c28513114c8e75786aea64315ac29a531f8a364c7602b8538a6371e8c403858125274a4c7905275a4ea0ba277acef51e3d4c660e783b2a5e34bc47a19312a5a34b44357531784ae086a93ac5c524e94c5640593138cae1a7c35b5311882a43a2987c2851d614c36075803305d14c2e0e783b0a61304f446c5307937a0eec49153058ea62fda981c2c922194c061dd891aa5ff0eec4955283877624a23c6c78d0fd91e762d786991d611e563d9879d0f2a1a842849282a5fb07942c8868d0d223bb42f152fb86b24be63558392a5ef163434952f599f640fa979c6990d61477620291dca5e316dc32b862ea5df136407652ed86b20f3c1d752eb8776271a974c05501794b9e1a08310a5cb152c59a52e3882a3bc2970c359224d4b7e1ff84d509354b761d6823503e14b6e05b8310a5b320a41dc884ea5af10140998ed909414b5626685330a3a146c25052d3a59e1432968c7ef0f423a6a967c4cd0a054a9606b80d925494b3604e92cb9d3e14ca94fc14900693cce9428f32950f2a3c5488a93253e2a1a964c8d91d6e2852963c4a1099a12f2962c03109414b0e34b90b8a58304940a952bf89de16aa44cc26b11314af691685e4a57714cc29c856b02a543763d090dca57300c40108158a397472c54652b7805e3caa95ac4f901d94abe01392aea52f4a5c54a52b3849e03b2958c1dd042d4abe07284a0a55b101c25052ab8772249a3dfc7950f7d4aa626c833925494a9e13e826f0bbd4a96177803309414a2652a928914b53bf634c8efd236d42ee34b855b21764202951d28b24cb499440352a184923f9a94fc64f1e654a761c8929b846604ac0f85299822a140a944d28914c14a5e53c911115314a563f786b4a5270efc0e783ae9e373c6c84052918f924a3e3eb8674a51b13bc33a528b8d3e193c35b5289a2222972591cb2316514a1e1ed83909647193c5914b258c92195c59252858c92195c5444af18aa6158c57852838a56150c22285a4a503040c7f3527fa2b62f0a93ec021052114be2ad852e9c1b38340e5527b869e0c52282c5050d6949e63238b269003200435952778c922e0293ac26f0bc549ce78f86af24e31a6c537526f8f2a1fdc78f526d8c923cca935c4f9097949a65498fa314d1499e14485e2a4cb1fc47d652638c9e4592930c22b01d93db602f8f6ca4bf0e641c6485384d6214a876d0ed0bad49762ac855b15fd496e2ad854b114943068608632a4b309d419a82eea4af1e548805255944e0ee449748f38aa623ca929c9230772286a928c3390cd9493e34b869d1429493651083b91251492e2ad854b14d9492678f8ea11429491e2ac855b1479491651283b91259490e48f83b9142d3c9e3518f26a3ff03f48ff511b8206446a7cbc0fd1f2d0dae270836a9ae7025c6b940a58086029291bc061248944463249110a09f03dc82751638662458a917c2310b3d480e08b8350a3ef14442c2507981ee41e2166c32305993d3e07f8f4e890b13242424ee1898e3b823ffc3250ffd1ff60c887fc8ff700e43fd4f8b84ee3e2a69cc4c11a7131460de8c50986f08dc61b4617846e185a8f8c0412485066e116819aa3cb04ac8fb472b821e1caa3f5c05f0fd5) (ReplayFast.packedGroup 6 0x294a992c3bf10031a5c4004b198aa6156c58c49e38aa6156c4f151ada35a1fb2799d325270e4e7488692ed19f6073c0ee935f0d562a645488a6d15163ccc787539da64a2a649e481cf14da4efc1df939d07594f261d9939d85922a4450985b127954c963e5937714f143b62a9939c91f7154c2b388fa9d5f1f2c5308a93139a156c9928eae8f974f2452f93cd06b20d4c3488a991522284c2d886a31e1229e428587c70f461f2c40390ed15294f3652f93cf15222a642d893cd25da073c88682c914f245343d287c10c62192454a53cd9532284c53c93cd039e45343d3880b272a2a529e6c5b127994f3e54c8a910b6207949768a13279b0ecc16493cb9e862a527d4d14d1f523c5a7a1c649272a3d0c31853c981a62a0a9e3c7790dc148ee3d4923a85fb4c443f742f985fa1f5c3dc87c9231e0be49db4eaf9d5e1ad25b8cb711d414d269a485a6a78b1abc757ceaf231d3ade75b93c39e061e5c3f653478a224d1c2bf53c189a216629dfc6a10a2244f435d5387805e4e1a9dec0b504353f9604e8fe4a76b079424693b527054eee0e78214a6970a148c787bb05f94c2e99289cca5c7152c97150fba1f64d2c87c510fa21e18c233fc67f0afd43b62d886490d7a4c2c35b42fd8b6219dc17a82fd21da4eda9dcca7b1e1e29ba908c6a10c922d1690885a6967f2d147878b3ea76f16c431850db8c8e2a32784c1e521b616547848eeca76b052c05a8218a7670a1445b53b1821a086a9d7c5b70d4e191c9d6c29d0bdd067e0cf81a504294d1e9a38544a75713648ee84a0a56b13dc95a51d1a3a218ba9d4c0330a4946260f291888f3714443cd8f0e9f87100c22047bf882a3f0c3df85d8a74f13a425653a5842a085c9d1c05302b1477e19e91dea74303642cf539f8aca2be29cec69b21794e6e097817c8fbf1f7c2d25207a40e16929ccc4ef00e62f7a796c4751e594dae32792fca62b0d1433b531389d64b7e1a28ecea48f19249ab50cb88ea12d278ac7c91d4a444a779c5591e2a3bca85cc40f09ce156485c47df8f661f7a589c647162542ee1bb83ac9e671e9c98a4679837e432a24fc3bf24c5034e79981e501a6127c54a8a4f09d62a444e58a990c924bb4509939510121b3433c8345130d127e24f8f3303ca034c976936b0ab6491c96f927714a2285427590baa5bf4bb45258ac92725491e0f29247152e1a5c3698a8f1e424c4c40f83bf25be2a229b5ca4114b629849b58a5ca72f152c4f753958c921a8c35b52df87620ebc3228cfb0d221a2c30c92df0b29178630d85e0a6cf135c24d5289881e3bca799c0d31e66291453c8a7514f629dc32484eb26ce298a799d28901a63cca944c0d3093e4e54944855b272e11ec9b08a9709d64db453753978ab6294493b8a4ca693073c9a45289893e4a24520539594b6292c549855b0d2e2a3c9c9c4eb1ded4e4619e82b09f83098c36287391f814e26137937c8d7f1afc3b0841ca1771a7477b50b99e2a3f0a0ead0bb21721acc40387ef0d6e18a43f1401783aa1c6400b528988f64a229bac2150432041c05f537189d64da2892c5bf22494d8623d90baa6b315748cf5145a28a1ac29a0c6a30d712bee2b18afaa5fb0d149ab52af86be0eb23a6c6a30e994a7e2ac8aa2a48f1a3c2e2932ea33f23bc2ac88f881a7034c0f292fd1e1246068c0859e9e13036c784518189a2122425a4eed89ae167a641c097013a034406f918095e3491c578939281c74e0c1d640d381a613c49638097016a038c8d5849f1dda44342b886ad27120194035888310fa222c436846d09c24d82069c4f10b2e127c2b692c7012e02d407180d3268244349c191ed253e0ecc1d68be5041e083488c83e31906467c46988d724ee2362069c0d327213bb627892c7012e02d40718eed2356095c9ac86ad27124dc40328067255e12d49ca83e326ea0eb29cac1cb0386119410785dd0d1e4cba9c4d2c71dda025c05a937127114e4e58f855115f12b1634b869d0d322b129c8c0e5255e49d628184b481c749d407182df27113bb634686910a4a178c0f08eeca6834d04278c0330042170c2785341893e15b49638097016a02bc9ac9341096a140c07280eb01d24e249c19275005e17141d683b3030217742f183e3041e3dcc0e45341a58e4d6405a8097255e12849c4938301d603a4017927503020eb41d983e3041e47640e4533b89d613bc516529fa53e158c2a88a6ca53f28f4939c553146149a653c855314c5437686e8f0ea48329a44698a0f0a223c0a8e5c5490a7605347558a6d0aaa235a8d1c5b70c8e18c28cfca6b11aa468c50851758a664cec29c449fa6ee127a543c4e92481127e5438151093e1a3c1af84f0893f2a1c0a6849f1e663aac0a89175077e0ebc1d680991fa2178c2e2929f01c60ba28bacf3324e61fbc3f687a11d4a49a48ba926d14f629448cf8a6ea2eb29ac7d18a969d57159c2a988ca950f127c29c86911d56073c5434eaba65e085410c801f04b202fa543c53b150e14e428f86910d12141c2a4849f1e6649cc3f787f50fee472c3d086cd0f660efc8ba83af075a077467d935f07363aac27585ab0cf609041a083f29d57292c7558a449e2308bc10a4a878a721a44346849f150e3c4299fc32d252f04241a851cb8fda3a943f787a124d23aac5318fa314f53aae7878eab148545d65358f0f14ed3cce5488a79149e)) (q (ReplayFast.packedGroup 6 0xeca6f5d2b705cd36567958216987308f41d74c31986237ac62082fb1b3530c661882f305fe30e2618cc3105ee36529cfc4d10b3d2c360f18b0ca70f0cb4199863ca70b4ccc7e85377846605ea827c045209d4d66119812b02f14d1611a8f2aa15f00bc85752c9857e385a961c5c30bc54ace1db89cc97072e0c6458b73031631b2670c11d02dd23962ad88e497072e5c5c1819119c12e5e0c28187172d4a7e19b82eea51f18ac1675277880a1262934c393071e08e40bd52658d1a178a550c5631541495e5e18df7057e372a924c0d52709490619d82b29ddb3bb42ca4671867e19c2919c4db08751f866c18be71c3234743f08de09bcf387c6c48de717da1f846915221891a12d245cc3a1117148760bd838c9547148c0f18aa31b2f4d9c2ca4aa38b1e164424d81e31db12a86550855b15452e76355913d0d252d1e5a38b9d1b2e362a904c393239704bc349519f871e44f61ad913ca17b08ec0e54b47a17a2d1a89ec35d006944d626884fca21f0cf415948eb8ab6159c475510780c248ca87dd359273e467a85ec2c105762e92127c1df049e0852799cbc71bf62bee15f8dce8a6b3a7c01a81490a6915662ac855b15f53c26127823e99d702e425c4bb3978633ac6254b038d220e3a55ad29f15691566581855916612d1e6dc8d9717652d0e0ef8594824f049c09486928c5b1a5c3164b3f84aa4aca59dc0ad042d2cce27484ae961b148c2c84b0b8d322cea564ca4d09ce28ea3d2d265103d009e2e082dd0c7a190404e8f33161a0b742e086410c7a13645b88f090d22443404e84750c8a2b2424c802720ca0ec40e781dd01da0d34188809f041e14e458580d30b061e943d3878310162ccc59f90bf16b52cfe31686b696672c1c3148b1696172ccc5858b4716861a848834b0d85ba1704320863d09b22dc4784868b013a02e493391b5091e4e0c75f92090c36140c25e4ac995920b742e086410c7a136404e84750932009c16e910d16e241941d881dd01da1994562834d06221abc3f787a1013e073c3228581158a1abc3f787a10f022cfc5c08b0c967f42fc5c08b3ea0cb0f448324ac985ba1704320863d013a2b24799cb7103ca44d41d88b19a43a418a564cac905ba1704320863d09b211d457891ab1e662c627dbc1dd07613cce8868ac520520ec40e786b10fde1e842c04f09813a0ecc1d681dd03ca0f44076802709323ade1f391b496e302b41a78310959315242e082dd0c7a190426c8ac90d2214ca564c3b3075a07941f391b50622126410791ea94ff192477c48fd8b62470a31ac2c90c6921e60f285948c6b11d431a48758b6218ba3e5c64922863c7a17ec41505f91e663dc928e8c5b1a843518aba8c531a84288913d0d6d0bf62098aee83ab10448d440d38a16144458f401781a6005c53f80d30f320d4c34882fd002e3c240ea86290a92154c2b38535029a23f2314ca71150a299434b86b30a221fbc3f687a10f921f8c75286291d35075600b80d30f321a4478482fd150a1a14538835314ae2994284869703a918a63168629221d1e66069879926ee0bf400b87cb0aa629923e5ca7114ca1a6c2888f3315091b4e2a986d28f33005c069879905fa1a145428a710d2e295c53285091e651e66069801703ca0ebc1df8a8514ae43ec53246d38ace23f2342c55b0aa62c6a17ec0d31506005e3698691002e1e6400b86850da62a4417e8a7506b2283c34e8a692482053412b90bd0429005e34287cb002e156c52d42fd8da61a4478440178da60d643e5868515920d4c0fc839d10ee21cc5498a5b05fa29d428592490fde1fb43c787a10fc643a4752852d229a16cc2da84191e42047c113801685fb1b4c3428a5b0f960d64549887510f21a440f2859516e24ed452582fd24912dc61b093a524423c7a3e3c35914211e662a485328d0b1b4c3488f090f3216c41ac8353249e1a144e089bf136a472c2888b708d0b1b4c3488f090d0a0d643cc85b106a6495c8e587c724ee4e1c5088fb71d6d1f1e9278a6f142a144496487c7029a095c3d19344a4af493c93492c312f91a1636986911e121e641ac8353273a4f0c92785b125864f344c482f9249e4e1c52e8a1114d63adc0e7850b04ae0854342813724ad4f3653d82f914ed1e66369835306b216c43e586911e12284c53686a914f214443f187c70f321e8c7818f0f11ae3ede0e7814d1f6d34ee2e48d3aa79707941d75325a4ca4dca799d2930d651b4e79991cb0da50be632482f8a397472c9ce4bb58aa629ba369c6d31e664c945da53c98a164a4e3f787ed0f423a94949857e976b07e41ce8a69152649040c182571e3e2ed43f78a5b0f4205349a2d3bb1e1d2ed62888f1f0fde1fdc3c787a121d21ecc2968f0f0832169c08f8141176a40b2920ca690d361acc53487ef0fda1e843cb8f0f268a4902992d3251e664f0e4e6927713914e1e8768a6aa64b3ccc992869724ee4b0c4c24eb794d623542888eb6a64b16c47998989050a3aba987d0ed14dd4b2653788d9259214449e152c3850a4f1291dc5b1261d42f60e790bc9d5f48ec2eb46d39e663abc9bb926914f629d4369937314ed1b4e531869b0da53abe7998eaf25862c649c38a75264a44349768cfb03ba4d7c3558a730cae2e02992ca7516321a5c50486d3272a29da961cf331d5e079499283ae900f3e8c9618806a64b4c949cec5532496) (q (ReplayFast.packedGroup 6 0x229e2b3855b117d22964f4855d118522863279190913b13a420885d58cea1eec2ea489b894a19d244cc6ab0b8e1842449c25311230f5c1f9488b892e163a441d2631f12440a238c60b08e121f61cc825707e51f062d887a90f8250042eb486da52218ba432c4b321e121862a790e690bf17ac71c48538636399a426c2e305aa005a424c22b03dd20ee0819008905f083c0f846f180ba1bc2415c2790569209e01d811f03f603e40eb93db00ed208e7c584411f8600cc1be82b49043130c29e91f4903b0ffc77291310b8e110240dc09b066a03b240bc4c707f6109a408c455095241da37dc12b0c2d16a601d86fa8a270fdc2238529083509a68f890a90fd507462338111226906c631b925081cb06440c58c6881c3170431e405b81f601e200cc82f00d601a403380190a92220c43092390fda3a944458fa317020efc322805b10920e5c347861910fa21b202dc0e501c2167c00c888310c2222c02d854924721fb475281b103a1016e2a492390fda3a947d18b810656214c40887f70f661e5c3f7878f0d3601a4032805b030615ac42f850922023bc4a0585a50a8a150c28a82210202130c7c08f670db25054a0841d180d2209c7d141c98b8e43320d8c3650735006607280e10b3e019c0328019036207240e888a51042155465741d180ce01940e481d1103a159c65741d18aa6391a0d8c01901ca03842cf806b00d2019c0d881d10d2e144c78f87ed1d4a16a47d18b851cfa377c68d8c6f1bba0c9c29f9417023a08a40c3816d04d241223d5cf45055116a60e881b10a26006407280e10b3e09ac035806900ce019473e8ddf1a362f946668b811002505c265842d023a08a40c387731dba05ba289c1d10aa621820e8c1b10032019c0328513114a15542a58821114222640e290eb048222a43d583bf102e16a43d687a11e1e073c9b2853710561a440e883af1125205e0358065281d1eae03580651f46202c3d9940f0b51144e0d8801901ca03842cf88a500d601a4033806500b61a845c28e7d1bbe346c6378817007614fc0c3811d104207141208513114243ac45485a70f5a1eac3d08ea504d23a6c7878fa307f6411c7e245138a7e1a842d387ad0f561e3c75282691de23e8c1fb9047212106c600c806700ca06c40e28241115e09ac44d88a700d601942a992390fee1ecc92f41b1914e019c03288230aaa0fbc5c14019911604dc07280e10b3e01a403380230032009440d815b02b207e40c1883b170a144c6ef8d1b1c8e06c41358d8101f221346ee8327247e41fc70b8db105160bc418587fb18c5213640090f9114120ee0118019103605640ad889d01ca03842cf806700ca496c452883b04ae22441cc81ca9037206c4304827a826373240dcddb01ca03842cf8b850d4201a4033888310ca154c2888ddf1a365054424884d104e053440d818b1f49213643280e1004607e40f88d3d03a24bb44264ddb81ca03842cf806b00d2019c01180190a36164443086a1170a220c2a98e7d1bbe346c29f941510924b246ed8152a593019c68d8f0d0416206c0c58d80a4bf503c2d54515823a14542a2521799fe485c5e2520f88ea18ea72cc511252520ee0328be500d2377c6ee8e47100239641ef92c91075377603480671bbe0da468d4ddb81c2019c03280230732376c1e781ef04ae05340e14ddb80d2019c92f4dd783a23c3a688c14d264133b61aa836c975f14242a1482f910621842a980e501c201ac034806700ca167c4458baf1a222f6c6ed8ced1036483c0c58d77105e0fac15f8e1299db01a40358ddb00ce34444008e3706d20e644244baf90c2222c07280e10b3e220c2a980692832377c6f28f1f17021fdc26587b319da060c0348065175e214ca038465073237746eb86ad01fa179c6c64ced80d2019c07280e10b3e33b40328baf1036062c2d354198d2a505c43686ab10925054284853f2832217aa0dc645170150660338d1b10922004a0988530ad60e6aa0bc5eb170150564008369235b46b491c541380ce0da467f4f9581f209347ca8076a82342645d7540f89c211b2737c4491cdd50362b5853290fb4a2c43e540b8ab63e92a04cea52515501e0348dcca80b15ac87a4b9b830e06145cd4bbf974a17ac5df540386b24322a00d3b705020b2418750e79e3e439c3f74b939726178a9ffd0cd05ba4c9a289c5130a9622829fec60b221d446e18f911aa3ff06148ff53fb817212ea954c637255135ce11e8d72814b03d4052419b8246066a7b3c05f1ecd428611190a0a44b017c91253f98bd63dec20551ff8442338284cc453007e01da3f2c18b23fe113476e87e50026000c84c53f780a23c729fac34f069a03b29f9c04f01094fc63228674a7df04547ce515f8666457a57ac55b0ac62bd2657ccaf1786061c67e53ed862a0c4c1a682eea7d70c141ef83b0a4f702b493d53e981ce03a433653e78c7a3acc30c53e5a70e0d429f1c097013a12ea9f0c6890d1604d29efc105017d36562e185dc84ab035412a8d9496f706440c28b7aa7bb1a3c3438390a7b71c5436b4ab58d561852550caa115694f6628d851f1e554f5e2e282870bbd4a9e95382eea7ab08ac79553d38436085c0929138a7a30d7479553cf806a07849c74bb39786368c5d982bd1b9536a604c8f2b01c200d2585cda916154f361bf8692a787158c4ba53b58a3a14e295bc0990136) (ReplayFast.packedGroup 6 0x53061bb8bfca463024c91854bf812602545fc8c05099a44caa16c2a71ed23d54000942ca97b3dcc60654bb85760afc6068bf516ba52e47b98c06a9733034a568b5d17fa461480b94b7981252d62d18bf2a96717ac26587710e5210a400a840aa9633024a57c1c117f952b60818329057e11348ed54ab8b163b92a54c65f0946189c24d48518002003442854a78bf23032a52c3e117f91cb65f7913f0e59528e3aa8bff044e30dc5f8549f8986527c3e787712943526c214549f89ae0274034821d063e19cc261865f0c4e527c21487710f1620ec2519367186e00c45f88227043e08945ff8bf317de0cec1c380ed04b605e2a4fc3f51da6162c5f88227043e2ffc1f48bf2a93b523c5fe549b87ee3002a4cd17b17f1525e11c949582fe2ff4a49c1a9035a2d742278c08a91f523c5f9903102562fc4113949187c22ffaa47c21f22322fc2854c3df17fd3dee1f58bf28e573034a4784431802118c2348c03215217ac1fb8f7b0e55523e0879467a91a022a395cc01021e024c19480610bd61ffc26583f706ca402c5f98bfd0e5606a45ff808b088611a42149467180d52360d48bfca46b17ac1fb84cb085d46160e08ee8a1f717dc8c24bdf815a086a5e8cbdf246a2f425efc44508922f7a63bd0fb11d7158c47548b58b463502459c8b30ab622d260ccc1918ed2e3e6ad8b8f031e336a560cea115813e464fe855b13d5319e0c78195032e319a453c0f91f21229645388a4a91722f4488813d1379474628891d0998f522c66384a9180d522e25584a51809404e07e901317094ff626e93fd0c1600cc2205489823a3d9aa37c09328dd3f1e0788fc682b7014c0ad5487894a2e1431587890ef612025c2c4a517091cf639e84f4a90b45ec8bb8312a9073dac9128013084d52066d28dcf057a2f1aa3fc3b3046a0eb2984d309126551f6a3b8bb0a8f70a045e554798b3a519407654778382421aa3ac11127e52f56226844517a94fae08781c10115465604c93eb232951ce27585aaa8e314242a7852ca3a311ec8e8857ca8df0c8c7b3546da3320a2a830c68b0d1e183a693d0610c7d31ee6408c230402349a610c201184122b64568c7aa0cf026c04c9066a8d7027404d8640a8cb027404c94650b2551a63b88428a8cf1ddc695546581be036c2cf54638c924bf2a30c03300620d8aa2fc0310a422dee2ca8b7b0b1d51761838331076608d4076545b84ae05348855459a8b20b640715459806a07b49c75457891a12eaa2ac5c100620b741b090cd20ae0ecc26c81ed0931514e04d809d20ad514616e8bcb289f0c4c08480bca89b171414385e2a12f02e428693fb25aa425c96393b51b2a05342328574a12f14349fd84cd0172425c0f2922f042d512e8bd8bbd0c79512624584b4a88f0cfc31e544589b240a2478c4eb11e150fea1f8a5ea887122c31d544194d613bc518543f882a293aa1ec58b1d9550ee14289bca873079497654378c8a4332a1ad005102d50ce259810b099a13faa18c2dd221950be37191f0a85b1b5403a542b8eda1d82670c22919c150a607e9098a4bb49745904af3a4ba2bca47ac56711e9144e0248512a84f1aac1cb54258b8e18f2147c2dd05ca0a3a9d6c6a7275946de6e78d0106d2388a8a2c5b70c8e451244dc647113646daa11c47521451f061a087c0a84310142c384a0a413049c01a51cd871e0e4c11c920902f5351e2ca8d470b1d43a687490d8a2bf1a4c30c827906760e041584fa7852a3e9a6dfc10d04b9367626f915e99db12448e646d187821a7467686d11f59364626f84d7214530e611b8c3899db0a746764bb19b222ec45d14d919b220afc15e8d9c9b2336441608dbea83f44d41608366a83b1a6c77b51e987f212048f4841ca7bf01349ef53238c3e38728e3d1c70abe4c8aa0cc6490c61505697b83b2a80f015c773815303da0eba60cd415280e3062a0bc64f0d3e3be29f7c09b06724fbaa0ac2031831305e10181fb182d504e246840896071a24581541184da0e1c89751db8996476a8ffc53d23fd4fe607880789a57088c08086f6984f0ce4177479f9b4a37ec15d8dce8cff3a943cf867f0d6d306e60d820103f6309a60dcc1b040634aa63dcc7b180531ce6398bf698eb07f463a4c7f98f207f46424c7b990e07f463d4c7398e607f463f4c2598022fdc60184cb04c20fdc22393f8983330940fd8c18a81f111c2948940a80f08046945401850a2a0a9add35b0cf544d601e9134a7b700f403b5377867e19b290cd219032e062c67e437d856e0acc1be8278a64300bc0a9416f824205ba964c12702a54a4633282e10c7949be11a83a92115497e110818b1f29496e13a85fb0565494613d8efea32317d43495135858201d2898c3fb098e10a2878c03900ed2dee11b81ee96db08ec0bf40e581ca2dec5b650e7870e0dec1f950a9898a132c62b46eb8ed61baa843c111210d41fe02885dd052141de08884690a06476427d84cd09753e1e7c3830704fd412613a83350561411e82d805101ae3d4a804c12b26ed3b8e0278ee29f17013c0ac4f8989aa0ffc2204e67a16610a46eec00f002a3f226edcbbd22ee178a6c0c4c50b490dc602f806106e134f6248859498df194c35b4c69824605f2631c33d056d2e1626084f4900f154c40348c38a12153c937852c917f1a6432b86b6915f1a342c88595080e4d9a454c4d70931))))) (q (q (q (ReplayFast.packedGroup 6 0x208e605823d0462208aa99cb5d17fa0b045fd83eb07be208e4118bf2aa63039ca97d50b056510ae2158c00917322e4a95cbff047a302a45ccb5d04da549413a8bf904ee0efca958bf304562fc41da88b8aa5709d45fc8b5d04da54945fa803d01f201d436e8747294337c4a50552597ea0b04a50cc0d2a4a2fea2b9d5290ae6402ea968bf28ae7060c073818b17de2ff42b98bf71fbb0dec805457381d2060ca958c0d03162fbc2b98c0301f2087402e823917fe0cac1198bf101223e043b88fdd0aea110ca50457388be10e42b984010a713f762f385eb1fba300aa96c231181554aea939529981608ec89f5527899613142648c03180e3014a82c4591da93d7e1b2904917f20c9404980e7056209b45fa801f056e087406a8bfd1ebe3d4c04394d50382110c6018c09099614f4a4181012a0a301a7afcb5d1ebe303426586011805208e5ae80e710460d9482d8bfd17ea0b041f68bfa904730345ae80f917fe03a4a908bf505822fec5fe9525181e548c60186011045549606a85fb20da45ec1895523843a0cac2658c0b046e2fc489680911ecd54866068b5d01f2039c8f191711806179c2fd8c0f0996547e6c68c00aa3b3f3c5f85519a092024c5fc416986ca0ac2012c27517f2024c1368bf517de546419d8c0b047a097c2f3806d233e303c26580252a3a30140b48c072276045c5f98bfb05823d7aa8ec2ad04ea09dc19d823d2492162c69b54218c7a5082012cbf517de14f46048c0b04be00ac012801f01da134426b8c07180a05a45ae94af1ea505a61fd8063007a3fa47cb876f02d21b0a8cfd50b04ea2fe41368bf50056009460584df20c608f49ed922f233e0462a8cc27517f209b45fa802b004a0c9460794cb20c6302aa8bc4dd0881532e1928c0f06322feca8593daa2a708e40c05017863a0cac5fd8c0f022e134c7f94589a0922fe21c5cbbd09860cbc07e844d071653b480b438b80c61b5436c876d0852179c8bd82b3056e2fe40178277070e0e2c3498bff29f608741138c0b17e216249578f2aa02f113407e84c300c60cbca688077030640245f880911f1e179c2fd8429181e1dc4805838717fe0cac1138f80a0170ac4017817c9f1f0cbc8bb82b729e22fd2765c4c107f21202763c56f17e611aca70456f981a3e3c60194cf18a230242b784c31816301c23490368adf30047638bf71d96303c92d856f23ea405c3ba8bef1e8a402c0d1836522a6532c5fa4f8f88c63e3aa65c26105420aeca674f8f821a532a384c22900be0da43848f811f1e1ca400882a88e13002c0068708a50319cc9404969861a0bcc1608968aa2708841118bef070e2ffa8e5c12d23954f6e08b8c072a2e03bc0878b5d02262fcca898bf701ae4f6c601951905654f6e0898bf3021e2d740c582210126017408b8c0701de11349ed8c0b0daa1b643da94fb064a2ffca8dc755181d546601980d90881545e26084c32a2b30147c48c02aa27062c11082bd244e42a68548bfcaa23060c0c5950f82f22fbaa0fc31905e6507aa86d4c11d3a542e2fd8c0ca08308f431b9040aa1353645fd550797fa3d6c5fa5235a46a3002a82c4691819540e032810f01d953e603694f8aa030e74a7fc1f903dd53ee04983231f013d2e7a594f329f653f60d28bfca9e706b45fe4f4b83563d2a8cfc4d30b3d3d2e0d1919f1e96301a8cfc1a900ce130c26084c518063014607809d07fe3e2476a94f30d56182c03f919ea9f712fc0e6837f06ea3d2c6038c0d098613146018c0f0bf23f0a7a5cf4b022253e61cc81cc9e9705dc033818306ca3024a468b5d039a0dec1bf837517ee3d2c601840329ef4134a7ac45b18193d2e06380cd097e113c26384cb180a303c04e80ed06720ccc5fc8bfb04ce0afc1508f4b00f53aee1ff8ebaa9e712fc04e84c3098a300c6058c0f07fe10e40409062a9e30af45fe837b17ed53be0d38fd8a9db00fc60054eb845253a65fe837b17dd539e10e8221043e2fbc5f881ab025605eaa6fd4e729be2feaa73c5a3181211ac9f58bfca9bf537c60554e58cde303aa6fd4df0442087c5f78bf1291a4022a71d4af1dd1537e92d8063012a130408086ef0ef65384a5794dea9c3168c60454df88d6022c60080d501b21b2469c5305a22e179c3009304a4b70c5c18c831b063e2fe45fb925b181d53760d58c08a9b72fec1608103063e19cc8bd834905e62fe2a6cc3df17f95356a6a801f29af021c2318c0ca9ab007c01994c9021a044460494b5180d532623094c78872036404350179d8e2fdc18d810d18a230246008bfd0376405c0458bf508d2098415d8c0710421dd47a282a129230da4a484ec79d96303c19e85fb0566007c7634ecba99a2feca64810d1ea604346008ecb09960194010805117ea531c5fb8c5101163024221846923ea301c3b787710ce6040c39b878b09ea128c6638c0b0462135c9b3881b0c4e447c5fc54c7857648d42f587751e8a47ca806c46901153b2e765853d298e30222b7d4d30ade3b2e5f7822d201915be29e8c09181606f42358ecb21ca15baa69c4df1815534607e8078a99f2feca66c3eb17f9532e04594c983762ff2763cec717f9531e6288c0ca98b1114600517385e60aec1a447cfa9722fdc13681030f9e1dc43b184cb00c6526c2f3917b22e22fe419d917317fe08a45f782b529870dec5fe549ba9361f72900d201010d) (ReplayFast.packedGroup 6 0x30342358622984b3094a58480388d2200c6054f9d86663e728cfc2bb297a2fd28a3c3f70996111c2f384290eee1b7c01f909117e6451c5fb94cd29762fea8a3c03f07ee132c22385e708521ddc36f877100c615248a38bfb01f60b0403b8bf5227e3d6c1bd8bff2092523ca7d8bf8a28f111c01f8f7b212303e40cb80769eff11147bf4fc5864a4a3a729c5eb171745ec5fb480382223b0a2b9d225084d138e8298021181a3b1401087e917f615bc5f983ff180a025460384c129c215bc5f980ff29ce4c14a718bf487d7301c1e6c56f296d0a6e7a28dd884ef087413b8bf7079a301c14f829b181608ec11e823717de2ffc5f8912d064e0da404883eb09c63d9a1f5c3eb16ba0a6c2218803180603a406a8183171602121f5c29b079a301c2298c0085370f34603829f04ee2fdc605823b047a08dc1188bef17fe2fc45f9836905362d740c58fcf061b3b7436d882285370f34603829b098230144018c03061a30242308ed4861b0f346038c0b046252d214dd52b079a301c14f829b0ae62d741868bf31f8a09dc5fb8061079a301c14f83eb043a0c9c7c087291006300c1b482a9002254cc7b3818d18110fae04883ea8ae70c345f983cd180e0a7c13b8bf70ae60244000800b17e208cc11a8bef17fe062c72990908ae7303413b8bf70ae60c9ca9545739006300c2b98c0f0bf230041e68c07053e09dc5fb8061043a3e0436c90992a52117c3114573879a301c14f827717ee018410e85730652259e7c086d910474264600430d879a301c14f829b04ee2fdc10e856f045608bc5ae8bf117fe024419386ed057e533a14fc0fd0202208a14dc5e71006300c1e68c0705362d742b78bf3053e1184a70429f9006300c074843e8537179c4018c03079a301c13b8bf700c20874074829b12ce10ec87783f5180a300404a9147007e3e043b2841d181a174c312429b84ee2fdc193829f05362ffc8cf94a10619259ea918c012a520f34603827717ee018410e803f2132259c36a829d0e061ed4048800b17e205b41198beeaa47200c601952188be3032a78c077000e10a282ec44520b9200e4018fc4a9cb179ca724803879a301c261827717ee08744018c092a5a2fcc0808c0b047a08dc5ff8bf1225a0c9c1b480911ece060c0c58b5d29e254762358c0ca9e303540454803879a301c261827717ee14f4a788bf30ade08ac1178b5d17e22ffc07e8802a9e354e41e6cc0d079a2d74a6ac4692015480e0d4808a879b54ac1e68fc597de08ec605465d8a06119460443cd981a03a406a83cd269e54a21e6c27717ee0f347e283eb97e208dc60543cd84ee2fdc1b48327043a03a4073870b1dba1d6c7a294d5057a0afc5fa8bfb17fa480c1f5830517e62fe41e680f90126099c6ec865d0bce3afc60754d584ee2fdc1b4821d01ce489c48b8f4101f62fd45fc8bfb060a480aa50cf4d00f5467e117823917e6062c5f7500b81d23f7606a850292cf54a413b8bf700c208747ae809117e208cc11a89669ebf09ec1774df1a9da01e24b3c72d17fd243607f80fb10472fcc2b78b5c861b08bc11c823517e654745f7427784ee0c345ae94c312190c3613b80e7061a060c7ee8bfc861b53b413b822d17e603e41198bf104722ffc41180d501ce01d436a86dd0e6a1d1c18682b12092097c1368bf917ea37c41668bfb05e20d42186d4c304ef208c5f78277181e259c5ae830d0ae63d7c805496797de03542b78bf3181a548c4b3516da9822ffa4b3c90d04ee303c5f7896729e2300a4b3c0e729aa22e630082b2861b09dc6078bef104608740738b5d0ae6402c07c919f181254ec8b68edd0db601ec03a844f007a303460191e317e909dea9880d5003e09dc7a994af2a4909de13b8b5d17de09040c5919f038a22e213bc26d04ea2fe413b882317e608ac1178bf1076a2ffc5fe83a107d62fe45fa8bfb061a0bcc4b3519f96ba208c07c818b2a42303ca98826d04ea2fd45fc803d00ea1b743a3919f29422ffaa90cb5d0316549ca9e803d2a422fd2a9ec18b10463d7c07c821d2a7a01d40059178aa7b15cc02e8823043a03e47af8feb1eba2fc4195823517fd54ee5ae882301ce3024a94853d1816300c11b823127fa2fc45f98c0d181e03e48f18f5f1fd600f45fa553381d203542308b8b010d5496486856f29930e640e3490d8ade2fcc41180e70562412413b8bf9181608f411b8bff17e2084c1da83a103fe2432411c0d501ce53245f79525104654cc158801f291b52347a95533a99253a2a92d4c917de035407381832a4a2d747a9801f29860ac2a92d4c917de039c2b98c0f17fa54941bd905aa9935324a998b5d1046062c80555378e1a1ddc21654c981aa039c158801f04da53240c18f5316ba15cca928c0ea993039c1588033003e0354411856f010e2fcca9b94c908ba3024a9cc5a3180d54de07382b72a16300c07382b1003e0354411808720922fe4049821d181e132c1928c0d088615bc5f9846b08d23024603853d0202520aa99d5330ade2fcc06a8c0d0bf618046078c0329e2548e0c1818d011611ac60454f181aa0d942b78bf32a46301c23494f10115548e08095232a5554d602882910b7e41faa99c0d501ce0acc15b801f1ea653c61cc8bfc9047039c5ae882322e20adc5fa94f12a662fba411cc0d16ba179c2fd8601181e300c265882317de08b45f980f92a3d)) (q (ReplayFast.packedGroup 6 0x1b5436e87350eae1c4c3da874706960f2c16981d9098e444238cc28f00e2303c19e8bf70e320ce45fc801d01ae0ccc5fd872b1e820d9413b817e91cf06a47a9472b857e52345ae4719851e01c4607833d17ee01840958bf1067e2ffc19c8bf90742099c1998bfb121a0b3407580911dfe046c01887270e521cdc38a8f8105a6076426386271ccd1bb60388c0f025e04b4a5a4071859a0a3c0958bf1012204bc0968eff0dda2fec196832f17f22fdc76d80710e562d745fe8c0d0e3217cc601471997ee018426586ef034b03e47bd40719db61c9c14786ed17f60cbc5fb806102562fc41988bff065a2fe41d08267025a0ed416680911dfe1c643778f4f180617ac205872b17fa2d7407c807117e606944734f4f851e1bb45fd832f17ee0184166812b17e2024477f8edb0e321bbc14f8c0701d600c4a7a843a9db704ac5f8828f0dda2fec1988bff065a2fe41d0832f17ee099c16680eb1dfe046c01887370e2a0b4c0ec86270c56399e2bc84a118091bb63768bf7005e04b40978c0d17fa0dec15a85ff23211bb614780d7003a1bb415f94bb16ba535c6014d09921a17ac3a98bf5297252f460346ed80621bb426284cb180e53dc60146ed852a018448682cd051e03ac0958bf1012204bc0968eff0062007437a87471e8a399c5ff86ed16ba15bc5f98f4f0ce630346038f7308d234245fa8edb18491bb6166806102562fc40488eff1f020a3c075803104ee1bb460185eb29663da41b294948ddb110421c85e708861bb2733c0eb066e2fe4133840b20810b3614780eb01ae04ac5f8812f025a3bfc01880230052031410f822718162fcc5ff90630ade458c19d8c0f16ba2fec5fb82bf1cce300c8ed94ad0886140c603428f825e04b401882cd051e41066018e67888217cc606428fa91e303ca508029004609dc16680ed01de0a3c5ff904117ee04ac5f88eff0bd6132ca4b8bf3043e399aa4bc0ef0ade44eca6291db16b9399e0488f691cce0d94a4b54a1859a0a3c5ff904117ee04bc0968031181a52846018edb08c63fa2a50c28f17fe41045fb948f296e303aa47c2cd181a04bc09690fb0cdd3fa65ae82bf2a110b367f4829f05993fa61478bff1fd22ff41bc948e9fd312fc1478bff20822fdc030812b17e2024477f801d0dea3e047a2877129a6303c7f484d5099a300c60385eb2942005420594b7a9765422a50c4bf01b210a43ee844308962d74a6e80849fd304ac5f880911dfe12fc8208bf700c2534c6078f810ee203641478bff003a301460584db09a2300c60385eb07f63fa42148b5d0886525c0ba8084851f0a3ca69828f025e04b4a5094b5a1f63032a50c66f051d47e62c884a0851f008c0148277051e41ee077829f01da0b3660384d118150a3e60782cd18161c64018907b18062ff48208bf70bd601840958bf101223bfc1138f810db21dc41478b6d030606a4a4994f116b90a3e8208bf70bd601840958bf101223bfc11386f51e8a0efc097812d003a00bc1b2837f1bb20aa47b4869317f20984a5d91f917ea2fec2e0828f22ad1c6626584c92a290b3660782770bce1c64355817f059a302c6c8cd910e7709dc2cf42cd82562fc411383bf20822fdc030812d1dfe00bca4c8bf904ce0e8439d82cd05a62ff4178862b035230145ae94a124620af48578bf48e33303c0958bf1044e0efc8208bf700c20244097812d1dfe046c018802f0d26171ca4c8bf904ce0e8439d82d30c563014a5080cf0e3207642bc8ed3181552860188023005209dc25f84c50996126c6038c03256a413239dc0911dfe046c39d87370e321bbc0ec84cb099215e46018ee5180952661d782eea083530c82054698bea30328b6c02f0565410601782b09dff3bfc18b802f05623bfc8208c0f065645b2820ceff062e00bca974eff862e2fdc1948c0f28d219b45fb832117f20c9c5ff8eff075251a41948c0f04ee302c82085230b413bfe5fb831b17f609dc014831728d20c9c5ff802301da0c845fc802f069e3bfaa34cbf706525086a698c0ea7fb0f7c5fd43e187c22fca9edc03308824f3626d8c0aa46f045c28150a986d242a23f3c4c5099613246038c03180a02743f3517784521b6402f829f29f62fe436a800b0f6a0c9c5fb950b22f53e3e114805f053e062c41186d50db21db4381816d0016004c7298c0f27fa300c26187dd29f6179ca4c4823853e208a003c22900be0a7c0008007000600f40b68bf50e1a1c1c8bb87770bce1f74601860b181e394e262832b1f012ef626585eb0851016e15f805a8cd3179c729438b9802300c1fb84c300c60274221829f04ee135c7c78c0f299a2fcc1c58065021e540c7f98ff706622fdc5fc8bff0bd6088ca3494fa8717027426b8f8f181e53345f98c031802110c270827716ba11bc1c585e70bd62fdc8bb832f1fe62ef45fa805922f63fb41598bf9005e4f6ca10866917dd0e2e1fb84c300c60a7c6c684290306062c3bb8bfd17de0e2c5b6900917ee0de45f8832917fe02446954f8f89ae300c600844309c209dc199950308de3e3ca668bf29f1f09dc26b83332a062d74261829f1f1e179c6c6818303162fbc0338fd916da0074018812f0be22e727c7c03f07ee130c031829f1bde1d545fc8bff0126088c19186f11f021bbc36c90990306062c5f78f8f1fb22fdc08d9236a60b0d7409793cca51f15bca5a52258bce) (q (ReplayFast.packedGroup 6 0x30dc6024023826a2fc40388bef1dfe046c011802904ee302c037807302e6303c38a84df01da016c603913b203e04445f98bfb16ba062c2de405b80b60a3c5f9405b852601cc0b98c0f0e2a302c6ee806f20f62fdc3958c0300e22fbc02f8eff004600a42b78d9d298a2d745fd903d05321dd43bb8f450dbe016c0b1807a85331cac601907b17ee5314014802302e6303c6058d9d17f60a4c2b78b5d10a6179c0388bef1dfe017c03780731bba1c5481e881729463012149c173181e41ec5fb8c0b004600a41478bf30ade36745ae82bf17f50a3e0398173181e1c546058ddd00de1cac601807117de3bfc08d801d04421f947b58d0916b905ce60580731bba01bc09a8bf10e56300c0388bef1dfe046c00e8023005209dc0b98bfb203e301c1478bf304421f945ae9503021e135c7a98c05030602547b5428f80e6302c0b98bfb00de01c45f7907b17ee377477f872b180617ac3848d9082e71cac601907b17ee17ac60580731bba01bc0388bef1dfe008c01494bb081608845f9856f201e2d74a568c0680e701bc83d8bf70e56300c0388bef1dfe05cc0398c0f0bd61c245ff8331066e2fec5fc94bb1eee1cbc3bb923482e703ac037907b17ee302c3958c0300e22fbc08d80c5053e24346038bfb11ce0ccc1968173181e2fe438585eb053501ce037907b17ee01c45f78eff02360cfc19c8bff17f208a41b4900680df41ec5fb8c0b0e56300c13b806f053e24346ee8c0717f603ac4738333065a16646078bf90bd63764914909880df1cac601807117de41ec5fb8c0b004600a4037822104522fcc5ff856f20822d746078073201e301ca5683e517f501ce075922e80df41ec5fb872b180601bc5ff807306620cdc19f8bfb17f2303c04982670bd652ec8fe4073a13e01c45f7907b17ee2ff40378bff0e56300c29e8c09181601cc14993fd0ea60afc1478bf4852741ec5fb813517e201c45f7805f1dfe00bc9188fc917f209841d4911517ea455c1788f3f17f501ce2f385eb2a3501be3958c0300e22fbc29e8c0920f62fdc02f8eff02360da41499023181e1c547c086ef1ece1b64394818300e6108c2128c0d00de245c37690a917e901be0c1907b17ee01c45f7805f0236007414c86c300de1ffc5ae407380e22fbc77f811b1ece060c02f8f810e521dc483d8bf70e56300c7b482a9002a0984606842917ea01cc854cee916b9408e149907b17ee302c09a8bf10e56300c0388bef00be3bfc08d80230bd6427c7c08f671ed21dc4394818329760aa45fd801504c2407c2148bf5180e11348118b5ca13f302c09a8bf1004600a413b8095180a135c2c5924901d90a4e605813517e209dc0758293012a3e0c602429385262fec06b907b17ee01c45f7805f1dfe046c00e8f811ece1ca40c1909f181e0ce45fc8f41057e3d4c5ae509f8e56300c77f85eb29760a9a149d07b17ee1cac601807117de017c77f8333065a303c5fc85eb01260a4c6ec507b981641ec19a8bf9067a303c0498eff065e2fec486807117de017c19d8bff04521bdc3bf909901d609dc2cc5099826a2fc43958c030af2162c7708c04a0f704d45f88133006200740118029005e0ac415994691739410626f922e9f67135ca1e4f7b889230026eec023005209dc077829f01da13446034d9187ca2ffa38ac13517e200c40178093012a2fe438a8c049a13060c0c68c090fff5474044471589b218dc17781ed0941102e8598ddd085d0a3e5ae9185181904d609a8c0f04ee302c0b4c4df0b3d04d609a8bf700e22fbc11280910e56300c77f85eb099605a42058bfb121a34241478b5d06d23dec5ff440b82d203ac3958c03026a2fdc0388bef044a046c13b832d06622fe45ff83a106d21ffc60587270e2a1b240ec416982d21cac60184cb026a2fdc2f5807117de0894048805f1dfe1bd437b8f450eee0a3c6c88bfb297634242058b5d002a001421781671eb936460388bef026a2fdc854828f8e56300c265807117de089477f809100be1bdc3bb86f51e8a04d45fb85eb02363d9c7b482a9297600541308bfb08522fd422180731d822d720b4c023005209dc83d4135805e05a409a890d17562fea09ac1cf02d204d40178d91066a0cec5fc8bff051e41026c8c16922d904d63958c0300e2008c014802f04ee12fc2658c0f18160cf415c80ed06ba04d4291924882d300bc0b4833b034b5304158416980e2073c9f0802f181a05a414f890d180e2fec7d9880306ba0e440d28b5c82d32ffc60685fb181e05a43958c030996302c8208bf921320e746c89258a13301c45f78091044a3bfc02f909ea08301c45f78091044a3bfc02f86f50eb640ea0b4c72b1806303c265807117de0894048805f1dfe046c017827706ca05a45fd890d0562412437780eb17f21c541d081d90af216646054f7b86620cdc5fd8bf9121a0afc91844e389c6302a7a7d50917fd3b6e26294a7181d0b3625f82cc9ccf2ffc8998bf891cf01c45f78023005209dc808811717fe3fcc1b48bf68e77300484c8b5c8e574f3416647198a3e14e2376c6ed00f1016e15f805b0ddb001415042cd8e76302a0b4c32f005e05a2147c365056901c60188071181e1bb4147951718050a3e00e828f01ae01c4607833317f60cf45fb872b00c204ac5f8833f17fe0ce45fc83a104ce243416680911dfe046c5fe88e716ba1c640c1949300f6) (ReplayFast.packedGroup 6 0x1e437886d5044e088c09a8c0b17e22fcc7d98c048ae753d46014367807a0b04179836700f10ff660683fd1ffe300a1fec29f16ba3004224857306ee0cd45fc807106820ff47ba896917e90ff614f8b5d1802112401f857306ee0cf460784cb066a2fe4049833b17fe0c5c038829917e617fc1608bf517fa0ff40d245ff921a0a7c5ae94eb0de115ce1bb833d181e132c19a8bf901260cec5ff831700e2243414f8b5d0bce300401f83f7089242ac2f384cb121a0a7c5ae805d004609dc5fe8c010892451c2148c090ee204547c0822917dd0dde0348071121a0a7c5ae805d04ee0ddc6038f6f180a02542ff8c030ae6131c1fd82c100de2fd45fe8c0f22e23d6c82d837b063e179c5ff8bef04523e043b88f7b085117fe1bb8c0700d209dc26780ed005a3034300845b210515ce1bb8c0700d209dc23a8c0b09a2206c0768bf900de303c315806f0c7e20e21a5c31f0696191c27d84a309010dde6068071053e2d7413b83771806130c32e85e70bf617fc2fa8c0f063e19cc334857305822fd45fe87cf1eb6416c1bd865f17fe0dcc5f786270d2608a46058f97180a135c2c38fe48ae70a7c5ae94ed0ae519a614f8b5d0daa1db4a4d465d86ee300c0388341053e2d7413b917117ea00f416085730dba1d1ca6d9421239d0dde30083768c43412479a83128b7b0a6c5f94573889a53422b7c4e108a6331c80983f929a2191c36a87790901138ea888bf2885718ac27084c9007e114c66391e90ba618821e6c18302f109e613c82b2853f0a7c606438b885607ba14fc803180e138c607829f1806118c686802101124a3ca58429f89c6303c1c58bfb24b6200c603829f0ade2fcc1e68bef0442017c261800f181211ac2b981831dd230045fa84450b7a3e043b892250cd516f6049883717f20aec5fb85fb22f515ce4018c070ade2fcca6f8c050046302c2b9809117e2086c30b45738ade2fcc1e68bef1006301c14f838b17f6496c0078c0908d6130c110805f1f021dc42b9865d117616f47748bf705762fd232ec38b17f6496c1e68bef0ade2fcc4018c07053e003ca58457390065314603400f898608840c6844b0a7a15cc007948289c70e2c5fd8803180e15bc5f984e329c2300c4018c070cd22fdca5d865c8ae70634225857289c7118c27143eb88c6180488e843e87172ff41f58803180e15bc5f984631806537c605838b18090fae9f5880307d50f361e68c0708d20444a3343cd80460f340d58fd9181515ce110853d0ae519a6a5786688cd7130c2228ffa8cd311ac2b78bf329be30142618ba7011602242de8bfb01ae0364600801f00421dd43b8831f0ce6111415987630f1620ec2f394a88cbb300c32e8bf7297217ac5fa91f30e521d1488d465d981a11ac88d87450ee252bc2dec4c30116022406b8c01003e11141fb82b30bce10a2212cc0301b22fdc2128bf529a6303ca568b5d181a3b1c612808a884b52e4a104377a7b622e217ac27709b60ddc19782f5239d0dde26d8bfb06ee1102205c29f06760cd419e8bff17f2303c11480931ca50dde1bb8c0908ae0a7c01983f507fe300460284c122f6443c5fc8c0f0ce6521a1bbd521222d0a665fe840b17f60cbc1bb951301f20d94034837b05322fbc603842528de44b480f8c0a884b045c1978277097e1f9c7f9805b181d102e1bb951301f20d945fe8c0d06f62fbc20594ed00ee1094600440b8daa102c3ab842b873a4292212c4430892300c6058601222d102e01182770daa1b6c3ab87232076229ca7f8bf086ef062ca7442f59fda044c5f98117180e0a6e5fe829986ca0dec1bb8bef1f1e2ffa149c2bf0636243402e85e710a23b6c3da426b97de08a439641a58996302418f890d089e06945fc809304d62fdca5d91da84d730242278f5b1eea2ffc1bd8bef227e14f41149482834b0c7c48681a522f652ec5fb41ad8b82178a0d2c44f23b62e2a08ac1ad02f501be08a811116ba01bc5fd8c0d09a606945fb82bf0636243413585e70bf2300c1668f7b0d8109ae08a84d301ae19ba0d2c0d70bf619ba08ac4d3181a09dc1498c0d09a619746068bfd00de2fec0d2826b16ba0c6c030811517e6243426982770a92065c14c807b0dba1d1c600803f05360bd45ff842501da102c04c821f17e1109603381c51031102e269827701da52fc02d8f5c85eb065c81283bb1f990a6e19f833917fe2fe417a902484d73b14a3b8469004230249018c011a1a2fbc60184470a7a26720d2c4d304ee09ac5fb82bf233e2d7208ac4d304ee15bc08a8b5d034a0afc149cbf704d70cf42fd91ce834b102c6048115121a134c135829b17f21b5439a829317ee0cf40d2440b822a134c9a7429b8ade2d746f8829988aa3002149c0231eaa3d041b2903129222fba135c56f16ba0454269827701360ce49f7901d00d609ac5f78c030532302489f853d00f64014149429988ca4812149c817180a37bc2f3842a834b09dc03485fb103645c43358bf917ea189c88f4173865e069209ac3fb09921db421485eb17ee179c3bc8735004609dc09a8bf91dc218ac2bc817317f60cbc159825f05a60e741d0828f9e562fc20b9c73504ee447c5fa917126f2302a09ac3fb09921db4334842880e7045c7ce407197f601be1f68bfc80b7008c015801b005a02746028c0d098e300c2fc845b23cd008e3958c03026a2fc401184c71816)))) (q (q (ReplayFast.packedGroup 6 0x2d7415f82b117ed01e602d80ef053e2d74011827702c601d489d84e280d7002c0338bef17fe0a7c5ae82c100d62fdc1b4883480d75464005cbff00d62fdc0058c0080e305b47a69134801701c4005800106ca019c5f7822900b603bc14f8b5d00f22fec08b8113180e2fcc229818b22f201da03cc07101222fc404a8c0501262fe4005836500ce2fbc114805b053e2d74011827700f244ec5f9818b02da3eec38581f90eb60e2a03cc0790eda303413a805b01ae45ec45c81a480f30a7c5ae845300b603643c38c0d22f62ff42fd85f50d560dcc607869310761634251927680e30d940338bef0452016c07780d7053e2d7402e87b51f021b5438e87710e0e01e40388bfb1802058c1608c0d17ea478c8b881a59806179c335407980ce2fbc114805b01de0a7c5ae805d004609dc603913b022e2fcc5fd8fcf21422fc4a8088a680e3016c14f8b5d022616f2035c36500ce2fbc5ff822900b603bc14f8b5d00ba01ac91382bf17f6045c603806f92ce016c08b8c0700ce2fbc077829f16ba002c186816c80d70d940338bef17fe08a402d80ef053e2d740c58bf32276044c5fd82bf180200fc0b184530de21b540068f550541019e02d80671806008c13b818102f63d2c0c180d901ae01ac5fb806f0bd65392037c05b01de0a7ca8f8b5c80d7008c13b94c30301019e011827702f653cc0118277030205ec7a5818306ca016c07780d9053e2d740338c072276045c5f981cd17f60dec1bc837f06ea2fdc5ff8fc3057e0c6c11185e72859019e035806717f501ae14f8b5d004609dc0bd818100b6044ca7c4067853e1384011827702f6016c1a094fd0231016e0338c03279a019c601829f16ba01c403c8bf7057e074c02d8bef04522ffc13b822517e202640358c0b20c6303c0378c070ce644cc5fc831b121a069436a86dd1eaa1d1c7bb834922e6179c1788bf51e62110202dc06f180e016c0338c0300d601c403c8bf706360a7c5ae82bf004609dc0c08365034a1b547aa8f4105420a9c5fc80050bce026c7c480ed180a300419c856f181d06960378c07053e2d74038807917ee0afc0d241d380de301c02d8067180601ac038807917ee0c6c14f8b5d057e243413b81d317f2026c600803f08a6058c37886dd012a1d1c60284d501da0ce488d8c0e83a701bc603805b00e201e45fb831b053e2d7415f890d00ba024c7c086d9034b30040b1c03f08a65342037c06f00ce300c267806b053e2d74038807917ee0afc486827704d60a64149913317f2300401f81a50efa1b64394807502c63d020d2c26b00ce300c26781d30bce10ec1fa81a5180a303c13b806b05320a4c8998bf90c56016c24084a320890a3e1108bf283a706946028c0f00ce300c267827700d609ac14c829322662fe4315807917ee099c02d807106360a7c5ae82bf00463ddc39387370ef60b4c1ce84ff0946120c2bc81d3051d0a660d28c05012a019c60184cf00b601ac038807917ee0c6c14f8b5d057e243413b82f524620a6473342f580e201e45fb831b121a06946028095053e2d7402e805b0dee1dfc60790b10e86019c60184cf057e09ac2f3843b07ea0d2a14cc05b00e201e45fb831b053e2d7415f890d00ba008c13b8fc91ed200141b283691eba0f345f7429397fe088c605903717e509ae0338572834b019c14c8c0280b7069402d8c06834b302c038807917ee0c6c486829f16ba0afc0d2829304d62ffc0338c0300d613142608c0f180a0274831405b80ce300c02d8c0f0992301414cd4f51da9016e605807100f22fdc18d890d053e2d7415f81a5052609ac5ff8067180601ac02d90628527549c6078067180630041498c0708b2529c8ac4293853e2d7401f80cb00ce300c038807917ee0afc260845329a2301436a82931f110696011827702f6008c13b8f4b0301058e1b2802304ee060c0b1950e826b069c0bd4067853e2d747bd8067180e01c403c8bf706360a7c5ae82bf121a476c08ac06f181d019e20f807100f22fdc18d829f16ba0afc4868277295a109422684c3181e1b042f3811517f2026c19c80ed00ce2fbc09a880f00ba1ed47c086f1207a1b54394800500f6059c1504135845204d208ac07917ee0a7c5ae8071057e0c6c261890d089a1b042f394ad181e045409acbff0eaa302a08ac07917ee099c04984c3053e2d74226807106360afc486805d004609dc08a87b51f021b54394807b0542060c1b4817b17dd045614f8b5d089a01c403c8bf706360afc486802304ee08a45f7811505423d5436a807b030605ea08ac22917de0d94a4e407980e2243414f8b5d00ba0ddc18b833d066a303c5fc809300f2301c2628673026a300c226836717ea1f3c08a85e70cbe18ac6058c05293e3dfc6004115981a04543114135822a01e46038377066a2fe419e8c0f053e2d746068601180243bc2158c04822b01e46038c0d026a04546014135853e2d7430082f518150456600829f16ba01c45fe890d06ee0c5c19a8bf906762ffc221836717ea01e460380eb083e0fdc23681151eea0a645f9922f1815045614f8b5d00ba008c13b85e70fba04543b8840b17dd01e61bb833517f20cf4607831700e2243414f8b5d07fa110c1b38bf500f230345fe845b08ca300c6048c01228e069203cc443066a2fe4049833b17fe0cf46078317121a0a7c5ae8c0d08b6300c60084cb007e) (ReplayFast.packedGroup 6 0x8522b9c05700aa0862165c2cb234515be80c8671075913fe2ee906f0b864b1a271c12503e1120e092822b03e1041e083843f80a602f221dd41b0c3110ae46c8a1514de1e6c53d42ed80660b9c17683391839109602280f303fa1b9c0eb4423836e51d220fc0510111102e16e831287fb13ac33a43e182ee0d6494343cd8b7e17821c5c4e923050dde67d942686cf00c40108152867b297409e892e866b27e427589de8637159c14d4069813a01a419e92ee861b1334259849c85eb156c47a429f813a135c8ae429b8aaa157458f41db871a0c3414d829f0696076c18d832f021e3d4c00f82b30d560e441ac82f503ea08ac1e6431b83b60e341f9822b05ea0cd479541db86ba0e44355829b061a0a7c1a5838d27ba0f840ed831a853f0e2c14dc29f04160c341fe827707e6083c14d857102a20d9a14fc125053e0e32186c377024a0e34186829f83ea0d641c886ab053d0c361bb838d03f2082c10783f3065e30dc205801f006e0acc355839105ea035410e835105e20c32205c37704160fcc107829b06cf0e3419782a727ba102c1a880d506cd102e04e8069290a1aac1568b9d25c20ffc2ee860f05224aa418943fd809e0f841058eeb07e50f861c683e107e6043c14f8f530d5600740fa835907210f861158dbe879b40e410d437786ee0e2e15385390ae10dde153853705360ddc7498379869223e42a58902866b443413ac391066a09d435582b286ef08dc7bc436786361aac1c882f586b24f4214dc38d27ba0a6c1c886ab05ea08ac18d434b995e0d2c635819516f90d2e0c7818916dd0d262ad88f2863745ec8868f2b005e00c4159910f01d618f425042f5a7ba0e341f9832f22f60acc886802f00663cac07480072896128214dc29b088602741c68069054e0d6c1ac835d1e5607d407380d501d2087411b822b03f20fcc15983510bf6186c17882f5227a126401b80b50946442c86b8f710ae209dc18d8c2d1f8e2e6218dc8131f2a2d8a186cd5d1026313217ac0211ea60a4417a8501096630749f642f58a1a485c46a8e4109d6232214dc38d00d20a9c9ee829b06b20d7479581f501ce0354074822b07e60d4428186250aea0bd401091ef1f56178a17ac09d227a4ccc24c42cd9dbe167a153c6890d220e42151d10f0c790a866918bed030e335214fd17b221a07d40f9802f01ce0aca14dc6230d560a66804839085272f442298bd8851f16bc2ea4277a4322e3a135c6470ce9074e24b863a834b37841b48d1c82e711d49fd4163a84a0c3c32291b2822b08f42cf407b85ba190203ac4910c8101be05d80d702163bec174406b896a12ec033c10b0175016e05a84ba807b1a3c343838e804b0cfc8b04023824a20ba006c04f20f9002e1fc9136800f199c33784d90c81001604b80b5279d000e24590a2800300141b2800d17ee019c5f7800100b6000c79a8bf529961622001c00506ca00345fb806717de0a7c5ae800b17e6062c00080cd00b603bc5fd831900062fe46018e9d0bce547a002c29f0016000402d800517f6046418f8114800b00345fb800100ce2fbc02d800717fe00145fc94cb17ea09b40b94005800e2ffc0068bf7000a019c5f7829f16ba002c5f9818b00b603bc0118275004a2fc47f58037007a2fd4182828a800f016c08b8c07001a2fdc002806717de0a7c5ae800b17e6062c00080cd019203bc1958007181e01d436a9177115500968b38bdf222900365fe8001064e2ffc18d93fc800b00040028bf706360c9c7a7400580162fcc00080cd00b6034414f8b5d04ee00145ff831d202e2fec603829b00d5001600080cd0009002e000805b02262fec18e8bff06322fe418f8c0f063654345fb400380020c745ff831917f20c7c607831b17ee53047544001859a002c0008bf700060016a60806717de016c07780d7053e2d7415882b71e6e2fd41608bfb181a045c0898601180e2fcc60180250fc9000e005806717de0a7c5ae800500ce2fbc001828f00b6000c0338bef044a2fc4005800117ee00340378bfb01de0a7c5ae802300f62fe4a0f950680f709648b34003801600045fb800d00ce2fbc02d80ef053e2d7402e8f5d000600f47b38bf506ca0692006c05b0046024c0488bf917e209d48b3911507d22f7a000c00b053e2d740338bef000200165fe818b07c10006006800b00ce2fbc02d80ef053e2d740b18bfb00021b6c36e94a50e461d1c5f9834704420eec4534001801a016c077829f16ba01d403d8001000901ee02d806717de08845f9913b01de0a7c39d400582c62fec006806717de016c07780d9053e2d7402e87b51f023d7488386d50e52001403d82a30886108c2f3843f1805058ea6c800a80df019c5f7805b02262fcc11080ef053e2d7402e94ed1eb90036005829f1fd1002e0338bef00b603bc14f8b5d00ba2ffc114800d17f6045c0898c0717e6062c0058bf706d201ba005c00d17f6002c5ff806b853e2d7402d806717de044c5f9818b022e301c11480ef00ba41245fc94fb0db2208a006c00b053e2d7400682c1057e058c5fa826d17ed003602d80ef053e2d7402e806717de2ffc114800d0f6a1b54005806b18010696136805b00f3035c158406b853e2d7401f8078801b002c5ff806717de016c06b8093000200345fc806b17ea09bc600816300f21b547aa81a520b62fda0d2c3690541058e02d80d7053e)) (q (ReplayFast.packedGroup 6 0x41fa653c0811806329c7ba826d24820e6467b4d098c8e26c267bd3dd20fd329e0408cb488af018c2658f7c86431e5429b408184da329c159808101d6039c2cf40819806329c67b8081211211a4136910f05663dd45d5839908ae14cc1904cf784da329c7ba8bab00a23e7c8734c6d835e31b2653c051194d1c2634d870899e733cc66c85a319e9338e92c831099bf1a4c663c523198d0c8668d8d1719ee0c846914cc78a4200d265ac26d2a69329e1368f56980701447a980d722e209b460186058bf6181483f4c0398060fac6534c03a08e01447a980d722e209b46014caf8dca1dc42148d0f1953168c66f4c0398060a42653c0511ea6035c8b8826d0c0e41fa551c041154532768538ca6993309b46cc8290864319cc1904c8d899654da645c2f11c1d31b60da83f298d706a41bd904698671704585873a984b37542f146318d621fbc3e487e505e618c2607c6992289303603d84d92199302e02a829098130d04a3d4b3d877224c2190cb1d167a152c596426784ce0c841674c078b9e0b6c31e4c0585ba0c42601c61b1b313006856908c97ff026c8954bfda6b20d2a5fdc44d10a518be252862e97f3434c77d4bf78a223c3c2d38545039e09040af823e80f301e40434bf580ca013c9044bf39d26361c2d18e8e97e30a144e64bef828a084a42fce5110be373a19bc337288d2f7e19e88d497b313149404bd781be12542c9859520c61a343214bd18d1a18ea5e7c0e701aa0d42477c4cb1b191e66476855511dd1e1e3cc8786979b259c7fc8816974f0b740704afd91da240c2b28afc973302e49634b978b5e470a5c7c49121452e2e32e86189713147c0a94b7da4ca14ca5b9c64513392d9611b81f296c7159499a4b6189d619ea5aec55b1e152d6e08686f296b311d42c04b579b4637dc15d8dca96ab136424c418d831a2d925a9d30914c12d460148152961719948514acf88b6177222bc2a70676115a551c4a709823d92549c11120192a4646b8931027a297a547c64f07f929d66468b9b19c50c9e347827886470c9c1918db694d31a2c3488f5e94b70ee450e4a4b825a454a51cc3c11f4528961e08f1693bf28741dc892493b318b43548ace8f2b051c0a780348a9b15343ca46c1843e1b021a4c5670691003e080800e933b1a8435b4969891a517a41dc4c51075207626a881c918700bc4614967898e2d82496c4a51d951ffe2b587fe922f130c82e490d860e4cfa006c1b7001904d61168134833b067477148f98b964a4247ac0f121e123ce01c93f890cb133443241b189b206c2449c3991125041e10881068847119c21144838416120a0fbc23303ed239e03293f691a703fc85048c3803a2a8a45dc189172d22e634b8b0a91570d6c99c48a78b1a4b5a439c0ab24d5218631d864109ba44a2428c0571e3905be112816e90930c2c94b48398752035406b93451bd604945ef4837846a44ca3e2c58b1da51d6619c8637218d115e3448e5485270a4c5e8844f0896111c5e742938526115c22a845117ad115e730845717990a4e1498e628ca7487c719455788d214322a1cbc31ee638fa15bc33b056d141620a855b21d113ce2b385051e490ef62d28f2d0af9033e53480cf0aa62a42067ca6915262a4440080cf141e0f1c1e08a8f17021a8435787f70f66194c32a883710e621dc77a874f0b4e13cc51c87b50f8a0bc42a183bd0aae08142b588c314b5033e5478a93152229a45c086a10d5e1fdc3d986530caa2004439887706ca3bd42d384f30e8a1ed406785570e3a1d640c18839079120de534869b0aa629d441b8a4b0d5e50743f787f709c21e843d98e9b1e1e169c23a87c503fe33ac4964837951e13ac41b46bf8b5e16ec35f48398772093241bca69106b154ca0e482f88ca1432413c3ab25b64e0a411c03d0bc5206e22f8d0c90333ebc91c46b39e1e07fc2d345158a121a6c2ad86b328161fbc3f687f70f1e1e5c3d994711de2151428a85a5009208840c2814102022e22166c2310599155e4698a91151e15542ab87f70f663c9449685a509c213ac525850d0f89150e2a992390fee1ecc2d2855324721fb43cb8b810caa193c329880710e621dc87a8a5b0a122184a0585431a56203e3bb866a9007146c68847ff829e14da3f3c3590d2509161228f6486df0ab413f435586aa0dba3f2d1430d611f762858f0b0afe04dc9dd47d98c9e3a9a3e7c4450f9d05860b281611ea11f3e2d785ec85270a4c73b47c5938e0edc1dd8a25002e24b2139c2730bb634123ccc79916a6195c5ab47998c92193c5a8478796aa2d6c3238b588eaf3584681818b17911d4e1ac813110911d1611188008e8719243cc91c48e77190431d83390cdd0a3e327828e8e5f42bc6ea439385ca09fa13cc39107260cec13c472d9a8a33a40c58ba48e5736dc1d08dc083874f7c0e1472986aa1f8a38ac7d90f8a4eb2257c4eb13b103d627680f5095d1bae022841b0dd6028a33ec5ad0cfa466c31e47098aa64f1237bcfd705191bc664c8d431866339c6d58daf094e09a2376c15126f51b9e284869b1e511b7626187e48d83064441346718a3612446a3853880df170403a81ad237a09bc02a830900dd19a62fd8c628cbf32d46548c6d16e6322c91f8c9c80171324005465d880610e22ffc92b14b204f446845e18c924eda2eacebd08da133424c45bd823e16a22c4c21700a6) (q (ReplayFast.packedGroup 6 0x47645ad815f0b4630a20afc0510102021c06b917104da01e464c80cd070a2d6c654808f019a1524028808104da01e420f8ec1010e035c8b886ab00ca32642fa80c903060d940778b5b00be057c0b68d791aa635a4262867308a212ac02284f51fce2eac3c482291a5a1b8c6b280a31eb60e048af81f91806071a0b6c5a3019b020420f816d019a06d40db8e34819b05b404091d9083e033462c81c1188903360b8816d019a03240288081010e035c8b88065083e03441368079193217d4355818306ca03bc5ad808f085a321c6bc811d098a3d9c1148d650b4235da216c17102da033402f8051010247641368079083e021c064818306ca03bc110842d198a32e426284ab008a322c7b2442d8442023c08e82691ece1314636417182da03340288081010e107c136807906ca04445ad91d918ae39dc6ba81b71982322c853416d819a014404091d904da01e420f808701ae45c464c836502222d6c0b6842d02e207046bd8c5d19920a2c17890a682e30144040808723b204440b68c4900a2020404380d722e2019420f80d104da01e464c8b5b01de04441b286ab0bea0324066816d085a060c0478171191235fc08e84cb1ece33542d08d7c82e3023c040841f16b6060c136805100f20d94043811101de476422584cb191605c2225c2211ece0474656442d80da06d40db854282db033406480510102021c06b9171083e09b403c85e701de3b045ad91d9085a112c2cc84450cd61dcc3ba8edd0ec605b40da81b7189505b62f3818306ca000408e87eb02da30bc11486730cc220045804599889602048ec841f18a60704621444b84da02040288079083e2d6c04380ef01ae45c42f380c9019a130c03280d1193217d4355818306ca023c0ba844b036e07042cc8c85023a3d9c1148d631ade16861c08cdf2491166626182211ece0474655444b8986060c1b28d6d04423d9c08e8cbd036a38b20bac66b02ea1dbc2e986e320360bc4846442d80a210b40db8e1b1aaa31047048221011e1114687442d83060d9414885d3085a00046118c3d08961faa216c4c3011e05d46a88ca5044252220bac4ab008a11141fb866b28561072066c081083e03340e08ec116b60fcc03280510102021c06b917101a209b403c8c990bea1aac65740cd819a0144040826d00f22d6c20f94c9036a33f2066c051010209b403c8ec116b6439a064c0510102107c136807906ca3b045ad91d90192383c17880cd02ea1684a0881ab1cae0c74708417582ea0c7c62d8e7f1af2429c0db8cc482eb38446a98c3f036e3272066c0811d8203246718051010e035c8b8806501a209b403c8c990bea383c35580d901aa47642a480cd24b205d42168cf7227a125c2cc8e8306560c7c6ff45a19a260c7c678442d84da01440408079010e035c8b886ab16b6107ca088f5b070232d40e340cd81a20d6467b40c99c1e03240288081010e035c8b8841f04da01e42f3818306ca04445ad91d905e230542d080cd02e210b46c281b7191e04746b8844b02d910b604091d9083e2d6c0288087022209b403c836505e205c406b91710bce10b40da81b71c9510b61b2842d214e1fac62a844b901e1c32216c001197e300433541719d1a35fc63081b7214e332a066c0cd0192060c1b2853d02e21c343bb842d23ea112c73845a1982a0144040808701ae45c420f826d00f203242f3818306ca0444760831f0b4214f4646844b088e381a2d0cc1500a2020420f826d00f20bc41b28ec116b6476461d80510102021c068826d00ca035c8b88079193217d4355838119be3d6c18f80d901aa3b042d08df898770c7c1958c3b1a9e380c85381b719453056040841f1d823054195831f18d633bca0881ab1c0533be0288081010e035c8b8806501a209b403c8c990bea1aac7608cf519de32be8af8e9f0ad931ae60a831f00a2020404381111d822d6c2a48cf3063e0cac0408051010e04447608b5b282238042d18d4e982b02047608c1519f231ac6fe4c158102107c17880cd063a340c60a941118d6389260acd1b00a2020404380d722e2107c068826d00f232642fa86ab0bce04445ad91d91a323054683844b1eb60e040e38bf5196a0fd468a8caf213a342a681c1ab0382340a68dcd1f282239721c2c0510102021c06b91710bea09b403c86ab01a201941c28cf78d263a7c5784ce399c638541928de899c70c6418f8df2991b32340b84cd5844208a46b34cb5813a1a4c2028bf48b0f161c26b927698db39a42558c5a82eb18ec6714081810201441368f5702e9300e04c8ead19be138a5d5c4c500be0244112812117b23d9c0808d5282eb05d4601826d24822eac636408182ea300c0da808102be09b465a8f75248233da628cd351c62357c627822518a1329e6ae8c4d03fa34ca628c04503fa204a330c4c5063e19cc330417584da05d4887917b1eea014415980d71ea6060c18b80eb01ce0d949208bab0102057c1cc887d221a0fcc67b8c5108d20fac2cf92551a36329c7228df51c3e335472f8e830126040c08e82290a7a130c7b54ca782be39043398e05194e05c438687771c1620847094d1b9d2a385c3398e889547319474b8e5b199e3a1c07b832b1545344674f85389a1f0fdc22b431b86360de2653c53d1c2505d613680511eae32d2040c26d18060204653953504da01440328f75056605d414880dd21aa) (ReplayFast.packedGroup 6 0x3ac2804cf9855e19b24c9c993076e25aa67bc125075d33d60a48538854745ec1514cf3985a1772678c241043533be2e28ce3856600f266fc32f061d05de1cc83d702ee0e3256ec55315b93376974831099af36545ca85dd0b8a1e5266acf07024d332e0cd838c998f146c6a34cc592e60edc4b2437786b20f3c00b8376998303549d04377a5da443494d8376997f146c3494cbda07212f265ccaff17390f6e0f583ae871f0e3c0d4839687b30f641ed80ec996b02dc9634caf8a6632b628e87950a7532ae26d8ca98b2e167c652c2370b2902ae25c858f015630fa14cc3590531302e1878c0b062124162a985671209328e09281f4993b0d641e7929d25d924062b3855312013266199861285330a641d74c8d86b20ebc804839698ab0ab455a4c09a1ae2a960a4803491d7052400c44af87ae03b2180cc0918be28ec180801718810c0651f8aa50fee1ecc3f68ea50fea1b343f787810fe2302451a8c5f11d631041808c5519062804519881f1e2e191432783bf183a28dc2e390a30c7a11d4172931b182a1a4486b43018d2e12bc51683fd09d61914327935b146e0c04a1190be895f12bc93985a491d731043fb87b30fde1e843c788eb04ae2bc46468a2f0fba2fe451948eb8f4223ac6468a2f17f228cc647c50b077932365168861145d302651d8a3f146a2a943fa8c0918ba033a604cc5f147e30240e48c8b8c8a1e92604cc5f147e28d45528a370fea1b343f787b90c9e440c6048676991315dc1cd8e4898db30440714c6b8392198c3328c111f6e03b2630c0b9042d317e51e92431402317c50b8a3f1e4e152429d814d0ace231a62fca3d142e28fc50083c115e2200262ec6490f812a8e09b8aa2954b1ac47d6869d1549316e331866501d9316633191e109aa428a624c4e127e1311e2fd85f12399310e0ee8c22894f312462384a7094a310a623ce290956311a624cc491c7612a4715415b82b6086262bc5750a75315624891888dd3313c01c80f10dd1314e16d864097171a343488b8a98a308d47884c4580723e52620c91f077626e200cc0191a212ffe00c8bfe80cb00640324c3f8032331a190c0190641214600c88508f2b00643ca4bd780322f5a41bc019106d209e00c88268ddb0064376429f80320a7a61ec0191a75001600c8004987700647b74073803201ca012c019004930c600c945c985f0064a2c4b9d80322e72616c01921a930ae00c94789853006496540e38032038a611c01927e9305600c93ce967f006459f4c118032419229ac0190a69300e00c913c9803006495a4bf380324e0a5f7c019271d2f8e00c92cc97bb00647fb4bd5803244ca5d6c01920b12eae00c900e9677006480840ed803203b201ac01900692bfe00c8e9e95fb04f44634af98922164a56cd08b0b252b4e98890d895a315844304255815e0952551c0b927f6086423a934c950f171c9f3489381ce03541a8889294d3285c1db89b8931702e418947c18d9a1f0433b488b805e4ea2430d3112529206616e932700f5203e8eb85388fd7014c29c40c3818601540d647558eaa0ea469e4755892201d431f85c70ea91e6686f8ced0d1a124403a926f0b250bf657c82fd15fd1d8e00c8cc7111600d23a9c6930e9b0064815470d8f322bf2378c5531ded1afe0f08bee82b74f5410d40fb8032025c965815a80e303ec038468b875207ca335ca870d5d1986091817a8c5f472c0bd461587ee106a306c5672135181e1248f668c0b0f8c1cb45b987360fca2d0c29d0e9916662bc84988a87187c5d844c58d32191c3f2444b8aa62062216c0b906290fae7a6816e87cb367c2f58da6870f16e435f438585822eb21c0c25916750dae17283b285634a0c4e142a7a12a04ac88c823326bd070e0e18be31cde39ea117c6990d3a262a0e3c68f0d161a4430a91df20c1070e1b58bd517b905c60b88ad109d62b4a0b8c4e709de2b620afd1190385033631786748193171413685de8103020410081fd1911020600081fb185501e662e82031af5019604c9260801f01e40c186070c1a182c00783eb23b2020415682af00ca043c1a8808705e2007402780c9035606f421c80e909aa136c06683cf043607bc6288d20819b0e441ac863b27d90326178807908720fac306860b099e135426d8bf303460f9412b8391054e1d4c29b8cd71a422bc402f80c880cb0204157807907d60194066815f021a08bc043801b01da136c726415f81020ab4303860d02be020406691d900f20fac0078171022205d6267850282e30e1c1b281711bf6313c6598d011abe0bfc85341719daa1bc2066c081055e01e4303860d0c16003c1f580cc82db313c1018d5e82bf013c5fa80d1010d03368ec8065112621f41f981a3021a06bc0de853b0722021c75c83590ea6006c07684d509b621846908cd715e229a402f8c3101932a8c7454081887203ac06c920080f3531c00f8399056203ac21c400f80a209b4040808701ae45c400783eb2a69003e028826d0102021c06b91710c0a09b4028808100f2021c06b91710bce107c08880d901aa2d6c8ec8c99019203341c2815f02da003c0b885a319b905c60ba85a31821003e00785490b3e30b40ba916a82db036406a816d0b3e35f20b6c18301de036406a83650b3e345c7488c5f0a7a132c0478f6c82bf014404080870222036406a815f0b3e39e20afc081019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c62fd847084ff09fc3494e1b813639da13fc27f15fd2306460938c84cf3e141334de3891603b2181c3450605350e2b9937491cb159c472496f8b6e2f4a4b6c96d1d3625ba459c56711652f4e323847b09d621b259cd04928492c869cb89e89333186c5e9478da3261e349d749959332265c4ca8bb313212b0e9728b208d5313ac41a46a78d4e2aec3528ac28d4f1a9c3548b3899cf439471448c18ace154c4604ba39a86339c0c58ba29b0b0d143f24d1f81d207ba66cd1dd0975104e00f80ba85fb104c17e4c7f9cf200d260dcc1b18fe0002640c57718ee2e0a5c6d45100a6102a072c0e519022e340c38cd880cf4b1c0298067017612d406c92ac97d336146f18be91a3e386c91f8e5c9c4f389c1d74e79987e39e2176c74d05da00d20e9cb9f01361d340e980349d1709ac7968efc8bdf16bc2f74de989be1cea43ac67509c221d26cfcde90969309e2be8e9b0a162c6a56ec55b15b91e4e2328efa89c736045c0427d9b3e09f499784e301ce0ba4a3f438b87161e4a5bad259184d22b62e3863d1d6618423f0c8ad0fc22dd2706d0bd1c1939c673885389d0f12f496784ba9d07056c05f80d51e552cbe0f28521092e1652592d0ff0bad2c8e5978b2516453a062e682ed85da398273fc0d701b219ba579caf30ac64972597cb2f24f22caa73dc2e31cc139e624b840888630ffc218873a9cef513c1874e75881210c4219873a882739d42098b208c273acc3094b0f8c822ee431d4413881e104c5874e758822104c5824aef89de2bba738c68d28d62bfa737c5fb0c7927d64fa83bb12b539a64fc83bb12bd393e3c38e4e9ccf03a439d42e785ce001a321c4d50c85398e2cb8e469997332c1f94e61891e1902643c21109753216776859099070fc410b4c79978e357c0c58d00890f121c20448958e9a001a253c09d012e129c44a4a758c4a29d2638c48f20ad2e6e641874c970f4e0491b4a758aee31dc72448ad94ea06440c58c7083fb22b45af8449183600045c381fd18f12e1e6428449190d2bbe58084eb15dd1f865cd8b86834b396c0d287e09c4f40241c64dbd9daa45648704bdba09219a407048ed97b62e92386c8ed0e19240e29993e315fd23b647689029b77372c0c78ce89b37389c6dd4d8f9c8638c42558c4e97b737142268dc8800f001c31e4bd39daa17e4870450f97a6143c5ed411382264f925dcc33905cd2e7e31e863f013a1d321c2c38517722e7c15f8d9a870b36f41c28d8e85f7362c61a82fb1b6d397e7108cff06d2373272bc0d701ce097272ac3052711392e26792369783100c76c865c8ca7390c5e384531c610a5e329829720aa2f02481c5650aa2240a719c4fb052538b65e38e43089a38e26ddce331c592c562738b14852f36ec14b4e4581d63e3271dc7df0cf538d604e84b69c672f0c2248e348e2b1c541fe4af78ab6158c57b4e2b82a24392714cb9327c64ed4963805500325134712c0bb01b2042c25084b490eb1f2486588749c3f0d644b48c02987b449c61e8b9c964f1a6434b8b269c2b1a6c34b8a6e865b10b44c5832d1ebd384e0f180349c233e2425a4e0f940a21845014e0b8ad6178c34685369c132e4ca26828900312a8e5518f0a9c0f47645d24e05a5a64fea408c5b11022463a701c5b70cae4eb2700c55b148137fe01c88129bfb14646fad0c310ea42dc1928fc09be7053495b8da70f2937761df8ddc9be34f8ca268cae9bd719248d34de99f1211b26eecc2f1bab13849104dbf980212d26d5c20528e5369e1af82d91b3f0ecca3f84e29b3b0f049364d978a36365c6a64d9989de4b7a6c8c08b23da47249d84d7f8c3e39226bdcb930bc635e60a8814918592ece32383fc95fb48645d94a4b95fa247a408c2810c691f3e32387cf04d5079e0788810805300a40f348618ab621824ecc69b13b11b7607c86dc8d1708d434548c38062230a1c1c3831495058602f81608ddb14c43764bd9863e2f62618c097186135de1138fee9023011440845bd832a16f26bad47d0f3d16a60ca85a890a70afc4294c2fa71630ba071d38b01c518d64c5863527f535c68a780ce9adf38c471c84451c8525162ad855312892e2e3448b8a9adb39d4740844917d5309e61386129ad33eb462e87f49acf02d402c48eb91d600d26b2c9bd076e286a6b1c0171a21253e4a789550c92267268cc5c908661484a09491d813e12c2488cd19123a24426aac4bd096a02dc05884891aa935862ad89789aab3044617491d876e24726a9c2470b55354634d869d1571349602b853a98e72bfca068153003130e60f58c730b261a4461c4c7383d616520f3c031003a038c5f782d503ce03b2610c4590811305e6398c1718423492593c55b164d353e2ad8a589563156c5584d47921234ee1dd89649a5b4acc5154d2b93fe0edc4da4d238cf20e6a55bc55b156d346e51083b7138534661dd83b9136d337666e830e9a2b191440f4d138a923c34386415f829a095c10d815f042934464e48a9d876e289a4e8c9d1076e2a72687c9c9077624ba0f4cc3f03d21652685c1231fb1341e0739378856745ec1594d03824e055225cc0b1097133be02a805704352cfe59f821a99bf27141db83bb1446005c49548f78ab6159c47b46b9949a033c23d8a7684f343dc4d586b8847317745ca86870d1e1a3413c812302f6039c11c8cee8567337c1594cfd81ae) (ReplayFast.packedGroup 6 0xf34121822f11c2090c95e822f26ca3aac12181ad0ffd13ce28d90e5211e321217ac68d1af214e2117c22f07ce0bd2117c2f5045e0fb447142f589e60c3c18a81ad22f60b2417a9039117215c418d86af070a192a297c7a51a590bd629783e7045e14bc1e784f3035a0bd2325c7ef13061f244c091a3130914be11783990486238c43e44f3848606b400b852f0ffd090e12183e709e50c9e346832689e708bc12183cf035a25c417ac973061d090e17a92bd079a08bc12188e305ea0fb4121d2bd079a08bc12184f3132d090e12181ad12220c5418785e30d1a1a1c7af80d7087e2e4a279c3cd06b24bb4747864a85eb4af4121856b16f90aae88692ed22f6242a121d2bd079a13cc15588b3035a08bc47b8243132e0ee492293251455090e0d6822f04860fb459386b10fde1f2447b82f5061e0b248d180ce855708bc2798991055513ce95e83cd104606b411786b50fea1b3406784f306820fb43e5899786b244348bd8e2689e7208c2b886b50fea1b340d684f3062a0c3c48a917b070a3c1a279c8230d6a1fbc3e481ad045e244488682c90bc616b468792eb234650642794823a57a0f3411781ad10460d044c888b90d5e1fd436692450f9749545b086770f962c4a4cac64f12b9208e1178399035a0fcc12d89951222337492c8822932b08bc4c8c399221a45ec411498fa21a24424b9c5e30b8a4a7a4b8c3cf122125be1cc814d04ae4c5c9ef81cc928b00740a8815a9273049c612493586b20f3c8868cfb1c4d242e94d838c91c7178c2f28ddb00790dbe1ad836e854f0a9ca1347ff91721abc3fa86cd002e238c6b147cd879e4a7a325d009072e1a1c2f145c384763532297cadd076e278a155c94507722b7213cc2ab000d09263558359079e4bb481f86930bf6163431d424387323b1a117c22f0486238413c4243849206b4297824315420f343ff4243849206b45078243142114be0d685c304f208bc46194650a5d090e1218a028b8709240d6822f0f9a170c3258aa1156e0f349518ab08c9709240d6822f0f9a170c35a87ed0fee3a943d9864b26e6426c557464ba1362aa22e1cab3158e2aac5669361157909e60d68249045e005c6954249849206b413c89850d3a1ac43fa86cd12720f3449a4279845e242c470864b045e092448581ad0d3a1ac43f68ea50bc64af41e6868f0b8a170c95b896f06820c5418780b3059230541df897104f2303c4d649719e2e26c24b7c6b10fea1b3433d87e512de491c32389ac92df13ac4cf464b849206b432589a3135e26cc4d09361134d192e325890a927324e406789892786367249cc997133626446f5898e926b26044ca88a11311242e11781ad002e092466248e3819e19345d98cde91c3461c6bd48df985a178a44dc4ef1de920b63fb87b32135192e1179187035a230c3e6852f8bc6171461680b327d9092634e81ad019e1ac43fa86cd04922934528878d0c92292494691ab1459092634e81ad0c961ac43fa86cd019e09243c68eed235614ba124c69d04921ac23e6c1e5115e178a325c1ad045e1a7400b80cf0c961ac43fa8d631a5a1b349b8464d93760edc50c464b93762934a318a5086431fd436687ef0f021f32121d24f142a1abc8a09370845f090c508822f0486297412181ad019e26142ad8ea104931fd43de92bd079a3c3a121c243045e28141248243035a033c77f8a030ab61ad43fa86cd0fde1f244b884eb06423ba444d83cd1419092612181ad127224d4485855b09d61ad477f8ecf0fea0d043668ee304d60f3449b42438d3a1ac43fa86cd035a033c121892126e224ca121c1ad019e1a7435888df04861e343fa86cd04920f34524852fa6e22a32190c7f70f661fbc3c7855b1b5614ba124c6b1035a0eec121922b0641090e06787f70f661fd4366882d106224244bb83bb0ab60ff45b094730c96193412482431e7d0c8651b8a490642271246fc22f035a033c34e897914824c1c3c68a59079a0c8451748b1918a0ee445848dd9212236e1dc8972864313a4775427d93820eec493422fa57a0f340d68b570a9243d4117856704fa178c34685ad0b86171419088dd11be238c46d8bd311c109f65ab92bd0a9243d42b38eb9035a178c705868f0b86171413e883f0f291ffe5088a03141a033c4b78a08845f08bc95e8b57079a06b406785671dfa178c34685c30b8a0c84468878d11a908be95e83cd035a08bc3ff86b096af4af41e681ad0bc6179434686871056386c5ab83411e22284450684c5019d3c4635a87f50d9a1ef40678f0f0f1a2d845244f0f9512380c54b4e1ba57a06b41e686b50fff1fd43668f0686431ffc70d83209e0f25dc4c280cf1766260277fd30113690c862b5832096af3bfc1c28b570a6e06d41cd4eff8ad611ac1cd8b469dfb033c687878d19bd3ba65088ee91d9d3bb699d8eeba6b63ba61a08ee3862a0c3c8ec9049245a2ec2762cec518813b8651f84e914a13b6e52e8f0b14ed3b1e75c8561260d3b162b48eb9917a0eec4584ea98ac628b274fc3bb13753a762b1927295b3124440a807b0e76137c0748ad89d2f124440a873b1d23134c25a47cd8f9a0ff4483c475120d255e2fc8ebd21c1241e32290e089e7241c279895685bf0b7c63649f38da227ca747d17b21753a369be83df075939e62aa8f24939f1b444e74e5d8d3646b2714cc0109792a4e81c8a93096d)) (q (ReplayFast.packedGroup 6 0x465c59f40ab81a202aa07dc05301f5244e6b18d0e83d3036c0f4479986c233da3b1d1a50ec51d563aa879891ff130c5fd48fd81d630ca47bc6a1241920e606c8bd68d1720e434548278132209a212c21f084923060848c30912308ac6a6485b856e187c42d8f2f0f3d216e30f88f68fcb25bc52646b993fe1aa61dc891a8cb730442a3c1eb0761150e84d8b4c8a0b154c84d44579796102c93d8097016626bc6088c0d0d1e1d340f090e288970b74a288b8d003a0084872824b0d1e4b74871424b80f6303424c416182c2294470a8a6f0d62154c3fb87b321362a5a0edc3b9145507562a9856711fd058e30f846e82c314140ea816303b6033c2a189731f5a1fbc3dc91c5231e012c3e490c30b621fdc3d987ed0f2e3a943fa86cd0d2e23f4066840d147626149b282831d5629ac46a84e3133a112c32b865b0e8a092c0b084570a8d150e7d687f50d9a244a0edc1d50a0a058c34b86a910b6293435c854306820f9c3f289af0c8a28640ed88c08a87075428281630d521ae442d897724f63eb43f68ea5045e2f2c187831514320b5c16d80b31182150c68a8aff0b8e32e489380310d56428c0e98ebd0926006430c80ed020e0dcc44848c19f5a1fb47528a031472290a35cc1f9134d1aa60ea850502c63eb43f68ea5045e1aa48c386b906820f9c4d788c11a2a076e1f389af07e20fb41a68c0703b60c1c31e942519c5076e98b8217043604940a8874d03a618ec0fb81da91833eb43f68ea50fea1b345b088c0935f0b7440c83b127fe136462146b9a30e49ec7d687f70f661fb43cb8ea50fea1b343f787a117960c3c18a82d705b6027c05989af13661ae404f8fad0fea1b343f78781217e13ac23a9355214626042a1d17b0c3e150c3cf8399207126ce57f8697130a242c51d940d11aa40e42b385430b8e32e4355843314d62dcc53585c72146124c24b80ed14ee165c8af8bf68a8745ec2a149af95fe3eb43fb87b30fda3a943f78781209223049a886450c9e242c85f8c5f08ea5034851839b0c3e1e7c4c048c1944e284451c8a6a8d7319141fe46a99f5a1fbc3fa86cd12de2a3c3c093510c8a1aa41a08b608d530c5404f896f10c242fca118a5882c73eb43fb87b30fea1b343f782f10d52058c06789730f72033c8e2918f009616c43e488fd081a23041ce80cd125e1ae44cd8a3a8d7321ec06787c90f421ae453b8dfd0af9266ea0288d51cf229aa0b1cfad0fea1b343f7878102c6266ca1889ae82c73eb43fa86cd0d2e248452683b914322f2c16e834102c5266e7d687f50d9a1fbc3c0899b135f495427583fd16c24d543228341062a027c85f8475214626b651189a1877224aa4cdcfad0fda3a943fa86cd17960d045b08a111e2e207c1df864527fd1aa67d687f50d9a1aa40678913922625ce9928a4c92274dc44b746a992263eb43fa86cd0d2e2f2c16e83410d522f2c1a08fad0fea1b345b0896f90c22972489c60d10c2494a460c7c924aa033632480cc8d5329340b1c1630fca193c524460d92420ee450c450583aa08bc7d687ef0fea1e043668a470a0a2a045b084eb07fa0d049aa8645062a29f4851809f08ea42fa282c0cf26e22a020eac6a903aa273469683bb25da24cc0e79439261e29ea0eac5050a4e1aa47d687f50e661fbc3dc869711820d94117891303aa25dc14291a9206a3ac42d985b5149a0d1497e86551f7e0b1c9ad82a908a600fc90d872683ab266c7d687f70f6607544858975130a25bc30688b683ab266c7d687ef0f721a5c142903503aa3ac42d6897312de3aac7d683b72626289c53583592872396453b499b9f5a1fbc3dc86971a8e0eec142903512223ac4495835925da16b43558cbf039e249c876892492e728dc51d86250d560d1497e8fa71f7d25be2b5896e922726ec7d687f70f6626fc2a989b28a0b1aa4460822f12261a5c4cd897312ee14144bc49739f5a1fbc1db87a10f721a5c14291a91d621a044b984150c9a0d64a1c93c9148925ce50d92ed2872073c2bf8a5492273eb43f787b91226351a460c22f150a08bc4e1897f1f5a1fd436689a1148d1aa64608977130a1aa44bd48c1918227344c887f514a21b344cf8a96918308bc4b989ad0d2e3eb43f6879711820a147588681135e0eec49089b11d52293499d92de9363280c9b28a431e0623224d7c697135a3eb41428eb10d021fdc3d987ed0f2e1fd4366899f1a1e26c446a8a111e0629aa460c9bb045e25cc7d687f70f6626bc4d888c11367426c4e449b1829a4c5c12b93df042a44640e2890b0ad60c024d7c9af0aa626fa4d7cfad0fee1ecc84d8d0e935b25fc5428a471f5a1fd436689c31343267c5404973845e25cc4bf897710c225e24b9c22f12e62a144cbca6110c229424b9c22f132e25cc0fc899b1342269e52089a38a2a290a4d0c6971f5a1fd4366850514ba267e1a28b6093371a5c4de8505137525ce7d687ef0f72244e34b8973260e244c2828e9e932f3eb43fb87b3148e1a1484d8a809323493c35849739f5a1fbc3dc82b123520eec98384151241244e60989130bb125c65428bf10f3a2a32485c563265923de15b948091c7238c4708d6091c7440c6a748e1850a278a0e1c1c3038235ba459cc130d9f0eec4e2455f8abe1b3a253c297094d208e8d393a70fff191490747cba1ea43943ca85748c9706840dc93dc848718bc1c8422fa57a) (q (ReplayFast.packedGroup 6 0x93e341883f0272105c12785cf0b8e1ae456286b10fde052c1768145042a078c9ce852c8297052c9de424f907e04e420b939d0832093c3638e45066e1aea1b8c6450a5d093e2d98371107e04e42e9828d082e1064248881500ea2c2c322866320921b1c1a88c5b0d7608dc12787a513120fcc33c901507091b1e05791bc8b672b1435887ef0f72238c09c8e9708310dc641f8139082e0e6c36385b307e601d45e7890d06e122862e785cd0d1e0eb40028639097521e62488878911f1ad43f787f50f1e1b3433b8eda8fcb1f7462d87e507e63044a228e908fcb3afc03994488fbb18f431d884d1bc516762ce8f9b288505a6248881519da30e40b44683882e095c120868316cd1b1e09c86b9066e16cc24880751f42164a35dc491102a1aec62d873a8d73171c56286b10fde105c09c86b90d1a124469e8b4303c60dc405a874c8b671a0c20cc6b50fde1e843c7841708320edc2d946bb8922077c2c946b98a5a1a0e47283b7114914b629689cd139226d44db88a1138916ce4de87dd138114b63d0878f082e0edc20cca1b0fba287a1eec8650c822c3c31d82e109a6316c33743718436085c09291bd1e550cde11e833707b904e609c8549082e0dc429d814d1d550dc60b08281249e1ac475885b1019e1fd436681390ba619ec20b83490fca095c70085d307fa19146038cef05210c06019927c8273058414086b50fde1ee48c785d30cf6105c0678eaf0b5a04e41b8814d262e4d9429d90e5061213ec180862503863af4320437185021ad475786810fda1e5c2e9841707360dc452689b109f6189499d8e4286e31ad492787f70f661fb43cb909b141d04e60b082811d5e1a0c34085ad0d6a1fbc3dc918f019e493c3f687491d4a1e843c78417132e383c3f287ff06e204e412b882d14822914296813724163c9c50c413982c20a043f285d30cf61ad43f787b9231e033c75785ad0d021e843f68ea50ffe176470785b50b661fdc3d987f50d9a1e3c1788f99082e07e435c86bb10b22324520852d083204e43628f270d8d1aeea3983fd048219146778c0703a512e625c8c148d73233452a8ad1148905e69ac817906c20eba33dc28d02c118c62b58cad281912e617280e283d3171c3aa849f092225a458590a300ea0b6c01a81e918b6300425c441782d618c435d85b1082e24cc92786b11d621fbc3fa87f705020ee43d086cd0f6628ac54b87c10c8e2a3433d86b88d9f13bc6a9467b952e223c33d874f147d19ee68c8d5509c213e427b867b18220d0461780b706291aee0678631082e05ac499924f0d621fbc3fb87a107721ecc51587550d7329ec5da86b314dd076e0ed89328c634cdc20bc4170c6205ac35d86b90d9e3eb43fa87ef18ba1fdc3d987a1124e29dc49bca6b0aa61aca493cfad0fea31749f187f70f66439487a8549124e053c53588071bba1692493c8d506ce091c8688d548d9f05ac7d687f50c62105c3f786b90d2e31743fb87b30f7a1e843c785d31422220452e8825238e156c18089851c062a2468c90d31aa91aee20b8fad0c621fd462e892e8d7318c47d687f5082e317492a4417882e033a318c631264a343a318c41725d5138e7d687ef0f72033c2d8918f1a221a5c3248630893f02dc8de441782d63eb43f68ea50fde1e8434b84170d9e138c1dc849f103e191435d83bf27fe49543278a230b8e1ffc2888a1c893f3eb43f68ea514ee21a450f89370d1e171c864849f14e5138e36784171f5a1fb475287ef0f421a5c493881f0c8a1aec1df93ff24aa1ae432783c109c6171c3ff8511127924de16e89c3123643345f98645016e4b9c9ab48b38e9e2522367c4171f5a1fb475287ef0f4209f46878937103e193c36785c7116524de7d687ed1d4a207c32789370b8e24aa49bcfad0fda3a9413e87ef0f4222ce3ff851115551ffe40f87ff0af9105e7d687f70f661fb4752816b11661d5492a88290c1a171c9458bf90ab6105a3aac49100f620643468754916705ac7d687ed1d4a1fbc3dc85d31a1e18342d685c70bae4a2c459491b85ba43246069121182120a6248851b219e34f411b9180904b24bc53b8a5d0ab619f65ae914d03f6169a306cc8b102905ae2e9816a8b57159c2d544e3926e289449f4417928e0ee456f416b82d6280c34e892102c20a0435887ef0fda1ee43d083bb1d4a463c4dd80cf082e171c758860d0d020b7403d81c9149a11d452886450afa19f49ab8a45077e0d0424b8c0500aa30ba20bc16b02c20a04501869d0d621fbc3dc9103149105ae20b816b02c20a041dc83bb249e2a5c4e68a2b1d621ac42d685b10fea033c36684e2882f058414084170d2e35c220bc69702d605841408fad07721e7475887f50fda0eec2d686cd1d4a105c412828d09d60ff432281c90de2296a412ca2325fe138ea1b83fc882f27245138d15219905ae0b5893b0d3a1ac43fb87b3129a154c559416b82c20a047d687ef0f72176420b87f70f661a5c75885b50b661a0448d8829104a24942a988071dee397427183c7078a13b40b58f50958f0d7c1c94abd8042092a55bc5c717392ace84d8960956324542364aab937e0eec4924aa986aa289a507ca6b14223c0446a43938b9e0e4a0f4c01d03d123fe15f88fe9413009c84b436f8b960dba4ffc5cd1cf5270e2e68e609367147429949a78d56311a376c1490dd925ce6898af092df) (ReplayFast.packedGroup 6 0x96412882410272056403489910fee1ecc3f787c928b64fec28693e308ea133461d8c23236a0b2416b90b703aa169a081c41702b204e4034945b0172085c9ac910b029209ec8bf89910fea1b343f793fb186e040c247803505b6301c8da8645068218841f383ed0cee397c50841038a1a4fec26684750172085c8bf87c90206077461191b5059242dc06741038a1a442c9fd92d5084614c4a2d80b9042e4d640a4917f03f245d4221882f08b2040c35681c307da46d4216826f16e9070e6af8bc718f2340462782211889040e1968ed710a20d8c8ee4069882e040c0ac81390ba601a400b83e92716070c34685cd21ae12e20e1c3e927160cda034c83f0272105c081825904ae09440ac85d3038614e4872868d0a3e056c05a8019068e0f7425a848b01da0b845cf8069051a47ea0e1c83f0272105c081825904a205640a4815104220c6417684bb097a30ec69682e103850d1e75580cf1a5a138c4db83471b3a26d21a3c9c909c62a5a0e1cc8b173d040e20b813902b209ec8bf81030386005c45084b90a3a123c73a9174859710cc218427b82a24ef20e1c3190596105c09c827b02b2174c1a385390a761a240e185751a5a1e943228a8708be22b20e1c0e91d024d9462f900b087218940e142cb882e04e413d8215039e4ef40ac831913221fb43cb87ef0f423a042e98e71068e14e429d90e50b9e03a4283854905961cec23a8d2d249e283c951858514e509ee09c83191d02056420b917f02a2052401a827b11f21d340a68c6902060d54344851b0b2e34b41b8823f041e12f48058c8b150e116c4564371a2fe4f6410b8f05175a0f74a24435582720c647408159082e45fc0a88149006a09ec47c874d029a31a408191750a6620a42cb8d2d06aa08fc10784bd08ca116464586130c790d567958c0128922eb213dc13906323a040ac841722fe05440a48035029a174c13d851b0a62165c755861f1d2509ee356827b06e22e7a18cc991019e34b409c84e307262722165d36518be187421e900b0385040e0ac841722fe04e41df82cb02060c6400b882907a6171c2968f050d16073c31e86451d4e10aa18cc3bf177634b2081c159082e45fc09c86ad0206005c1e88319277a08547d081e111290c660a481510e9a001c17283a5033f2bfc3a941038d5a0b2c1df8159082e45fc2e98e4502060f8c814899106aa067c7d09251042a14c46bf89050fb224020cfc63d0d1a1a3c86b8cf50ea5040e09c83bf0596493c75586af06aa056429384a30ba62dfc9278eab0d5e1fbc3dc824f0fda3a94067819f020643dc4b842cb82b2105c8bf8139029a4d9498b814b042a314405783190596005c0f08b9b0a590d1e2ab82148633105c09c8159029a08547d0814b26ca0b2c00b81e107a22e6c00342cb882e05640a6821518a2155a081c04b0b5e2b143fa86cd0f7a1fbc067819f0c8e131460787cf04d60b2c2f68319020618541a387470ed1067e3f687490fde27240cf8a11155229aa1aac7ed0e9223445068a6706aa288a2abd3d90a710b2e3e482f3276e033a0cfc7c9019e231446a82cb11a1056620b813902b2067c2e9855713221fbc1f8842d050215663dc824e8aaf095c8d08251073629d42ab834d184630042458cea8aaf02e48da82d71c511066600850c874f0c044284159882e04e40cf80b9042e05647d08eb682b3105c09c819f0172085c04c85d302b207740f283a70832155c1f98341069a38a42ac4419935e30121d3c0b922160e9c20c852fa5724b1a0acc4170272067c05c910b042e04942e9852f02b24e7420c455995ee15649238af48aaf1ae488544198306442c05c82f103f210643128557088620bc2ce86b987da46d4216826f1a0905669e98159003e4fb2297c4170272067c2e9939d074f02e488582f103f20e9c0c184190c4a155c221852f105e16765e187fb189514be1f691b5085a0b6c6824419830610647248d5f1c46313c0db8223102600e45e34419830606d40dc8d831cb631945f382231bfd0e9e88580b9042e049417881f927a605649ac8f8b073629d44c5927b27f6143401b904905ae30ec10e83a708ca2bf46ad43a79abe31e44098c4e872719241d3419f833e0e4c0678139083214bc3f789908a5f105c00b87b9231e23842ad8992883316c435a8eaf074e192498543a78fde1fd436688748727358c20b424fa31e033a0cfc4170272174c127819f04ae468419b83e911410cde12b839b04b209440b4859d0a5a187c726419f849e174c1468139082e067c2e388a107c60efc1e8885b177626220cfd46b082e04e41278169066e067c1c98af1074e14b406b80af1c510e9e562914911c5067e1e981dd0832067c2cb8f088727105c09c83370296093c0b485d3051a1674297852d015e3c1410d86bf026e16cc322888f06821ae41f983bf0d160e9c75389c3131200d45f883930cd2369235cc341037206d408c84f90d07189474945b3983a16cc31e452f8272105c127833702961a0c3f284170272093c19b814b0a5e1a0e06b80af1cfe001c35f8c1d0b670b9401a452f8ba6187c20b8139066e093c3ee864518c614bc9c08ebe8a5f174c146852f176207046d98de105763862297c7a513110cde1278139082e174c1cd8a7508320cdc30f852d015e3c14439821b03c20562296cc5b0fb910665e783d307e50cde0b4859d1c99)))) (q (q (ReplayFast.packedGroup 6 0xd242b88aef0349044e01a85b3141e0e4a053c0ab28620a340b08071221a0b941ac92b725da0f3c09581130d121a1c1bf861320120aac0538753068d044e9768233025601c488682e506b226449af40e584f6261a055d10d05ca0d64038899128620f3c05580e5162a1a1c1f683ef1ba650e42cb81130bc604ce677828a8227187c14693231bca36d415d898681cb0f3c1ac8e26815744341718359256e50c41e783991126029c055887d07e60aac12d849501d902ae9768359256e0f3c1cc9431221a0b8c0538c3700e23e241728991007a2c0c1c68893121a0d4408993812a06045c055821b03420a5c723846d12e502aea188dd2814f0f3c88682e506b201c44c88399007a2c0ca1883550e76163c9c0887d055501c688682e306b24adca1892ed079e1aac2e380ab00e20e641f08431193a0e440f0887d04ae24341a893812a06045c3499317043614940d08fcb080a100c25d81ad08da058417e4071a8621aac2e380a701ca02ac88682e506b24adc97683cf06ca1a4c0998243051a05848518597191a402414c85fb07da0fbc14d81f101aa087425d8725267a1f846da8d2119a638745f5811d00e10a6e851813303ba016c62d803515fe02bc95c821a84871aac1e790e120de17ec64640a7815603942e386ab221a0b941ac92b728624bb41e790a30d26029c2418243041e12ec12493d3035a0a6a124c15115fd090e09986ab253607c40ab83971ee23cec29884bb08e21b1a053d4311ba64bb41ac85c70d561a4c09980e5214602ac88682e5256e077462d8259043640e405780a7021600d457f84030ae211b436340e588ea02ac2e386ab25da073c1ac94310d26141c0728dd304861fbc3d0858304f9090e7d689050d69039697683590b8e1aac3498133221a0b9495b91dd006a00dc61b82e3286209241a881b1015607e40ee87dd1876149412181510c5e0fbc10d8cef27be058462b84430542039454a42a19afa2f8492f8d1681cb23c4072867305410a6e14d898704f6293c52f8a790f7e2a0a13dd4011395092605585c70d560d6495b92ed079e035406c869323ba30dc93b8ea3097221cc12c827b18ee15dc677922d1d2502ae2e386ab06b24bb497b8b3f079e0e641ac85c7256e44341728b3d25da07aca1c90932862428c1248c5b20de096c14683f300e602ac5934b3f8d564bb459e83592872424c2e38cbf2862055c8518571063619146668a9116a62f7ca4592fd1a8d2cf635583590b8e1a4a593c1611ba5251e11e8bd49237170493382dd18e22fcc48d455d8aba251a58ac39916152c4e140816096170d647478c8c96030fa460a4afd9e6242bc994849895ef0a241438034876b2fcc1da4af5831650a2577c21b042e04947c547f9848e304a2f6d0670bd90e9e3fc83a695bb005c1754ad1a7564002559d0d7156d214e74a8e851bbe39f470b8be5099217ac4294aab8ae63562554c55325a12a1e14383090f2a38223ddc411234e1eec2ec48fda0ae23f48aa4415882a1d0a3e0c6470f8129d62e091ab0e7604e4870429b8536235a52dc7ef11771fb43d08ea50ffd0a8e2fc915884f345ec13c82a2832700fc03b942901f235220c6cb8318ce063445d819316ed0636633818d16d1289628f8bc0943b05446b34a0f89a619ba3fdc6890ff5283633385971c9d280e298846c936f2f7c5a9864f0bfd0c9e3438326936b0b641b749b18cc603824d7c61b1f120b2ca8b90e0932f0bd42ee4081810234bc0408c1f18f9264e0d693ec932345ec92083ac889b113473649718b2e1e1c6f3450fa7ae00d414485e4890f0a2495e444d8a1e11342298e64886f10dc243494d8d1a499c57f4949a3b212da4a3c5a71e263c2a000cc750001251688b8f89087a10042c7493f824a4bb249ec017266d24ee35787f50d9a3a2a493c5c1000d23fe28d88fe916b123445a48ffa63e4c32472c5c11029238e13682a291c3171c7598e6e916b1484910939f0b1d22963928d9e912b3ab49ec486d879e0aae15586ab193905ce0b9886c9123272414289848fb749a43ed91710722223e073817a8c87171c62d80ed0c86186243cd3b311791ede6498b6b192a325c47f8c908e1b440ca0487b686cf0d9c9da42cd859a2242363c59709f61b1c38685751d1121d68048c8490b702d48de48138596123c20447fb8d1a1a448e645c3a012170c31047e5a1ca05440a4874d18fd1f3e24793fa8a6b26cc29a81510a751da659e8a288ec7272c1db8a288ea7095c0a5474989de23da17ec4fb0ada0bf23a3ced50975139e2738ef28def492c52f42fd85fa2bc473586c795de2c5458046bf87b200a235dd0df102a01d469e8cc1046e2ffa35cc8b51b59188628d8c848c3b1e1c3338e988c27437c248835484870d641e7910d25da005c0ee81e1243a45ec35585c70485131628d84c521ca4b8445587948bdb0d6461e459d98b618f22c2d285019d00965cf864109b200922abc2db063114b68ec86f3022212f2271c0b31289131628d896911561e5429c43099386123c18484ba88630f3c81f442b8a662e2429d43dd8dee10b21e9d33309720e4e24784b486e31a343a681e31a790d566f4863a868f123c01a433781e21baa196c8790d1a05a20dfc1bf0372442a18ccb0d0ec5070e27c8f2282b3186422f8610828b07840a282148273122c7484103a58a3caa034c4170206) (ReplayFast.packedGroup 6 0x2e946e180f9023605940ba91b082cb03e408d803f007201dc36b875f0c2a106c6e283f52099046e01f80390886116403b8dc50dae1d7c30a406d80da0b0487a8cc31b9901b694c84cd190e3b7a01cc06d1a8a06145d280391b9636ec0ca819b193500e608d8dc9058201b46a2855d0306046c6e480392016097201cc11b1b92059461a8185174a00e4078855d03f2062428184fb01d612fc26784cd09a6128c6e28dc701460fec37087790902373c313908515ba040c312418982360b046e44185823637240c1908700da35140c281af193506160c1813700da35146e5818919d23b240b290090431059608d8dc900da35140c181650422326c15184a3016a12cc6e38dc307f206145d291ed1da2110c22e8dcb1b8a131c28987610eda1554213418580da35140b282111936060c0c242a38236372427d811b1b9201b46a281650422326c1518ba5032a0bde6e582c188ca373a151c11b1b92060c8f6818788d2373a0b2c06d1a8a060c2ae825d00da05946a2411b80da35142ae8183023609740b2c2311b99046e08d806d1a8a060c1088c9b02ca2e940c2c187032a33a46e5822d1b9a53bc09788750b2d05967b0811a82ab117c6e7411b8236370a09ac0f70e7a028a08dc1830aba046c221845301162e9208dc11b00da0fc46a2411b830a2e9461a8db9026a1d940c28ba51b7230d408d813589561b943be878b0fa6029441d82f105ee362c6e88db704de1d6419c82e91b8e189c765411b9b722e9402e84ab008a023c0368d450ee21b6447986c7168e0b0409a8c9b00ae046c0aa8dc5033601746748dbb08be05945ec82a31ba105960b28a3082ab326c0368d4503060fdc26184290c2a245c20e86a50a4e16bc0aa819b21fa082c67487c31a6208945ec85ee8237326c02e80310236048c0928ce91b7634c41128bd91ba2206c6e283f7098610a448b841d0d4a0e1c59285ee826b01b46a28195030e372c67485831b8a117c4078135006204bc2f9843c8b070fdc20e85d31f3204d20c2cc351b9e060c2ae808b08d6118c6e58ba91b8901b60c1855d00da2e942c18ce9030a3f8c64d46eb89561baa2c1c06d174a060c2ae90711fb23732036c24100da160c6e6480f825a04d23f0c03f1f29120e24185790b1634e46e347dd8b46372a3e7c3e91b811efe2d18dc88e5b168c6a24207840e41e22c1cd450b062e92363cafb11e51a2e2528dc28ce734c48f28ce88cbf110c309c2a31b9d17fe61b8d308b07060c39681911a16326a2aeccc11b99155e101824c819303249c841738b6202e425e84e102e514be1f7821488e3124447e408584ae0212202c0b92379078e0f185231a790cb6196801684670c5418780b30aad06fe5ef8a910bfe303c7da4103817211c42c1855d0a5e0a2414393fb0a1a13340df825704b2094461180ed236a0b540818219046600c420291ef105e4a62119c0b908e2160c2978289050e4fec28684cd037e094461191b504b203b416a8103043200d45cc81291909040e08194571c2506fe297855d0a1a4fec26682870512160c23880b92216318409288a715ee515c0df913923de28244178fdd1e5506fe05c852f0b06442c630812515ee515c144828708e215749fd88a70a1a3dcc26685db037e46ac41781c30c26308c11983ed0395184e63091b5106e21f43568693075651820dfd45b03064fec1ff8c61114e442c092850d099a188c2f38613236a06c4281900b186e03bc952868b0bda0fcc0c09049037e2bc45f48e7d17ca23bc7394613869e140a297c58308e210b46bd83f122163184092852f0ea6237a297d10b18c202e4297944d03ca264a2aec5830aba17922c1c09d27f515766ca850f0aba442c0928c608abb15741f891b48abb09446ca850f05124f5c238855d01d64fec2508c3f03c632122aecb01254d11c6238910b18c204940d694530f9e2bda238c3f104b209448da82d727f630ec2864431857e2dba201d38719b90f8686482dd27fe20644e183b109b23afc413437f85ba4ffc40c84d91cfe3afc66e4355a1920b74347800685fb091c2ae42aba0be316a150ca4b145d0a6e7ef899c8533162c454427ba78e028a0face8303e9090e00f932083c3024c83541a58af2165a089c0a7002d02ae12c80ec814f02ac88682e506b201c44c89431014e17040898689034a50e430980c302c20a2c02b8051263e07841aa858e83c34bb40f59439221a0b8c1ac92b7079e37bc61b849501da0784713818304b60fcc08b8cb11c8231347178bc51aba080c83c41e1879e0e641f683ef06fe0c6c2b88be9136e197a0d2c0a70b82178c0f0910d05ca01c405385c10226165c3448359132250c41e78fd30516015c0d2880f097641bc25e82ab1bde188c2328399063633344db8e9483c3443417280710156029c2e08359132250c49768161215e06940f88afd1ccd06961e7835902660fbc12b8e2682270d644c883cf162a10c2053c0ab00e250c41e7861f051a05840538da507322c2c34486870c26165c6da40a7815650c4146816100e24434172835913220b8c95b92ed079e029c1c6839708fa0e641f683ef0d0e1a5430986b10b2e1fbc3d08113003a049430f8019069215c474941138c26165c146861f022607c460980d501d21cec23a81a5176240e47b8808b0a7212f423383491d2506961dd896c8227187c08990d7016a)) (q (ReplayFast.packedGroup 6 0x3464d80151a62047c0788c351b9600e481081f903b22e94a148dc9096614020ecc09d009a1c9448a82d5091a2fcc1d941a18aba0a7c05d8579073a003464d80151a62047c0ec822707a2370205dc39d09ae005469880f1186a372c0068c9b007215746e180490a5204c46a2829f046202ec7698ee5061a12740188dc51b92128c28987610ed61db436f8821285233a45d281a302f504c608f81fb176e40b205dc627001a326c6e580f1186a370c2948049073a0054698811f013a00e42ae831705c636dc05d81430df21cd4834820b05a2370412f826305e22c646c580e11e3102ee0788c350aba07e405d80bd004222a205dc00d193600540788c3505c636dc6e58dc30a52027429d848f01761a3c5f99387009a02dc02a8db91b162d1c179896a81770b8c1d9401581e230d404e855d1b9a135c2c5823701da00540fc861703e600bc00e8031026202ec3e290c905aa2c6419891b9181500560d08dc91b9603c461a8dcd09ae162c6e18451001a326c2948049046e157404e80ed00720824674811d20421be438087350eda1dac4108dc51d7a52ac251841b002a082c0f38b648417189c18b839d05c60b4c6db420981e230d46e581a11b92373437d81e7841a1cb20d0c0f1186a15746e684b30b1608dc14c830d006200842e68f2b017e3e6c86640f19b9a17fc0788d451b9a003464d820301ee372c08d823b030e1bf40f341878e420682078c1871b9a2e946e585ff01e2003464d82010311061e0c38209206e37320c3c1870413003464d820901ed081ea1981b388b6373a07bcdc9001a326c02080391b8641e48278ba50dca1bf40d9845101ed06ce6e48dc3209e1b9437e803920f22e940068c9b0082004c07bcdcb0282003464d811d023e19ca009d04f0dca1bf407b85292042004c3754135898612ac222813482df128c23a84b30366370c61a86e50e0e05bc1038d3082df003464d854909c200e408f842526da05bc67481ab210d081e6e682370b164f020f3c00d193607ec08f80391b9640846e141b3801a326c25184b323e230d20d0c55d187613340068c9b0e2e40b40d08db917ba0cc439541a1843e00e407f419580720ccc07f8db88237003464d811b174a03e40c4c5bd1b85046e0068ce91936047c01c8dc320421be438191ff1d76371207fc0ff0499031e23081bd0115020e26d8f8280db3b9425a4023807e4242006c0390aba0654221806d1b86008c00681f90236128c2598c35008a05d45d2842308ba020c6e58dc519d214f406380a30dca1c1c0b785ff1b99031e0ca806d0072110c00681f90236128c01184b3186a370c0228175174a11746e284231b9615740418ce90a7a031c07991f51a8a1dcc1058edd031105d647a80f120e9046e03683f5004502969ce86f6801b008c036855d001a12cc21f400d80da06540ba8195186a01b401184cd014a0654221803900da008c266800d0aba14042518fc705e21cba052c443186a00e447a86d70dc615746c5850109463f1c05282f105f636e45e78bdc804701b40ca82f71b9e15740118083174a370c6e383f900da0654221803908b63714263811b186a23d425486d50ef2373423f84d104761b2208dcdc7032a01b422d8dc5098e370c2ae802301062e9401f805d012a110c04b811b0422083c6a28d3101f2424410f86d51b9a1ed4268823b062e03b208dc053001a3f84011cdc71b8601b40ca8443007215746748dcf08ca116c2348dcb1b8a2e9429e803f0342046c40b8c350ee61ddc21f8edd0dbe128c0b79091179a34c46a285790456008a0d0cdc3007e0654221803903f2079c61a8211041e351469883eb212101b66e18dcd036635140d7855d032a06840d98d45033633a41188dc900722e9423685832852136c12e86d50e061de42418d311eb20d9403641b39b921f740d0c195084e16bc0d08ce9036635146e481b7174a37342618101007215746e1803f28520fdc6c686d50dae1b643818207186a0d5c698820f186e12d421f43578dba14fc2a0822100ba040404881211f9e1b0c1ab85bb0fc63ff43a58e5306d916be00685708b0700e40fc821120f230d20cac195001a15b20cac00d15e2372a083c5970af200e45d294290daa1de469c8dc709ae48bc85e859e801b00340c2406da45e3832006c06d1b92149c2ae8dc3032a15ac08384a3001a3f8c5d2400d801a00e401f94290dae1d7c30a842782aa37120cac1950946109a0cac06d1b92370c00685270072160c0db81948b0701b46e48dc3001a149c01c855d27e606565d2803f28521b5c3af8615083637141fc8ed51b8d00362ae844508a637140068ba4820f370c0368dc90a4e00e4213844302aa37141fb81070b062e9401f81952851160e2b5855d1fc5041e6e1856b088615742558c35020e014c21f8d4503f2083c69885831ea62e922c1c21f00721f82213cdc300da372429380390aba109c6e2800d1daa2e946e38453007e10f6a1484a507f20652213cdc300da3724293855d088a0fdc2ba814d034206cc0db843f19d235145d28c35007e2bd42558195a4361b5a036c18500da14c40b28195219d01b603683f58aba133428042a39b9a13442804195994a4e7a0c4c16f1a61046ea1a88f480db128c03681850366046c6a2406d894601b46a2811b030b43d40b24175830e2e920b2c5971b99046e293855d0846) (q (ReplayFast.packedGroup 6 0x131c01c942901fa1b5436f8d8d0ef21d744968d39170a008e32385791f363742008c0091a8a08c49cf400b8aba128c00582a31b91002e00a868b1b8d00266e18dcd010600546e38009098e37142608dc90992374432f8dcb001a326c0058ba50076424436d87230dae1d7c36a8735019612fc2ae852907f2106c25184a908f211dc61a86c1012e34c411b8bff01da01cc6db81951b7207e488f92e91b15002e00a8dc70012131c6e284c11b9213246e8845d0c2500266e180111ba2020c6e580090886111c3098dc4801300446e8800b1b82088c0418dcb1b9a00546e38095001a326c2ae8009174a00ec07c802306462ffc11b8d3103f60622004c0111ba2002c6e08dcd0aba0264004804d06462ffc06094d51b9d00260418dcb002a371c0068c9b00be002467480f11b92370c29484a5009103c60318dc51b96003464d845d209a370c8f58529112d01360058dc10106372c11180151b8e02543da871d01e230d42d1804d1b9103c6111800d193600e42ab40118022370a011c05d1e7a4242008c00b1b820cac11180831b9600546e38095001a326c01c852900462e94008805f0012018c6748dc501fe30d40788049094a372429d845d112d012600a8dc707f2003464d80490072106c3b087670ef21bfc23f81430af207e40fd929b1a6103fe2548b78802300546e380950106372c0058dc104460cac0118ba5001a326c00880f1186a03cc254942f0ddd03c622191d8802300546e380950106372c0058dc104460cac0118ba50022026608080f31b9230d4026cd6b1b9d004600a8dc7012a088c1958023174a0fe40068c9b0a52012401c8f810dde42c437e87650e6e1c7420d84a3095230d4026891527be07e417880ff204236e400891691f8a36da011c05d08aa03e479e80228017020c6e58dcd048200546e3800d1936157411e80c109a22f546db8dc3009214a41fc800b174a073402e845501f2008c36a86d70db21de43af841b095230d404b8b191ba20784242821f044215e46988ce903ee04ac1ec90728017003464d80831b96370c2948dcd002a371c01c855d001637446b98b19186a02642548b79023e34c2005c00d1936370c0248dcd047a157406084d117aa36dc12080151b8e0c940058b3b0132025c6988213183230d440684a91975002e00a8dc71b6e18ac6e1855d1b72373c2348f731b16447c39f877f0016128c27e40c181061efc6e540839b9a020c06080f10282041c08d88ec8283373406081318aba3b0a08dd1d9186903c60788dcc820f003464d820301ed03c606080f101e603e47038c3481e3041c26880151b8e020c6e284c707f603046e180f10e3e1b5c0068c9b0092018c04a80390aba01dc5d281310dde0c5c08d809701da08dc7c98d308237157408384d1002a03042104107802a371c0418dc5098e0fec0608dc301e21e2436b81070852018c1208095007237240c98101170a2e9408d86ef0263087c11086728237179c18b865121e63742083c0c1002a371c0418dc507f6131c3b780f18ef600546e3855d017a372426884fd0946069423f40bd8ef602f2060c2c11b8600546e380391b92373c2358ba528521b543bc80bd834a34e2041c15509b610e4200800d0a7215b200ac00d1936005405e8d45010630d410180f72a0a020c61a80bd1a8a003464d820301ee370c024801500720fd4251816f174a46c40ba40839b9a03046e280bd1a8a00540068c9b1daa020c22184611a622e940d286c0810708dc04140c1817a351406084b31b9204040068c9b1b86012401c80630986046c6988091023e087c0fd80f10f6a1be40a040f181e23734083809d0aba0c5c076823d1b820cac191831d1ba236e431b830708260ba208dcc371b99041e26b8dcc818303045d2891501e3373405e800d186e0852060c3f51b9203046e680bd1a8a003464d8c370ffa34c2060cdc30886111476a8dc4817b373426b922e817706f484340159b9a003464d80151a62047c0788c351b96157405e84b31b92370c05d80b901822e9407e85a903f63514118810704b9030605e80f1186a370c2598dc90946372c0068c9b0182371428987610eda20842d18ce920663512060c0bd01e230d405d80b70172003464d8dcb1b8614a42598dc908a214ec00a8d3107fe03044a080c588c6373a060cdc31b96372422884a30122003464d855d03f63514118825d034633a402f82251b9e118c3f48d0d1b722f646e840bb801a14ec6e18c9b1b9614a405d8d64817b135c0068c9b002a34c408f80f1186a372c01c855d1b8602f406080bf27be07e40108ba5204216f424c86f9018a15e482840bd801a326c6e1804909ae0054698811f012203c461a8dcb0072157417880bd0042013402a849926ce2e946c585790c4e017422a86c11a8a0a7c18b82d71b6e098c16787390db21b14a1483f71b92081c6e240bd9b86161c26b800d19360054698811f01e230d46e580390aba02f40fc90210df21c4c08d8d450262127446188af0af2075c0628225044e16a46748dc1174a0e24813411b801a326c6e580151a62047c01c90210dfa168c6e481870476046a098c62703f234c4006855d042a0a7c16b8db720d21f3a05dcdcb001a326c09880bb0a52370a098c00d193601246e140bb873a003464d80151a6200e40988d4503421c5c36c86fd1b86157414f80bb09ae) (ReplayFast.packedGroup 6 0x233420288c91d5620b20bacfad0fda3a943f787a1103e4a2c5dd864511a20e7c5ac90a280ef46f428d90e5010a34f2039c8d70d2e22f403b88d7117a01a4053807282e7029c034416f91961a6c4648eab272505ae46491ab11a21a6475586af0fea1b3445b893b019e06b40b58103117a4c5496f864509c24e14070416b91923aac8d588d10d3224ec067806f119a031446541658056006ca3641558d121a4428f87da82a70dd40be41439d820a4a0a0cf311fa23d1a098cf31093104be15e83e482574c2c542412590f2233a08dcc110759041e18a830f016e0b6401a41018c9205ca07fcc69273614e207ec555242103e655784eb159903062ee93e305e902f606080cf152e02f42e080b314ee01c452e8b1d01763c7a060c0f9016601c458e86270d6a1fbc3c787f70f661e8405e891302062092059c0c10166033c07cc07114ba293405e855b130a1ad43f787f50fda1e3c3e487bd1d4a03e45138a6b251228ec8d58a89152e444c70187c681f301c407c8a5c816702f4060822f00e2297444080b301ee289c07cc3b90a2a29aa059c9c901822a5c34b80bd00e22974117888101662004a058a9d1a1e0efc1208b2f19de12e207bc5c100f60a1c1449455092e00d2060c071163a02f4251807114ba21ec43f8881018203c44978a970776272407b8a1114d63c7c3fb87b30fda3a947d193310b4e15341e283c71dea360495040f7a5da44341e781ed03d60b5407b88b5185d03de01080b724ce143c71485bf0c4503c6081832c8183495405e81031a2102f605e8a8114d601c452e854f24721fbc3c7910100d20d943fb87b30fda1e5c34d850910fe24bc19e813b152e4cc440385a7175e151419584cb0452181a05ec07114ba29ac0fc85148177142c52d4071817602f40b0828101822a040b5879d1512495403880cf0e1229aa060c0bd125e030451d91ab15124bcc3fb87b301e2266c53b40f1817a030451d91ab15124bcc3fb87b30fde1e8449b892e818302ec52685630d6a1fdc3d9890a817b2a5c05d80bd150208bc52688810d2e3eb43fb87b301821704535855326624cb43228a3b01c218ec8d5826f08ea3e2455487e514ed03067d687f70f6602f45408a6b017629342a99331265a16148d58a3a817b02ec526887b10fe174c034836514d6154c34d92390fee1ecc54b9331100e169c77b86451b020cac3a284ed0dea1d6c1e483b7073e27248768a771c56058414082910e12301c06740bb818202ec05e8a8111022a5c0598069014e289c7d680cb0fda1fdc75287b31dea207c2d383b709c2191412089c907264ccc6308c07221604946d440cb8a36078c30690d70e99030605d80c1152d02f605d80b3110202f454b86b50fda3a9417a85e31dea207c2708645097a3f4c31e40c79c4a4b1a062c69b106a3cb455440bb9102343c92a8a97018a246c05380ba818b3eb43f68ea5019e031445f8a88818b4954067892f0fde0eec4e487c9110203145408069079e44341ac82c905b242dc23a84bb016e006457f87991879031649787ef0776272405987f70f661e844408ce7289a46ac2df922b247a015c4a68903018a15d42fe879514d61024359848d14ed0316059892f0fee1ecc3f787a11102049c4288a6b0d6629dc6ea8ef481833eb43f787c90f72033c05e8a81231e204444840bd8206244a05dc069150102ce2a98a6a813319248b2408580a60494107815281070a740044077819e48ec45b4073876e231202fc85b06e21832026c50b154501265de85eb0f561dd2005c00b1355011e059831080770fcc665819b04e900e65df8bc880470da41614015a6b22db49cd8590802319840bd812f0a6d00364bd8285137d002e3278649135100266e1800d1936008c6e58529007200245d280151b8e002c008803b088610f40d98dc8804700440aa800a802300440118dc8802300546e38dc300122e9401c94290dae02f46e64009801603140068c9b1b8600546e380111b9212940048dcb0a521144023894915d9011e0c28009801600246a2855d018d004600a800b08ba133c0048d450aba411482184ba801700246a2800b045a37340268dc5008e372c00580091a8a00447648ba5089e37340248dc2808f00440048d45001608b42ae81a704b900460048d45001608b412b817f20121fec6428164801737140048d450aba33a4008800b0a7a37346e581bd0b3607e481c80091a8a30d405d80f6801737346e280151b8e0fec2638ce9001601cc217805f0e0a1dec2408627008e179c33340479b8a00546e383fb098e33a40058073085e017c382877b090216dc31389670e161d6c40b84430022003464d811d00c602542ae8dd1210a19642f486470cae1bcc6c580470d86097c13280771a6208942bd87e30e96020c1df87cd06da2b32041cdc1073e0f2a03bc063002a371c04a800d193604741fd80470d86097c0048d450462131c3bd84810c4e259c2bc84430aba01dc6e0822907960e749ea81f3003a021203bc3a9253d017e674800d193600246a2803900bd01ce0068c9b0012351401c87731dba017e67087ce804704c46e64011974a002c0048d451b9a0044221903711d900460048d450462003464d803b002a371c6e283fb098e00e40088dc901fa01dc36a86df0eda1de43ae913112ce120401184f4809b4e7c6e440498012351411880151b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x38e2007c08b23b2021c00d801d0042013c00780a3196638c40098e43023e39240de93bd03a1047e2a48529088e14ec517400f996638c462781f902da08040de81a3046234d47248d0103de07c430b857921ca38f4254800f1c72111c29e8bcc801f08c40d184db246603b400792fb07a246dc55040a3810e008414180a3087238e2051c087009e32cc7188037003a006c00f808b23b2313c1fb83391abe03cc0518d35046e07c430b85791c7a131c254827b08fd028e03791d9189e022c043801f003638c40278cb30026390c19c8d5f01e60fdc3798da5006e060c08f81851c9206ac0e88d01094609a405183650dc235dc8b78e23225e00220c2c529088e2de40c28942867306f47248caf281d0a0e26d84d11c72390c009c06f1c620fdc0318087009e32cc3798da5006e022c0c191d9189e12ac82784450dca25d400987651c9210740d58d01050604743624319830647640db8c4f22a2227c659430388da188a17cc5e30c3d0b4e79890af05a5020e55d808313490b464af895b0c92258a162c0e707ae45c41c6413985ba31aa078c5c700e90256026850d0f5a434a048c16f0a75023e72b8baa80bb018402e82c480b7415c02d8fd0811b122c09c863a80df221403786b1110a1a5c446406f8452023c442806910d601bc3f780950fda3a943c0808d01221914067884b111a0a14427802701e2246c42c82f923562152078c66701270b7448d82d0812301bc3f780950ea2024404980cf109622345d383a3109d01be3f7806f012b1f2404980950c662232037c0cf110a01a418188450b82178c3f787a1012202540378581108501be3f7878100de4314420406f8b82239403a833922aa03c40374303910a01a43f7886b106217043a083030502178a047c7ef0f920c64861808f06f20edc4274379814e033a047c83d06f21fbc3e483192186033c3f787ed1d4a1fd436687a10f02024404a808f111a218c8fb90bf2516219c42c81f310dd0de63f783190f92430c96c80a710ed0c664358319019e029c4278379076e20f21bcc7ef0632033c3d087810122025404790bf0b022164151886686330c644464303811e024c1814319910a025404990c11f590be604a808f166508ce10b8d4d046218820f3c68d0a3e146c28e833d0496138c01a40b3846633bc18c405f86f2017c0b082f10ba60a3202fc0b300be0eec17c837f02e6079a1bfcfad0fde1ee417885d306fd0be603480b31f5a1fb475282f11222082c40f80a70b0902ce034805f05e2044c05983b7143e0e2406782f9144d0e26178883f1f5a1fdc3d987ef0f421a5c7408a9d0e9e4a8c50b8a2326ca2acc7558507077902ce02f9465019602cc17c80ce86f301a41dd82f106f2044c499405f80d20eec17885d300be24cc7d687ef12221ee4053837f9826093a02fc05f00d20bc40898d6510c2193202fc06905e2044c1bf8fad0fde1fdc1db8d65107e156c3d087b304520be4067805f191e287a1bfc06905e2044c1bcc2f11a590dde25a84bd016a0c8a1bac01b16a10dc61ea84ae8137026c04e80dd01be349a1b6c33d05210da661183579faa0c5219ec0330b9e0cf21a3c09b025d0cf616d812e866701a492642b385661812198d33b01310cae98e8290864b0c049f64323813a0d1a097c63d16aa190201cc12f00710c5e31689d916810c364f7806913d904963fc8124860f14ec027842a85fb30441d741afa07206bc7b893d9042d0bee2b286ce85ef091c5b142f3877e1682174c5510e910b4e24d8b7a83ab1444167403b814a154c01d40c79366339c0a790f5018d00ee01d85631462075406791ab14ce281c4bd878d0179075601d806914c906862b18a34807707542a4839900760ba416981a11e190ba688683cf05d2005c98b830710f90ba687582df873221b201dc1d507320534169910d079e00ec0a982c925d61aac66f8c0f12250b4e2a989de807707541698161073244341ac830500750b4e0ea814d0a9226cc6f882d306b243d46f942d3a4aa49149268d690aa62b9a0eac1d512024c9448240498652012207ec24701f90b462e0863d124e39fc20142cf8aaa481a165c6011ee90b066738b7d00ae10aa15ec16f18510a8e081806e853f0e7c2c04299892232a486f428587824d0213ac979027a242207bd45301ed046e95b811a819319a40644265827a0bf2131c5c9086d097e20784e684bb029c49a4153814e4bd2096c12d02a509362e58c54847b4f8c7044239a7c6335a115cac50d4d08a605e8a948007198c001422783063202112d23d0471088e06e82de843f4f8c71442138a9e1b9a106c5cd0595082e0538376826b011409a420987c20dfa103c6cd0f061ea48e184110b5a208a0fbc3d9280501363c787a1009907ce2488b8f189233aa0f3c51b21ca46f4338820f1a79078e075849883c30afc00440f781ee06b20ecc5c100ea3f4c8de41d79356002c68441b39b2a143a0d0c257112a08520cad0f50b2d064e57288e902ce2a7a0c4c4e9172e10448dd84b0830f192414d4185894605820b7c56b00e7235446b807302dd05fe28d859121ca4c7c960417d86f2236446b869700e623249c988d482d74dc4067407391ae01cc46788d5094605ac4638fb911b105d630d906e80e7235403988bd11b205d46b480ce80e70bc403988d882eb235446c80731f5a05cc46288b102ea) (ReplayFast.packedGroup 6 0xa5c6cd850310ca035c13b8574844326646de421d81e6032c08181bd1f72244a101d2bd01e506ee065839b0aea366a0d4cf1f1581060e034894b07760c3208ec0bd11362a12079c06914161a74065874f150101061cd81a9036a06ec0c18ccf1b0634746328041040603cc110811d1e9103de3aa80f68193032459c40b3822a08d42c840a39952163a02ec649019d010e53c8a7b00864a8c53b404394ee25f453c80a314f609f418283390086033c0d587ef0f72463c0808b12808729e405185d30c4a0ce40658a7b0d2e09f40b980430502452c2088a450a1a381480580b2808705cc17881ab0fea1b34399869702c210b425180b906820fb41f88c4f23aa19dc9ad805d1b4a010c10e86551a7d0c165398305067329e405185d306710c164348305014629ec13e836b019e04041c3436b94f2028c03481ab0fee1ecc53d827d0b8e0dac2718a630f4a154c322909b180e18ec522848f19710dae53c827d03f2295428a8a62860b29e4051806903561fdc3d987ef0f9229ec13e80a720ce44341e792ed05920b540ee85e108320584584830510fa23ec84d40a3874629c405191ab14e5028e4be8a7114f229dc53d864f01461a5c6c289c086970dac1a543a394e2028c0658a791d3a25f44e08d9914ed0e2679881e38b8204bc8aa81e311f90e1e53c8a7b1f5a1fd436680cf26e22912051ca7714f229ec7d687f70f661fd4366827d020629ec52284eb26aa29cc8d58e9d01450dfe2ad882c86f34b8c3c88a388283170482b812f092600840a081ac86d713dca24435f84a24ac21a5cc1109710436322864f02190ce64e0805f14e10c867178bc5089238da13ec27d2556287c53d8a7914ee0c845388339264a033a19cc0930672158c19dd1ab01950ce62e085dd14f61a5c53b8869174e024c48d86450c36291433580ca8643174c9558a1f0642105a197d1ab251a032a190c1ab0fde1f245388173221a29ec06782c90bc208a218cc5cf005e0b941af825900ea4b72184c4dd20950bfe3428ac285a726544ac42a78172515a151c3bf039e3ea2150cba11a82062c67240938136009c049427b8136024a065c2a3147a28fc34b82a1019628d408186b10fee1ecc74e8171826a1692065ca3f147628f495181ab1d3a1fd43668a3d01960a8c51f8697054209ec5178a3715a6171c51680bb03e628ca065c2a3054228c451e8a3f0d2e09ec42b8e9d100e05c477b839f21da28cc065813482e30a845188a3d147e1a5c13d85532662201c77b8645077e13849ff850d02e10a8e51f82a114d209ec51e8173146a3a7478f87f70f661fb47528a3b28a6029c5008f171dea0efc05184e107a50a8651f8a3d04f631049218173146a0a0e6458ba684f7033c51f8a3d264a28ea13bc14d12dd09d631180c084d31704133c6230bb909661af836a848b1d8c00b8dd28167096478280af23a5003e0078e2c815b096406a91a5184602b41ab80b28477248448f8923124a103c2af42378a363cc485782d31a3e365a118cc1107b508169098cde81332a2435a87f70f662a3443882050546040c067892b01320ee42708a23044f48846aa42059512080684d8a4883df099c6ec41e1a31a1f2a0e8c51d205d047e08f8292839b18449f4862e83971aac05392ed079e4434a1c8cfb054d06364a6817d850e26d20b5c39916a504b62b68e32811346ac0444127939a26ec6f589b88113022411440a3a6761692044c08926763a7491140899d3a16fc04485e30d5606ac3fb87b30fda3a949f1852d0146499ca268103047a25344818cb9024e3f6c2f6830912d2033c2cb93731c5e2f142d28453147d028e0448e9d0b7e178c35581ab0fee1ecc47f820b0b4a13bc5344089a35615b457881ab0fee1ecc3f68ea5247a02f404485a7048204b405183f3077e41dc71f944109de3e8c51f412d83561fdc3d9816b23562bc42d38241011215b42df86ab025a072c35585bf02d646ac578856d011204b45e181cd026e24e4081811302fa38fc5c38df721ce0784662417d817a51042778213145d04b60be812d0c5e08ec723412d869609dc49c81272746096474340898b7e05ac8d5839903a205f42b686ab011204b41f7818d024e44e495e41d1883e178a096c399235616fc355930506f604b43178fd92012449407492ed17164fa47408af90a4902261cc817d017a06ac3fb856d15e21ecc93381031a0602240e883ef044e18bc7ec900b199a0a849cc827483a34c14882818c837b24f4696416ba73a06ac3f7878f037a02f43fb87b30fea1b343f7878f03de290c0e8816a83df169c84d8a410a2a081488041d194a6290c190840f235628c20deca6f14c2294494491ab147d06ae3588fad24e101be0378386834701bc469418580de1ed20b6c6ab156a33e43074135a6762b2208fc1b9052d043e4a68532821b509454540ef86760cbc1f940a39d8248b2045cb17160e43e4582407d891e29d2031c5d3233900de14e83451f7a464a009c3ff080e1862007c00f0222043472180131722003c0868d5f021e37ec0888e4301de47646278e3900c6130c03e8089083e472401b8da5196638c46c78d6f05fe05b409a807312ea0d0c122407d801e0444721810d0027357c00985a31c91004e007807d021a357c08791d90356340411083191bf6313c17882ff235e3f446d2400f9c9a021c010800f20a6)) (q (ReplayFast.packedGroup 6 0x24441758a1d06de23aa009c4f1276a12f47b1851d0042013c00d8147096a3b94203846f0c3e1aac00982af00da0dcc349406d8d5601ac8af92c907e6070c1a8404f80d632f200dc147003614e43448691275612d200dc04f028e01ac33391ab0d5617c42fc820b1d6a0a341b7806d136611b400d8bf480db01ac0a3804f0cce46ac2fc85f1097a05bc7b19039012e199c021808525da3ad4146836f27d2448c02d933d0dda11d403681ab0fde1e8474d811080db165c14680e50541013e0a3806b029e01b402791231ea501b60a3806d08dd053e0358539276a1a243468691275612dc81c846f2a2e10d43059377039a11f20a3c06b27c612f425a9039091e043c0a380a7029e14e4344868d0c7a058c5ca846f051a3e24305827f016a24420b1c147029e14e4346863d0a3e14ec2a4806b097a40e404880a727c612d4247810f08be058c2f3817511c2269c146859723f60fb41f1837708fa05ec1168165024a2e840c887b682c7053c0a385390d1a18f403584b50916147c34682f902aa238c1f1847d111e19ba0a7c06b097a40e40a384b5029e0384a12881d02c5053e03584bd20724f8c25a848f00a6053c23685490c8a029c3b18b811a5905966a08b6701c9053e1848f8908e614c455b4147828e14e4344853b096a18e431b806b097a40e40538fd31d66178c0ac808702c5051e25a863927c612f4247806b2072014c0a38533156e021c2378fd305f1051e25e8f6300a612d49f1847500d640e4283853115fe367c1378175032a010c2be87a30fe206ac07280fb8d7236c2035c56b26ca4d8c0a38533029e1a24346869100d651ac0cf80fb05ca0b6c48840fb80d603ec25e9363029e15ac4d98533028e4d945cf81650e4a280c184847282cb01ac9b18147029e03ec25a848b097a15ac299868d28d61a24348819f26ca02c40b28d9f036a06741b8839082cb02c4346946b0b3a0ab40bb40fba6c6051c2b585330d1a01aca35814f0d121a440cf936509f203ec99e84b318a503ee9b181470ad614cc346806b28d6053c3448691033e03ec136817726c6051c07d856b136614cc346806b28d6059457b814f0d121a440cf826f173e09b425d84f918760aac19f838f024d05960359363028e053c2b585330d1a51ac3448691033e09bc5cf826d09ee13e483681b681f701ac9b181470ad614cc346946b029e1a24348819f01f60b8416d8893180103ee0cf827f06de09e2035c56b26c6053c9b2816501f64b5403540fb8ad64d940b285330d221a343449363029e50140dd80fb055a2b4403540fb9366051c3ca80fb1c6906ee0b2856b136650149b288a5258d05960dd8165280a0e6450641bb8ad626cca0292c701624f8c65793630a661a449b2868d0d120ab45688f87096a13dc0dbc39906e2332a0b2c56b27c632bc4d9940526c614cc3488df326ca031c3468689007605941568ad1096a138441a89de82cb4d8c2b58127036a35fa093c9b30c3e3fc2088c9bf00be2992087c6910fd6300a043c4591c21016e330871902f5010625e84bb08ce4b5200dc01b01a23d4a017c00f1d3a32240208203001e00bc065839b1d3a107c2bb915b1b36392c16592568083080c007839b1d3a107c2bb8bc2805f032c017856900e500be065822911362622016c40f274d003e101802d083e003c101802d1d820144079828b2332014457f810f036e14e2007c203005a014402d80f3005600bc019826f04e20a1c8ec808701ae035406c8111001e010425e849b1982433a020c1f11a6e0ed4488400f840609bc07985c5006600b4070800f0a5a04ba007c02d04060144043811101b2476406582710066146c21c81271d3a003c0e08040824f43ec311411f84de04ba016c127023e00b41cd805b019613ec76281f4824f00b41cd811f00b6080c07980cb090e0a1c27d81270c460a5c0b281bb0d2214e20ddc5fd144a17ca0b2c28706ea3b9c4a685f2824f13ec09a8e42823f00b402d80f3023e15d4160411fa0de188c8378999037500b602d820301e600b49f182390bb6047c54382210c462f6c09381650a7614e42a4868908764cda0b2d3e3150e0c643e841278406016c07993e3150e244208fc02d00b603cc08f80c79be2031a08fc0f3005a016c673811f024e1d1c267937e824f03cc016805b19ce047c805939f03720c84065411f819612d476a811e805b03cc093924f0d621fdc3d98165005a00cc087854902e105960938f310405049e27d80f3046a016c10180cb04ee049c143816504fa10e406f8e0884fb165c2264165828e1e5476c81650872465425342778196146c87a90e503c23b5c0dc82710d5a0a5c2f98652824f03cc27d8127019508d602d820301e6032c144931f09f6049e2cb9337024e41bc110844c824f00ec44d8d0e80b7080c079805b024e170411a814d276a43940978fd3262d08d602d80f3024e13ec065906f18ae0e6c8e48221052d08760f39174824f016c065803b09f6049c6c8839b03eb15d493f412781e6049c12b814d22fe3822093c05b0406049c12b814d262e005c67793b51a8602fc85781f501b2146c24d80a2824f016c0658913019e01cc2b486b50fea1b3409383311dc24b7c4c4405b81e6030408182030196087413a81d900b614b44cc823507364c5c2cb9433089908d60798203043a4f8c17a808d0182040c065805b1332) (q (ReplayFast.packedGroup 6 0x4403493e300260c643188029235606b413d906f0516349402a8465097900a692780430da606a43f787a1002b1b4c77b84e1096a11d474d8a64802720a400991ab002a013c87a816f002200a402089f51cd201241dd830d01fa27f2024ce6913ea2464168934b121d00a641480132356005487a804f02de152400880690d6a1fb43fb8ea50f66060c014894f12a101065a58b49166a254c07e8b4e805339e40c14015809e004c68c882921ea4394a02918d002200546aa824309f213dc22c8465009230440149407020e0c4c1a68c23038e07aca4c40158022013c00991ab0666501487a804f00b20044414851b21ca331c244805b016600540b780410b724fa41f68f710eae091c168405b82ba188202cc2cd09e501060089405073643940278cc7091220a487a8011280a005466d81930082090c0428d4d0c4234a408a80e71aae0bbc1d08d4a808305bc25e804108ca31e2027c04f010e1432027c32d002646ac41480110073091400dc0691a35004e41490f50026119425e90e5280a02146a680130022501487a816f08ca11ac25a84890c3e117c2a480150a360e6c35686670b3e0454917882b0eae039c3c383f3179e212404c80090cce00e40eb40138a364394a028013207201242378f890035012628d90e5280a12cc00dc0850b29004e87a816f0022501400a918d0736004c25e805b018201040bf808f18f1004e87a816f002250141cd801521ca110c7188d010a361ab4027866719aa20ac71c8e5110be0e9c00483f714ce369413081670091004600d801309f21384035801100b214cc29d90f500ee044c0d7828d0b2e028c03980e5174236c40c7819719ca066c6a040a3906a044203bd33d1ba606ac3f787a1008614cc28380678afa11d425d40598036004c27b84e10a92116423280590b2e019c1ac80a7041644342b78cfb0409019e3b18ef51a590166009806b08ca05bc84385c300b2019c0ef939f0189019e28d82330966165202cc51b21ca016400d92bb127e244202cc01308ca01ac843801b00220a3400f8a1d00b201dc488835904ba44347468cfb00cd016600d8011051a004c0359087143a007c232845909ee016425980530a721a34051820b161e05b2051c0a322f6263a02cc01b00220a34009806b210e287402c80eb04ba2442075c53100360044146801300d6421c50e80eb04162442075c01b00220a34009806b210e2874232816f021e028e14680a30b2e2f3c7fa80eb1b69043e146837d06f6395c6838ba301d704946c340a3851a019e6ba8d468023004c02d8011263e0154692846509fd016e5be84650bc9004600984f900d63d4c02d84f727c60dc48d5801b08860a2c8578f311fa209b4679844108ca0fb429990f5085611f42cb9009002208b40738217124e19b4259806700e61e1c4298bed032e3622033c5970076214a02dd1ab002601ac11284650a6605545be401ba7c6019c02d8533003602e429a835707da2254641401b80ce016c87a85970a76006c035830708561fcc029831507da0fc40398e47178a065c6ae4067a7c6004c27b84f900d60d6405392ed0d7e443416a82d9180208c40ee8367196a31ca02dc16f002601ac843801b00b6019c043c0b927c613dc87282a71c5608cc0a481df06d200d2033c0b90b2e138c1ee83ed07e2320c804921680b7004c232816f00d6421c00d805b010e090c29880a31946019a051c4f71052028c43293ec80cf01ac009801b210e05bc232805b0a4e128c22180430b2e03ac25d831508ea0fb41f88067189a329c5e28e2f0a2e0cda075c08700d6090c009908702de11949f180b718e6048c062ce4d17d634841f7818b1b0d021e009854908b211949f184f709c2439429c80430b2e141c346851f2446019c23a84bb016e31cc126873b0c39016e3f990e50b2e39345f58cd307de06446c3401b80264f8c27c84f709c25134081894d0a66152423281b30d7e488c3b4401380d6004c28693e3097a40e405b801b1b3e021c2a4816f08de0d9c087861f289a08f4639808502464bb402d80c50bc61a1c15940c58c3e08f405b84b508ea143413992c90d2a031477d876903561fdc3d98f25125603ac97882d3170103ae4ae893b12c10316021876900db03144ef405b847a40e419385e3058a0e543108597242d006e00d80432356004c25e80b1016e12d423a93e30a1a01ac1b3810f00b6122c55b81f70a0e019e2be87a30fe206ac3b4405b885640e477284a108de03ac07484d900b601b404292ed00cd01b629c932b0031019e298824305de019c1f68c0a80cf4be42fa8b9c80371aac8d58013097a02c405b93e3096a143477d90e50a3648842448e1f115600d409186bf1f320dc41c8839707da4964187401380264634872851b00363464455806718122442033c3590395006e00d80131df6146c872918d00d6019c96184bd096a178c042848905ea47e479d859e80cf004c30f806b009e32f4237404f8a363e2465590ce8037004c98f90e521ea152477d806b051a0a2c8d58243002e1d8c0de85851701004e009804f0036051c035806d235612f425a84a101d603a402d806722e2053c29c87fb07c611f20a7c4a1270211d402183651ec625c40d587ef0f423a6c5338913254606f2033d3e30bc62e4c17a806680db004c0278147096a027477284a108de03ac30f828d0416) (ReplayFast.packedGroup 6 0x6ac3f78013008a1e8400a804b0a36010c28e868d0a0e003401c824b14b6014a022c04f05020112027c1ab002a012c0068013009a15643f7404d8a361474346834703cd012e03481ab0fde1ee400981610502093c0068013002a05840d587ef0f720a043f68ea52206174c1958c0711561914533899d151900e60d587ef0f72004c01c8160802b01a4009816103561fbc3dc801500730a041274015802a004c01c817310c22862022c01302c100e600a8861002a004c1dc89a2802b00540098a40802b06ac3f787c9007201140b98015165216c4a1c80432606462a00ac039008a0054a1c8042802b01140b98359073a06ac3f787c90f421ee400682f1009a00544518b2b0b62471423d918b009610341648df5076614649ae401583561fd436687ef002a033a026c04502e60d640d587ef0f72463c2eb8b2b0d024a4a022c04d007207e40d587ed1d4a1fd436687ef0f0200341788a5d09d60ff45b08645063e298442e8a1b0d2e4dc463780cf214611d485f84ad01ea011405086e1030a0f0c5dd404d94b229749518a608073494c00981ab0fde1ee40b0828102e6093a009c039001a004c05c804f237a00340d587ef0ba6010c0268a6128b6004474e85970aea1a0a026c55b0099013e01c800d002602f40b981ab0fda3a943f787a10d2e2eec951804f0086207c322874f0196004402c85c7214602ec23a829f143501666a7804d14b1013e01c800d080a004e01c800d013605cc0d587f50d9a02f40ed92a3135a171c00981e9171e032c322928c80271a5c02180bb0e9e004c929403980d2033c00680bd1ad206ac3fa80cf001a1f0454686ab0fde1ee412782810f9216c431a804f0f42174c0ed83cf25da443416c82d5059242dc23a803914c247040658059187236fa02cc1ab0fde1e3c021886d02d62d7201cc1cf00724ee2029c9331456375c537404f80c6003200dc0750ffe010a006c1ab0fde1ee405e800d231e4c94985400d80be01a400689f7014e34b2006c0cf017a06ac3f787b9001a175c2d685d30cf61fd4366801b008620546248efa803706ac3f787b9001a175c34085ad1175003600685d300d219ec05e805f03564c2c06792a3014e271435585c700360dcc759869301e2141c52d80428037033c02f8069017a4c2c95189c50ba619ec34b800d073221e4146896500361894008943b0ac2013c7d8804309221e4c1f68a930709013e09e85150221006e0d587ed1d4a345444c400d817a017c00d930b019e4a8c4e2804f0012259402f80bd26164a8c4e285d30cf606ac3fa86cd0fde1e8415d86770c8a2e3c851800d008611d474d404f80d2006c06780a71d664c2c0d587ed1d4a3454a12401b8ba601a4146805f03561fbc3dc85d71b4a16b430f86ab02a6006c0048eb30bf618f44e3401b80d2174c1468da50c3e1aac31280bd03561fbc3dc85d70b6a16b42ec910300be1fd43668365052a07bc00d8d930e4e1dec0278645036219d44968da0809f19ec008828d02b2278c6d1401b83561fbc3dc91030fea1b343998365054a0aa41a1801b0ced01260b7801103ce14ca019c0111a4a30a401985cf023d010601980d7044500fe0f282dd07622dc441c8c1080730044833835921ea4f2c65f85750c9613149da85d08057154427781868053419c1ac818d2249006e18f832905850066149846d019500563e487b90b6203348e24013819600460098043002a00440368011002a1da2008c01126ca03fc00980190a76024400d80c1073611ac2cb9214804b4d242bf401b8026005400c85390a3e00440ad80b90071006600d80130b2e0064015801126ca03fc8d582f50bc608ac35681c3073609b480182710d2614c46cf84e1159e00945458e6319fe38dc29e8082804b1ac43fb87b300e648642d5401b8026165c00c801126ca03fc1cd8cff1c5e00cc0a881f90026110c0e180291ea62f1401f925f1aba084412892c711f2087a00cc01300324f8c29a84bd08ca13fc0a8814909760c8c01a801500220c9401c4019817200540a88149012e00d415e853505da092400883630026006401282f50b920f8c00d8a0c803302e400a80970022006434982f50073006c3b140198422083c057809700224d9407f80130b2e1ab411f843304c603b4009801126ca03fc1cd83f3003203bc64c402582a2025c00a814901720bb4124801106c6005400886930d5a46ac01c40198b2e11ac90b40158026005402081c327c614e49da868d0a3e012400c802501720d2c00b4025a7c6086c96384b905ca0092024c5390d224ed40e19333016a4ef427b92c704320194171811a808300549f18013029205440208535049200d402480b9002e123c1c9874d1841012600a93e30026010429a8151029212f425d8465064613fc00b804906be1062024c84d0522262a020c15103864f8c019804106964b1a020c0b9041e096400b401580220054009804100e60d9c07f8597073633fc726804908ca11ac25e9217242a014c04283e917dd01260398597060e398c0c78bc480834f8c00993630c62369c6e940298022187c726839b0ad64d8c0da8126802b0044927806927c6004c021802900761abc3f787a1008200549b186311b4e0ac2020c013008215ac063404199ce4f8c2cb801101fe0b04121836702de4b1c029808517e62fbc99783e307d202c47a992168053)))) (q (q (ReplayFast.packedGroup 6 0x40068015000603cc007801105fe06a43fb87b30b4a13843fa86cd0fde1e8401c8043184e11d48518ceb0c8a1e945758b371bae255201cd05f03e607a2007c00d0002000c6a8800f17761ac43fb87b3003600e41e08aa70a0a2ae201cc00d15aa1414571401b95d20f0455f400f801a2d345888b3709d61bc2001c00f06b200040068d1b002a006c00185c7001e1a4435580010072189401d85330532165c2ba8e4d06e606e49da93528077032c0068af3023900e62e3946b06b21a440d587ef0f4200444098ab7093e010c0068c2708ea4fec926401b801e0d741ad83590d2206ac3558001001a49340b083a70522015429c87f70f66003452b8a471502156c6789472801f0004007867b0002003400781ab0fda3a943fa86cd002a171c005801b102a191440f80388037006c0088015001e171c35586930a0e06ac3f787a10086222c2be857f08ea073c9768b0e8037005400185c70d56000400680cb0cba068400d8cbf0c4a165c7498d6d1c9a07042ba401b8ada000400a85c70006003c00681a1051a1aac32e86930a0e06ac3f68ea50fde1e8431280a7115a09346d98bb9003604aa01cc9f1262a2d32012c07b05ba5052007c015001e00040d585c70d561a4c2838025001a1a1401e85230076163400690e30fee1ecc3f68ea50b4e090401c881f0c8a301c0e98589249900ee3fb87b30fda3a94006803a807b1fdc3d987ed1d4a1fbc3d0800d008615f423a803ba146191440f80398a862c42012c5c70d561a4c0068cbf0a3a0134125924c801f005482f85c70d561a4c28381ab0fde1e840008003001e147c0088cbf0cba010c012819f016e019a012c6250499003e2e386ab0d26141c0d587f70f661fbc3d0800d0d0a003c05c8cd9237a010c7668024801f00342e386ab0d26141c0d5800f0eaa4932007c0430fda3a943f787a1001a003a017c0010cf5003e3ff8a848003022491e91ab0196158c00a9453000200e4007891b24aa226c0ed400f8072005400091ab0196158c35a87f70f66003c2fc8ba726864952007d1ab011e00e400084fb0196003c2b1802f002a15b4096814323b22d6c3798c051e72495411d83f309de06d403c8cc88073000408191ab0196158c35a87f70f6605c2000c015011e46ac06585630d6a1fbc3d0802f0072076402180010ea63f4414580e120ae09c423a90fb0a0e15f2000c0150072000c8d580cb0ac61ad43fb87b3005e514c2e380010482094c12d859d01da0b8c95f9254800300542e3808f2356032c007803903b2010c02c872f000642bc00585630d6a1fbc3d080c9007a3f4c7e88051007617e4870847500c2073c60b8c1b16be0afc2298081246e31ec0fd800080c342d4983403b819607f40f880d5007501662b186b5002a24cc34b80bb116500f68d5800f002a023c01c81d9000642bc07086450bf200ec06a81f112220ec41df8ea7266d00ee28186f30ada006201cc015011e3cc485791ab001e00bc06494530b8e00e401d80e120ae26c433285f90bee00f4030891100b230442a3864280c3032c0998ed70b1a04b48ec821680b3415c27d80cb28a6030c48894150d22239c14b83ed023100f6129825b0c8500ee00a808f1fa201448d589990196003c0964039802a023c8d5800f01963cc42e38957025e3f44028812c802b016400a80890079005602c8039002a021c0088274802b00f401c80590076018488692ed03da00548c6931f04de00d463986231b29018601d803900b20184032808680c300e401d805900c201ac1174061807201640348236807701d40ed8075007a06ac3fb87b300720164886886d073208a401d80151fa601dc1b392c6807b00e4005800f0022018402c80392356003a01cc059007200f406782290122156c35a87f50d9a025c50a869d00c5025e324832e812308a40678a610c924cc4529408f879a080a041c9cf13c101860d587f50d9a08a4067808514924c943c680f904d500f60d587ed1d4a00e400580cf045200f49b98a8c807b4c943c68a1480730164005836503561fd43fb86cd0e22020c047839d221a0f3c16480890cce45ec01c803d02ae06fc5918cb7193e018411480730cee19d42b382bf09ca068c0cc403d811e44340418039059206fc10981570cce00ec2b88cd10b0a29ba01cd10d22f60f3c02c800b073200f41c6803b007239541f981a71d92495a047c08303b6020c92a93252489021e0d587f50d9a08a40678085264a2942042c3fd26e2436a041c03b00b2002c0448083122606f466f932526d6271a041c103017a06ac3fb87b300ea01de84d8a5080eb16143d2406d8022003a035c05900d30044007851b0a6602242ba862304710196008800f289a02244a281e1091a074202cc04b019e3eb43f68ea5103e1924114404b801a2a12022c5710031005600a81608017262402580590d2e011414187a5130a002c031c74f0675017e2ad8f1f0fee1ecc3f787a10f1e19f202cc04b1a7601144848017130a016495180cb02ea260202dc1e5002501662b1889b1309011602289851312016400880cb1d3a226a02cc04b008a20cc46e898513123eb43fa86cd12ee13ac9b89355130633144c081e7009f46ac8ba404b801a25fa022c00d12fe35844c48f1f0fee1ecc022897721362612022c8db1212040c662403985f2177a00ac0112579004e2b98eee801b) (ReplayFast.packedGroup 6 0x1a3c2e390c900ce0efc441802080ff026c16e8079981a006a03bc011091a515c86780b11d86488203ad2e9089501c61dc804680030004541406f80020432036c001164101ae000808a80d3000418b406780022a2a032c00101c9018e000876280c300046e9405f80021da202ec001287d016e000833480b3000406940578002221a02ac001163d014e0008a6c809b0004556404b8002293a023c001145100f60008a128077000452f4039800227a201bc00113f100ce00089fc805f0004423402580022cc2010c0011531007600089d2802b00045654013800227ba007c001126100360008986801700044c6400980022cb2003c001153201741144005961a010a001c51b0085000600280070012002c53081ab0fea1b340008a590006040c5208a8f14b9002e00380050006040c1178287002a170493394530002079c03888b90d621fbc3fb87a10f66002c4cb9365185214e422f8eab0dda1f9423a80431d36426c521400b802a0014001800728a6040c10e4009800a001c0d580030206156c11487f70f66002401c80768013001400380150a4e17040008a8d1a9e02ec04c8042800f02f40258001001a4a8c53e4005800a003468d8015001206ac3f787a1035a0014238804311fa11d48408009000a001c0368d648013000400a81ad000e00140048f310d5a23fc0f14009801e005400081ab0fea1b340d68281000e002c4f389eb00122792005c0050002002c1db8a9b15c200dc56f400f800206ac3fa86cd000e2b14002800b001e0edc009899f1b0a2b5c3278ada8027001454e400f800e0014000800b001e27444fd89f313ad003e0d587f70f66003c4f08f912135003e00081ab0fea1b34004837f13b90026002864f00120ff44ea4009800e002c1fe8082800f00140068d1b001200140018001002a514c2e081ad04f223f40078471091642bc009913902b602bc7e98371000e039c795852f2439004e449825501da0dc49c3887c801f001400a81ad0712001400a8001035a23f40078f89092a000c0048fd101c2249c73f833f1d7e21f467e857120060062007c001002a06b42e08279000a000c00f801d00ae015417380e7270e086c1ea887d07de4872004c0050006000400a80090042004c2e085e31c56003c0f140098012004e00680051a35002600280150b82178c7e880e10c8a00249988d2c801306ac00a85c10002003c3fa86cd001602f498a83fd13b5001600a8025000a06b400194530b82004c02180090a9200cc017807d011a070c60884b90ea60d22017c013008600242a48015004a00140d68003004e1704000814105c63cc47e8906f00a21754870873b141e13741814013802a00140d68003004e016a004c00100060054002802728a606ac3f7878f007a3c2c2bc803b004a06b414085c111c6002c0178013008e01b40199365132e05044d786ad08ca11ac1cd83ab0d26280c00484311941011e000800b14b23b6c5028037137900f609b803d0482000c00a8005004e00040898ac51f4900f60018015000a009ca298025035a1704798803d04364ef404681c31fa631b201ec0030af2005400281ad004e050417281328077005400281ad0006009ca298bcf270217049c380ed022e212425e805b000204c439d4005804a0004017803b0c3e00f4023917d27023afc1468003002a002c0b08ac7002230741f683e707e20014a4084b902962bba023c001000600bc01e861f0076009400a800b051a19ec04d879f17620e6c1f183ef00fe051425c83d3114216cc4ff8a0e807b412415a82b7255d00ee00a82dd000607e4000800b0c3e026c01f81ab0fea1ccc22b803b236a011c1b6403b85020b74178862706820d3418582c3058e0d541ef86e91bd900be0538014804b005401280a701e5009600082690029000e05e800d005e2a140008a7d0006009400a87d9077e500c926402f8006005405381db005e005400180a7000208a40d587f70f661fb475289df2516154c100402f8452000c00a80a70b8206ac3f787a10002003c74b804300a602ec9518a58800700340018a850006076c00a8025000209ea001c001002a0094001802f04f6288c01cd2a3045100be000800b13421b443544003802a00bc0b08281004a0004005800d14fa282c7cc80030da20d045108c0505ba4ba402a8e7f173d00be0128001002a002c006802f007229f45058a850eaa1b445104039802a009400085c115b100be00a8043005e17040368001007224ac499892301764bca01cc001002a0094021802f28a601b42518ac500722854546888914c24bcc285855b0fde1e3c5ae852b04d2246c09d813f1456110c03787288073010c01280150506017c000800b140a286c3688a58805f003449480f30022295c02f8a84804b343c99b800125464bfa007c01104cd000e14e8fbd25e50006000800f005d000600680010006003c68d4003800600542e381690049000e000800d000603cc00880150b8e010c17f81a9150a296c05d851116350096007800d00020ac2007c001001a000c0798015001e0724322802500220bfc5c08a84804b005400781c90cca000c0b0905b0002002c82f85c70602092c01f82dd0392303400d8c051816245402a827101c600941f185f71e65006e1a7865b1845003e0078001001a000c079801105fe06a43f68ea500722d3400d8f208073)) (q (ReplayFast.packedGroup 6 0xac00780e925da005c02b825903f20e741f4825707e20fbc1d781790d1e18ec33184df057233fc6fc8e211a66397c090831d0e35003e06c8007002e122c24984cd09aa46fc1f48257075e12e434886cb21ae0112004d2ed000e005c02b8005005600a410b82150b1204dc007847510ca00d406a80af020a1b242cc803107fe00642a48009075e0f8c0c08f1b242e01cc0af803a8013001c015801700ae00a410b8589001e219401a8105000a02bc2cc83ff0032152406a86c9021211d410a813725da00fc1f183bf07063c6c90b807302be01ac012800900aa13ac47b403f842e21941ff801925da348c1f9403584b202fc17e836106ed003e00281a5000e005c02b8d27005600a410a8589042e0964002800f02160424082803f07c600d4346824902521cec31d8041080200642b6804f08de2aac2fd8b47001900d6003801700ae349c1d28589042a096401580350246051490b8072806b00d43a6873b0c76180c204403f800e00ac00b80570052085c10a8589001e09641d784b90d1e0d8401f93a5185215d410686ec807f0ebc10b810907e61a3c00380170216096433c81330bc6019407d400f800e00ac00b80bf05fa1a445f9800f24e900ae04d8016800b001404e80d101b6037406f8c2b007d0016003801700ae0014015803f005a137c5e84057909a0ecc1d8868f288d00160038017003e09640148589182a2fcc01a83b3000a33044a3402984a202aa00fc01f005200b2027ceef035901260038112807f009c01f404789de032a021c551019501062bc8524807f164c021402d8b2a010a015c495008500a624b8042804f0794021401f8a42010a00dc01f0081003e2e68812800f08a4010800f0002001c0218027009600a402f802b09d6033ca0b833d00ce00b4065801b2172081c322803b0f62428c27185a50a922f8a016c021000e010c014805f004e012c275941700ce00ac0678047005a11d48518645007e1f541fe403f9d4a19fc1cf86bc805b012c275804300ae014c9b6855500920292014c02d004f001c02180210052009c01580ce8053001c021802100be00ac067806f0076029404a40078052012c01f80cf00a600a40258007001e0004010899d18ba202201fc4910eaa4fec02f4007804219143278007171e019a014c00f0002008402b84a3007e00a4023805f009e19140039425180e0b5c8518497092a01d4076805304a2077c2c48215187e00d455b803d02920de401d4075892a0e0461b80ac809f13ac010800f0002006c065804f0076014c2a5829a809f200c02980730aaa0a6a01fc04b0042019c2759416805b012c010800f0002009c06780070b62014c35091d1008600a488487d5010900a6025803f0052014c01090f50a9200b201fc021001e0004025803b004e033c2758414805b13ac14d40298c8a0724003400f8042015c007804b007e08a40278027019e001c03c803d00ea00a40be803b005a010c61f8289079a014c065838b251100b623d91ab0196469c3c2802c80f316fc2ee86a30452012c30d80cb09d23be2027c03f001e012c04980cf001a019c2db80210c9e1c54042803d0fae1f541ac8f14807f003c0258021007e017c11484eb009e505c033404f80f200ec28d804e80f3012c029825f067501de9b28072807f010c010803f045101d62df86ab0fcd003e1148103001e008402b803f008601d4008944d047a01dc06581370f2a01cc17d87af0e1e0bdc00640758452008403a80cf0206017c01f804300ae01e403d8af12356019c34f8a7e80f71f7c9b4407989c2089a03ac10300ae246c02f406f8452004406584ef282e019c03780750086014c174855121ba009c1cf804680eb171c03a406f8452004406584ef282e019c2e3806f008601d628d86ba80df004406584ef282e019c02b806100c6029c01e86a31df2191403790a305ca11d429a854926da014a038c4eb009500fe01f802b019e015c081804b09d601c401d81e700a614cc2a4829b120e4db2038d0b9019601d4840847521c2191403888090d9a0ff203ac7a7101601c694591ab00cd00ae9b7804b0056040c01fc00f007e01c2015c02b0076142c00085b100ea00f435193951e86201416487a10fc61ca48a683532632011a03ac00126de012c03a80470772040400740758c924bb40e7862900a500fe0078027019e00ac01d826500e6001c2bc803f05be00f201fc02b00761a8c9ca88050f4245340ff80a5168900ae9b7804b0022032c0158052804f08a401380a7007a0084006803f00ce0bcc104403f85ba008403780a7007a1a8c2e3807b08ea00fc40286b6804f015c16e802700022dc422b813900420a043868066807f1e8401f80431d36014a01fc755007d006e2748021113a469c3ea8ea50fae1e042088743019e0a3c03387bb050216b42e984a300ae006c0238285007a1aac221862518b201d200dc2dd1796303422b801b157a39da03ac229019613a403a8625069e140c1f68e4280eb247418a403f80fe102c8c3803f17960b7403c804b021201d404f834101ee000416e868f0b8e432403383bf1182062424a80cb0c7e191426984dd0cee2ac43eb87d50a924c447529263004901fe04d803f0102026c14080f700020b7402590cd00f6191424b87bb019601fc66e8311015239fc085891517e650542fb860908dd020614080f70002) (q (ReplayFast.packedGroup 4 0x1f443a9805108ca0fbc5fe80728007000c0078229001a2bc41a280471c750016006822900960004024800b000a000c01d850b00221f5c3ea87a11d4a008401e857d0d46241c35b4011933e003a005c007002d000e003800502260024010803d002e073c037800b00a600643cd80768003014c0098001000e044c00880030026002e0388228800715540038017001e16943d886cd003a002c16781d50a0e000c04e802c80170134005899f002900760e790dd004d00460398257029a4c5c10a93df002244640b781c48003004c00080a500a6017401d804b1de21e3c3d6909b0451004e0038113002e003c0028009039e004c02c857f0f461cc403480a500a600f41148021001a01949df9347068a008a009c06f0041004609a801e801f00442708007006600140078039002e029c00e802f00b60f4c15180088023001c002800f007200240e7914d0f421eb403685a4801f00140038037001e00440048047039e004a00fc62509f601941468dae801f001c02d8017014e00240e7800f00e64d94009c0130033010c86e400f803a1e6c00940038006435c013801f04b22a949ba4005804e0012004c007002e001400480d9001e08542c491bf00320ebc1f18007002e00ac0d28025029205142b8831b1c8d00963a6808c80331a3c046400f800e) (ReplayFast.packedGroup 1 0xe018c00380610002001c015804900161704002800903ba000c2ee85e300fa070c04680ed1822006c25c83d30266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35119 : (runProg 6 (evenMask 217) (s35119,get4 s35119 0) p35119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h84 h90 h96 h98 h107 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s35119 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z657,(R (R Z5315 u26 26) u90 90),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z6893 u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7700,Z2649,Z2649⟩⟩,⟨⟨Z185,(R (R (R Z4304 u26 26) u90 90) u120 120),Z185,Z185⟩,⟨Z864,(R (R (R Z5405 u26 26) u90 90) u120 120),Z864,Z864⟩,⟨Z1894,Z7071,Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R (R Z7830 u47 47) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4873 u107 107) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1090 30),(R (R Z5705 u120 120) u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3420⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,Z6759,Z1378,Z1378⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7483 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4042 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z710 7),(R (R Z5334 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z6933,Z1770,Z1770⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7738 u28 28) u47 47),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4582 u124 124),Z268,Z268⟩,⟨Z938,Z5444,Z938,Z938⟩,⟨Z1923,(R Z7118 u28 28),Z1923,Z1923⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4941 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z5777 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z7290 u47 47) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨Z576,(R (R Z5145 u84 84) u120 120),Z576,Z576⟩,⟨Z1461,(R Z6803 u47 47),Z1461,Z1461⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7525 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,(R (R Z5363 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1817 u107 107),Z6988,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7760 u28 28) u47 47),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z297,(R Z4775 u107 107),Z297,Z297⟩,⟨Z982,(R Z5498 u127 127),Z982,Z982⟩,⟨(R u7 Z1981 7),Z7153,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨(R Z461 u26 26),Z4992,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1182,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1182,Z1182⟩,⟨Z2209,(R Z7408 u47 47),Z2209,Z2209⟩,Z3528⟩,⟨⟨Z592,(R (R Z5200 u26 26) u90 90),Z592,Z592⟩,⟨Z1566,(R Z6843 u28 28),Z1566,Z1566⟩,⟨(R u121 Z2538 121),(R Z7588 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,Z7030,Z1853,Z1853⟩,⟨Z2850,(R Z7798 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),Z4809,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,(R Z5548 u120 120),Z1062,Z1062⟩,⟨Z2030,Z7198,Z2030,Z2030⟩,Z3372⟩,⟨⟨Z497,(R (R Z5055 u120 120) u127 127),Z497,Z497⟩,⟨(R u121 Z1280 121),Z6716,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z7452 u28 28),Z2258,Z2258⟩,Z3632⟩,⟨⟨Z631,(R Z5267 u127 127),Z631,Z631⟩,⟨(R u96 Z1638 96),(R Z6875 u47 47),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7628 u52 52),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z669 30),(R (R Z5319 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1706 u98 98),Z6897,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2656,(R Z7708 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4309 u26 26) u90 90) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z909,(R (R (R Z5409 u26 26) u90 90) u120 120),Z909,Z909⟩,⟨Z1899,Z7077,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z7843 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,Z5728,Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z7267 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨Z550,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z550,Z550⟩,⟨Z1386,Z6764,Z1386,Z1386⟩,⟨Z2334,(R Z7487 u47 47),Z2334,Z2334⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4059 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z722 7),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,⟨Z2731,(R (R Z7742 u28 28) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z285,(R Z4642 u124 124),Z285,Z285⟩,⟨Z943,Z5460,Z943,Z943⟩,⟨Z1931,Z7124,Z1931,Z1931⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4946 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5783 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z7297 u28 28),Z2151,Z2151⟩,Z3501⟩,⟨⟨Z580,(R Z5183 u84 84),Z580,Z580⟩,⟨Z1487,Z6811,Z1487,Z1487⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z7547,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4254 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 Z773 48),(R (R Z5368 u26 26) u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1822,(R Z6996 u28 28),Z1822,Z1822⟩,⟨Z2827,(R (R Z7764 u28 28) u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4788 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5505 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z7163,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨Z473,(R Z5018 u120 120),Z473,Z473⟩,⟨Z1205,(R Z5858 u124 124),Z1205,Z1205⟩,⟨Z2242,Z7418,Z2242,Z2242⟩,Z3572⟩,⟨⟨Z596,(R (R (R Z5205 u26 26) u90 90) u120 120),Z596,Z596⟩,⟨(R Z1574 u32 32),(R Z6847 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1863,Z7042,Z1863,Z1863⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7802 u98 98),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4824 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R Z5574 u120 120),Z1072,Z1072⟩,⟨Z2042,(R Z7217 u28 28),Z2042,Z2042⟩,Z3378⟩,⟨⟨Z506,(R Z5061 u84 84),Z506,Z506⟩,⟨Z1358,Z6733,Z1358,Z1358⟩,⟨Z2262,(R Z7461 u98 98),Z2262,Z2262⟩,Z3639⟩,⟨⟨Z638,(R Z5275 u124 124),Z638,Z638⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6880,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2630,Z7636,Z2630,Z2630⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3911 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z689,(R (R (R Z5324 u26 26) u90 90) u120 120),Z689,Z689⟩,⟨Z1724,Z6902,Z1724,Z1724⟩,⟨Z2661,Z7714,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5413 u26 26) u90 90) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1905,Z7082,Z1905,Z1905⟩,⟨(R u121 Z2963 121),(R Z7847 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4921 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5742 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7275 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3437⟩,⟨⟨Z557,(R Z5104 u84 84),Z557,Z557⟩,⟨Z1390,(R Z6785 u98 98),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7499 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1792,Z6955,Z1792,Z1792⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4735 u26 26) u90 90),Z289,Z289⟩,⟨(R Z964 u84 84),Z5468,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7134 u28 28) u47 47),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5788 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z7322 u28 28),Z2166,Z2166⟩,Z3510⟩,⟨⟨Z584,(R (R Z5189 u84 84) u127 127),Z584,Z584⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6816 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7561 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4260 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z787 96),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1829,Z7002,Z1829,Z1829⟩,⟨Z2832,(R (R Z7768 u28 28) u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4794 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,Z5521,Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z7169,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3339⟩,⟨⟨Z484,(R Z5044 u120 120),Z484,Z484⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5864 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u48 Z2247 48),(R Z7436 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3591⟩,⟨⟨Z609,(R Z5219 u120 120),Z609,Z609⟩,⟨(R u96 Z1581 96),(R Z6859 u98 98),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2556,(R Z7596 u28 28),Z2556,Z2556⟩,Z3823⟩⟩,⟨⟨⟨Z158,(R (R Z4296 u26 26) u90 90),Z158,Z158⟩,⟨(R u65 Z845 65),(R (R Z5391 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u98 98),(R Z7051 u52 52),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2877 u127 127),(R Z7811 u98 98),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4857 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5663 u107 107),Z1076,Z1076⟩,⟨(R u48 Z2048 48),Z7241,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3385⟩,⟨⟨Z518,(R (R (R Z5073 u26 26) u84 84) u90 90),Z518,Z518⟩,⟨(R Z1365 u28 28),Z6743,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7467 u98 98),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3645⟩,⟨⟨Z647,(R Z5302 u127 127),Z647,Z647⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6885,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2640,Z7668,Z2640,Z2640⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3978 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z5329 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1732,(R Z6922 u28 28),Z1732,Z1732⟩,⟨Z2665,(R Z7728 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z921,(R (R (R (R Z5417 u26 26) u90 90) u124 124) u127 127),Z921,Z921⟩,⟨Z1919,(R Z7093 u52 52),Z1919,Z1919⟩,⟨(R u57 Z3020 57),(R (R Z7852 u47 47) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R Z4935 u124 124),Z386,Z386⟩,⟨(R u7 Z1132 7),(R Z5753 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z7286,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3446⟩,⟨⟨(R Z572 u28 28),(R (R Z5112 u84 84) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1426 96),(R Z6790 u47 47),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7515,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),(R (R Z5359 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),Z6978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,(R (R Z7752 u28 28) u52 52),Z2764,Z2764⟩⟩,⟨⟨Z293,(R Z4754 u84 84),Z293,Z293⟩,⟨Z969,(R Z5475 u107 107),Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7145 u98 98),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z444,Z4962,Z444,Z444⟩,⟨(R u71 Z1171 71),(R (R Z5809 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7370 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z588,(R (R Z5196 u26 26) u90 90),Z588,Z588⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6835,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2521 57),(R Z7578 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4271 u26 26) u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u96 Z798 96),(R (R Z5377 u26 26) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1849,Z7018,Z1849,Z1849⟩,⟨Z2838,(R Z7791 u47 47),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5539 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z7191,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨(R Z490 u90 90),(R Z5051 u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z5871 u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2253 48),(R Z7446 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3610⟩,⟨⟨Z625,Z5247,Z625,Z625⟩,⟨Z1590,Z6865,Z1590,Z1590⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7613,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3828⟩⟩,⟨⟨⟨Z164,(R (R Z4300 u26 26) u90 90),Z164,Z164⟩,⟨(R u65 Z853 65),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z7060 u98 98),Z1874,Z1874⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7824 u47 47),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4866 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1081 30),(R Z5670 u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2069,Z7247,Z2069,Z2069⟩,Z3412⟩,⟨⟨Z540,(R (R (R Z5078 u26 26) u84 84) u90 90),Z540,Z540⟩,⟨Z1373,Z6751,Z1373,Z1373⟩,⟨Z2295,Z7473,Z2295,Z2295⟩,Z3661⟩,⟨⟨Z652,(R (R Z5310 u120 120) u124 124),Z652,Z652⟩,⟨(R u1 Z1666 1),Z6889,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R (R Z7694 u28 28) u47 47),Z2645,Z2645⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z663,(R (R Z5316 u26 26) u90 90),Z663,Z663⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7701,Z2651,Z2651⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z868,(R (R (R Z5406 u26 26) u90 90) u124 124),Z868,Z868⟩,⟨Z1895,(R Z7072 u28 28),Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z7831 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4874 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1099 u54 54),(R (R Z5707 u124 124) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7256 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3422⟩,⟨⟨Z546,(R (R (R Z5084 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨Z1379,Z6760,Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7484 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4046 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z713 7),(R (R Z5335 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z6935,Z1773,Z1773⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z7739 u28 28) u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z269,(R Z4585 u127 127),Z269,Z269⟩,⟨Z940,(R Z5452 u124 124),Z940,Z940⟩,⟨Z1924,Z7119,Z1924,Z1924⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4942 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5779,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z7291 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨Z577,(R (R Z5154 u84 84) u120 120),Z577,Z577⟩,⟨(R Z1473 u61 61),(R Z6804 u52 52),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u48 Z2472 48),(R Z7527 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4223,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z762 48),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1818,(R (R Z6993 u28 28) u98 98),Z1818,Z1818⟩,⟨(R Z2771 u125 125),(R (R Z7761 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,(R Z4782 u124 124),Z298,Z298⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5501 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z7155 u47 47),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨Z462,(R Z5000 u124 124),Z462,Z462⟩,⟨Z1189,(R (R Z5835 u120 120) u124 124),Z1189,Z1189⟩,⟨(R Z2210 u47 47),(R Z7409 u52 52),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3545⟩,⟨⟨Z593,(R (R Z5202 u26 26) u90 90),Z593,Z593⟩,⟨Z1569,(R Z6844 u28 28),Z1569,Z1569⟩,⟨(R u121 Z2541 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,(R Z7031 u47 47),Z1854,Z1854⟩,⟨Z2863,(R Z7799 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),(R Z4810 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,(R Z5553 u107 107),Z1064,Z1064⟩,⟨(R u48 Z2035 48),(R Z7200 u52 52),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3373⟩,⟨⟨Z499,(R (R Z5056 u124 124) u127 127),Z499,Z499⟩,⟨(R Z1282 u90 90),(R Z6728 u47 47),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2259 48),(R Z7453 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3633⟩,⟨⟨Z632,(R Z5268 u107 107),Z632,Z632⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6876 u52 52),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7629,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z679,(R (R Z5321 u26 26) u90 90),Z679,Z679⟩,⟨Z1714,(R Z6898 u47 47),Z1714,Z1714⟩,⟨Z2658,(R (R Z7709 u47 47) u98 98),Z2658,Z2658⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4310 u26 26) u90 90) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5410 u26 26) u90 90) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1900,Z7078,Z1900,Z1900⟩,⟨(R u121 Z2957 121),(R Z7844 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4906 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5730 u124 124),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z7271 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z551,(R Z5097 u84 84),Z551,Z551⟩,⟨Z1387,Z6774,Z1387,Z1387⟩,⟨Z2336,(R Z7491 u28 28),Z2336,Z2336⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z733 71),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,Z6941,Z1789,Z1789⟩,⟨Z2735,(R (R Z7743 u28 28) u98 98),Z2735,Z2735⟩⟩,⟨⟨Z286,(R (R Z4722 u120 120) u124 124),Z286,Z286⟩,⟨Z954,(R Z5461 u120 120),Z954,Z954⟩,⟨Z1937,(R (R Z7129 u28 28) u98 98),Z1937,Z1937⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4947 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5785 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7299 u98 98),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z581,(R (R Z5184 u84 84) u120 120),Z581,Z581⟩,⟨Z1490,Z6813,Z1490,Z1490⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7555 u52 52),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4255 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 Z776 48),(R (R Z5369 u26 26) u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1823,(R Z6997 u28 28),Z1823,Z1823⟩,⟨Z2828,(R Z7765 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R (R Z5506 u120 120) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z7166,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨Z477,(R Z5023 u107 107),Z477,Z477⟩,⟨(R Z1207 u32 32),(R (R Z5860 u120 120) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2243 48),(R Z7424 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3574⟩,⟨⟨Z597,(R (R (R Z5206 u26 26) u90 90) u124 124),Z597,Z597⟩,⟨(R Z1577 u32 32),Z6851,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5387 u26 26) u90 90) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1864,(R Z7043 u28 28),Z1864,Z1864⟩,⟨(R Z2874 u120 120),(R Z7808 u98 98),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4839,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,(R Z5576 u127 127),Z1073,Z1073⟩,⟨(R u48 Z2044 48),Z7220,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3380⟩,⟨⟨Z509,(R Z5063 u84 84),Z509,Z509⟩,⟨Z1361,Z6734,Z1361,Z1361⟩,⟨Z2283,(R Z7463 u98 98),Z2283,Z2283⟩,Z3641⟩,⟨⟨Z641,(R Z5276 u127 127),Z641,Z641⟩,⟨(R u96 Z1649 96),(R (R Z6881 u47 47) u52 52),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2632,Z7639,Z2632,Z2632⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z699 u94 94),(R (R (R Z5325 u26 26) u90 90) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,Z6910,Z1726,Z1726⟩,⟨Z2662,(R Z7715 u47 47),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5414 u26 26) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1909,Z7084,Z1909,Z1909⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7849 u47 47) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4926,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5746 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z7277,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3441⟩,⟨⟨Z559,(R Z5105 u84 84),Z559,Z559⟩,⟨Z1391,Z6786,Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7502 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R (R Z5355 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R Z6957 u52 52),Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7749 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4741,Z290,Z290⟩,⟨(R Z966 u84 84),(R Z5470 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R (R Z7135 u28 28) u52 52),Z1954,Z1954⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5794 u107 107) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z7359 u28 28) u47 47),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3512⟩,⟨⟨Z585,(R (R (R Z5191 u84 84) u120 120) u127 127),Z585,Z585⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6829 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z7562 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z790 96),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1831,(R Z7012 u98 98),Z1831,Z1831⟩,⟨Z2833,Z7776,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4795 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z5529 u120 120),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R (R Z7170 u47 47) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3341⟩,⟨⟨(R Z487 u90 90),(R Z5045 u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1235,(R (R Z5866 u120 120) u124 124),Z1235,Z1235⟩,⟨(R u48 Z2248 48),Z7437,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3598⟩,⟨⟨Z615,(R Z5220 u124 124),Z615,Z615⟩,⟨(R u96 Z1582 96),(R (R Z6860 u47 47) u98 98),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2560,(R Z7605 u98 98),Z2560,Z2560⟩,Z3824⟩⟩,⟨⟨⟨Z161,(R (R Z4297 u26 26) u90 90),Z161,Z161⟩,⟨(R u65 Z847 65),(R (R Z5392 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u98 98),Z7055,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2888,(R (R Z7812 u47 47) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R Z4859 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5666,Z1077,Z1077⟩,⟨(R u48 Z2050 48),Z7243,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3386⟩,⟨⟨Z519,(R (R (R Z5074 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨Z1369,Z6744,Z1369,Z1369⟩,⟨(R (R Z2292 u107 107) u124 124),Z7468,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3647⟩,⟨⟨Z649,(R Z5304 u120 120),Z649,Z649⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6886,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2642,Z7672,Z2642,Z2642⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z5330 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1734,(R Z6924 u98 98),Z1734,Z1734⟩,⟨Z2695,Z7729,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z924,Z5421,Z924,Z924⟩,⟨Z1920,(R Z7097 u28 28),Z1920,Z1920⟩,(R u57 Z3021 57)⟩,⟨⟨Z387,(R (R Z4937 u26 26) u90 90),Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5755 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z7287 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨Z573,(R (R Z5114 u84 84) u127 127),Z573,Z573⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z6791 u52 52),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7518,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4186 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5360 u26 26) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z6983,Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7754 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4756 u84 84),Z294,Z294⟩,⟨Z971,(R (R Z5479 u107 107) u124 124),Z971,Z971⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7147 u98 98),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z447,(R Z4965 u127 127),Z447,Z447⟩,⟨(R u71 Z1172 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7378,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3522⟩,⟨⟨Z589,(R (R Z5197 u26 26) u90 90),Z589,Z589⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6837 u52 52),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2522 57),Z7581,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4272 u26 26) u90 90),Z88,Z88⟩,⟨(R u96 Z801 96),(R (R Z5378 u26 26) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1850,Z7021,Z1850,Z1850⟩,⟨Z2840,(R Z7792 u52 52),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z324 71),Z4802,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1056,(R Z5541 u127 127),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z7192 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨(R Z491 u90 90),(R Z5052 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1276 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2254 48),(R Z7449 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3611⟩,⟨⟨Z626,(R Z5259 u107 107),Z626,Z626⟩,⟨Z1591,(R Z6866 u47 47),Z1591,Z1591⟩,⟨Z2590,(R Z7615 u47 47),Z2590,Z2590⟩,Z3829⟩⟩,⟨⟨⟨Z166,(R (R (R Z4301 u26 26) u90 90) u120 120),Z166,Z166⟩,⟨(R u65 Z854 65),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z7061,Z1879,Z1879⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7825 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4868 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5671 u127 127),Z1082,Z1082⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7250 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3413⟩,⟨⟨(R Z541 u107 107),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1375,Z6753,Z1375,Z1375⟩,⟨Z2313,Z7479,Z2313,Z2313⟩,Z3663⟩,⟨⟨Z653,(R (R Z5311 u120 120) u127 127),Z653,Z653⟩,⟨(R u1 Z1672 1),Z6890,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R (R Z7695 u28 28) u52 52),Z2646,Z2646⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z664 30),(R (R Z5317 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z7702 u47 47),Z2652,Z2652⟩⟩,⟨⟨Z189,(R (R (R Z4307 u26 26) u90 90) u124 124),Z189,Z189⟩,⟨Z877,(R (R (R Z5407 u26 26) u90 90) u127 127),Z877,Z877⟩,⟨Z1897,(R Z7074 u98 98),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7837 u47 47),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4875 u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z5715 u124 124),Z1103,Z1103⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7262 u47 47),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z547,(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120),Z547,Z547⟩,⟨Z1381,(R Z6761 u47 47),Z1381,Z1381⟩,⟨(R (R Z2321 u47 47) u61 61),Z7485,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4057 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z716 7),(R (R Z5336 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z6936 u28 28),Z1779,Z1779⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7740 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z270,(R (R Z4614 u107 107) u124 124),Z270,Z270⟩,⟨Z941,(R Z5453 u127 127),Z941,Z941⟩,⟨Z1925,(R Z7120 u98 98),Z1925,Z1925⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5780 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z7294,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3498⟩,⟨⟨Z578,(R (R (R Z5163 u84 84) u107 107) u124 124),Z578,Z578⟩,⟨Z1484,(R Z6808 u28 28),Z1484,Z1484⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R Z7529 u28 28) u52 52),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 Z765 48),(R (R Z5365 u26 26) u90 90),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1819,(R Z6994 u28 28),Z1819,Z1819⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4785 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5502 u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z7157,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨Z467,(R Z5012 u107 107),Z467,Z467⟩,⟨Z1195,(R (R Z5836 u120 120) u127 127),Z1195,Z1195⟩,⟨(R Z2212 u47 47),(R Z7413 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3547⟩,⟨⟨Z594,(R (R Z5203 u26 26) u90 90),Z594,Z594⟩,⟨Z1571,(R (R Z6845 u28 28) u47 47),Z1571,Z1571⟩,⟨(R u121 Z2542 121),(R Z7590 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4282 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z819 1),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1861,(R Z7032 u52 52),Z1861,Z1861⟩,⟨Z2864,(R (R Z7800 u47 47) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),Z4816,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R (R Z5557 u107 107) u124 124),Z1067,Z1067⟩,⟨(R u48 Z2038 48),(R Z7212 u47 47),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3375⟩,⟨⟨Z500,(R (R (R Z5057 u26 26) u84 84) u90 90),Z500,Z500⟩,⟨Z1341,Z6731,Z1341,Z1341⟩,⟨(R u48 Z2260 48),Z7454,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3635⟩,⟨⟨Z635,Z5272,Z635,Z635⟩,⟨(R u96 Z1640 96),(R Z6878 u47 47),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z7630 u47 47) u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3898,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z680,(R (R Z5322 u26 26) u90 90),Z680,Z680⟩,⟨Z1718,(R Z6899 u52 52),Z1718,Z1718⟩,⟨Z2659,Z7712,Z2659,Z2659⟩⟩,⟨⟨Z194,(R (R (R Z4311 u26 26) u90 90) u127 127),Z194,Z194⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5411 u26 26) u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R Z7080 u52 52),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7845,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4907 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R Z5731 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),Z7273,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3430⟩,⟨⟨Z553,(R (R Z5100 u84 84) u124 124),Z553,Z553⟩,⟨Z1388,Z6782,Z1388,Z1388⟩,⟨Z2339,Z7494,Z2339,Z2339⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z736 71),(R (R Z5352 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z6943 u47 47),Z1790,Z1790⟩,⟨Z2738,(R (R Z7744 u28 28) u98 98),Z2738,Z2738⟩⟩,⟨⟨Z287,(R (R Z4726 u120 120) u127 127),Z287,Z287⟩,⟨Z958,(R Z5462 u124 124),Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7132 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u65 Z427 65),(R (R Z4948 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R Z5786 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7300,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z582,(R (R Z5186 u84 84) u127 127),Z582,Z582⟩,⟨(R (R Z1495 u94 94) u125 125),Z6814,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,(R Z7558 u47 47),Z2507,Z2507⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4258 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z779 u32 32),(R (R (R Z5370 u26 26) u90 90) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1825,(R (R Z6998 u28 28) u47 47),Z1825,Z1825⟩,⟨Z2829,(R (R (R Z7766 u28 28) u47 47) u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4791 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R Z5507 u120 120) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z7167 u47 47),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3335⟩,⟨⟨Z479,(R (R Z5028 u107 107) u127 127),Z479,Z479⟩,⟨(R u96 Z1210 96),(R (R Z5861 u120 120) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2244,Z7427,Z2244,Z2244⟩,Z3575⟩,⟨⟨Z598,(R (R (R Z5207 u26 26) u90 90) u127 127),Z598,Z598⟩,⟨(R Z1578 u32 32),(R Z6856 u98 98),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2550 121),(R (R Z7594 u28 28) u47 47),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R (R Z4294 u26 26) u90 90),Z141,Z141⟩,⟨(R u65 Z840 65),(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u98 98),Z7049,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7809 u47 47) u98 98),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4840 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,Z5653,Z1074,Z1074⟩,⟨(R u48 Z2045 48),(R Z7224 u47 47),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3382⟩,⟨⟨Z514,(R (R Z5064 u84 84) u107 107),Z514,Z514⟩,⟨(R Z1363 u28 28),Z6737,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7464 u98 98),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3642⟩,⟨⟨Z644,(R Z5279 u107 107),Z644,Z644⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6882 u47 47),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2634 u52 52),(R (R Z7650 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3963 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5326 u26 26) u90 90) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,Z6916,Z1729,Z1729⟩,⟨Z2663,Z7717,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R (R (R (R Z5415 u26 26) u90 90) u120 120) u124 124),Z917,Z917⟩,⟨Z1911,Z7088,Z1911,Z1911⟩,⟨Z3018,(R Z7850 u47 47),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),Z4927,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5750 u120 120) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z7282,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3443⟩,⟨⟨Z561,(R Z5110 u84 84),Z561,Z561⟩,⟨Z1392,Z6788,Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z7508,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R (R Z5357 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z6961 u28 28),Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7750 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4749 u124 124),Z291,Z291⟩,⟨(R Z967 u84 84),(R Z5471 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z7141,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z436,Z4955,Z436,Z436⟩,⟨(R u71 Z1167 71),(R (R Z5805 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7360 u28 28) u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3517⟩,⟨⟨Z586,(R (R Z5193 u26 26) u90 90),Z586,Z586⟩,⟨(R Z1499 u125 125),(R Z6831 u98 98),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2516 57),(R (R Z7564 u47 47) u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4267 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R (R Z5374 u26 26) u90 90),Z795,Z795⟩,⟨Z1833,(R Z7015 u98 98),Z1833,Z1833⟩,⟨Z2834,Z7777,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4796 u26 26) u90 90) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5536,Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z7171 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨Z488,(R Z5046 u127 127),Z488,Z488⟩,⟨(R u57 Z1248 57),(R (R Z5868 u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2249 48),Z7440,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3601⟩,⟨⟨Z620,Z5224,Z620,Z620⟩,⟨(R u96 Z1584 96),(R (R Z6861 u52 52) u98 98),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7607 u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨Z162,(R (R Z4298 u26 26) u90 90),Z162,Z162⟩,⟨(R u65 Z849 65),(R (R Z5393 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7057,Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z7815 u47 47) u52 52) u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1078 30),Z5668,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2053,Z7244,Z2053,Z2053⟩,Z3388⟩,⟨⟨Z522,(R (R (R Z5076 u26 26) u84 84) u90 90),Z522,Z522⟩,⟨Z1370,(R Z6746 u52 52),Z1370,Z1370⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7469,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3649⟩,⟨⟨Z650,(R Z5308 u124 124),Z650,Z650⟩,⟨Z1659,Z6887,Z1659,Z1659⟩,⟨Z2643,(R Z7686 u47 47),Z2643,Z2643⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,(R (R (R Z5331 u26 26) u90 90) u107 107),Z705,Z705⟩,⟨Z1735,Z6925,Z1735,Z1735⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7730 u47 47) u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z926,(R Z5428 u120 120),Z926,Z926⟩,⟨Z1921,Z7103,Z1921,Z1921⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4938 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z7288 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469⟩,⟨⟨Z574,(R (R Z5129 u84 84) u107 107),Z574,Z574⟩,⟨Z1447,(R Z6796 u28 28),Z1447,Z1447⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7520 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4191 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5361 u26 26) u90 90) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),(R Z6984 u98 98),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7757 u28 28) u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4768 u26 26) u90 90),Z295,Z295⟩,⟨Z973,(R Z5485 u120 120),Z973,Z973⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7148 u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z453,(R Z4970 u107 107),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z7392 u47 47),Z2198,Z2198⟩,Z3524⟩,⟨⟨Z590,(R (R Z5198 u26 26) u90 90),Z590,Z590⟩,⟨(R (R u30 (R Z1521 u26 26) 30) u32 32),(R (R Z6840 u28 28) u98 98),(R (R u30 (R Z1521 u26 26) 30) u32 32),(R (R u30 (R Z1521 u26 26) 30) u32 32)⟩,⟨(R u57 Z2524 57),Z7584,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4273 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z806 u112 112),(R (R (R Z5379 u26 26) u90 90) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1851,Z7027,Z1851,Z1851⟩,⟨Z2842,Z7793,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),Z4805,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1058,(R Z5542 u107 107),Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z7194 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨(R Z492 u90 90),(R Z5053 u127 127),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1277 121),Z6713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2255 48),(R (R Z7450 u28 28) u47 47),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3613⟩,⟨⟨Z628,Z5263,Z628,Z628⟩,⟨(R Z1605 u127 127),(R Z6867 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7624 u47 47),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨Z178,(R (R (R Z4302 u26 26) u90 90) u120 120),Z178,Z178⟩,⟨(R u65 Z856 65),(R (R Z5403 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,Z7063,Z1883,Z1883⟩,⟨(R u57 Z2939 57),(R Z7827 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4870 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1087 30),(R (R Z5678 u107 107) u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2078 u112 112),(R Z7253 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3415⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1376,(R Z6754 u28 28),Z1376,Z1376⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7480 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3665⟩,⟨⟨Z654,(R (R Z5312 u124 124) u127 127),Z654,Z654⟩,⟨Z1680,(R Z6891 u28 28),Z1680,Z1680⟩,⟨Z2647,(R Z7696 u28 28),Z2647,Z2647⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z666 30),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1704 65),Z6896,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z7707 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4308 u26 26) u90 90) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z897,(R (R Z5408 u26 26) u90 90),Z897,Z897⟩,⟨Z1898,Z7075,Z1898,Z1898⟩,⟨(R u121 Z2955 121),(R Z7838 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4897 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R Z5723 u107 107) u124 124),Z1105,Z1105⟩,⟨Z2083,Z7264,Z2083,Z2083⟩,Z3425⟩,⟨⟨Z548,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z548,Z548⟩,⟨Z1384,(R Z6762 u52 52),Z1384,Z1384⟩,⟨Z2332,(R (R Z7486 u47 47) u52 52),Z2332,Z2332⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4058 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z719 7),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z6938 u98 98),Z1787,Z1787⟩,⟨Z2719,(R (R Z7741 u28 28) u98 98),Z2719,Z2719⟩⟩,⟨⟨Z284,(R (R Z4618 u107 107) u127 127),Z284,Z284⟩,⟨Z942,Z5458,Z942,Z942⟩,⟨Z1928,Z7121,Z1928,Z1928⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4944 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5782 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z7296,Z2136,Z2136⟩,Z3500⟩,⟨⟨Z579,(R (R Z5169 u84 84) u120 120),Z579,Z579⟩,⟨Z1485,(R Z6810 u98 98),Z1485,Z1485⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R Z7530 u28 28),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4248 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z771 48),(R (R Z5367 u26 26) u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1820,(R Z6995 u28 28),Z1820,Z1820⟩,⟨Z2826,(R (R Z7763 u28 28) u47 47),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4787 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5503 u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z7158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨Z470,Z5016,Z470,Z470⟩,⟨(R Z1203 u32 32),(R (R Z5837 u124 124) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2214 u47 47),Z7416,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3550⟩,⟨⟨Z595,(R (R Z5204 u26 26) u90 90),Z595,Z595⟩,⟨Z1572,(R (R Z6846 u28 28) u52 52),Z1572,Z1572⟩,⟨(R u121 Z2544 121),(R Z7591 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4283 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1862,Z7038,Z1862,Z1862⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7801 u52 52) u98 98),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4821,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,(R (R Z5558 u107 107) u127 127),Z1070,Z1070⟩,⟨(R u48 Z2041 48),(R Z7213 u52 52),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3376⟩,⟨⟨Z503,(R Z5059 u84 84),Z503,Z503⟩,⟨Z1355,Z6732,Z1355,Z1355⟩,⟨(R u48 Z2261 48),Z7456,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3637⟩,⟨⟨Z637,(R Z5274 u120 120),Z637,Z637⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6879 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2613,(R Z7631 u47 47),Z2613,Z2613⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z683,(R (R Z5323 u26 26) u90 90),Z683,Z683⟩,⟨Z1723,Z6900,Z1723,Z1723⟩,⟨Z2660,Z7713,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z5412 u26 26) u90 90) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z7081,Z1903,Z1903⟩,⟨(R u121 Z2962 121),(R (R Z7846 u47 47) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4919 u84 84) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5741 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),Z7274,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3434⟩,⟨⟨Z555,(R Z5103 u84 84),Z555,Z555⟩,⟨Z1389,(R Z6783 u28 28),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z7497,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R (R Z5353 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z6945,Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7745 u28 28) u47 47) u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4730 u124 124) u127 127),Z288,Z288⟩,⟨Z961,(R Z5463 u127 127),Z961,Z961⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7133 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4949 u26 26) u90 90) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R (R Z5787 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7302,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z583,(R (R Z5187 u84 84) u120 120),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6815 u47 47),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7559 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4259 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,(R (R (R Z5371 u26 26) u90 90) u124 124),Z785,Z785⟩,⟨Z1827,(R (R Z6999 u28 28) u52 52),Z1827,Z1827⟩,⟨Z2830,(R (R Z7767 u28 28) u47 47),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4793 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z5508 u124 124) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z7168 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3337⟩,⟨⟨Z481,Z5043,Z481,Z481⟩,⟨(R u96 Z1222 96),(R (R Z5862 u124 124) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2245,Z7435,Z2245,Z2245⟩,Z3579⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z6858 u98 98),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2551 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3821⟩⟩,⟨⟨⟨Z155,(R (R Z4295 u26 26) u90 90),Z155,Z155⟩,⟨(R u65 Z843 65),(R (R (R (R Z5389 u26 26) u90 90) u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u98 98),(R Z7050 u47 47),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7810 u52 52) u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4847 u124 124),Z334,Z334⟩,⟨Z1075,(R Z5661 u124 124),Z1075,Z1075⟩,⟨(R u48 Z2047 48),Z7239,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3384⟩,⟨⟨Z515,(R Z5065 u84 84),Z515,Z515⟩,⟨(R Z1364 u28 28),(R Z6738 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2290 u107 107) u112 112),(R (R Z7465 u47 47) u98 98),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3644⟩,⟨⟨Z646,(R (R Z5283 u107 107) u124 124),Z646,Z646⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6884,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2635 u52 52),Z7667,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3967 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z5328 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1731,Z6919,Z1731,Z1731⟩,⟨Z2664,(R Z7727 u47 47),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4473,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z919,(R (R (R (R Z5416 u26 26) u90 90) u120 120) u127 127),Z919,Z919⟩,⟨Z1914,Z7090,Z1914,Z1914⟩,⟨(R u57 Z3019 57),(R Z7851 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R (R Z5752 u124 124) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z7284 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3445⟩,⟨⟨Z564,(R Z5111 u84 84),Z564,Z564⟩,⟨Z1393,Z6789,Z1393,Z1393⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7512 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4143 u84 84),Z35,Z35⟩,⟨(R u71 Z746 71),(R (R Z5358 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1803,Z6975,Z1803,Z1803⟩,⟨Z2761,(R (R Z7751 u28 28) u47 47),Z2761,Z2761⟩⟩,⟨⟨Z292,(R (R (R Z4752 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨(R Z968 u84 84),(R Z5472 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1973 u98 98) u118 118),Z7144,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z440,Z4961,Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R Z5806 u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7367 u47 47),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3519⟩,⟨⟨Z587,(R (R Z5194 u26 26) u90 90),Z587,Z587⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6834,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4268 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z796 96),(R (R Z5376 u26 26) u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1836,Z7017,Z1836,Z1836⟩,⟨Z2836,Z7778,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4797 u26 26) u90 90) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,Z5537,Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z7185 u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨(R Z489 u90 90),(R Z5050 u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1250 57),(R (R Z5869 u120 120) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,(R Z7444 u28 28),Z2252,Z2252⟩,Z3606⟩,⟨⟨Z621,(R Z5232 u120 120),Z621,Z621⟩,⟨(R u96 Z1585 96),Z6864,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7609 u47 47) u98 98),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨Z163,(R (R Z4299 u26 26) u90 90),Z163,Z163⟩,⟨(R u65 Z851 65),(R (R (R Z5394 u26 26) u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z7058 u28 28),Z1873,Z1873⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7823,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4865 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R Z5669 u120 120),Z1079,Z1079⟩,⟨Z2057,(R Z7245 u47 47),Z2057,Z2057⟩,Z3390⟩,⟨⟨Z525,(R (R (R Z5077 u26 26) u84 84) u90 90),Z525,Z525⟩,⟨Z1372,Z6749,Z1372,Z1372⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7471 u47 47),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3651⟩,⟨⟨Z651,(R Z5309 u127 127),Z651,Z651⟩,⟨(R u1 Z1663 1),Z6888,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z7693 u28 28),Z2644,Z2644⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z707 7),(R (R Z5332 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z6927,Z1765,Z1765⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7731 u47 47),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z4578 u120 120),Z247,Z247⟩,⟨Z935,(R Z5429 u124 124),Z935,Z935⟩,⟨Z1922,Z7106,Z1922,Z1922⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4940 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R Z5759 u107 107) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z7289,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470⟩,⟨⟨Z575,(R Z5144 u84 84),Z575,Z575⟩,⟨(R u30 Z1450 30),Z6802,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7524 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4192 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z754,(R (R (R Z5362 u26 26) u90 90) u127 127),Z754,Z754⟩,⟨(R Z1816 u107 107),Z6985,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7759 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4774,Z296,Z296⟩,⟨Z976,(R Z5496 u120 120),Z976,Z976⟩,⟨Z1977,(R Z7151 u98 98),Z1977,Z1977⟩,Z3317⟩,⟨⟨Z458,Z4974,Z458,Z458⟩,⟨(R u71 Z1175 71),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z7404,Z2204,Z2204⟩,Z3525⟩,⟨⟨Z591,(R (R (R Z5199 u26 26) u90 90) u107 107),Z591,Z591⟩,⟨Z1553,(R Z6841 u28 28),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z7586 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R (R (R Z5380 u26 26) u90 90) u124 124),Z811,Z811⟩,⟨Z1852,(R Z7028 u47 47),Z1852,Z1852⟩,⟨Z2848,(R Z7795 u47 47),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4808,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1060,Z5546,Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z7195,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨Z493,(R (R Z5054 u120 120) u124 124),Z493,Z493⟩,⟨(R u121 Z1279 121),Z6715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R (R Z7451 u28 28) u52 52),Z2256,Z2256⟩,Z3627⟩,⟨⟨Z629,(R Z5266 u124 124),Z629,Z629⟩,⟨(R u96 Z1637 96),Z6874,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7627 u47 47),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3831⟩⟩,⟨⟨⟨Z182,(R (R (R Z4303 u26 26) u90 90) u120 120),Z182,Z182⟩,⟨Z859,(R (R Z5404 u26 26) u90 90),Z859,Z859⟩,⟨Z1893,Z7069,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7829,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4872 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R Z5696 u124 124),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R (R Z7254 u28 28) u47 47),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3417⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1377,(R Z6756 u98 98),Z1377,Z1377⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7482,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3670⟩,⟨⟨(R u30 Z655 30),(R (R Z5313 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),Z6892,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7698,Z2648,Z2648⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35119 ok35119)
