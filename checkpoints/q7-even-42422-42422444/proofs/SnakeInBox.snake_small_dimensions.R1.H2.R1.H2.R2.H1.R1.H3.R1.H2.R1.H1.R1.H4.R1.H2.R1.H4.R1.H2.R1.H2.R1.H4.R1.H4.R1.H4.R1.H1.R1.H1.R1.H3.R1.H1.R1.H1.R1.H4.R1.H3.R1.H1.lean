import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857684640038919) (lf 7674566187574735667212) (lf 90117)) (node (lf 53328528744465) (lf 774702706307989528) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412670172896167501956) (lf 819754092523339828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023651) (lf 1035937873511891016) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 128655074705419) (lf 7305631311597431685142) (lf 1138699)) (node (lf 11879637157) (lf 119856968892440) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 128654940831796) (lf 1679437) (lf 1679437)) (node (lf 3490073) (lf 126451354222678) (lf 3490073) (lf 3490073))) (node (node (lf 9731940489) (lf 954873081225707592) (lf 118758262505508) (lf 9731940489)) (node (lf 16040468655) (lf 8412616103305648078876) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 119860190724168) (lf 14698586323) (lf 14698586323)) (node (lf 3195211) (lf 96767089967126) (lf 3195211) (lf 3195211))) (node (node (lf 972878685320454294) (lf 14630715403) (lf 8191246189211708604484) (lf 972878685320454294)) (node (lf 104466155454618) (lf 102266124894252) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727093284) (lf 116554004594752) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 9060679691) (lf 828744803935240200) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 1138823) (lf 94567329103916) (lf 828759097855049740) (lf 1138823)) (node (lf 2886000675) (lf 8412535036313332006936) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 918833285130879028) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023615) (lf 128656551444556) (lf 2023615) (lf 2023615))) (node (node (lf 95117487743109) (lf 116560715931732) (lf 999900282413105174) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 83570937692184) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114362968211596) (lf 119859251167286) (lf 114362968211596) (lf 114362968211596)) (node (lf 3227941) (lf 15705260152) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 954875276826345483) (lf 792726999885283370) (lf 14161240211)) (node (lf 97318457409680) (lf 1026906483659030556) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497259716) (lf 116560715579476) (lf 14497259716) (lf 14497259716)) (node (lf 3424599) (lf 14496825376) (lf 3424599) (lf 3424599))) (node (node (lf 120409073868947) (lf 128658162376804) (lf 1071971067906293840) (lf 120409073868947)) (node (lf 175926223028256) (lf 981894681472860204) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 14630649920) (lf 127008828350631) (lf 127008828350631)) (node (lf 83569326358535) (lf 7674593206973476683784) (lf 83569326358535) (lf 83569326358535)))) (node (node (node (lf 2483134469) (lf 98962489376775) (lf 720658405899026452) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 83569326686232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 1053952276047659060) (lf 114912455614661) (lf 114912455614661)) (node (lf 3326211) (lf 1026940576035799124) (lf 3326211) (lf 3326211))) (node (node (lf 647185) (lf 15704997899) (lf 891813891624452122) (lf 647185)) (node (lf 8633913990596238000266) (lf 7822230220953321111580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 954863183003811894) (lf 14966972619) (lf 14966972619)) (node (lf 3178801) (lf 128658162253924) (lf 3178801) (lf 3178801))) (node (node (lf 47830836387863) (lf 1035944471588290644) (lf 7674737344151785357360) (lf 47830836387863)) (node (lf 101716973740197) (lf 1026906484464451612) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060489179290) (lf 14631256184) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309929) (lf 1769656) (lf 3309929) (lf 3309929))) (node (node (lf 87971467575436) (lf 126453166309478) (lf 87971467575436) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 954857684774584364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 7822338331533634011208) (lf 62129454227529) (lf 62129454227529)) (node (lf 102265050595339) (lf 7305793433487435923464) (lf 102265050595339) (lf 102265050595339)))) (node (node (node (lf 1237127) (lf 102266795638791) (lf 87967909806100) (lf 1237127)) (node (lf 125906229436549) (lf 918817894384107544) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175202411205714526218) (lf 954862085102796852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3244303) (lf 1035944470581657684) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 9060483136) (lf 7305793446681575456800) (lf 1695879)) (node (lf 792728653582860428) (lf 119859250954268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 1035927977370370102) (lf 62127843418129) (lf 62127843418129)) (node (lf 3440961) (lf 9395404812) (lf 3440961) (lf 3440961))) (node (node (lf 13745439023113) (lf 9060679766) (lf 936857586492899398) (lf 13745439023113)) (node (lf 100617327796375) (lf 1053941280394346540) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 918844280247222336) (lf 15504023779) (lf 15504023779)) (node (lf 3506553) (lf 6272523563778688778248) (lf 3506553) (lf 3506553))) (node (node (lf 10805829787) (lf 8486204919017992585240) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 119858311069740) (lf 125908377182403) (lf 125908377182403)) (node (lf 1648378493358686254) (lf 119860189986888) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 1035913683047514123) (lf 101164465160204) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 155659) (lf 119858311258156) (lf 738667311682322444) (lf 155659)) (node (lf 87046200935750735069642768) (lf 7379508360984463310872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 102266661503028) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 954875277631717452) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 100063611633675) (lf 828753600967917590) (lf 614411)) (node (lf 11879637129) (lf 128653061783576) (lf 11879637129) (lf 11879637129)) (node (lf 12248998395249496195084) (lf 1053967669210677300) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3244315) (lf 125358956118112) (lf 3244315) (lf 3244315))) (node (node (lf 10805715081) (lf 119860189790219) (lf 1071957877524906022) (lf 10805715081)) (node (lf 12819226791) (lf 918820092333621276) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 109963645943880) (lf 14698569875) (lf 14698569875)) (node (lf 3457357) (lf 10067181590) (lf 3457357) (lf 3457357))) (node (node (lf 10404098780955983101962) (lf 125351037239307) (lf 118760409989188) (lf 10404098780955983101962)) (node (lf 35738356211759) (lf 102266125090860) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 1035944469373550656) (lf 125909249589412) (lf 125909249589412)) (node (lf 810731499300257799) (lf 8191029983444245594120) (lf 810731499300257799) (lf 810731499300257799)))) (node (node (node (lf 1204363) (lf 98965106720820) (lf 909828289194442764) (lf 1204363)) (node (lf 15235063971) (lf 102264782635032) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 1026919677798383668) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847519) (lf 1026932872743518284) (lf 16577847519) (lf 16577847519))) (node (node (lf 112711552868493) (lf 14631256075) (lf 7674737329858134196246) (lf 112711552868493)) (node (lf 102816082665643) (lf 7822194192156302082076) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 102266796179510) (lf 6376005711) (lf 6376005711)) (node (lf 3260711) (lf 125351842578528) (lf 3260711) (lf 3260711))) (node (node (lf 46732801122323) (lf 1026932874287022156) (lf 7453376411968333201450) (lf 46732801122323)) (node (lf 12148170899) (lf 119857237196828) (lf 12148170899) (lf 12148170899)) (node (lf 188022327394326) (lf 116560715710548) (lf 188022327394326) (lf 188022327394326)) (node (lf 3408225) (lf 96768163708966) (lf 3408225) (lf 3408225))) (node (node (lf 8043618171440365453450) (lf 125351842578443) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1053952275510788140) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 7516979264) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1035911486239457304) (lf 828759097586614280) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 891795194289242132) (lf 9463472261)) (node (lf 99517413499043) (lf 83570937298968) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 981896881033019444) (lf 114912455614601) (lf 114912455614601)) (node (lf 3514795) (lf 119860995489876) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 12483387504) (lf 8191246166121964421146) (lf 647215)) (node (lf 26941055131661) (lf 8486313007608072929308) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 119858982027318) (lf 16040845519) (lf 16040845519)) (node (lf 3424565) (lf 126451891175526) (lf 3424565) (lf 3424565))) (node (node (lf 84022336846697872777953286) (lf 128657088667732) (lf 972891880533131312) (lf 84022336846697872777953286)) (node (lf 12349513892) (lf 1035913684256079900) (lf 12349513892) (lf 12349513892)) (node (lf 53332690001999) (lf 12483166304) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342703) (lf 12751536190) (lf 3342703) (lf 3342703))) (node (node (lf 10738704524) (lf 15704580216) (lf 10738704524) (lf 10738704524)) (node (lf 46734412161093) (lf 8486457131592242069548) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962027) (lf 8412634141893413404744) (lf 131407411962027) (lf 131407411962027)) (node (lf 900805696441352220) (lf 7674737322161552801800) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 9739988966106397196292) (lf 100064618348598) (lf 12348882964) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 8486457120597125791768) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1035926877187522612) (lf 120410282221763) (lf 120410282221763)) (node (lf 3178773) (lf 14630518870) (lf 3178773) (lf 3178773))) (node (node (lf 7600842271574581133446) (lf 125353654517824) (lf 936836690403262496) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 102265051283484) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 109963645616192) (lf 62128917192721) (lf 62128917192721)) (node (lf 3547567) (lf 12349177868) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685128) (lf 125358956404836) (lf 1071965575314260038) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 7822239236948668891180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 109957605818432) (lf 15772475619) (lf 15772475619)) (node (lf 3416479) (lf 792708304429285384) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 6641602569237720039448) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 94565516967980) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943823) (lf 119860190117960) (lf 16040943823) (lf 16040943823)) (node (lf 85770967580700) (lf 828744804203675660) (lf 85770967580700) (lf 85770967580700))))) (node (node (node (node (lf 548883) (lf 1026915279751708683) (lf 828755799320117260) (lf 548883)) (node (lf 725166411895472272) (lf 810731502253277208) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 119859251150900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023607) (lf 954875279242330188) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 109963646132296) (lf 828759098526138390) (lf 1663115)) (node (lf 12416589961) (lf 1053967667331629080) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082885) (lf 1035926877858742324) (lf 114912724082885) (lf 114912724082885)) (node (lf 3473693) (lf 1035953273251348580) (lf 3473693) (lf 3473693))) (node (node (lf 14027202705) (lf 1035937872303685643) (lf 8191246172719034187814) (lf 14027202705)) (node (lf 62126769446959) (lf 918820093944234012) (lf 62126769446959) (lf 62126769446959)) (node (lf 22817710100) (lf 119860459159628) (lf 22817710100) (lf 22817710100)) (node (lf 3342673) (lf 14496776218) (lf 3342673) (lf 3342673))) (node (node (lf 87421711769747) (lf 15704260619) (lf 8781587036667273412678) (lf 87421711769747)) (node (lf 12819325111) (lf 94563771875372) (lf 12819325111) (lf 12819325111)) (node (lf 61029942616135) (lf 14630436928) (lf 61029942616135) (lf 61029942616135)) (node (lf 102264783036440) (lf 6493974564656153624584) (lf 102264783036440) (lf 102264783036440)))) (node (node (node (lf 1597587) (lf 918833285130780683) (lf 972881982512414732) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1035930179077980184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 98964100087860) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255903944894) (lf 1035940072535146572) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 112711552966797) (lf 12483035147) (lf 972891878788300822) (lf 112711552966797)) (node (lf 129205167038635) (lf 8486276978811053899804) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 100062001102902) (lf 6375989319) (lf 6375989319)) (node (lf 3244331) (lf 126451891093600) (lf 3244331) (lf 3244331))) (node (node (lf 46730922074117) (lf 112159246647372) (lf 882806693846089776) (lf 46730922074117)) (node (lf 12550824099) (lf 119857237393436) (lf 12550824099) (lf 12550824099)) (node (lf 119311240331416) (lf 126456320278614) (lf 119311240331416) (lf 119311240331416)) (node (lf 3539297) (lf 12349423658) (lf 3539297) (lf 3539297))) (node (node (lf 18143888236557) (lf 128658296324107) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 918828887755554860) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 125351842578496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 83571944390680) (lf 855785093397463048) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 13221798021) (lf 128654940471307) (lf 101165404733460) (lf 13221798021)) (node (lf 11611185285) (lf 1053952274168610840) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 918833287546896436) (lf 119311039013001) (lf 119311039013001)) (node (lf 3227913) (lf 116555749523540) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 109960223064128) (lf 7305703374689027883040) (lf 1302673)) (node (lf 1351106279510458380) (lf 837769596718465052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434573) (lf 119858982223926) (lf 62127843434573) (lf 62127843434573)) (node (lf 3359031) (lf 87970057289736) (lf 3359031) (lf 3359031))) (node (node (lf 100615985504407) (lf 14630838358) (lf 891817192172601406) (lf 100615985504407)) (node (lf 170428463505430) (lf 6715425585324827770924) (lf 170428463505430) (lf 170428463505430)) (node (lf 14967070879) (lf 125356808732772) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 13288407110) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 8053981195) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 1026915279752052780) (lf 55530505150469) (lf 55530505150469)) (node (lf 130857656139946) (lf 954873078608461896) (lf 130857656139946) (lf 130857656139946)) (node (lf 85770967367708) (lf 7674755336560062316552) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 9740205143287027277830) (lf 100064618528822) (lf 114356189265940) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 119856968679448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509461699) (lf 119858847809588) (lf 129206509461699) (lf 129206509461699)) (node (lf 3293461) (lf 125351037239382) (lf 3293461) (lf 3293461))) (node (node (lf 3288473613) (lf 15704580160) (lf 972874287541518372) (lf 3288473613)) (node (lf 3154468903) (lf 119857236934684) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 14631256128) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227975) (lf 122055186694156) (lf 3227975) (lf 3227975))) (node (node (lf 101715094462601) (lf 126458467762187) (lf 1071978769453793374) (lf 101715094462601)) (node (lf 101717107974297) (lf 1053942379905990700) (lf 101717107974297) (lf 101717107974297)) (node (lf 15772442787) (lf 109958679560256) (lf 15772442787) (lf 15772442787)) (node (lf 12483354635) (lf 118756382769160) (lf 12483354635) (lf 12483354635))) (node (node (lf 14966579351) (lf 7527046284777389129752) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1026915281094344748) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913489) (lf 128656283009096) (lf 62129856913489) (lf 62129856913489)) (node (lf 810742499986800684) (lf 7231817308207136849932) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 1138821) (lf 128654404313132) (lf 7674611223571009454092) (lf 1138821)) (node (lf 88521156264080) (lf 810731503327019032) (lf 88521156264080) (lf 88521156264080)) (node (lf 127007486189767) (lf 128655344173108) (lf 127007486189767) (lf 127007486189767)) (node (lf 3080313) (lf 128657491853388) (lf 3080313) (lf 3080313))) (node (node (lf 80999653353768227677749252) (lf 112162668904459) (lf 882806692101259286) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 1035911484695953432) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362968260804) (lf 98964100481076) (lf 114362968260804) (lf 114362968260804)) (node (lf 3178785) (lf 128658297274470) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 109959216431111) (lf 8781587019075087368230) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8486457122796149047324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118761551708356) (lf 128656552181836) (lf 118761551708356) (lf 118761551708356)) (node (lf 3490133) (lf 12349341728) (lf 3490133) (lf 3490133))) (node (node (lf 120407060603027) (lf 8053850123) (lf 936859780147445834) (lf 120407060603027)) (node (lf 12819292319) (lf 128654403698732) (lf 12819292319) (lf 12819292319)) (node (lf 1612349146718330950) (lf 14630518848) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 954846693215076376) (lf 972865489569316872) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1409359877) (lf 98965106901044) (lf 972888579582279692) (lf 1409359877)) (node (lf 55528894275619) (lf 900803493190172696) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 981894682009731124) (lf 57729796874249) (lf 57729796874249)) (node (lf 3227907) (lf 1035944469373567060) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980976582794) (lf 125356808634379) (lf 828750302701420570) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 6715425576528734748700) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 1053952276181876790) (lf 14027448519) (lf 14027448519)) (node (lf 3440941) (lf 1053968771943546980) (lf 3440941) (lf 3440941))) (node (node (lf 46732801122309) (lf 119860995194891) (lf 118759605272624) (lf 46732801122309)) (node (lf 20669964324) (lf 85769423945756) (lf 20669964324) (lf 20669964324)) (node (lf 122610245001371) (lf 14631256160) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506533) (lf 14496956464) (lf 3506533) (lf 3506533))) (node (node (lf 1279039888305635340) (lf 126451354222603) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 126451891093568) (lf 66528037642343) (lf 66528037642343)) (node (lf 810733698323546123) (lf 101164197412872) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 188423) (lf 98963563118603) (lf 101165807435796) (lf 188423)) (node (lf 15369281669) (lf 918817893310365720) (lf 15369281669) (lf 15369281669)) (node (lf 972888033719779464) (lf 8412670159695316156468) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3195149) (lf 1026937270790029396) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 116557561364544) (lf 936849888300892192) (lf 1433739)) (node (lf 97318390292621) (lf 1053942378832248860) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8486529194683838267446) (lf 53331750395977) (lf 53331750395977)) (node (lf 3309887) (lf 111059801817096) (lf 3309887) (lf 3309887))) (node (node (lf 819742003801809030) (lf 125353654517846) (lf 1071961177267748926) (lf 819742003801809030)) (node (lf 105015777091735) (lf 981883686356418604) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818464) (lf 126456320426086) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408249) (lf 14899937374) (lf 3408249) (lf 3408249))) (node (node (lf 4228112407) (lf 837755302798655512) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 119858310938668) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 954873079682203720) (lf 1957999) (lf 1957999)) (node (lf 1026906486007955484) (lf 999917873659625480) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 10268844169) (lf 1026920779927552054) (lf 6125039690877872898070) (lf 10268844169)) (node (lf 15503581351) (lf 83570937479192) (lf 15503581351) (lf 15503581351)) (node (lf 8634004080183119200394) (lf 119858847940660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3277079) (lf 128658162090070) (lf 3277079) (lf 3277079))) (node (node (lf 5435957257) (lf 9060679744) (lf 7674737337554715590692) (lf 5435957257)) (node (lf 7449600047) (lf 85769423683612) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 12483231808) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3408201) (lf 12751192084) (lf 3408201) (lf 3408201))) (node (node (lf 119307817394313) (lf 14630838384) (lf 972886383914434622) (lf 119307817394313)) (node (lf 105015911276715) (lf 918836590108311596) (lf 105015911276715) (lf 105015911276715)) (node (lf 195720049893444) (lf 1026932871938015296) (lf 195720049893444) (lf 195720049893444)) (node (lf 14630838283) (lf 6051207670890045292552) (lf 14630838283) (lf 14630838283))) (node (node (lf 35736342732825) (lf 774702705234247704) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 128654404091948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1657386792662138960) (lf 1026930673720262728) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 94567060209708) (lf 6272613637970259607564) (lf 94567060209708) (lf 94567060209708)))))) (node (node (node (node (node (lf 155653) (lf 954857684640038923) (lf 972865489837752332) (lf 155653)) (node (lf 53330676293657) (lf 774702706844860440) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 981884786404933684) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 128656283140168) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 128655075401782) (lf 972865490508840982) (lf 106507)) (node (lf 12416508069) (lf 119856968957976) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 98963563479092) (lf 44535388921925) (lf 44535388921925)) (node (lf 3522841) (lf 15704391766) (lf 3522841) (lf 3522841))) (node (node (lf 10805715085) (lf 109960223178824) (lf 972874287675736102) (lf 10805715085)) (node (lf 11745452199) (lf 8486403079600620503068) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 109963645812808) (lf 14295916739) (lf 14295916739)) (node (lf 3244363) (lf 12349259798) (lf 3244363) (lf 3244363))) (node (node (lf 972878684850667656) (lf 14630871160) (lf 891820485338775620) (lf 972878684850667656)) (node (lf 104466155389082) (lf 1026922981165400108) (lf 104466155389082) (lf 104466155389082)) (node (lf 125909316706469) (lf 119860995194944) (lf 125909316706469) (lf 125909316706469)) (node (lf 702645113813434392) (lf 7305586267904576503816) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1204359) (lf 819754097288069172) (lf 972874285930905612) (lf 1204359)) (node (lf 11208532131) (lf 900822190256619544) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 954862082686713908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958111) (lf 112158239883340) (lf 1958111) (lf 1958111))) (node (node (lf 112709673787525) (lf 12483354710) (lf 101165136936982) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 6641602571436743295004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1026922981836488758) (lf 1695823) (lf 1695823)) (node (lf 3309861) (lf 14630715504) (lf 3309861) (lf 3309861))) (node (node (lf 945853788618670227) (lf 112159246434380) (lf 891813892698193962) (lf 945853788618670227)) (node (lf 12282405043) (lf 1035913683047989276) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1026937275756085332) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490135) (lf 10738270240) (lf 3490135) (lf 3490135))) (node (node (lf 6862900449933387776138) (lf 128658162409572) (lf 130856380121192) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 900814489917128748) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 14630715456) (lf 135805726941383) (lf 135805726941383)) (node (lf 83571944194072) (lf 747672311913824264) (lf 83571944194072) (lf 83571944194072)))) (node (node (node (lf 2483200005) (lf 98965106982964) (lf 747680004065902612) (lf 2483200005)) (node (lf 11611185315) (lf 1026904284635594776) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125765) (lf 900818889037381684) (lf 119310502125765) (lf 119310502125765)) (node (lf 3350935) (lf 1035947775290556500) (lf 3350935) (lf 3350935))) (node (node (lf 253963) (lf 15704998027) (lf 909828290133966874) (lf 253963)) (node (lf 8633913991695749628042) (lf 981883685282676764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1053958873251741750) (lf 16040714443) (lf 16040714443)) (node (lf 3244337) (lf 125352379547748) (lf 3244337) (lf 3244337))) (node (node (lf 47832447000599) (lf 1035944469373550603) (lf 8191246178216592326704) (lf 47832447000599)) (node (lf 101167217918116) (lf 1026906485001322524) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410617757850) (lf 125356808634464) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244399) (lf 14899675230) (lf 3244399) (lf 3244399))) (node (node (lf 10738704538) (lf 15704580208) (lf 10738704538) (lf 10738704538)) (node (lf 1613893) (lf 981901278542725164) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 918844280918343752) (lf 66527500738633) (lf 66527500738633)) (node (lf 102265051504668) (lf 7674728314962298044424) (lf 102265051504668) (lf 102265051504668)))) (node (node (node (lf 1368199) (lf 102266796302390) (lf 118758396182548) (lf 1368199)) (node (lf 8412526040113556504708) (lf 918817894920978456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486229663507824650) (lf 119858847727668) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3260687) (lf 128657088446548) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 9328918592) (lf 8191246169420499304480) (lf 1433759)) (node (lf 96768634470540) (lf 102265051152412) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192777) (lf 128655075180598) (lf 62128917192777) (lf 62128917192777)) (node (lf 3473729) (lf 87970325725196) (lf 3473729) (lf 3473729))) (node (node (lf 18143619768329) (lf 14630518791) (lf 118760544862278) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 810742498443296812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772459235) (lf 954873077803057216) (lf 15772459235) (lf 15772459235)) (node (lf 3539321) (lf 7674476113383164837896) (lf 3539321) (lf 3539321))) (node (node (lf 10805829783) (lf 1053928084912439320) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 119858311135276) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943847) (lf 1026940575230492744) (lf 16040943847) (lf 16040943847)) (node (lf 128653330538524) (lf 118756651204620) (lf 128653330538524) (lf 128653330538524))))) (node (node (node (node (lf 286731) (lf 119858310512651) (lf 7674593209172499939340) (lf 286731)) (node (lf 87046201075363972919787536) (lf 7527082313574408159256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687883331) (lf 900822192135667764) (lf 56630687883331) (lf 56630687883331)) (node (lf 1728691) (lf 8412670172889455689804) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 12483354688) (lf 972868789043773462) (lf 1155211)) (node (lf 12416508041) (lf 83570400690200) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104460) (lf 1026919678603984948) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3277083) (lf 15705260128) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 109960223260744) (lf 7674728331454972461094) (lf 14026940553)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 109963646009416) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3490125) (lf 93468823470106) (lf 3490125) (lf 3490125))) (node (node (lf 10404098780955983101962) (lf 126452897726560) (lf 909835983359918150) (lf 10404098780955983101962)) (node (lf 35738356211743) (lf 900814488306450476) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909249589412) (lf 128657088217152) (lf 125909249589412) (lf 125909249589412)) (node (lf 810731504870522904) (lf 675614717875765256) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1335435) (lf 98960341893131) (lf 936849886958714892) (lf 1335435)) (node (lf 11476983971) (lf 119859250921496) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1035926877187342388) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847487) (lf 1026932873280389196) (lf 16577847487) (lf 16577847487))) (node (node (lf 95118293049477) (lf 14631256203) (lf 972886381230080022) (lf 95118293049477)) (node (lf 129204361732267) (lf 981879287236100124) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 900819985864589366) (lf 7449747535) (lf 7449747535)) (node (lf 3309863) (lf 125352379449440) (lf 3309863) (lf 3309863))) (node (node (lf 29139004497941) (lf 1026932871938015243) (lf 7674737340853250474026) (lf 29139004497941)) (node (lf 12550856883) (lf 1026940572277702684) (lf 12550856883) (lf 12550856883)) (node (lf 119311307448473) (lf 116560715776084) (lf 119311307448473) (lf 119311307448473)) (node (lf 3440993) (lf 12349390886) (lf 3440993) (lf 3440993))) (node (node (lf 8043618172539877081226) (lf 125353654616164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 900814490990870572) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 8053850176) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 83570400100359) (lf 7674638242969750470664) (lf 83570400100359) (lf 83570400100359)))) (node (node (node (lf 13221568645) (lf 1026919680415924276) (lf 118757322309652) (lf 13221568645)) (node (lf 125905692565667) (lf 7822320290746845429784) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125705) (lf 918833286473154612) (lf 119310502125705) (lf 119310502125705)) (node (lf 3547567) (lf 1026937269984690260) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 12483354744) (lf 891797395594592282) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1053941279320604700) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1026940574022533174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3473717) (lf 15704457328) (lf 3473717) (lf 3473717))) (node (node (lf 84023517438318590189256710) (lf 116557293158484) (lf 936845486496284720) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 128653330350108) (lf 1499191) (lf 1499191)) (node (lf 53332690001951) (lf 12483231840) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408241) (lf 14497120324) (lf 3408241) (lf 3408241))) (node (node (lf 1302559) (lf 15704457227) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1053958872580653100) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 8486421118188385828936) (lf 131407411765419) (lf 131407411765419)) (node (lf 918820090991050763) (lf 972886380290555912) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 936857579513495572) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1053958871238475800) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 128654940749876) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195157) (lf 126458467762262) (lf 3195157) (lf 3195157))) (node (node (lf 1187857) (lf 126452897726528) (lf 118757994070048) (lf 1187857)) (node (lf 3288719399) (lf 102265051349020) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 112162668904512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178821) (lf 107761535320076) (lf 3178821) (lf 3178821))) (node (node (lf 1261025489527668744) (lf 125358956118027) (lf 118760813297738) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 981884785868062764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 1026930672914726976) (lf 15504007363) (lf 15504007363)) (node (lf 3383707) (lf 101164196724744) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 6715389545532692463640) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 94566053838892) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943791) (lf 119860190183496) (lf 16040943791) (lf 16040943791)) (node (lf 85769423388683) (lf 972859992279531532) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 548899) (lf 1026915282369413164) (lf 7010528436916257636364) (lf 548899)) (node (lf 88521290514584) (lf 8412526029114077249560) (lf 88521290514584) (lf 88521290514584)) (node (lf 98531217821735768159698950) (lf 102266661765172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781943) (lf 128656551362636) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 109963645616139) (lf 972874286601994262) (lf 1155085)) (node (lf 828759099600830600) (lf 1026904285441196056) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082829) (lf 1035926878395613236) (lf 114912724082829) (lf 114912724082829)) (node (lf 3490077) (lf 128658163056740) (lf 3490077) (lf 3490077))) (node (node (lf 1543675923) (lf 128656283328584) (lf 891803992664358950) (lf 1543675923)) (node (lf 35737416605713) (lf 981901277468983324) (lf 35737416605713) (lf 35737416605713)) (node (lf 186922681532436) (lf 112162669068364) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391829) (lf 90170691190816) (lf 3391829) (lf 3391829))) (node (node (lf 102815008792731) (lf 15704612960) (lf 999917877820375110) (lf 102815008792731)) (node (lf 12819325103) (lf 119858310676524) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 125351037157440) (lf 61029942616103) (lf 61029942616103)) (node (lf 83571943931928) (lf 828750301493461000) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 1597603) (lf 954862086109429812) (lf 7674737324360576057356) (lf 1597603)) (node (lf 1351717) (lf 128655343943704) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 3162371) (lf 128656551575628) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 12483387488) (lf 936831192845123606) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 1053936881274028060) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 1026920777310011446) (lf 7449731143) (lf 7449731143)) (node (lf 3260715) (lf 15704391776) (lf 3260715) (lf 3260715))) (node (node (lf 46732801155093) (lf 112159246712908) (lf 891813893100847152) (lf 46732801155093)) (node (lf 12550824083) (lf 1026906483659112476) (lf 12550824083) (lf 12550824083)) (node (lf 14564262040) (lf 15704997974) (lf 14564262040) (lf 14564262040)) (node (lf 3391845) (lf 111062083518506) (lf 3391845) (lf 3391845))) (node (node (lf 15944730714125) (lf 128658296627302) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 981896880496148524) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 125352379449408) (lf 62129454243941) (lf 62129454243941)) (node (lf 83572212826136) (lf 891813890416492552) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 882795696314450053) (lf 128654941184052) (lf 118757590777876) (lf 882795696314450053)) (node (lf 15369347237) (lf 900803496411463704) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211819716) (lf 918833288083767348) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3260681) (lf 116556286394452) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 112159246352448) (lf 972874287273082912) (lf 1433745)) (node (lf 1351104630041640972) (lf 7822239228152575868956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750412361) (lf 1026920777310273590) (lf 53331750412361) (lf 53331750412361)) (node (lf 3424567) (lf 93467615510536) (lf 3424567) (lf 3424567))) (node (node (lf 6715326495144419672198) (lf 9060483158) (lf 909831590682116158) (lf 6715326495144419672198)) (node (lf 170427993604118) (lf 837768498280562732) (lf 170427993604118) (lf 170427993604118)) (node (lf 122610177917086) (lf 125356808798308) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539313) (lf 13556842570) (lf 3539313) (lf 3539313))) (node (node (lf 6375612447) (lf 9329115248) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1035922479141011500) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857655943338) (lf 8412670170690432434248) (lf 130857655943338) (lf 130857655943338)) (node (lf 119857236639755) (lf 972891877848776712) (lf 119857236639755) (lf 119857236639755)))) (node (node (node (lf 10268778629) (lf 119858982346806) (lf 14496366612) (lf 10268778629)) (node (lf 12282290339) (lf 83569326866456) (lf 12282290339) (lf 12282290339)) (node (lf 129207314800843) (lf 1026940573888315444) (lf 129207314800843) (lf 129207314800843)) (node (lf 3162391) (lf 15704260694) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 15703998475) (lf 792723701350400036) (lf 5435957261)) (node (lf 4228243499) (lf 1026906483658850332) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 12483035200) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260743) (lf 9396092940) (lf 3260743) (lf 3260743))) (node (node (lf 119307280507017) (lf 15705260167) (lf 130854232637544) (lf 119307280507017)) (node (lf 12416639129) (lf 819749698234925100) (lf 12416639129) (lf 12416639129)) (node (lf 8634112179769926238370) (lf 109959216431168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9060220939) (lf 999873890375335944) (lf 9060220939) (lf 9060220939))) (node (node (lf 1318945) (lf 7822194189957278826520) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1053968768185450540) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856913457) (lf 109959216627784) (lf 62129856913457) (lf 62129856913457)) (node (lf 810742494416699403) (lf 7305604284502109274124) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1204357) (lf 94567329038380) (lf 972870987395973132) (lf 1204357)) (node (lf 1335331) (lf 810731503863889944) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 102266661896244) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 25233924200) (lf 119860458553420) (lf 25233924200) (lf 25233924200))) (node (node (lf 81000833945388945089052676) (lf 116560715481095) (lf 891813891356016662) (lf 81000833945388945089052676)) (node (lf 101166882275464) (lf 1035911485232824344) (lf 101166882275464) (lf 101166882275464)) (node (lf 936861435992506508) (lf 102266795720758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211553) (lf 126458467844198) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 109960223457352) (lf 118758396723238) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 1053958871506911260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14497259730) (lf 112162669199436) (lf 14497259730) (lf 14497259730)) (node (lf 3539285) (lf 104464342564896) (lf 3539285) (lf 3539285))) (node (node (lf 120409073885339) (lf 1035953267681312868) (lf 118760812642378) (lf 120409073885339)) (node (lf 860289795624386718) (lf 94565516705836) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1612349146718330918) (lf 125358956118080) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 83571944112152) (lf 8191075019440519381000) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 2483101701) (lf 119858847449095) (lf 909804097522712588) (lf 2483101701)) (node (lf 55528894341157) (lf 918817891968090136) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077023300) (lf 900818887963639860) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3260675) (lf 128657088233556) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 125356808953956) (lf 7231844337501482516506) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 837768497206820892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 900819989085880374) (lf 14966989007) (lf 14966989007)) (node (lf 3457325) (lf 1035953266137808996) (lf 3457325) (lf 3457325))) (node (node (lf 83417800140907063963435012) (lf 116557293027412) (lf 999900284157935664) (lf 83417800140907063963435012)) (node (lf 20669964308) (lf 85769960816668) (lf 20669964308) (lf 20669964308)) (node (lf 120410684874907) (lf 125358956822628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3539301) (lf 11812012080) (lf 3539301) (lf 3539301))) (node (node (lf 1279038238836817932) (lf 126453166243942) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 1053954474534076460) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 15704391744) (lf 62129454243913) (lf 62129454243913)) (node (lf 810733704162213916) (lf 7305766411889671651336) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 319495) (lf 98965375549492) (lf 891800691847462932) (lf 319495)) (node (lf 99517413499013) (lf 8412634115505134338072) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211819656) (lf 8486457135990288580660) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3244301) (lf 1026937271326900308) (lf 3244301) (lf 3244301))) (node (node (lf 1695883) (lf 9060401216) (lf 118759605141536) (lf 1695883)) (node (lf 95119232770189) (lf 900822190525055004) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1053967669344895030) (lf 62127843418185) (lf 62127843418185)) (node (lf 3350935) (lf 114358336749576) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 126452897726550) (lf 891820490707484740) (lf 819742003734659206)) (node (lf 101717107859607) (lf 810742497369554988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457250336) (lf 15704998000) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424633) (lf 1769576) (lf 3424633) (lf 3424633))) (node (node (lf 6375596055) (lf 7379400274593406222360) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1026940573351444524) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856897103) (lf 954873080219074632) (lf 62129856897103) (lf 62129856897103)) (node (lf 1026906483658555403) (lf 118756383457288) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 6493974572352735019030) (lf 13490069641)) (node (lf 15503646887) (lf 1026940572009267224) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456714) (lf 119858848006196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3293463) (lf 125351842578518) (lf 3293463) (lf 3293463))) (node (node (lf 3288604689) (lf 8053587979) (lf 8191246171619522560036) (lf 3288604689)) (node (lf 11879702699) (lf 85769960554524) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 918844287629230152) (lf 114912791199888) (lf 114912791199888)) (node (lf 3424585) (lf 1769492) (lf 3424585) (lf 3424585))) (node (node (lf 119309428072601) (lf 14630649867) (lf 909831585313407038) (lf 119309428072601)) (node (lf 105015911211163) (lf 954865387127341100) (lf 105015911211163) (lf 105015911211163)) (node (lf 195720049893412) (lf 128656551280704) (lf 195720049893412) (lf 195720049893412)) (node (lf 9060483083) (lf 6124994647185017716744) (lf 9060483083) (lf 9060483083))) (node (node (lf 53328528777241) (lf 8412490000317058220056) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 128654404157484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1657386792662138928) (lf 1026930674257133640) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 94562295316491) (lf 828750301761896460) (lf 94562295316491) (lf 94562295316491)))))) (node (node (node (node (node (lf 286725) (lf 94567060389932) (lf 720652913172807692) (lf 286725)) (node (lf 53330676293649) (lf 837768496938385432) (lf 53330676293649) (lf 53330676293649)) (node (lf 47833655337027) (lf 819754094670823476) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023603) (lf 128656283205704) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 100064618741814) (lf 8191075027137100775446) (lf 221195)) (node (lf 11208532105) (lf 1026904284635856920) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 98964100350004) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162395) (lf 15704457302) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 119860189790215) (lf 891813892429758502) (lf 11879456909)) (node (lf 12819226795) (lf 1053952274437046300) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1026930678686318664) (lf 14295916691) (lf 14295916691)) (node (lf 3391821) (lf 104463671476246) (lf 3391821) (lf 3391821))) (node (node (lf 972878685320454280) (lf 125351037239303) (lf 972891881875308612) (lf 972878685320454280)) (node (lf 102816283967642) (lf 1035930180420157484) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369781444) (lf 116554675683392) (lf 15369781444) (lf 15369781444)) (node (lf 702645114081869848) (lf 7674521149379438624776) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1335431) (lf 102266662084660) (lf 792710507210866700) (lf 1335431)) (node (lf 11476967587) (lf 918836588766134296) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 119858847547444) (lf 1646665) (lf 1646665)) (node (lf 1958079) (lf 8486529206778466173004) (lf 1958079) (lf 1958079))) (node (node (lf 95118293082253) (lf 12483387478) (lf 1071957876451164182) (lf 95118293082253)) (node (lf 1342096881098178570) (lf 6715389547731715719196) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 5436465227) (lf 128655344189494) (lf 5436465227) (lf 5436465227)) (node (lf 3162407) (lf 1035953265466703968) (lf 3162407) (lf 3162407))) (node (node (lf 29138736029715) (lf 119860458258443) (lf 936849888971980842) (lf 29138736029715)) (node (lf 12550840499) (lf 128653330137116) (lf 12550840499) (lf 12550840499)) (node (lf 188022797295686) (lf 1035944475010842708) (lf 188022797295686) (lf 188022797295686)) (node (lf 3318163) (lf 107763145932836) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 125351842578439) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 8412616112101741101100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805189808295) (lf 125351037239360) (lf 135805189808295) (lf 135805189808295)) (node (lf 83569326358539) (lf 7674611221371986198536) (lf 83569326358539) (lf 83569326358539)))) (node (node (node (lf 4630683653) (lf 98962489376779) (lf 792716001010696212) (lf 4630683653)) (node (lf 12148056227) (lf 128653061521432) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 900818889574252596) (lf 110514274869385) (lf 110514274869385)) (node (lf 3449251) (lf 128657491918932) (lf 3449251) (lf 3449251))) (node (node (lf 385035) (lf 12483354736) (lf 101165405372442) (lf 385035)) (node (lf 1417261) (lf 810733701276532764) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 954863184077553718) (lf 14966972615) (lf 14966972615)) (node (lf 3309873) (lf 128658296406118) (lf 3309873) (lf 3309873))) (node (node (lf 47832446984211) (lf 128657088217095) (lf 891809490222497840) (lf 47832446984211)) (node (lf 12349513906) (lf 1053968767111708700) (lf 12349513906) (lf 12349513906)) (node (lf 999919527894007962) (lf 126456320278624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3285391) (lf 1507432) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 15704391691) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505150531) (lf 954857685445673004) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642313) (lf 981896882375196744) (lf 66528037642313) (lf 66528037642313)) (node (lf 85770967187484) (lf 972885280778911752) (lf 85770967187484) (lf 85770967187484)))) (node (node (node (lf 1630343) (lf 102266795638795) (lf 108863999754260) (lf 1630343)) (node (lf 1368103) (lf 981901277200547864) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 98962489655348) (lf 120410416455883) (lf 120410416455883)) (node (lf 3293455) (lf 128657088512084) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 125353386082368) (lf 891800694129475616) (lf 1695903)) (node (lf 95119165653132) (lf 1026922980091658268) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750363153) (lf 128655075246134) (lf 53331750363153) (lf 53331750363153)) (node (lf 3506497) (lf 90169349013516) (lf 3506497) (lf 3506497))) (node (node (lf 18143619751945) (lf 14630838368) (lf 999907981276201030) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 810742498980167724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 109956934729792) (lf 15369789635) (lf 15369789635)) (node (lf 3187075) (lf 972854494452875272) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 702645112269930520) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1026915279752134700) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411994831) (lf 1035947774485250120) (lf 131407411994831) (lf 131407411994831)) (node (lf 128653329661963) (lf 5903633720499123699724) (lf 128653329661963) (lf 128653329661963))))) (node (node (node (node (lf 548875) (lf 119858311290924) (lf 972868788372684812) (lf 548875)) (node (lf 88521357631641) (lf 7822230218754297856024) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687948871) (lf 918836590645182516) (lf 56630687948871) (lf 56630687948871)) (node (lf 135255098540210) (lf 1053958874728136780) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269899) (lf 12482773003) (lf 747680008495218710) (lf 1269899)) (node (lf 12416589989) (lf 83570937561112) (lf 12416589989) (lf 12416589989)) (node (lf 1495237412451287052) (lf 1026919679140855860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3391773) (lf 14630649952) (lf 3391773) (lf 3391773))) (node (node (lf 11879587985) (lf 1026930675263766600) (lf 7674737338654227218470) (lf 11879587985)) (node (lf 1450033) (lf 1053954473460334620) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 954875283671515212) (lf 1744981) (lf 1744981)) (node (lf 3539277) (lf 12349292570) (lf 3539277) (lf 3539277))) (node (node (lf 1270030489893355530) (lf 126450683084811) (lf 972891882009526342) (lf 1270030489893355530)) (node (lf 1432179870104141854) (lf 918828887084367916) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15369535652) (lf 116555749425216) (lf 15369535652) (lf 15369535652)) (node (lf 810731505138958360) (lf 7674539163777948139528) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 999900281742016524) (lf 1597579)) (node (lf 12013887651) (lf 102264782716952) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 128654940569652) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577716415) (lf 1053968770332934220) (lf 16577716415) (lf 16577716415))) (node (node (lf 112710479093893) (lf 12483035143) (lf 8191246163922941165590) (lf 112710479093893)) (node (lf 102815948431523) (lf 774704904257503260) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 954863182198341686) (lf 5302214727) (lf 5302214727)) (node (lf 3162411) (lf 128658296324192) (lf 3162411) (lf 3162411))) (node (node (lf 46731190542357) (lf 1035940071326973963) (lf 891806191687614506) (lf 46731190542357)) (node (lf 12282388643) (lf 128657491460124) (lf 12282388643) (lf 12282388643)) (node (lf 14564360392) (lf 12483035222) (lf 14564360392) (lf 14564360392)) (node (lf 3490145) (lf 14496874534) (lf 3490145) (lf 3490145))) (node (node (lf 1286173) (lf 125353386246244) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 900814491527741484) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 1035953265466703936) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 83571944325144) (lf 972874285662470152) (lf 83571944325144) (lf 83571944325144)))) (node (node (node (lf 11074117765) (lf 1035926879402246196) (lf 999881586956746772) (lf 11074117765)) (node (lf 125906229436579) (lf 981894680130682904) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311039013061) (lf 8412634130898297126964) (lf 119311039013061) (lf 119311039013061)) (node (lf 3178761) (lf 1035944469373648980) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 12483231755) (lf 909811794104107034) (lf 1187979)) (node (lf 26941055082509) (lf 810733702350274588) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 128657491673142) (lf 1712209) (lf 1712209)) (node (lf 3506485) (lf 76974940848136) (lf 3506485) (lf 3506485))) (node (node (lf 84023517546408279848181766) (lf 116555749425163) (lf 118759067811888) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 128653330415644) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312652513787934) (lf 1035953271103864932) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3441009) (lf 13154189380) (lf 3441009) (lf 3441009))) (node (node (lf 2214846491) (lf 15704612984) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 954857686519414828) (lf 55531042054213) (lf 55531042054213)) (node (lf 129207851638955) (lf 1053954476413124680) (lf 129207851638955) (lf 129207851638955)) (node (lf 954848891969896476) (lf 8191246156226359771144) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9740205138888510980100) (lf 918834388602028086) (lf 118760543928340) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 954846691403137048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 98963563397172) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227925) (lf 15705260118) (lf 3227925) (lf 3227925))) (node (node (lf 1140957193) (lf 126450682822667) (lf 972870989006585892) (lf 1140957193)) (node (lf 4228259887) (lf 900805692213428252) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 116560715481152) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162439) (lf 114358605185036) (lf 3162439) (lf 3162439))) (node (node (lf 101715631349911) (lf 125358956437604) (lf 114361558171728) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 819749696624312364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1035937872303685696) (lf 15504007331) (lf 15504007331)) (node (lf 85770966892555) (lf 891787497707831304) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 14966579355) (lf 837764098891808792) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 8486529189186280128556) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911055) (lf 1026930672914923592) (lf 16040911055) (lf 16040911055)) (node (lf 85770967646236) (lf 6272586616372495335436) (lf 85770967646236) (lf 85770967646236))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 7305676342096147333132) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 8486313005409049673752) (lf 88521290514576) (lf 88521290514576)) (node (lf 113812943986883) (lf 1026922981702271028) (lf 113812943986883) (lf 113812943986883)) (node (lf 25233924200) (lf 119860458422348) (lf 25233924200) (lf 25233924200))) (node (node (lf 42333143965709) (lf 109963646165064) (lf 792716004769005590) (lf 42333143965709)) (node (lf 101166882275492) (lf 1026904285978066968) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 128654940962868) (lf 112713566560397) (lf 112713566560397)) (node (lf 3522845) (lf 125358956216420) (lf 3522845) (lf 3522845))) (node (node (lf 1812111379) (lf 128656283361352) (lf 7674755353052736733222) (lf 1812111379)) (node (lf 62126769446957) (lf 954848889352650780) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681532436) (lf 1026932877709574220) (lf 186922681532436) (lf 186922681532436)) (node (lf 3424597) (lf 91270202834976) (lf 3424597) (lf 3424597))) (node (node (lf 120407194837147) (lf 9060614240) (lf 118760544206918) (lf 120407194837147)) (node (lf 12819325087) (lf 94564442964012) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 15704178752) (lf 57731273252903) (lf 57731273252903)) (node (lf 900803497418096664) (lf 7305631303900850290696) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 7158066364012550996100) (lf 954862082686615563) (lf 8191246158425383026700) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 102264782848024) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 3187075) (lf 128656551641164) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 125356808634375) (lf 118757322981398) (lf 7526974222789667537028)) (node (lf 129204361715875) (lf 774704905331245084) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449862223) (lf 128655074787382) (lf 7449862223) (lf 7449862223)) (node (lf 3309867) (lf 15704457312) (lf 3309867) (lf 3309867))) (node (node (lf 29139004465157) (lf 112158239719435) (lf 909828291610361904) (lf 29139004465157)) (node (lf 6863008549520194945170) (lf 1035913683048071196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311240331416) (lf 12483166294) (lf 119311240331416) (lf 119311240331416)) (node (lf 3424613) (lf 12349472816) (lf 3424613) (lf 3424613))) (node (node (lf 18143888187405) (lf 126451354222599) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 918828888426643500) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 128658296324160) (lf 66527500755045) (lf 66527500755045)) (node (lf 774704900767711243) (lf 936849886690279432) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1105927) (lf 98963563118599) (lf 747685501624123412) (lf 1105927)) (node (lf 12148056197) (lf 918817892639277080) (lf 12148056197) (lf 12148056197)) (node (lf 7969930299079227113608) (lf 981901279079596084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3293449) (lf 8486529211176512684116) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 116557292929088) (lf 891813892027105312) (lf 1695889)) (node (lf 1351106279510409228) (lf 981884784794320924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843434569) (lf 1035927976699232310) (lf 62127843434569) (lf 62127843434569)) (node (lf 3522871) (lf 12349145096) (lf 3522871) (lf 3522871))) (node (node (lf 711652314142883974) (lf 125353386082390) (lf 936853188446388286) (lf 711652314142883974)) (node (lf 105015777091763) (lf 7527082324569524437036) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332689952801) (lf 128658297012326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 14497218640) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 6346382606463792283672) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 128654403878956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 8486457146985404858440) (lf 129207784521898) (lf 129207784521898)) (node (lf 119857237549084) (lf 8191291192222633558024) (lf 119857237549084) (lf 119857237549084)))) (node (node (node (lf 110511187370117) (lf 100064618610742) (lf 828747003898052630) (lf 110511187370117)) (node (lf 15503515811) (lf 1026904284635775000) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 1035947773143072820) (lf 129207314768067) (lf 129207314768067)) (node (lf 3211543) (lf 8053850198) (lf 3211543) (lf 3211543))) (node (node (lf 2214731785) (lf 15704612928) (lf 101166076461092) (lf 2214731785)) (node (lf 4228243495) (lf 1035913683047809052) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199944) (lf 125356808634432) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293511) (lf 11811553300) (lf 3293511) (lf 3293511))) (node (node (lf 119309428007063) (lf 15705260043) (lf 7453376422963449479230) (lf 119309428007063)) (node (lf 12416622745) (lf 102266124632108) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 954875276826345536) (lf 1876069) (lf 1876069)) (node (lf 109960223064075) (lf 74773770174472) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 35736342749209) (lf 774702704563159064) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377182341) (lf 1035922479812231212) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 8486529204579442917448) (lf 62129856716849) (lf 62129856716849)) (node (lf 102266124468231) (lf 7453178237092054122508) (lf 102266124468231) (lf 102266124468231))))) (node (node (node (node (lf 1335429) (lf 94567060668460) (lf 8191120057635816423436) (lf 1335429)) (node (lf 2617548835) (lf 837769596450029592) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 102266661961780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023663) (lf 119860458618956) (lf 2023663) (lf 2023663))) (node (node (lf 81000834017446539126980612) (lf 116560715898964) (lf 936849887629803542) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 128653061914648) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362968260748) (lf 918836590779400246) (lf 114362968260748) (lf 114362968260748)) (node (lf 3244321) (lf 126458467909734) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 109959216431115) (lf 7305703380186586021930) (lf 14161207443)) (node (lf 11879702701) (lf 954848890426392604) (lf 11879702701) (lf 11879702701)) (node (lf 118761551708356) (lf 112162669264972) (lf 118761551708356) (lf 118761551708356)) (node (lf 3359063) (lf 108862389141536) (lf 3359063) (lf 3359063))) (node (node (lf 102815008776339) (lf 1035953265466703883) (lf 118761215295568) (lf 102815008776339)) (node (lf 35738356162593) (lf 94566053576748) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612345848116068390) (lf 126458467762240) (lf 1612345848116068390) (lf 1612345848116068390)) (node (lf 119856969080856) (lf 720650714149552136) (lf 119856969080856) (lf 119856969080856)))) (node (node (node (lf 4630585349) (lf 119858848129076) (lf 936825695286984716) (lf 4630585349)) (node (lf 55528894275589) (lf 83568655597592) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101532526851584983048) (lf 8412616116499787612212) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3293443) (lf 116556286312532) (lf 3293443) (lf 3293443))) (node (node (lf 139275) (lf 126456320548966) (lf 7305631313796454940698) (lf 139275)) (node (lf 8633859947400709554314) (lf 810733699129049116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 981896881167237174) (lf 16040730831) (lf 16040730831)) (node (lf 3506477) (lf 1035953266674679908) (lf 3506477) (lf 3506477))) (node (node (lf 83418980732527781374738436) (lf 116554675683339) (lf 7305766433879904206896) (lf 83418980732527781374738436)) (node (lf 169328347742228) (lf 8486529180390187106332) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 15705260218) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359079) (lf 13289062470) (lf 3359079) (lf 3359079))) (node (node (lf 1279039888305586188) (lf 126452897874022) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 918828889500385324) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 15704457280) (lf 66527500755017) (lf 66527500755017)) (node (lf 819740903148535836) (lf 7674701293364533772296) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 581639) (lf 98965107179572) (lf 118757993480212) (lf 581639)) (node (lf 125906229502117) (lf 8486421091800106762264) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211803272) (lf 1053958873117524020) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 3162383) (lf 1053968770869805140) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 14630838336) (lf 101165808025632) (lf 1302663)) (node (lf 97318390243469) (lf 918836589034569756) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1026920778115612726) (lf 62128917192781) (lf 62128917192781)) (node (lf 3375425) (lf 14496628744) (lf 3375425) (lf 3375425))) (node (node (lf 1253401) (lf 15704580182) (lf 107764488405060) (lf 1253401)) (node (lf 135802102669463) (lf 8412526040109193527340) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457250336) (lf 15704998008) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3449251) (lf 15973679214) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 981870490874511384) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1035947772606201900) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 109958679674952) (lf 62129856897071) (lf 62129856897071)) (node (lf 1026906486276390940) (lf 999873891047030792) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13490135177) (lf 128655074705415) (lf 828750302432985110) (lf 13490135177)) (node (lf 127005875298467) (lf 1035947771264024600) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 1026919677798645812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3326231) (lf 125352379449430) (lf 3326231) (lf 3326231))) (node (node (lf 5436088337) (lf 9329115200) (lf 891802893152731172) (lf 5436088337)) (node (lf 11879702695) (lf 900805693153017884) (lf 11879702695) (lf 11879702695)) (node (lf 114912791167120) (lf 954873084648259656) (lf 114912791167120) (lf 114912791167120)) (node (lf 3457353) (lf 87970996813846) (lf 3457353) (lf 3457353))) (node (node (lf 828750302635278472) (lf 14630871152) (lf 7674737355146901635140) (lf 828750302635278472)) (node (lf 102816351084699) (lf 102266124812332) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 112157702848576) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 126452897726475) (lf 6272568599774962565128) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 53330676293661) (lf 8486276976612030644248) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 94566053969964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1657386792661942320) (lf 1053968770064498760) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 900814492534374444) (lf 7231844329804901122060) (lf 900814492534374444) (lf 900814492534374444)))))) (node (node (node (node (node (lf 548869) (lf 119858310512647) (lf 972867688861040652) (lf 548869)) (node (lf 87045020344130017658339344) (lf 810731500105793560) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 47834058006599) (lf 819754095744565300) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859795) (lf 109959216758856) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 100064618807350) (lf 720658410730946582) (lf 352267)) (node (lf 12416589991) (lf 1035911484024815640) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920104516) (lf 8486529193584326639668) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3195163) (lf 8053981270) (lf 3195163) (lf 3195163))) (node (node (lf 14026940557) (lf 119860190306376) (lf 118759605190694) (lf 14026940557)) (node (lf 16040452267) (lf 900805695434719260) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 128656283746376) (lf 14698569923) (lf 14698569923)) (node (lf 3440973) (lf 14496743446) (lf 3440973) (lf 3440973))) (node (node (lf 1269787) (lf 125353386082400) (lf 936856481612562500) (lf 1269787)) (node (lf 1564735) (lf 128655344107564) (lf 1564735) (lf 1564735)) (node (lf 15369781412) (lf 1026937269984591936) (lf 15369781412) (lf 15369781412)) (node (lf 774702707851493400) (lf 972859992011096072) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1597575) (lf 102266661404683) (lf 891813890684928012) (lf 1597575)) (node (lf 12013838499) (lf 954865385785163800) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 98962489475124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827007) (lf 1053967670821290060) (lf 1827007) (lf 1827007))) (node (node (lf 112710479126669) (lf 14631256071) (lf 7453376400973216923670) (lf 112710479126669)) (node (lf 1342097980609806346) (lf 7527046286976412385308) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436465223) (lf 102266796113974) (lf 5436465223) (lf 5436465223)) (node (lf 3227943) (lf 128658162090080) (lf 3227943) (lf 3227943))) (node (node (lf 29139004465171) (lf 112159246516300) (lf 101166479114282) (lf 29139004465171)) (node (lf 12148170915) (lf 85769960734748) (lf 12148170915) (lf 12148170915)) (node (lf 188022797295638) (lf 128657089052756) (lf 188022797295638) (lf 188022797295638)) (node (lf 3342687) (lf 14496858148) (lf 3342687) (lf 3342687))) (node (node (lf 8043618172539944263818) (lf 125353386180708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 8486403088396713525292) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 15704260672) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026904286984699928) (lf 765686710423339016) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 4630814725) (lf 1026919680147488820) (lf 101165136265236) (lf 4630814725)) (node (lf 15369281699) (lf 83570400428056) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013063) (lf 7822338320538517733428) (lf 119311039013063) (lf 119311039013063)) (node (lf 3482023) (lf 119860995424340) (lf 3482023) (lf 3482023))) (node (node (lf 647179) (lf 12483166219) (lf 7674737332057157451802) (lf 647179)) (node (lf 26941055131685) (lf 8412526031313100505116) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 128655074967606) (lf 16040714439) (lf 16040714439)) (node (lf 3391797) (lf 128658296471654) (lf 3391797) (lf 3391797))) (node (node (lf 47832447049751) (lf 128657088217099) (lf 909823888732012592) (lf 47832447049751)) (node (lf 12148162724) (lf 1035913683719208988) (lf 12148162724) (lf 12148162724)) (node (lf 1826911) (lf 15704997984) (lf 1826911) (lf 1826911)) (node (lf 3309935) (lf 14497071166) (lf 3309935) (lf 3309935))) (node (node (lf 10537353356) (lf 15704612976) (lf 10537353356) (lf 10537353356)) (node (lf 55531042021443) (lf 8412670155297269645356) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960349040712) (lf 918844281589432392) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 85766202163211) (lf 882780300735184904) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1122313) (lf 102266796335158) (lf 14497021972) (lf 1122313)) (node (lf 30239724199971) (lf 8412670144302153367576) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509478091) (lf 1026919677798563892) (lf 129206509478091) (lf 129206509478091)) (node (lf 3326223) (lf 116556286525524) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 125351036977163) (lf 909815092638990368) (lf 1695919)) (node (lf 96768634421388) (lf 128655343976476) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843385361) (lf 100063612108854) (lf 62127843385361) (lf 62127843385361)) (node (lf 3522881) (lf 96766418878476) (lf 3522881) (lf 3522881))) (node (node (lf 1261025489527685140) (lf 125358956118023) (lf 108864000032838) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 837769597792206892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 119860189790272) (lf 15369789603) (lf 15369789603)) (node (lf 3219847) (lf 630578721601978376) (lf 3219847) (lf 3219847))) (node (node (lf 14966595743) (lf 702645112806801432) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 128654403960876) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407411994799) (lf 128657491820616) (lf 131407411994799) (lf 131407411994799)) (node (lf 128653330571292) (lf 6272568601973985820684) (lf 128653330571292) (lf 128653330571292))))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 6494019602851450667020) (lf 286739)) (node (lf 88521223381137) (lf 981883685014241304) (lf 88521223381137) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 954865387664212020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023655) (lf 954875278705459276) (lf 2023655) (lf 2023655))) (node (node (lf 1400971) (lf 109963645616135) (lf 828755799991205910) (lf 1400971)) (node (lf 12416491657) (lf 8486529178191163850776) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920055308) (lf 1053968768722321460) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3440925) (lf 14630715488) (lf 3440925) (lf 3440925))) (node (node (lf 14027071633) (lf 1035937874518523976) (lf 972886382303821862) (lf 14027071633)) (node (lf 35737416622125) (lf 918820093407363100) (lf 35737416622125) (lf 35737416622125)) (node (lf 22817710148) (lf 112162668986444) (lf 22817710148) (lf 22817710148)) (node (lf 3178833) (lf 111061009776666) (lf 3178833) (lf 3178833))) (node (node (lf 1270031589404983306) (lf 15704580192) (lf 936857581124190278) (lf 1270031589404983306)) (node (lf 1432179319744348190) (lf 954857684640202796) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1892455) (lf 116556286296128) (lf 1892455) (lf 1892455)) (node (lf 819738704125280280) (lf 6125039683181291503624) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1335443) (lf 918833289090400308) (lf 101164465848332) (lf 1335443)) (node (lf 15235113123) (lf 1026922979823222808) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 98963563216948) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040845503) (lf 1035940071998275660) (lf 16040845503) (lf 16040845503))) (node (node (lf 112711552835717) (lf 12483354720) (lf 891795196571336726) (lf 112711552835717)) (node (lf 129204227498147) (lf 8412490002516081475612) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 119858981765174) (lf 7449731147) (lf 7449731147)) (node (lf 3195179) (lf 126451354222688) (lf 3195179) (lf 3195179))) (node (node (lf 29138736029701) (lf 128656551796812) (lf 855785096081817648) (lf 29138736029701)) (node (lf 12282388627) (lf 119857237327900) (lf 12282388627) (lf 12282388627)) (node (lf 14564360344) (lf 125356808634454) (lf 14564360344) (lf 14564360344)) (node (lf 3514795) (lf 11140923430) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 125353654681700) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 7822338316140471222316) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 128658162090048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 83570400100363) (lf 792708308187611144) (lf 83570400100363) (lf 83570400100363)))) (node (node (node (lf 13221601413) (lf 128654940471303) (lf 82470351585300) (lf 13221601413)) (node (lf 12148121765) (lf 8486403077401597247512) (lf 12148121765) (lf 12148121765)) (node (lf 119310502109321) (lf 1053954475070947380) (lf 119310502109321) (lf 119310502109321)) (node (lf 3211529) (lf 128657088315476) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 12483387512) (lf 747685506053357600) (lf 1187975)) (node (lf 1351106279510458404) (lf 810733702887145500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750412365) (lf 119858982158390) (lf 53331750412365) (lf 53331750412365)) (node (lf 3522869) (lf 84671522357256) (lf 3522869) (lf 3522869))) (node (node (lf 100615582834835) (lf 116557293224020) (lf 1071975470382039088) (lf 100615582834835)) (node (lf 170428463505446) (lf 85769960947740) (lf 170428463505446) (lf 170428463505446)) (node (lf 14967070927) (lf 128658162794596) (lf 14967070927) (lf 14967070927)) (node (lf 3457393) (lf 14497136710) (lf 3457393) (lf 3457393))) (node (node (lf 2214846487) (lf 9060679792) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 954857687056285740) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139978) (lf 918844283200045128) (lf 130857656139978) (lf 130857656139978)) (node (lf 954848892238331932) (lf 891787499989942280) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9740205143286557491204) (lf 954863185621057590) (lf 108858631045140) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 954846691940007960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 98964100268084) (lf 120410416439491) (lf 120410416439491)) (node (lf 3277077) (lf 14630715478) (lf 3277077) (lf 3277077))) (node (node (lf 2214731789) (lf 15703998471) (lf 765702103586127908) (lf 2214731789)) (node (lf 7449485359) (lf 918820090991345692) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 12482953280) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211591) (lf 14496661516) (lf 3211591) (lf 3211591))) (node (node (lf 119307817394327) (lf 126458468032614) (lf 14497022056) (lf 119307817394327)) (node (lf 12416639157) (lf 8412535047308448284716) (lf 12416639157) (lf 12416639157)) (node (lf 15772442819) (lf 128656282812480) (lf 15772442819) (lf 15772442819)) (node (lf 98965106622475) (lf 936823494652624904) (lf 98965106622475) (lf 98965106622475))) (node (node (lf 12819095703) (lf 774702703086764056) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 1053967668673806380) (lf 125908377247941) (lf 125908377247941)) (node (lf 1076488969238724782) (lf 1035937872303882312) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 85769960259595) (lf 828747003226963980) (lf 85769960259595) (lf 85769960259595))))) (node (node (node (node (lf 1106053) (lf 128654403534859) (lf 7453250294686092181516) (lf 1106053)) (node (lf 88521290481808) (lf 1053941279052169240) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007083520195) (lf 1035930180957028404) (lf 127007083520195) (lf 127007083520195)) (node (lf 25233924200) (lf 1026940575498928204) (lf 25233924200) (lf 25233924200))) (node (node (lf 42334217805837) (lf 112162668904455) (lf 855785094336987158) (lf 42334217805837)) (node (lf 96768164659336) (lf 1053968766843273240) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 128654941028404) (lf 114912724033677) (lf 114912724033677)) (node (lf 3490079) (lf 125358956281956) (lf 3490079) (lf 3490079))) (node (node (lf 1812127763) (lf 109960223391816) (lf 936839988938145830) (lf 1812127763)) (node (lf 62126769446929) (lf 8412670146501176623132) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 1035940076964331596) (lf 119311307530437) (lf 119311307530437)) (node (lf 3473749) (lf 96767761055776) (lf 3473749) (lf 3473749))) (node (node (lf 102814874558611) (lf 9060679776) (lf 999907975907491910) (lf 102814874558611)) (node (lf 12819292335) (lf 1026915279751872556) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 7516897344) (lf 61029808136231) (lf 61029808136231)) (node (lf 954846692946640920) (lf 7674566185375712411656) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 891789699013197836) (lf 872488965)) (node (lf 55528357404707) (lf 102264782913560) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259970569) (lf 900818887292551220) (lf 57729259970569) (lf 57729259970569)) (node (lf 3195139) (lf 112158240014412) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 125356808921188) (lf 1071939182069088278) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 774704905868115996) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 100063074844726) (lf 14027448523) (lf 14027448523)) (node (lf 3391789) (lf 8053981280) (lf 3391789) (lf 3391789))) (node (node (lf 46732801187861) (lf 119860995612756) (lf 936849889374634032) (lf 46732801187861)) (node (lf 1482805) (lf 128653330219036) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 12483231830) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457381) (lf 114361021104176) (lf 3457381) (lf 3457381))) (node (node (lf 1279039888305635348) (lf 126452897808486) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 8412634126500250615852) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 126451354222656) (lf 57731273498697) (lf 57731273498697)) (node (lf 810733703893778460) (lf 118759604944904) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 73735) (lf 98965107114036) (lf 792721498568917012) (lf 73735)) (node (lf 15369412773) (lf 981896879153971224) (lf 15369412773) (lf 15369412773)) (node (lf 936859236700815496) (lf 954862083492184116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178765) (lf 1053967671358160980) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 116553870213131) (lf 909828290536620064) (lf 1302667)) (node (lf 97318390292645) (lf 8412535038512355262492) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 128655075049526) (lf 62128917192783) (lf 62128917192783)) (node (lf 3277119) (lf 108860778528776) (lf 3277119) (lf 3277119))) (node (node (lf 819738705199775878) (lf 125351037157387) (lf 118760007991358) (lf 819738705199775878)) (node (lf 105015777091751) (lf 7822230229749414133804) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818512) (lf 126456320360550) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375481) (lf 13959495760) (lf 3375481) (lf 3375481))) (node (node (lf 4228112411) (lf 6641530511643681980440) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 94566053756972) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071985919098699946) (lf 1053958874459701320) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1026906483658555399) (lf 936823496263729160) (lf 1026906483658555399) (lf 1026906483658555399)))) (node (node (node (lf 13490004101) (lf 1026920779659116598) (lf 7305604289999667413014) (lf 13490004101)) (node (lf 12282355879) (lf 83570400608280) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 128657491656756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3227927) (lf 1035953265466703958) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 9060614208) (lf 972881984123027492) (lf 3288473609)) (node (lf 7449468967) (lf 128653329956892) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 15704997952) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3342663) (lf 1507348) (lf 3342663) (lf 3342663))) (node (node (lf 101715631349897) (lf 15705260171) (lf 7674737351848366751806) (lf 101715631349897)) (node (lf 101717040857240) (lf 900822191598796844) (lf 101717040857240) (lf 101717040857240)) (node (lf 57731139018789) (lf 119860458258496) (lf 57731139018789) (lf 57731139018789)) (node (lf 9060401163) (lf 5903633718300100444168) (lf 9060401163) (lf 9060401163))) (node (node (lf 53330676293663) (lf 981879286967664664) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 1035922480349102124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454063665) (lf 1053967670552854600) (lf 62129454063665) (lf 62129454063665)) (node (lf 102266124468235) (lf 972862191302819852) (lf 102266124468235) (lf 102266124468235))))) (node (node (node (node (lf 1597573) (lf 94566053412875) (lf 765688909446594572) (lf 1597573)) (node (lf 2885984291) (lf 819738701508034584) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 900818886352961588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023647) (lf 1026932871938179148) (lf 2023647) (lf 2023647))) (node (node (lf 81000834017453136196747268) (lf 116560715481099) (lf 118759605059606) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 128653061980184) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 954865387798429750) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195173) (lf 15705260144) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 954875280248963148) (lf 972874287944171562) (lf 12013756563)) (node (lf 11879686289) (lf 954848890963263516) (lf 11879686289) (lf 11879686289)) (node (lf 14295908548) (lf 119860996030548) (lf 14295908548) (lf 14295908548)) (node (lf 3408215) (lf 114359947362336) (lf 3408215) (lf 3408215))) (node (node (lf 120409073901723) (lf 1035953267949748324) (lf 1071975472529522768) (lf 120409073901723)) (node (lf 175926223028272) (lf 7527172396562072010796) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 15705260096) (lf 131407143526599) (lf 131407143526599)) (node (lf 119856969113624) (lf 7674584199774221926408) (lf 119856969113624) (lf 119856969113624)))) (node (node (node (lf 1409392645) (lf 119858847449099) (lf 118756651892748) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 119856968499224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532530700077023240) (lf 8486403092794760036404) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 3318163) (lf 119860995293268) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 126456320278539) (lf 972865490777276442) (lf 385041)) (node (lf 8633913991695816810634) (lf 7527082315773431414812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 1053954475205165110) (lf 13893198023) (lf 13893198023)) (node (lf 3522861) (lf 128658162188388) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 1026937272333533268) (lf 972881984928333872) (lf 1237015)) (node (lf 169328347742228) (lf 1053967667600064540) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244826) (lf 14631256176) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457383) (lf 13960151120) (lf 3457383) (lf 3457383))) (node (node (lf 88521223397517) (lf 126451891093515) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 918828890037256236) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 8053981248) (lf 66528037642341) (lf 66528037642341)) (node (lf 102265051471900) (lf 855758702970912776) (lf 102265051471900) (lf 102265051471900)))) (node (node (node (lf 1122439) (lf 98965375615028) (lf 999887084514967572) (lf 1122439)) (node (lf 125905692565637) (lf 1053954473191899160) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 954862084565925940) (lf 1663051) (lf 1663051)) (node (lf 3211535) (lf 1035944470044786772) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 14630256651) (lf 855771897110446112) (lf 1433735)) (node (lf 96768634470564) (lf 954865386053599260) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395921) (lf 1053968768856539190) (lf 53331750395921) (lf 53331750395921)) (node (lf 3408193) (lf 9127657480) (lf 3408193) (lf 3408193))) (node (node (lf 18143619768341) (lf 9060614230) (lf 909835988728627270) (lf 18143619768341)) (node (lf 105015642841239) (lf 8486313016404165951532) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556703776) (lf 12483231856) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473785) (lf 6124949611188743929864) (lf 3473785) (lf 3473785))) (node (node (lf 86441664369572614550798358) (lf 8412417942723020161048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840311491) (lf 128657491591212) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503521126143398363182) (lf 109959216545864) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1035913685262712860) (lf 1071931485487693832) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 7379382255801213173892) (lf 128655075369014) (lf 7231844335302459260950) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 128657491427352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1035926877187604532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3408153) (lf 128658296324182) (lf 3408153) (lf 3408153))) (node (node (lf 5436219409) (lf 918844284206678088) (lf 936838889426518052) (lf 5436219409)) (node (lf 12819243183) (lf 900805693824106524) (lf 12819243183) (lf 12819243183)) (node (lf 114912656949392) (lf 109963645730888) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162443) (lf 91269531746326) (lf 3162443) (lf 3162443))) (node (node (lf 972865490711134344) (lf 14630838392) (lf 972886384317087812) (lf 972865490711134344)) (node (lf 104466155454634) (lf 119859251085356) (lf 104466155454634) (lf 104466155454634)) (node (lf 195719848296484) (lf 112158239719488) (lf 195719848296484) (lf 195719848296484)) (node (lf 9060614155) (lf 6493929528659879837704) (lf 9060614155) (lf 9060614155))) (node (node (lf 35736342700049) (lf 1053936881005592600) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172895966150788) (lf 837769598329077812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657386792259289136) (lf 1035937872975020104) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 918828887084204043) (lf 7305631306099873546252) (lf 918828887084204043) (lf 918828887084204043)))))))
set_option maxRecDepth 524288 in
private def p33176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1640a4446181121182231c08908c5026e041809a8e7f137424342a7810e0a9a0c6c08503191cd60b692668e431d7439046fb8eba1bea369c75d0da51cbe3ae87348e0b1da438246b78ed21ada346c7690d1918e63aa86388d431d54350466d8eaa19b237fc76524b118ce3b286328dd31d9437f46e78dd21b9a367c6e90d9d1afe37486be8d2b1ba434a46838dd21a0a0efc72f03bd1cb6397872c8e471cbc39147198e5e1c62385c72f0e151a4e39786928e7b1d4439f47098ea21c2237ec7510df91cde3a887368e4f1dac39e46db8db61d22392c6db0e4d1c4636d87108d471c943a3469f8e4a1d0234bc7250d4518de3b386368c831d9c34f41df8d2e077a00ac641002918f631e80148c7718ec00a46398c72005231bc637002918ce31980148e03016c3804189839a06228f5c08f23d5479604791e4a3d3023c8f44477812211da05dc08b017502de04580b688f3024423c447d812211f213fc06304fd0b0e04782c28577023c15d42bd811e0af215fc08f057d46ee04791ba8583023c160441d80ca10720a9c06102a5056e030815a80ff017c03f40b5811602d2059c08b016502e604580b882ab01840aa51b3811a46ca0d2c08d0349068e04681a2835302340d4441f80ca107a210c0650841473e1db91cea397012c8e551ad80c646b20c4c085022a06bc0c4526d8ade00d20abc06102ad49ae36586bb8ea21aea91ec0f72479495e0f1815980c20562924d257071d108e03284228db31c9436c46858eca1a12355c01524921aaa934c11302be0522933c06303c60d6c0a9523983c603a2331c14f024509be02d826e8197198c0654745a4720272337c7450cdd4996376864ca4c71d4c916c6e90dce0e9a915c37306c9484e91580ca8e030bc490946ef8dde1bc63b3870088f7024423d465d80ae032c32e87650c9a01b400292148cc3032c916814a800f032c32e86610eca1d5432686f1000e103a23fc09108fd498603182fd01d1001e003806c80070d34001525f806e0272387c6510d6113b638784ec8ccf199c065525d819619743b2864d00d9496e02b81630295496632e80caa42b48541375257a4ae032a90ec05724391b0e32886c280e3015c038521d807601a233dc16301ea0bac001400f80ae1d3a001c05700061c94355826d001e001490e400380ae195433d8002a45748ac13852578cc61b5e3a286d6a4ab19dc3445221802a032c91086368d6b1c9435a46f78db61bda91cd2390195197e32f80caa4a7493c1d3525180ae03b404c806b2477194432d42a1810e0a8216ec08b020a0b7491d524f8eb61b8231fc63f0e2149369258a1718ba04b4565524ba49604ac0998b1aa49729ac09b89e2a4931c9431e46498c921c62923c4ff0ab11d6e3ae875a8ccb199406547138ed21c4a922c15f0675490e2da91b88cd719ac3b3864e8d5f12f407446a582021a92151c2a30196488435746ad8eca1ab2353c7550d4d490634e86518eaa194291ec05b247948fe19c920ba416185a91ec03900d119663b386588d831b0418d523b809a02ca915d22b0d4d48e632e87650cad489e07882cd06351a9604580490165190e02481c68c7f032c32186668c6b1a9435586350c7e193437a9226a46f19840655227a44e01b291ac7550de148ce0f7806106b20562918c6ab0e4a1bd2001c06900060522917c4b701d148a691480ca8cef1d5433b522d8cee48ae3aa8660a453198c8eb81488d8b18fc3625227800e1042339c7650ce5489602c803b01ea058c3a7c06901961d3c326468b8e8a1a2a90dd21b0d49488e3b286a48d0f1d9c34346ed8eca1bb2910c7670cbd487e34c82088d5303ec10380cb0e9e1a620d3c08d034d19e633c87450d5148760a480690ce6486e3b2864ca4331d9c33552178c7e1aaa90ac6ab019618fc3325213844209b218cc3190d83032c360874f8eca1972323c6470e9d06ae04681aaa3c3138c2e291e08dab0f8c28c464b8c961b52908c265069d19263248760a41f07ec2ac520d814e1282905c7590d8f1da436346458eb61914370839ea4130c341cf520788121492902c3230689480e39686490dca0e82900c203074147fe1d083510dbb1b74368c76b0da147f60fe83a0a3f7083c0e146c98d920e8432286e0a3f30dd48fa51f780fa116a8fac325068947ce0a183508e2b1d7438a46818c921a0238ec76b0e3947c61c0838306620af28f7c68f23db1d7436451eb845e0c1c15e51e9860a0aea8f3c31703fe0e9a8f2c30305791bae1f7849887ab0f5400a86eb0eca18ca8f1c46d0931478630a91df8aae13fe3ad875d0e5513d627a80d509fd477611382250709470e1c08385011e089418282bc9c5f0edc8e14e259c4a38bc2d985bf1c6138be71b85b51c5d38967158e290b7238928edcd1d0b7e346a8eccfd3085a3f2a20dc0650835475e3a28678a3ab0c941a151d381b6038401a51d1844e08a430651cf80ca12fc20d51cd83ce154a8e5c10900be05e4227807e8433033c06e8214842708640688212a39312ec27e51c781c608528e2c10d0641470e04884bf08ed470612b858ca37f02441d88491096e11da8dec261049a00d28ddc22b057546e630b91b78af646d63ac87338ed21cca8d9c121034946c62818505006946be18a85fea35b08ac181827ea35713648d251a9862a0b3a8d3c4db09c6388a8d2c4090875) (ReplayFast.packedGroup 6 0x85a9cec5e50ad2169a9cdc49527330ec423b5397821a08529cac1dd05f20e3a9c9c103037e02ca9c8c3bf0c194e3e08e815aa71b080c95fd2bf0c354e2e38a86e094cf4e2c53389df02662c5a533c12b026e299a9c5ca13158e04b462c5389a5b61d6290ac459242a11729c3c71b0d9e0cf21b8c37124094e161e585c30af14e0e39b857aa623079498853818b824dfe1e692daa6fb11b424f537b8ac216129bcc4870e161ce2971c5870b0a014497153778ac60aac2e8537586520d1a9b9c0b105c54dc61ed83ed00694dbe1ba807d03054db602780ba8d370244047869aa6d71cbc3a652e1a5c21cea9b4c6c706794d9e045808f04ba0b929b2c24f06914d8e1f48458a437486c03653618a8e156a9afc07d05394d760968510a6b7136c2fc5359812202342a05357879e15e2828c3cf0a1d3f8682c905103623f829aac13326a14d4e09b935186764d3e367934d8ec618629a5c5bf23714d26095833a906f1e6445547cf847646e23ddc609068d1e66048808d26851e163c287bb0f1a04dc3cc47bb825a04ac41b47858f0a1eec09987cea68f0cec367871aa68b022c04681c4a68714042a153418e6e15e299fc24f05c94cf61a8933b8c32192c3b1533989fa127299bc6490a214cd60d99002a667013c05b422d845a08bc306533186624cbe306822f07094cb608884faa657016c10e8632847f087411f5329820a0b6405b532783d60dec0d141e783ce03a2992c4c708410b5e17d82d72647089415d4dff8b8616fc6ff53218b7216f42da8df8a347468c88d859723294c7e2df8581236a185a98ec24f052d4c6e8d68296a6334c44074808d070924a698c88ff079a24a298cc3cf0792243298bc5fb262b191c3af531385fe0e6a04cd23b01314c46047830501d14c3e31b864e8cc30164330525583aa4952150c22105414c360288034a61704240bc807ea61315ac309860ca60f07a408c815a880312fc200530583d60dec182839aa6070dec8f45301870e0a7c1bf52ffa3da1b8297ec0b103914bee399857aa5f3093c1a152f787ca161297ac68d0e514bce1f18520a5e30f0c28752ef8c0e1612976c5010da94bae2808518a5d3041c27d4401876e10721fbc3f7003e1002973c107016d4b96027849525c70ec41fc52e18d9e0ce296fc5010a354b761928384a5b71ccc2bc52d9879e123296bc7130a1d4b56280851ea5a709741a352d181624b3e0cd81c6a59b095c14e52cb87d21482964c07d03094b1e30385870b0a01441d983f8a58b0fbc2c552a385620e128f0c5470a7d25c64b88510a073158c2e749bf88da14f24dcc19b0a7d26c62af84ff0c3126762b38034931b01f422e49718e3224b63b0861892231d6430c47e18406157a34ac6950fc2267234ac98d20721d643b0872d0e0a1ccc4df869512e2151c4dc85bf1362155c95784cd125a478c476c3c30af120562b3856500691f86476898d20721d6434692a70fc21d8439686b7137e1a542a389b90106021c8f085571222133426e892d07ca12840588814a07318644df46958d2a25c24a1c50f0786072425088bf83e61df6266855e8d2b2634476877d0102022404189b10d2a181c2808943117e24b423685410baa173c18385e925461a3c95387e1032a03a4053849d207213cc29652a3a54226fa45fc9b9131a022404184dd25461c1c2454695937226344768089010614f429f846d125a1374245870d0d2a4a9c45f52c38a0214f2960c619257f493c1d048bf917e066c3f04815902a4af618a82d0a57704dc0dd52b984ae0d0a95bc2b10ba14ad62b18586a5670ac41bf52b1844a0af2957c08901064aaa956d2a10d1d4aae26e848aa55318b41c052a7810a020c952c1fd03714a8e38a850f07860f3c2c2899ca5431d6c30c521780b61bd491a9217253f48dc005826ea53b0ebc221841aa537013c05a5265882249940365299807e016407792970e9219cc32b5297836a026294ac5690b9d4a4e01e842b082249940355291809202d2947c1e90232068a0d3c1d9069a0522090c1a3034e048429e528d8d5609ba0f7c1ef02a949b62b8926c8b3f167c2d1860ca517108c22b43bb87760ee4306521ba43609ba380c34d02261c0433c8148a5130dac1fc5287843a487490d826ca50b0c8c1a1528380c207bc0745281806e10d4242806b2476026a36ec6dd073d49fe2b18584a473018491c527d81da00dc034527b86560e1234dc5690ba90826104809b0cb21a6a93cc36b07f949de2628422a4eb131421052738ac61752938c66d0cb549069208208a4df131420d526986721b1c36f839ea4cf0ebc1fc525f80660fea90fc6ff243d13b637f84eca4ab052c92a818aa4b70ebc211470f8e1e0a8292cd1d104c5494626383af083948c637b8410a44b0eac20852158972108a909c02f02360d14131476b8ca201c23b4c65100d10ed61d783fc86d70ed41d9860c86c70d8c302836a8ecf48c4208474581061d123b2c05b24291d7602d92128c6b017431a4755839e48923a8c08324a11d260e792688e8f073c92d467b839e19ea3a0c08324bd01b602b806c80d3015c034406f80ae01ba035c05700d509b602d826c813b020c04e409f8106027a152c0870549062e042818a831f02140c7441180ba104204cc0830131103e02e840e88270174209427180b609c20a5c0590295053602c814c8293)) (q (ReplayFast.packedGroup 6 0x3d401c90a700ca018485742a180061bcc76b85af00c20194854811302ca03d401c842520ca0a84034463f8226059401c82a18c9e48647ec40038de63b5c2d7816501ea033c032806300c2005c0d681b5035e18fc88690a92066431c0e780b3058a000c16e82d921f244ac90e821d05e21c3a001c02300c201948548063221a450488e923d000619348bb86ad264e0a84895463f9dae01940308439215e3b5c21c806500c6444c2d781ad1dae10e486581b500ca40dc06e8023034a3b5c2d780cf002e02d4059912305ba0b6421c843500ca44f431f8495225243f48968089222118fe21c84350c7d44f603284a9094a44a424a8539230144a6032918aa247073c01180dd034610e40b280f500ca447489e9129224612948c5513da23a033c00b80b501ba008c0d2843500ca125429c91810aaa12a43bd9122a253021c044912906f6000c8ba511d80ca008c17582f505e244f4993911ca247073c0b280f5007201543a750cb835e0194865511185e21d52853c1cf214d24b629287238e4624b287dc555034d438e17882a0813706d404d50c9807e026e077809a841306d410447e381de1f8a860c6070a3d42f61f792ef0a3d42b6032805f217a42b47e050bd88523f1c2138fd6a15b3f242198fce885310b4214491f884a247a33dc34d0cf5429e0b1924100d13f7e166809c9edf3dbc8be463f80ca460a277c63f09dd3f0e21280e1019e13f47e146f18de211827e1c05f1f86429c7ef8fb4a14f3f0c21793ce9f87017c0328fb31f86458283bc1fd0abd41c63799065a0e241bc832507180ca017c8ec8fda844308843b2506f886210bc8ce506b939e0c5447c506580ca3db23cbc0630f2d4126031805f277d40d6905833a9fff066c9d4491f9252247c1e5893e9fe718449dc4fdf886245b27e1c43922cd3dbe21c91829edb463421c91948b5f019402f85af1eda1bcc835843920dd1bce21286548b5f109407080cf0de610bc2d746498c921852379c05f084a19549e68f6e80131bcc91a91d7246e00240a5442988523f0a498c5610b0d1e5e02f82968ed31fb40fe88f88cd70bd4001465581c2033c27e45af886213f483845ab8b5e18042d545df81ba033c9f1431b806e1d3a0d3c0650bbe19ac832866b00ca177c02f8fb322c6456c030909b00c6441426984d909ca138c21280dd02c200e408987690c9a193c32a86730cb2486436281a722a224c4813831b0f2e05f49cb81ad1fb304f4286852c86370184032909b0226017c7d9803902c2018c88280cf00aa005c89982eb06360b1405b80b3092a06b48af813d0112143437f853503aa05f40df90c09263017c0328fb300720374012809b0e8206b40da81b3058a43548609303272e448c16491328ed3017c0328fb30072018484d816100d119ae2ef84d309b2139407080dd00ca01847ef879702ba24c482490ad0072154c3358011022a41dc29c8769214d24c62ef8fdf08720194498906e8ed311843b487029263109427284d90bbe3f7c3cb8fd90a5a14340bd815d086a037406780650046005c01c81130cd6438c8c085170fc640d449881ad035e02d486484950a7a0692498c06300ca444401c813d0cde194c90e923d21f60a348a147e3836a49c2335cfdf084a138c27284d90bbe1e5c7ec852d0a1a05ec0ae8439099a038406e85530a02147c498866b0fc6024c24a8543139e1fa49e881870c3607f43ac868d037119ae01c81ad0cd51f8e032849d0a7211b43f18ff3217a06cc7ff4ff3836a06bc7f94fd9887201948ca47979fbe10d421c85df084a038406e806500c214cc7ec90ab20da154c0b092df0f621e5c9f5c61b27d3192428753e782c2416a9f2d3890c354f2623685ce9fbf177c76bc05f00ca3b5a7e6c4250a651dfe05884a08c6b087431a45df89c6273c216861b0ec21cb421784d309ca017c7e68fb927963dd408993c900be10b4031842f1f464f2c7ed877f00ca05740bd895f232e10240e789b70bbe183c2d782f50c5e3efa2efc05f00c63e8c02a92290cce0d3436d8fbf0bbe18bc7ef53e382f6085a9f0d2470c354f7e212852ca7bb0eb423053db903a217411d89aca7b31d649ebc6c706714f5611d8580a7934f240af8558a7a70374067815d042e3e6a938c09b24e204f23bbc7770cc14f4647084e311ed4f3e032805f1f6610b47dc53cd80ca017c7ba842d1ed94996009800524c94f2e032806100be3e2c2168f82a32f019402f8f9d085a3e528c9c901026e1f227cdc06100be3e6a8adc42f086a456a7e6c06500be464c8cb84391f99464e217842d1fb93f66032805f1fb210bc8c953c98f46138c3d6426ba43a193413586fea78f019402f845aa5270eac9495059a5c215ea361c6c306353e6e7c48f9b1ed6018402f904782be3e027cdc0611f12017c7c94f899f12058c0b290469f1341640b0907c9ee7018402f8f891f36057c7b953c58336070a9e1c6c706754f0611993bf861a0a5a9dad32b276a1bfa86fc34d21bd4ef68f6872aa777050c83c90870b2a4202335c13d0cd601a29dcc06300c20e44195836ca76f018c030832306d14ed61c4834ea767019403193b18ac216b29d7c1330a2118d6175876484df18d413751ff83aa075c8ff53ad8c0e182c11853ab85864ea61958380a74f0bdc13753a58092040403f53a3898e10729d0c5690bad4e7e07280d502de) (ReplayFast.packedGroup 6 0x40f60f082149fef0c7c1734fdf8b66416234bc4cd0d2d3f660208fde885310c4214423f807608fa6ffc5b51bfd3f5608b92549fa300fc94b4fcd81e64a023a8c0370ea1082608282089f8716cc2bd474181da1d027dfc32506fd17262e491ea9f7b0c0c8dd4f6d9eda3e9405b4faf809a098a7d5c47b08f214047d3c3b10a3d3e9600e801f057a039c23c4fa1833615027cfc19b1f1b14fc30583849edb034c06a82bd006611e2264c4c9060e03a27b3d1ef06753d8e26e85569ebf08ec1694ed78e0e1c542874df58336101a6e9c087010608ec1698b018d72293e8f6833892cb0cac1b249278c1216b23f1c5ff0eef4c5430d426f81ee09ba3a4c60b06d11d1e19283808e03041c05c46f789860c1c2e585ee84df499413746f3863a098a378c5bf0b723532374c5bf0b723ae2350cff7266a42fa34ec5c10b76171475e4697885e3dba33ec5610b4d19e652985b9149d19c633891d88cef19c47ed4675987a374c09b8b008ce341bc7b646559cc20f3c71846358b6617042df8e008c6737ec9908df480d300dc03445af8b024dac2fd414d8cf20532277c21d05ea09b2230c1012521101e280853e880b18341b582a18ada00d204cc22b23c901a6076809900d1099e2b7846b0b9d088e111827e84830ac416f420985b2013c05941cf8b6a4f92011c597274d000e030805f0046000c21281cf0caa08220e7c4250caa073a105c061210d08269e58f8483b7196c3508240839f018421784312165069e0df80b483171c4c0a5c7290abd026e86387608047008c7e690708047000c2d78fc320e20a84338818b004610b4031805f01363e8a05fc6450c35026e00185af1f8641c415086710316008c0bd91970b5e000c7e19071054219c40c58023084a43ec4a984090a5a076c00185af1f8641c415086710316008c21690fb132e18543b186e70a2e262c3bd80fd039e129c26683c302ba044c02a89270dd6261c05f86f109de026c31a931e817f16bc0018fc320e20a84338818b004643ec3bd842d02ba044c02a830d0136183c17882f500be22bc4b293b90a863efc9828fa6813703f40e784a70d3a48a4105834d073d008e212817b02ba044c02f8055004e005c0a583fd07f61434240809b04121bcc7e88f9701120eb401180bf01f63eac1468fd71f3e1654021821d2519008e0e783ad095a0224089805f034e3eac1468fd71f3e1654021821d26561d9433482f505e204f47de80231f49069e0e783ad095a022402a81a68413018c02f8fa10d2e3d7a04dc017084a009c1fd848107fa1434089806300be00fc04d87e31f1d026e00b8425004e0fec24080e1019e017c02a809b09fa3e5a0a5c17b02ba044c212806300be015401380170296020c01f82091fa23e847cb84ad075a073c0da80ef013612041fc850d027a1ba433486730c66099c3a44209884a11841f793de813700fc0418113039e03bc202809a82971bcc0a541a785d619d20a5c42502f60574089806300be3f447d08f971ec612b41d681cf034e3eac104814b0cfa1bdc20985951fad08260bd805f1f2e073c0318fa102ba005c2918fd50c4e14b47de83ef26521c047d241a7839e017c7e884ad0112018c7d0815d0226015407d82eb0e8e48a4291834d1faa189c7de418b8ce20a848388fc302f605742d781130006109407080cf00c6017c01380171f5e08241fc84770a1a069c7d08f97039e101c7d5818b05d603ec7b180b5038614e47ea84b10a461dda203c209002e1094338802707f6038423c85630e1e3f0a0d3c003080e249c4918523034d101e26c81db89b626520c5c03f02263e5c0e781b5027a19a4339868503b6062c7ea85391f19082621290710ce23ebc1508fc302f605742d781130006018c02f8055090212547ec8f6704123e847cb81cf036a03bc86484058cb6196433b8407029603242028ed6841316bc01f82a120e23f0c0bd815d01e6465c0e790fb04113d9e150800300be3d9a7ecc05f01063d9e7b1842d1ecd3ebe24884608e8f073c07d86608de3018c02f8faf05d63e8a33ac6f1080f19d4203865e8047017c01181ad035e4c9c7c646e982261bfc3348fd88d3b1a7434c86770dfe101e203814a8ce30a8437990ac8c7f037c067832088c3038406784f685431bcc00185af007241c47e1817b02ba43a407a863f0ce201a4217842b00c6442c01c8113084a193432786730dd248643a382a1080a101c240849508c24452338d03d01ea10c4217842b0072044c2128055230e43fc034821d0c9a193c3388673092a1d1c8cc8405011218da81ec055207a10bc218828d229540f60e780f5022648f4175864d0ca219cc91187470812101c94f463f885e10c481e80f50072109403481b50c7d43a6217843121d13fde0da81af1fed432e0f990c78e5a157a857c3a70abe42a639686e49daf00fc0418113039e026c077865b0cae19dc31c86ff04ce052234bc0e1019e125c27b4671819e009c00b83fb016e0a842ba82c50ce21a5c12046ad895a4f720edc1db0a46052a001ced700ca000c21280e1019e459c21c84fd22c1000e00186ad1dad429e32780688543033c0138017016a0fe40d682a0a0cb076c0a45037862a0e9a7b7cf6f086a10dc8c7470f851a161a356c065084a177c32a8f6c8cd7076433540038006019478e42a18a1a04f2001c2a121f63b5c21c80030b5e))) (q (q (ReplayFast.packedGroup 6 0x3e7c7b681c68e2b5084745447b8376117c23d943d1f4e1c348c18fa9026e44c487c87070e2a1442898c13728aa2eec26e818a9f5350f47d3845f0e1a460c5598af7062a2d3458684dd27e61f8c4b885c50b72492c0998b05168a01f430785610b5a169c22b85890506130c99684fb226644ec8988fa901d612c4949518397f246645a58e331b76025c0fe91828e1b398c5e58e0d1636362c24581fd062a48b43864fa79f4e513ca028b4d17f636f409b945583fa462e18a918aa80b18643ac86c7280a0ce2a27cb4b26a63b2a7d3ce6317962c6c6c58e65062a46042dc8fa7289d50f67278b37026e25c475a54318b7240d287ccb991af6122e26e8097091511ee0dd847b033614fc303860b2386162a23dce8b21f211ec07380d5096e0c8474f8bdf1b3e38648a0c31509ba3cda87cce8b1d3e3a847228bdf1b3e0c5430c87590ec6250c35b86c70dce024c19c839f05a208cc1c3829f2876162a868c5610b113e9e9468e5c83773e9c280853f030e515c868851f078645040dd8ec11d962fec6de90f902564b7c54f852b1c0a4f3c27193d5a7aa4dac8d741bba282140429f851f07620f0c0c393fd0122117ca18943d037604ac96f94550c2a1d6439987050af21cfc713543d87860fc41f18913260600d4198945b28ba36bc5cc8d6f047650f2a2ed181062a2fbc0e78bf2a8b7183c202543187620f0c28080911d7e2fe44e1823b039e3b14307943107e250a40278e3328b3025c7725431806a0cc420251418a0237d428f83c315662d2c59f944d169943e67608bfb1b7a08ec87c50d19f4e515c280853f033e4ff46fa845f25aa0f0c1f783b107d20fd49f9847909ea474c07380d50662159c19082150c1a183c8a094311d962fec6de8e051d0a3b1c18a81fd08124342a18c6190eb21d7c3b087050dfa50c439f8dcd1c2638b427185c5234945065598b0d16962bdc5828b25168a137418a84092281515e2808eb317ce515c75a8ea7285a5132a2bcdf5166e2f9c75992d507de0fa4710936d09ea37c404b84db1dd950c63858e3317f250c45a55455a60616fc2958a90a8a714ac54e5451812e3bb2a27c5c50b7216142b08dfc9f4f3e9c75052ff876211f27d3cfa725fd4c0e98185bf0b8a37da981cebf0b86380a97fd2ff07863a7c5ef944d1d254bfe28f86030a0611fc2618631070e3a7c6cf8bdf1d260c5411d92689f4f4bfc23e83bd1f4d4bfe1f792ff07de147c1f784b709424c0c04886070b16013412391b0a89b08ec98f544b8d6e1d62a24c6190eb21b1ca068bdea88f07f42ac41bb9ece42fc0dd8d7b012e2e62a22c3ef0b0915b6309856d0c19510e1019246a88302641bf543f8ace1612182c38507020c1415e543d8b8646e28c0c1fd230150ee304837ea48f491c30c54398e5e50b42bf5437812e4a92a1ac567048e161aa19c5670496161aa18c097285f1234a16c3c30a3d50ae295851aa8531404a13c0510a3d45d68ba82bca5b70c34a0c51758ace45d24b2c3cf25b51bd613d89648d3f1a7c37a5425881216f4a1286188e4f1c9c3ab54258ebe1cf42cc499d8b1a161c1f9899ca4130e1c904542383fa0e9aa10c46503363e7c29f86070c16470c1c0858b060a125415e81c5275e0094988541f8466161aa03c613280d14ee29d860ca83b04cc4ed541b84764f669ec8618a75f029c0e35347a68e4ebaa0cc1f3074d505e0a1871b0d06059aa0ac1fd03f22842a09c27b2455504611d92e10afd503e02680baa81b08ec19c5391877a4e428ecc23b079e476419f540b8bb216aa4b2c61312c9502602680b4a80f09ec2d6540584661632a01c387073d50061198338a7ff118417353fd8a12068429f53e9a7d218629fdc3cf27ed4fe62da8616a7ef04dc9fac33b23b3476436653f3876e12fc23c510b8762442a9f8c37f03d606929f7d2a50d1a1b7a9f6c4b709f94f8e0fe81f915094d3e0cb81c6a32f465c30a433da69e0cf29efc47f096e128287dd0fb15e54f760fe89e2a7a307f459653cf8b7e170470253cd89c63d5a9e5c3f10a3d4ee60fe93a989c6157a9d3c0031235234600188d0a15342a41d3538781624cd29b4c387069d4cd64a18616a65713cc0745303804e4c0a994d2530c314c9e2df8616a6430834074531584f616aa981c0e108fd4bfe2c283bf08fd4a7e1c8929e92871d643b087130e5a250a977c4cd0bf14a7e30886308a27144c94bc7190e7148a61df9228a27b08bc89e52818eb21c4c94052918b8a1852946c3e526f54a06287927187861612932c36724ab07a408c81a4a48308cc1e1858aa47b043c27e522987621612905c5bf0bf547be1f290fea3d704dc8f2c1fd0379476638c8512a3774e1c2885199969604dc7315197a6d21d6233bc137232d19c63388676a32f07f48c5c33b25fe0e9a8c1cf67037946061d3917da49e185a8bbc55f09ff13fc30d5175844a162a8afc3cd0a1d062e09b81fd031614428adc0df0069452e09f8526a2870f942c5513d844a161a896c051094144ae1f384a0a2534d1c288512387e6447612f858aa22b0f9422b5113969e04dc733511183c203a2885c2530b1520b6001882ca1ff094c2c650fd84a6161a87dc1fb148543e685f90e9a3de0cfa864c181089e05f2489c003122542fe0fe81b693af080c4eb50b380fa05fa856c22b06060b0a838c13703fa4172837c1fd1b7d) (ReplayFast.packedGroup 6 0x45d4750507d8406050c83e517583360e042808df50c5a4cba4b9c099295e0d1c8e1819b28c645d44b98255048a504c8d8851f0a3650861ec8532a827091412a8034a75f184c13d856b082e16b204cc09903762fbc9d781bb013236bc749819b29320c5475f53af813206ec76044a5894a488299bc5bf29093e96a0d8c7694fb4cdc30d4a4d8a8e176431843058336391204cc30514fa0264a248a4d060a29f463b809983363e949a680990dce182c0e181c70a8607cc056846928420e8253ecea1060a29340cd8c9717f6510411d926914fa0ce2182cdbd149a08ba159c3cf27d108be6168b9904764d2c6dd4099833652d48ba91c3070a0e041828099072a08bc9d782b294fb0e1c36583830d760a7c1674a4da9963a2ca658a4d1d4239149f483cf1c31293619294af299e532c192852f2826530ca688193149a3efc7508d9f0c3225c43ac8733068a0d1c1198225051e0af406980e7060e085c2a986310c1e534c5408fc314f9534e1018f9902c2420a526c32522ea0e1c1c98ea10c321d643b18345068e1c4c373850f051e0f0c1e68d9f0742080c3ce8a4d26561172a68c32528e1533ea658e44a49f493c30c54cd8796073aa65c3250336470c1a354c9879e0f346e35463805e518aa63c0ad0391531611d8fde8e5f1cbc39554c3a60e055c01783330609530618a948ea97f1b7c81b45af8b8216baa5ec31524d14cbe9978304a9771afc39d5421870e5082a5cd2fb0e95498e93185fe8cff1b1c33f416d82da070aa5bc3e3226152d62a784650a8151ee2608552a65713c4995534383364d0a950c4d91ad51c560cd947083771c540dd819b064a51ea168c4dd0fc106ee16881bb254231daa59d32d0222039c19052a19d163a8474f8e191b3e1374950872b04ae157c8ea820306ea29faa58c11d02ad52be1ba8344a95b095c2c454ab840615620ddc337037544ce26e9132a953137426c8d70a94f5234a52c04f038d528e26e85fca9434dc42c2549f862a17eaa4ec3ed0b114d1e0999346a8fb05ec0e15419806651f28adc313061e032a865d41f23511c560dd90cb192d06ee8658dbd22b61c540cd90cb293a3b2c71a84dd288206ec2a3855728321cc20ddc1bb0a8152768658eb4a937130423c50cb8e2a066c8ad949b1f4a36ec6bd84dd0c321d8486581c2a937456c38a8fa51b4d526630c876328331b9ca0c81c2a92f0f242874fa583364d34373948d038600740f983050742182c1c385431f4a0e0a38ac71518ed525626685470aad1c567508715269a1864367875906721c4ca49c2332923143c1e1858ca91f080c1d351dfa3be1862a46c1c3038e040c05b548b803a00cc1fc548980960a5aa43c2590b191c5638a8e44a90b0c5405f547f87be162aa3ac01f015a0fcc9ef542187020e0ca3f833128e9456e168819b2842189c1c083830c160ccc047854322b6520e05681c6a8cb119424c5421a8423e82168c71505a20f7c1f283f328ca52060458091019a036c99c54659226519489e946128ca0dfc310947c8f2b000c3ca547f811a0084a35547d805e142c8cc5477a8c20dfa159c02504620acc0745475a8ea51928bac08d00560c12404c10f24190b4638a93f322ea1614304897f0c3225e440482d111b945d69ef9477011602b4302862122ea0dfaa3bd3df28ee022c056919928c945d68ba80df05665192a3bc6070c16142c2c5819723854fce2b285848e2b51dc1fa83e907c21c54192945f068e093448994648e2b51dc9f98714a66713742718c32a3f747ec99981c6a8f70c1489e8384a8ef51dc192947984ae0d1aa3bd2d50e2b1c5463b547380be019406780e128e551d606f82bca8e713ec22b5471a8aa0e040f2c1e5038551be2e28c3ea8db32542e28c40a89f30ec2e28c828e2b1c54a2793f38a0237d40cd854f27e6150aa35c3810706023ca305469811a023c1c1544f9b3e1c541f4944f28260cdc1bb85331e81519e06680d7042e4d12a32d461006a518e0cb8304a82711f40cb847d2826064c0aa42d18eb60b42a27d45f0e2a0f841f783e907ea244ca30944f032e00d41988ea10c321d6c5ef8e9f05a30c54168546186620ccc01a545f811a022c0e3545d841e0724080817e8e2b4b5438a851ea8af138c8d754558386071c0818216a89f071c18291fb003a02da38ac7151d415106765831517f51c5630c87590d8e181c38a53dfa7be127aa1ec4b708fd4cc618a839ea3e309642c4515b833611a430f86272662456c8f8541386560e44308944106d95016305860307220d9a9f9c3ef245b0ec423c51998662159c306518389ba13646f4514189ba1364701513389b22eaa898c52b0a4143e6309827b0ac216a27d4c61328251c56a0085888e1b16b42d484c7898e106a168c6b90dc20e7c1d3838703e60dfc0e4829f01260b42364c6c9067111f61958391070111ee195839106fd06ee0dd845f08f60f0c1d8847d0e2a3ea423c870d21f2039c06a84b7064244c45598b0d22822bda898d353226236f27d4c3c307ca3ea487c93f7226544ee09b833aa2672acc5828af709c60c547b68b4ca1f346649fa4fa99cc62f2c58d8dd71b160c5473285c523011c561e18e4f27ee2cda23ec47b07621c547d4847d08f23e7c073913d05793ea61f294211d3e3a845ef8d9f1bce3e9e18a84e31edb17143f1471588f60ec438a847d0336)) (q (ReplayFast.packedGroup 6 0x7342a3877b0c0601543b78611105a208c21286190eb21d843b1868d0e5a1b9c41c854b0a9220f443a8389104a26e43db81fd0abe4ca407f865f0cb2262c0c392a5217e00fc417848109da40dc04e482f905e137442b498b8c0614fa43ac8751372209243ad1fd0f6d10360328061212e148c8a841cd8c22183c3bd86190ec21cb47cd9447132a1d5c38e86d10eb21b1c001898b02ba018402f8875105a21ac487877506724d4478481cd230e103428685590a5a07cc0bf51878ec61b9c3b0872d040a15740efc0ff074d07360fb8147071607340ef4f098226149a206c04300aa04f43348525081a102c9da48758ef618643b0872d0eb21c4c4c5860310ea3c24a15883290eb1dec30c87610e5a1d64389806500be21d43bd8f9b0c06262c30c87610e5a511ca1587590d8e0ce411987630dce1814031805f0f9a265c844c387113a0e040cd89369f470e9c18682929f37262c3bd860311a23e6ca1588d49f37234430c87610e5a1d643898f0980ca017c43ac8750a1d26563bd86190ec61b9c3b0872d0eb21b1c302806300be20e446d944706721f441198995132f4efc1cf4995870e228c1c0819b12a1262e308898b0ef618643b0872d019e037410b8605131e1e4ca2387830e2a1e424c7c3771f351d9e259821d0ecd262e06e80e10aa618441bb8f42930f000c481495380c60194a0547718eda26e43b8493b8f7a26e44314015a4620052442c52b25bd21b644284dd10d9242e4de806300c2422c470c595216922be1e184cd08a921d68ff8556908710ac8c347a389f6116a3bdc77b12a51dde2df877724151dee031877b131601942d585e3131d1dee4cb890b115e21d43d188430c2e1d8c373875f0c8e3c243bd806300be48fc1198297061a23841d38995017e0e241a685fb1f46176c3aa47a392163c24457887502861e8c4cb806300be0dd414c823304ae46e44c3490b932e16f448585b5130e18643ac87131276158c4c750438a5654aa457cff3115d3e760b0815f1f393c26784908913153c264cb86190eae1c7478490430b2a14a2a9bc0f901fa05a2844c60f00c601942d68569131d3c260308f08a087018c03090892086265c1b9887526760d4a821c06100be018c7bd87a32116422482181650bbe41e2821c06300c2410aa9ad30f00d924ee2c283c307d2143c49d553380ca018c0308613224e18241b6553180ca018c2d5552fa182162aa96d2b7056250ea7ddc5231f7554ae1f492eaa3ff0f0c26684568d570fa49bd44ef843a1aac2774fd98162127a7e8c0f11fb103be0778fd084d7016c13541cd839a47fa004c05900111d9e2cb8767004554a621a803d00d5549e1298930aa4b199c36d85e0aa471614a1a9370aa43043c357551f82564d42232c4650a7947c6197832d0c264ecc2b093af26e247c486d4fb7a0ce3edc0b0909eaa3b022c048849eaa3702340488542aa330d9c141836caa2f053c1b455158c2609ec3864101820202da1fcc58d0b0e15941fc551382ca057c7bf55098c1218041b354f984e608c2933c9310ac209ec893825924cd449e30985aca1eb518487a511f87ea53e287ad1b12a1200d2878c1e10355411e19781aa9f2700d40cb946a86bb0d743064f89a1ea40bc16591269ed73e247c990471ed543b61f085030a3d412e046808f0709406e048904aa00f401c88f9023059643c2803d007058e0b3480d5007a00e0b24876510b8332442a17dc2fb06021742a88d2e3207107a60f48154a10701442c2415383d204640a9504b876200d27b8cf9920ba3dc40b1904a9f333e647c3816521053e660af81611f310ef61de847683df0da40f78364aa1f0d940ba836c883b131420e41918322070c0f18122a3a714240cc91d32a1b526c2a151d38a7a14fc23c819923a5542e0ca853eaa1353bc0cb8123038605bca38550789b2123aa82c61321b61832a81c3af29f554061b4811d0c1953fe21684391f6553f63dd8586a9f70c9c1948034a9f30f84a7a50db865a53e25bad0db16e953e6197803489ef12ec27b51459f16148c7e75095a12a148c8a254f789b2157a943c2f701f24a1aa7ad375068e0c9c01a54f3837e04640be54f1a27a0b0a106c191041a0702a77d1b10a3553b6058849ca273136c8d250dba2ae44e41ce90daa9d703540728216a6430cbc1b2420f841e4c823a8cfdb0ea240faa73c56321f9539626c94e6a217142429f4f8d8ac60ac42e8910b03363e343178382a217539488554e998a213646214dc589c6460c6e254e787924612a72c2b10162094c17254e38c561832885c2b10ac617542e884c3221611daa70c1930705537e11d934a859f293c35c82ce9473359465581431471537665a8a4502863652a6dc3771e8153662da85bf1921535e00187fca9ab066c2a154d397ee08ec64954d184660a4aa67c3af083d532e2db8ec8a987504c1a154bb870e4b02a5ac3c3039d52662e085fea8832ff411d8c988b5f0f342d74973a9760b520ddc39503260e0204cc973037602647498501288151260f98093039125ce4b980992932530ca5a9448a9873a8404c8973296b182ca20549992e60c9404c860b18ee51060cd89b90a86153ca20546382863c0a9c2c7332709510628f81c7092a3eaa150c56b05414cbe03e8298a387066c1c05175a3623e961ee851e92e702648e1897322ea3e945ef51c38132) (q (ReplayFast.packedGroup 6 0x2a349e18a111512178c2b485d1250a2a1454585bf14820a7c30b87590d6e28b415891d513f208cc8d453c39512178c2b485d1250a2a1454585bf0f9e27e41588a2ca76b09ec9b5c5e30ad2183c2d452e9855a0e122d3c5e30b4d497e00e925ea43b03dc90e52a9846646e2942c9310466095c50893d9151949761f78518a17711b47d050b9852a0a5c03e83769f2f03dc07d80ff1f2d3ff6280832b0342198a7fdc501208104062df8b3c80930124080453b8a760e124d7cffd135e3fea829c36f25093ff60da8ffa9fe30bac2ca87648ccf074407e8666884312e42104fe3879615e20d9cfe3036606bc7fe4fe39fe206d485d41b19fc6414c0d8905c9ff73fec0d78fee935f06cc85c41db935e208411d885e8083010416681db1fa101ae01d806aa4633eb40b19092a45f08b415d522d83d60dec090504f82c6413a1d6c3ad095a104201bc03700d5485e25b922ca2f3117c29e5151812e280a882c01b22093da60f681a283e307c40ac479d8f3a544c7b44fed810e02147f6510f8b064112882c03107f52cd60198031066a0daa57acb3513c2080c57a50d5a8aa078c0e141e9823207a284bc109042d42260ac815701a2006c03f4423897e0edc2114765a42e104400680130ec9421625a84ab0aad16762dc859ca0fb016402d8352a0bf16d42ce504188da150a7d1c13327852ee65df8bbd0b7e2edc2dc8bb9208215842c482331f464f645aa5041977e2ef42df8bb70b8a41045cf505ba09a24c2361c0f70d8601b2826c23327b1411602882629f472efc7d18bb90b6a16f45db8b9f238241061e183e927d22eba7ddc37525713e8e7b98bb70b7e2ef27cdd4fb06893e561e193e89ee7095c49843bf8c0e14fc2a183bf29353bfe26d83cb1daf17e44cad36b0af1263e13d86130ad216a24a8c4750a7924ee028901a9217124c97448af9dae1cfa43ac06128d6046401a48698b2e164c8b3426f85d609ba41ec2b705520262417c1e1011a043c917482980ae49723e2c08f060603a23cec16502c641123cdc5e32a611de62b185d08ee30c34a6846f98e261be23b7c76f0f364f4c3b783771fe6228a3b7c77106961dbc3c587b10c321d643638377067208cc031805f05311dbe3b8834b0edd1dc606e80cf042e1e744c7879d0ef2151c3bd8ff31116080c3b8924710b91dc6031805f1196080c30c875926521b1c186877106711de63ce877b0ef2080c4348ff311151de63bc80cf01ba085c3ce806500be1f142918825a7ce3e523e2c0cf01ba085c0308efc8f6f143c8ff855e8ef31de43cec78f1fe61e423c1cff311951de606e80cf042e073238fc233053109a62b492b6839b01847b981cd20be058c82641cd82c20594842409d8c160e0201fc0dd019e00fc04e81cd04d21c7c10a42698ef623e4308888700c609a438f8768881b1814301840c8e3f1814301897f119610360cd92a9137109ae0cd947c84d3156439587310e421b9c29383a1069a3c520e6c03f12c1027601f8961007e23e43bd80dd019e01843088887013a1ec410b837720f9027601f877b0c22217430789bd12fe15242a585470c0602740e685230816242c0ae93a70ef6018c030852b0bbe253c77f93a7084a221c3c0806100be0154134826b1eee41040948139261e01ba135c40d0ed107360ae803f110e217447c87810c061dec032806100be1de40e690ab0a523e0c2ef871f21021b1c102826b06711de69d3942b129e1dec03280630ef2443a0e6c603007e4e9ca158887069a00fc42e86030ef6037c06e8065129e1e0c8bc839b137208640e647838ef61de62ef81cd081b26e446541cd80ca1da43f6813720b50276443877b12fe151c06f80dd00ca018c030809d213644141a6840d073626e43b4821921a9027603085231e0500fe01f809d0f2618443b7409d807e20a40e685470c0623744689351013a221446a409d826e1f144dc888a807f02740e6877b007e000c3c1879d0c1e184430c87630dce1d8439687590e261b1c30086050c060194030805f00aa2544439896f120e1de42a58549067208cc3db882502fe14ac49b850f078620f4102882f07121bfc3268071228a16242da8968907b018c02f93bf074d20963bd80dd019e019402f81f3042a177c1d0851b21121f2628788af0abd1ede031806100be05f40f98fa28f0718440ae876f86ee4f4a3aac52f1ee102763bd81cd0a8e180c3b781fd0f6e073430185470ede1dec10181fd013a1e0c4dc8790813b1dec0e68549007e180c2a3876f03a608140fe882526a218643ac86c70672010c119868d013a1d8c373871300061804032806100be01543aa87c90c1e50ac3ef87cd0a1e0f0c41783890dfe193403691450b1216d43ec482f8466018c02f89968eab1dec2a486190eb21b1c19c834b0c06151c346809d0ec61b9c3ab86d101be0374032805f13720e6c417834f073e4cf417587551f7520be3bd935100c2017c2a486190eb21b1c19c8043046608140e9871300061804302860300ca01541c486ff11221934a15860f00da422445e850f078645142c485b5116d209630185470c2224ea3b7c1cd0ede00fa3dbc7d11372228a3b8c233052d1dbe3bd86190ec61b9c1d083a705da077430185470eb21a3404e87610e5a000c02f80550abe12a407f86ff0c9a4f649a8804300da3b4476a85df1db902769538770807f) (ReplayFast.packedGroup 6 0x184423e832b07224992acec39307054c5e98b8616ab2b325417885bf2b29566e0968a7cab334a34644559781ee1d3aacad5271911499e933937aab274a5c2bc5591825a25c27e5cfcb23190c2618491ad06fd563e09b81b68637020c02b80ed06355636236958b8baa174c30386230a7956262a885410a7a07ac3018630ab0f150429e81210c06181c94f8631260a175aac2c5e3252907be30881eeab07066ca46558182360cd2151c087054555fe08682168cff050c33f557d857208c2184c30904fd4d862ec85f526c218c2abdc23b25f555e68678607208155de02c805702d155d65ba85a8a9431824197832d29413f1e2b190cf0d5e4df4112804d05b63f1aa81c3e50b1930f60329502986b00bc019948b133a0ff2619cc3d18660f3c61a48bb917655d40968137142955d6534812b18b555ce08180b8a997340c1018ce881af01340e340cd819a035c10a539b902a09742c5467f8256059c33f833aa3070eec20f4dc59b8a460c70d4ebb8baa0b94261939a8d3b2e846f1941b187118ce319869d2996170c2de8ebaa9971a74a658ec2aae3136c3f154cb8aea1a74a65556f80660aec160830704cd55ae2b890ceaa470dd41a4497392e615eaa4ec2b105c9521e26e85f8a8f7548ca1a881526e2521aa33c56129394e860fc92bea68b0c7c14b533f849e414a986c25b000d4b369548296a4d349a40968133159949a658e812b18bd48e68128b1302563152812c12d02662b0a804cbfd17d613745df41e7812213040f342c98592409480482c7203d48d60f6947aa08f0cac82352258c06182c1b34fcb92ee10d47e55133a2662e7a76bc5b31dad0bc664785b91929008e1788022a39304448e4521b8bb21de290bc2b926e249fa8bac51b089a147a890c2b10ba943ce9be83dd21df00d42b882b9219d437ea148006a19f11b42ea4fe184b60d1a7e3c0b301a6041c8f182bc9deb45d401a4dff820e02ca5bac6090c020d92165c4a903ba1bfa164c2c922420b2c87942c9859a0b24877463586020c82319c6331bfe18d470346a7811602b47c9426d88ce4a52003c325068d001602b86ff246e20a4003864d0d4e0014038814304d92c6691a89f3894e109c91246af8ac6162a32ec1110d5d0006000865c93a70d3413645a58c5218322d0c5a10b4a18324e3c4ab05f248da1aec32f023a0d72357c3010d5d103e004840e937708b416149b38ad2172c2d449b1887212a4414469f81f220a22e3c10d2471142e03183610c1a0dac08e91b10a1510461b5930c8443104434f85c682a305441b34023810e0882009c597096648d435384110026008a005c491242d0006000800b243526ae05281c892ef25dc7e2842f230925de213842b1fa51c9e9fc872720bd25b64d78fe08447088c14e49159b1e2bec09b8c3091fb23f448a8aa902662a8a48ac12b025a2d5a47ec9f313aa04dc4f44853a00e2dd2330c7e7129204dc42940118cc20024008840e91930e140f5837e9177278458c81331591216e84390df219d206611982408347047c0d14785885e109c7e346a184fe0a5a06cc27b053500863c292dd0d42008406c80cd11764d9c19088c90b8a556c48a807d06ea4b323c2c78501ae0334a2f82148fab13744d847c389ba157a3c2c78512ee25b23c2c0210f0a1f544e385bf13451e16aad89c72ab600842dc89b32ab61e64045808d0382036406685610f0a214c4a4813721fa206447a8321062a3bd23c2d55b0fcd1a8647e878525ba22ac9a286a10f851e1642d955b0f0a214a42dc85b11774b7445d485b8f0a008442d85bf10951f5634d80210faa26ac2dc899e8fab26ec01046a191fa1e64045808d0d411e7e045808f267d1a8629781b18d4206c23c2c8fd00421e7c19b808b011a07043c293508f3f0084a3387990faa547c3cf497d87de54724b6c02112da25f24bbd55b12ed25b62df896c9177008445d85bf119126ee2da85bf137523f606b80cd042d076e045808f05c9008601092dd119d00b6048808f2741008646788fd13a6217c045808f2ade00840ed831505c62082010c021005a0064046838728d5076e42f808b011e49a411982e12ad6076aab7c8fd01b20334045808f061a0c84a34838724d208cc172556d812e123a7b7c4311edd55aeaad89cc924f1814493527b811e023493d55698122023c2ea556785ca0c8296ec08f011a4b722d3c60f0ad2169aab2c3ef21824b12ab1c0310a0e3da62a18f690a795586aaf82ad28ed557e01a81a128d555762b1803105620ccc95b9273070a130c0d08476aab7023c0489272a23b0fd488e55598562090417281050169555e2b3824b2589555612782de9dff170477f5553824e0ceaaa8c28902f948ee54684dd14c51d0691d8740aa9f099414951b5a36a3f0aaa6c5b515314b86a6c8c870b72322a2c0d2e10b01552e9428a869ba3374409b8afe892f125c94d5549821a0b9aaa3c0f92a51551609b8b06aa8716e454955419cb6399c2d98e60aa7f16cc54a553d8b7216fc72a553b9cb216d472f5539969216cc5a75531820a0722a95c61306d9544e2b485d0a78715a42f185d0a50b2a242f1858f250a2a1454593c3151a544c4fc82691459544e2df87a10f4a1f3c508836f143e290418a86170ebe1d8c32386e7206e46bc2fd839f03a203f425583892a49502e1c893e7865611f40f4836ca787))))) (q (q (q (ReplayFast.packedGroup 6 0x81e3bd85ef11e2177425a85d90b72185c3ac87130e0a151c3c9815d11b6152c46e82070d334f2430389be840f185c3b0872d0eb21c143b980dd019e015400b88d30f8613743f180fb061a1bfc34c8207035a02d4ac3888b2292117c24587f88f27151c46e87930a024b0c4df845f11a650b439f479381ba033c10b879300c2017c46a852f1f3214422f7c58f216e16e430b875f0c8e1d64389877b01be03842f78547290e234c46e89bf0a02235428783c325de478a85bc5b90c2e1d7c39e806111b642dc2918598a29f16cc2bc513785720e127ebc2b125460e0c3048625256d210e2a78406885b10b47eb8843231d3f3e02f806103051a5e2e785d5060e48ba216c697085a3f3a888d11119f61374684511189b2138c68d5021a5be34e22fbd1cf207117c62f885f7229d3fd66af85c11a15142e9818ec1279e3b2a079c08d222103c6078902b01fe4082078c0f101e644da207d02f036a43721b0c361289a142a008c011001a103a29bc08301123fd2260c53709820ef2a4ac37f035551b68d8851ea89b18348a2c5090a0e00d2342d12109864ada038c0710c9a1a140c74fdda28a3f728cfc571055e17428a4c2b105c51e160d081d98a12048a0a6c1d9069a05343c244c9811e1322846d1e3292a26fa02cc05900b642322ebc56f08ea175a2f9d19f0be645221afc1a306be03745b094faa7bb021c0419014a1d343a40de52ed85621de2902c36f24094b2e30585030a0a504c1a34513879e144c9ab46f99f564b0a21dc50f0df210ea94bc4c3273148e62db8fe2a46b0abc2b894f8a427497430392c4a3c315c411842a38a564bb210fc21f0545474e26e85fea2ff0f9493f517788be5612324c5c30c92457a8acc5c522ed45561f286aea25f130c23b510f88c20b82857c5e725292b465ff8ad1026e327a843c63322dd41be12182510069299691c8a65026e283a640d06f19022812837c12b025a303a823c1371ece563a7f6c1cf1a853f2e6a485b91a89349669485b91a49325e8308f9d210d32568aa912f0bea4562647cc7d158e07f46144c89840607e45714c8199022b7c09989d8990304dc0958a2698ef31ac6944c5d98ba058a635cae9026e306a62ecae7026e349a627c1fd257d30b63288da7166e07e454449d39516291c0fe89e48d3b3adc8378b4e861746b413f830b0ef1131e5a08c8b1cb24d4c76144c5830e47821bccdc51e7d036e30580db0a350d7e08f81a881b714ac20d84c5098e1814318852b098e473c30485cf00ca14ac263841b01b6039c07284c513a614ac8e7841b098a4b0c07280d501ce182c20180650a3e0de41e183f506bd0de607280e701b6518486d839a86bf14ac1fd80510096013c1bc904706aa0d7c0e3821502f90de61cd832506f20b946168ea11b8a1a7430c875f0dfa10ec2e18c418b8a3a52616ce891d1e31c4746944d17b1274e302860b2796518486d839b0c611e1617a89d2885b10b43c24b6188d2558a50bc02f142d18d6088863484530dd49b240ed8452443a01bc0ed006d242e25b890a8f8b018c3e24acb81063fb224bc107092d29161979500942f006c8e9456d8036484a1dcc32d0ad90ebe1d783b90a3d088e111829a8207040c94d41a78206069a4bbc5392469214602c81d90cc9213e02783b1092a0fea3a4c6030e911bb64bb8fcb22fd194632881fb04062bda328d3dd1489167630d875907471ccca16857885e30f3c9f241778a564b2a0b1cc95007b1bb463b8c1916c23c8c6168c810dda325c1788c5d0c2a1d7c323803d191e0b2c53e8c190ec21cb463b8b610f86313c3ac87130a1e0f0c2af84cd02c62b2c0968a1709c6310427484d70ab2213c428817702f605e4635854b246e1944a948ed485970c442ee85fa82ef13341e186150ec61b9c3af873d02ee115476e84032a5216742cc864d05ee17d416583a2807b325c3768c8105e2317453e8c190c2a1d843968c7716c21f0c62787590e26143c1e1855f099a058c565812d142e163c01e8f2319123b740bbc1771e8132260bd81791da92d866168c8103e607f49e28aca8ddb325c6408c2d2b2a1bb45b08c4f062a137460c809915961c8e0fe90ae85e3325c39182f128da16fc3558c888e47325c30a87610e5a569c5658723189e4a5c60c4723992e18543b0872d2b4e2b2c64b86150ec21cb43af8647190230b439191af0abe2d840f992fc8e47320426684e318820f8c39155a7990230b40fe855f09ba138c63b8c4f18821404ad2c3e30a3d568e1869599899a17fa94bcc97190218543b0872d09ba155c63b85471be927ce82885b3252e4d5a3a7c54723bd1c8e0b18c188ddb566417840f9a51a0f942f784f128c900f601e84351882019c26683c318d603e4201845682c71dfc04c40f982ba10d46208067099a0f0c07c850d0a5e117207cc3c318ba03e4391852881f33204266816102c618643ac87610ec61a3439686e70ab2151c63b8407030e325461684dd206e42fc6278b610efe2b2a01ec435188203e450b95290c9a1bb44f9874f0a5631746358c81192e03e4a94864d0ce618643ac87570e261c7428885290a4a044c2a5803d02911d3e21a8c41099a019c1e1845c807b03e401e8c81109e214430c87570ec61c743738529028e14942aa85490e9e30b41c483a0ab43117492d845aab3332542df959928d9567eac9915ea4cb) (ReplayFast.packedGroup 6 0x11409c882d01de24341fe85bf0f9e185c81a87fd0eb2464c39980f909fa1dfa07cc90d0ee615e2077c139004a20b4001891700ca018c07c85b9247e08cc02ad2b512250116012803f008a0dd441640458006009448b8045121a16fc031805f237208cc9df8003004a21ac10385bf206a46e402187cf0c2e1d8c37387570e3a1d64346850d0eea057402a8777017e1f8c1d3838b071212ac07e89c70dfe032c33686570d1603bc0c489030ef64a942aa8f0902790116012803f0006245c032806306ea20b40228233247e16e407cc0f9121d01160018025122e081c0ae80e1019e017c0bf8617008a1d643af876106221c14323872d2aca23fc27c89070a02147c3bd89030786137439f8f63290e123c257854b06363b6a0bfc003122e018c02f85b9052e1c7c48740458006559447f87e309ba1dea012c0450466009401f837502fe086449f894f1066252c2df923e8433019402f852b08b20f8c06780e10f4505fe01f837504660864032805f02fd086603280631296253c419923f0b72250407cc60f27610116012806300be011407c8297061a18fc87f83e90f9a1db44a7417f8a564d8a07cc219008a009401f820706ea05fc4a587cd127e253c2df80f90af505fe030805f0a5605fa3b8c5bf0b6626f210cc04504311c7ea93863e8af7253c10380630c2e1d8c37383a7061a42e2022c045004a253c442897e808b412401280e1019e019402f857b008a252c38f86170b7e16e449f952712811c7e10387630dce0e9c0f9889d278a24da2bdc63f0f2d011629594b70f45009602290490049011601f8375008a08cc2bd86190eb21ccc103802510ae0c543f88253108e3f0c0b1879b109915ee9ec8045804a0c3401f806500be04e402281f302f61dec42e879704660ce422d86cd099a431a022c1390089053605882e6808b009418680450a1a018c013801720d6207485c92fd04a60ffca394025807e0dd4022803f01c2033c3bd857b02f600944e7813b137a053427d893309ba27cc4d689c9256a0a3479b414da5fa27248bf885d135a4f6c7ef4025829a01142bd806500be18643ac87130a1e0f0c22b803f0ef618643ac86c702f60384067806500c6018400b8025099a13ec8ef92fd0c7e42e484a823304c60ce494688570b7221322bdc77b00ca018402f857b0c321d643b087130e5a143c1e1817f117e11522bdc13b137a273c07080cf00ca017c22d845909f60f0c1f2850f135a08de38b85b3268105364b0804502ba00fc103806300c21c7c0bd86190ef6257c3ac875f0ec61ccc32386e70ee2256c2dc87e3099a1374491878b25fa255431f88050af608dc1cf8f29029a3c023c5c06500be44523b8c06500c61dc44aa928d0b56248c2ec94a28ee3254c905471f92be1dc438f895a8ee316e430b875f0c8e56649e3471f8f362572022c71f0ee201143e8876d840e4ca407cc1fd0ef501163b882070e3e03e430c87630dce1deca1186190eb21c4c288850f008a0f0c3b0872d0eda1fa43bd806500c2017c22b9473099a155c84a85bf0b721f6494687de8edb1fa43b6877b040e18643b186e70ec21cb4001806500c2017c31f845728e613348f7855f0aae1f641cf820503ee151c2a485bf071220a47ee4771807e0dd4186871f00c6017c14b823327b2215c9a593e902c6211c1e1927e8e3f1fb401f837510ba1b2609b912882771e6c4e4413986ea00fa07cc0f9027214ac443886f10e604ec3de93c510c504ee01f935306ea208a09cc0f900c2017c0bf40f9807e177c0f9877b110e019402f86190eb21d84389872d10e64b7c3e4886e807f00fc9e981390edd00fe01f8207027603e4030805f02fa07cc3b8883323ea227207cc0f9111504ee01f888b129e03e62958fce807f03e401f885d23ea232a09cd1f50f2103e63bd803f27a6018402f80f9027207cc0be88910f1504e6030806301f20d8c1c388d281f300fc07c883923ea228a07cc03f0a1a4f4c06f80dd00c2017c07c81f302fa1e2c3c7852f23ea427c1cd87f881f318643ac87130a22143c02283c30ec21cb401f850d27a6222c06e80cf00ca018402f92470abe2354266954708aa193c297921902fa08540d68fcd0276044c08a8fe9037e41d201fc88b00ca018402f877b11b605f40f9803f0c321d643b087130e5a1eda01fc783040e222c9e9912901ba033c02f80610ef6236c0be821503e623744b0897f11aa152c2a48547066e00fc09c8063110e03e41c3871f0d911e0616c832081f31e0402a8631139e2394372872d0abe1f0c26689330dbe0cdc06f86c70e260ce428783c30efe478c07c93da91cb0e841d383892b2d2376031805f0ab21ca439886c70dce0e9c18694d10671236e19b876e91ab0194030805f1f02148c7d948d3a582081a1a6c34d2581234628f860b0689224630893b691174e9c103806100be222c0f9817d1ed61e52445c0030ee220b48fa88908ee318643ac86c700c6017c19c877126511fe68ab8063069a441a3b9c929123e24022f7c06500c6468a103c8f711a223e42f786170ec21cb410388dd0ee614043bd8f632b4a234a3c9c3e924fd17be2dc88eb0c1e17ba3b9c77b11f2185c3b0872d1ec6234c3ac871311aa143c8ef83c3099a478c478420791f2081c475860f0bde0194031805f0b564ec42ec88e523724f0498b45ef80ca018c2df93b111c9)) (q (ReplayFast.packedGroup 6 0x3bf2036c06d01c2340a036cd0b00da302ca658d091446033ca9140e180023424685806d1816341c68088950c324ca43b0830d062a1cb45bb85590abe093caaa8547099a444417382af137e478c027914481bb07c49838406819f08cc12b934b1a090306394944680db342c68080c119fa01b4064c53325bd03066838d0126a64f6430c8adb04661d64389850f07861abc68283cf283633ec5bb80b126f901b69a88d0119fa14040ae888f1126147c67f8d03078618649a693d90eb21d5c3b086e70c96010c382871d0e5a01b42a38557288e156429285271e12461c0fb84a7027a19a433986ff02920e241cf82eb069d01b668085011a0e4b0c4df845f19f644442434065a406157a031c0011f3e26e4156914480c343c40e4405f87ba146201fc11124c100e61d58766804f08cc9eb402589be4882002c005068d008e1e6959e802f025c16a40058c16146a001c2332569000600b8001000a000c3c84005802e1dba001c027002e00043d4821101dd000600182070ef6080c06e8017019e085c0008189004a0384297876f22ea00e400285010045000e103877b0406037400b80cf042e0004077876f007218643b0872d000a148c001855c800b019402f8824800703bc3bd82070406005c3b780390c321d8c3738001028203740678217000a000c02f84a7074e3e5c7f88f9d20c100e6002800101de00fc103836f069a21c2011c5530a460732002c001002e081c06e80cf00c6017c3bd821704063e3c0b090548003018c0308001002e03740678005042e41e2002c0f9040d000610380f9000203040648023004e082c0778005002e00fc00181ff0ec21a040b3803900da1934911827106960ddc45e933d064a0e1c8e1896e83ff186407740018046082c077801700060374067806500c2000410b908104de186492982068003081c077800303fe07d410c800081bf191430c4023841603bc013806500c2017c7c180df12b618643ab871d0a4e12c401140df81de05a4341934c8047018402f80651f06082c0028003040e037c06781f303fe07d43b2802305d63df47bf87810391082e10380f904150c3e1878828843318643b186e705ea0bac1cf420b802e0374067806500c2082c10b9080841700fc01285950bbe082a077c027002e00fc10380dd019e01940318061137a1ec43b7877b042e25841b782032776221a002c00501dd0846003823304ae490c3d340ef81de0092002c0dd019e005c1088027007e000c103806500c6018402f876f0ef60dbc002887b0f52256c4de8143040641e47bb90812652491c2a4826e800b1dec00b876f01ba033c108803f00ca018c030836f000a221c3d889610ed24eea002c03f0ef6005c3b7836f01ba033c10882190636001400387be800b081c3bd86190ec21cb43ac868d00064a9c0fe944725824ca42af838b071203fc254806500c6018402f8f151e3a3bf40028ed08637081c30c87610e5a1ef40fe94470a8e157c439850110da26fc43f4219807e0dbc10380dd019e005c108823304ae0c6c0fe8219248621da18dd2430fb10866103806300c24b041c3885b0b7216d44d34189804a005c299417f868e182c28f413b816e0702013c027027504e61278346804f009c30793b312aa261c03180650b5617644af85bf0c361d643af87330c8e05fa013c00300ca018c02f86190ebe191c2d585d9004e183c48b93b3121a482c2df830d2599009e03180650b56176401286190ebe191c3ac87330f36183c9d9802702723fcc45b88c502ff019402f85bf0af247fc2fc4139870e081c30c87630dce1d7c32380df01ba018c02f839b0272265c00b803f06ee081c127817f134e4cc4407417f807e005c1bb824f0466081c8dc80990b7e1fa40fc92c08273005c01f8377040e018c02f8138804f018c032860f0b5a181c9d9879b0b561764493803f040e18643af8647002e017ca998377004e04e63d687a724160c54186931d0f0d009e00b803f06ee081c06e80cf01de1dec10b8203027250b42a3806500c2009c83f852321c1009e070802707c611e41a392c3046625a498f89788273510c10340ef802e14ba012c06500be00943cd80ef08b6244a077c0ef00ca018c012860f0f364ecc2d585d91386133430c875f0c8e17e42df89a081df04ec012405584ae4ad2012c02500be0194001890f08b611644db80170f52081c07080dd019e1dec10b84fb04060f948758771133501162ca8f7a804b01140128017040e1ec44d680ef00aa03e6101877a81df017c032803f0006246c22d84cd08b20f0c2c7801700c603bc14b824f0f060dda077c30d139e1dc44ca85fe80ab017c06f80cf00c60154190829680ab26b440e805f00ca000c48d84590786081c119857f0e761b9c81b89ce808b0094032805f008a11641f48961129e005c3d8803f00aa050c443836f10ba04cc77d405580ca018c030908b11c242aa022d3a7004b005c01f8003008a03bc2dc86170ec61b9c0128795121a0154146825329ae081c030805f062a48c481b4025808a03bc2dc86170ebe191c032805f08b6133401285f881df000c032805f122e269c22c83c307d24fa44a540458006019402f8045296a116448b4045a7f21d64399806300be3f0c11993bf27f21d7c32385b5241600962ec85ee802f00fc1b98003004a246c001802501c2033c0138017122e) (q (ReplayFast.packedGroup 6 0x14b401c806d0206163c2b485e3256e4f247ae83f709ea3d2c7aa84ab00e23d1c17c92950bc2473c3a18b191e9d01c601b80ef01f230cc0388dd103ce19d4a0d9132820718cc7ad40db8a5a3d6a064c001228a254401a40378072032401c85010a3e0f0c3cc806d022e00dc08180db04320734137827105aa0f741d882112b064b0c2a181cf1606151c0c38d6d1b96511c97a943685ab00041fd9041034243ba108c06d007214043cc851f022e036c1378103006e0f741084271974a073c5d3426f8002183c2b485e30c1a0cc419994612036175c1be8542839b01b401c85010a3e045c01b80db043207345d642198562562cac683b107f5073603681cd23f231120e6c037007237ec280851f0786504206dc037022e00e4280851f00da437c1f89429009e527406d8dcf188a37ec5d6823b1dca025c583819b23f5036e01c85010a3e0fc400f8103006e073406d82119b9213d43198df9041713747ab40db822e00e4280860f0ad2036a0e6c06d0072437c08b85010a3e0f0c0e681cf187e15a401c801f022e140430780db8c1a036c2d341cd8072140428f804f00da045ca14949d283616742df8baa820700dc08b80390a02147c0368df31bda040c86f9429009e30eca4e941b174505b607d860c8207000401c8501006e37b46f981170a3e0f0c3cc806d039e37bc30785690c1a169c1d79460806f073401b86191be500de0e68619000201b401c879925be045c87685010a3e0fd42b194610c1a05b4105860f299e10341f7815d1ae6247448c8ddf1c022c1c6228f3d1dee07f42058135024e3c640b7817902061e1476a8ee9006a00dc10d930e839b08640e682111bbd08661088d64839b000403680390f324b7c08b90ed0a02147c1fa856328c218340b6820b081a0fbc10c8aff1876371c9ec82332ab24db40e68ba2843300043b0872d00da00e428081170ac61e6428f83f521da5184306840d07de084457e8dc303fa1f0c6ee421180021d5c38e80390f32140428f83f500da43b4a30811704220ae401a93fd0f0a151c8a54211800201b401c879925be045c87685010a3e0fd42b194610c1a184410585d10c52262c98382111e05082e000946102ea1e14a1a803482db00043cc85010a3e0fd4876946125be47d400381750f0a46f208bc0390a02147c0368d6f1c0a37c430c876102da1cb408b83ef081a373458281fd2282157a08bc11700d905b66fb80390a02147c1e187590e66142c2bc41178002140428f8799217a43b41fa919928c200d430681a1077d03ee000926c80e300e4036839106ee066ca3e816d035a05741ca83931e223c1c0ea81171faa03ec2a7945f0002057407480eb00f201c476e40fb9f423d648e785231e9d03e607c80ef070e3d04105934d0dce1b3c1cf83a10c4e14b47a181d301f601b41ca839100724ff420392c302b64c148e78f031e623cf410882e9096230dc922801084233d0c9618523239e3cf2105cf41007201b4313820b1bea14b2105cf431bbe38140368395072200e4583820b1e06148c79e91cf2b0e178c992420ba60e05640b78ef71e1a06bc78c41e7aa8a376a07cc0ef1ae2307c1058d7300da0e44655838701f2079c51c8f02841703bc60f8d7100da0e441bb81e783ce182c6b9806d1ade00e49a6861926a24f6435f875904661c4c0f385011ac604dc2878aed0786066c0e386af070a4a8c0498d6b053e3d7c5c541e7800235cc01c86190eb21c149a8838700da0e4465580f90726082c6b1813715da4f144dc94d50a5a51740f3420b9ade00e428f8d690786189c4df92c31ac2117c39f40f9827e4cf2077c20b1ae6082c6b8806d072232ac192838701de35b42dc86170eae1b441a894af147103be10580f900da0c941ca83910072183c2f1856901de4f2430691d51ad213d46b08501271e0dd4a54852d147242c2105c621041603e4077800700d903be000806d25ba0c9401c823304ae091412a80ef289a451401881a10ad241041c2863307f6173427a8f5723723d347a984831b91082e07c806d1c0e082c1868315175a0ac4aaa420b80da03e4703820b064a0e1c1cf86df0dc61ccc32382110bb2178c2fd80550c65084670380391be608442b185691bf618cc2bc85ff0786133426e91e31b9d08466f98e07279218346e784f50a0213742968f54841701b41ca83870072180c300840d0c5618b44df8b07256e561c6e78bad08be0c541cf86df0e0a122c6f942078bc609a207cce031c0a0e1c6b780391be2082c52882070406151c07c420ba3f201b2103c06d25ba493c1cf83a1062a07e45d48b0503134c3403141498002530a077c001048a504c2b7944c807337a46f582071e8a082c6f2814901de37846b38de712122414036818917420ac495b919f25da174c23d86091bc6100418481cf007246e20c4cf450c2e1d8c373875f0c8e0c548d7903703123cec27481d104060a444e3876b1dbd082e10380ef1ace379c036936b04d22e8418a82871e75081e0778de71bd616e42df8de51bc617dc2d341ff847652e2077cde71bd2178c2ec80ef029237aa01ccf5100723cba0e6c0971dd106262dc948482cf178c2d391cf2529052630b875f0c8e359c6f3806d262e527c1868ba105620904aaa8233247e30e20a0c29f243503e69238df081df37ac6f285b91bd103860a18f0680db01b467440cf8286) (ReplayFast.packedGroup 6 0xc8c1b7836903d2217442d80d905ba06c2438cc5f2b222862437c1ad066e21bc53681fb24d24172437d35520e2291a426c50f0aee4f621ddc3eb0a3d05f609f807b077616fc0be43bb877609ec309940b00f616fc426486d85da1b0242ec27b0042216c14c484d8042052469f43bb80f616fc902827b0c260eeca058d28877709ec30993b52816306417fd355153905f69da8b4a827f01ec309827b06e620e401093af00fa0a643c580d905fe0c3419091c502224ed42df8dbb0b7e18641b9802100fa0a643b186e702fa04fc326417da80648aa09fc7570e3a01440be8457027e100c2948e82860301f41b9802110720a6420880350776116217fc61305fe0c04aba4839865e545a03dc07b10723a9a419c3911ffd07660cc81d8829314041dc851f07d60f8c1ec80350ede15a450b407b80f605246a8847d03363a5203dd20500f50d8e18a932881bf50a492c407b90661bc4419836319ea171400985ed276a09ec4198021109a0e1c1cc839701d2306403d93d904660a5c18680de909b20cc42693b5183121362e28013209a28bc30c87610d024ebc13d802104064ca4186829700ce01dc0b4864d027e54aa1b1c37304f61714009807d053208cc9da93d91831055613d83630c260d949908021275e19340aa807701c6034406c82990f160c82419c1490b7220cc0a4832b0b8a008413d8013276a17b423d847d03764ebc04c883d032e1e2c074807b2689210e0f4952a90670e447ff8e908deb080c9604149909a20cc75485b91d4a052463e85b91d4a1bd41b98b332a3e2a12419c833109a0084421836f267e475412a8245168236c40fe885c90d7084c78c485d8656491c2a3929f0c2211ec93285c90f29210e4198b41191621b44268833168221bc3198c8b16822174435884290df21bc645814986de0522437c6f510db0dcc42ed51f152520ce41985b9167a4ed459f4833909a16e4419836f267e05245f68dad03fa0c5478c8f350fd24712419c5b910ba18cc643883310de0dcc436486f90d621b6a8f8a8e90d714ac7a0485d90ba0dcc9da816310c7547c548485d909a1bd61c886f48293475412a933f06560084309827b06d215b40a482a10776449a426c84d1a9d216e2f693af04f6184c03b807b0c9a0d941b48397250517b620c85ed2629215e09b91ba906720cc72a484d9aa24ed437848478c9a1832421cb411cb24d4c64548399d5216e49da8ea49067321c9a98b3c905f11d42e7482da8be1e3a3ecd45f0fb1209614482de8fb31e3c28d47b18f6202c43ec45e78bca179c07448238bca4e7425f9294895f12bc94a481d83d21d1a33fc1fb0cfd20561c39210901f050c8514805861a09023fec1f9206d1fe609187f1a79600d212dc51f02fe1414281825b049200d23f6c31d063e03a23f4c0d3238d1f7e30785e30c611f6696f851b0a0a018603081c68f634b7c28d85210a0a140c1fd87b1009e01823b9c0b1038e065ca2f930d000e09243b947d183364d0c4218fd71f551f3623693428f93568c3bf47bf86721ef611987a68f6f48c486947b1a94a0fea3d6c16f24491ea623695848f4f4bf496d814c8f4707a486a479b82a643522bdc57b28390d8608280b8800300041b04797800251b2264c001099103ce00080f28f2b0004a264791800245123c7c00125951e2e000906e8f0f000490b4783800252823c0c00127351dee0008c348543000415046a780021a9a208c00108211dd6000893a8cbb000432e477380023bd23b8c0012ac11dbe00095048edb0004aaf476b800220523b4c00128ed1d9e00095208e870004417471f80023e6a37fc00128f51afe0008f92841f00041074683800243d233ac001203519ce00094ee8cdb0004a7d46698002447a32bc00129e9193600090da8c8b0004995463f8002504a317c00128c118b6000946a8bef0004a2d45ef80022672202c0010809177e00093708baf000498845b180024c62074c00101d100d600080348b5b00048d840c18a8e0302077c23301dd16ae0fe90368af704dc0968a088abb07a41b34555864a0dd497c453981f64ada27cc2b12b1912c61b99264895f473c2d84483899a46ba22dc163160a4d4c702440b8466548a1a6c0b105c90c6e2d382e99c5e5612138c5b50b39028e051849c84df0ac4a1d9120843300040cd934308ea51aa108c3f50a3d079e00090f307e24df20ebd36d0a3d0736776811781764db402686ae82070004a9086351e2d03e609b8a7c81df0dd48ea407180e20dec820407188da18bc2e94039937e42ec303803880db025c779403988da433c9168540806f07f426e8064802700e400980371bae01b403885611c0a4a0430c40718026381401b8e031bfa16e406d406d9c0a01b46fb850b2372185453e82330eb2001c4b281631b9a506c09b8ba925a22c12009c01300e2158c01c85e3279200dca88401381f2188c00080ef00da00e403880f90c4e3d1c93a8f4f00ba15442a7955b0ac640e43bc8f5d279214e415c82b705f212cc27a8f1101d23d5404281d701d6271c06580130dae3cb41c7834b04fd03e60388563007203e49e4810281f3000401c807100da4ff407c955b0ac6187408189bf219e0fcc30582b92899040e01c807100da4ff407c955b0ac600dca4580c900a2161a07cd55b0ac6162c1238259019103be01b852c80e300dc2968efb006e)))) (q (q (ReplayFast.packedGroup 6 0x1ec00080b50a66484c96f88ba816b0004308807b004202d41f488cb0a56163413d91f104b2091c18040b580f60004010814f21da096412385ad0c22193405a414f8042000403d858d07c20fd4326827d299e0fbc1b986110b0e21cc482814f04ee542427a8399072253c40f7890301d2069c97f86250c4e132a0d3c3731206053c0ec81a7042a55420f7c07b0b0e0dcc0008873029e54241c88d3d00f6000413e887706e6161c439814f2a1218444828277072253c42c683e100420fd4326838707de13d4469834b03b202ec2e38cf725824d4447288db213a449481582c7253102d630685830a3d0006308807b004200042b193b5256a49fc87e94350466095c12c81ef00620cbc3068795050a0474a8c839123d21de493985e908ee0f9405a428584b2158c30881ef065e1e54306803106e6053c41c8367050a50148f481830ef249cc2f4847707ca14b20f7c563116d000603d888b000106060f49518816b234c19e8d251a7e04cc2e286788003240400080b5072207bc03d80210b0e1bfc2b28181057907be00080b503de0d5c1c8838700f616341fc817d061a2392000c8ff00f6540c469885d016a07bc1ac83550722000469e81d90af60d6a024d097009207221add35111a507be00085ec834f443c46e40b58002184403d85870c12069c0f780b506da07a486a82bd800223840b140b591fe01ec2c685870aca50d4000802104ee0a2c143835b0dfe0fb415e82df05ce224424b80b501aa225215ec001057a058c23d818111c10d6e47f807b0b1a000429794cf09ea19c400941ef834e01ec2c680010a5e23fca8188d3299e07bc1ad81e921aa084c2bd906d20ba418c2ca887f11aa36da0f7c07b0b1a0fcc42e9503034e161c2b28609286a000447f861100420db414581ef0d7e076469e41ef8a5e084c7b88870834f01ec2c68587286a000429788ff0c2254245ba81e904ee07bc9d590d50426069ca8188bd053a0b7c0248852917b0a2445e929b2acd22f606a81111129069e469857b20cd060650b8d3c8003240403d81812a061844000860711fe01f44478373053209dc1398565121a22f40a79509072226ec48489070036432409181a705c9242687f8908921b008437f490986420354088928a800301f41b9829904e609dc447802121fa16241f68001120f4714864418191fe060411985c7a7b2234a0c0c07b0a5a18442c38181120a171c45d490586e6008441c829900e61daa2e3c27706e600842c683f90096013c0c18185053a171c8e280e5259e53c4172418180f614b42c386090c0e0dcc42e814f2a120e4469e81d90c4e060429f4903863e01e414e41518732054247fc07b0ac223fc12b858691ff23fc480c23311e123fe498807a91f31de493985e908ed23de02681c891e34f640b148eb841e0722472d34d0dce0e7c67b48e1866e49349a848dd853a0d5c14b48db872244447e548bb89ea3a2c6e28f548af70cdc45d85bd0b7215ec6ec48d58b7217146b648d391a616e4a3748d3988616f464848cb87d201f429593f32429231618a8f38917f1e4429e48bd8042182419785df0b1122de451877508220ecc1958696914750d412c8034913b151c8bc48958a5e5682449c0d301ce13ea13ec5610c26008486883f507c209f2448c021052e0a741ab86bf2159223e03e83730539222e12b9052910f0664091487f95ea07e40fe8a8690f707f4a7b41818302060c03c903c90ef0c8c7dd4873804216342c383f50ed521c643885bd13c229a49a98a1490e3276c5049353149521be1ef858490bb00842f7c58d07be17ba386c07b0042184c9bd89310ac20144386807b10ba499a386d0ed04fb09f4386485d90b601ea072c0d501ca085242dd37b0ac20f7ca8a484d93be296c04b89fa8ebb16f400946c3842614bc79046879c724d4c59141158c321d8c37387610e5a1d643468203241e157c99483a1095203fc0ee82ed0d8213b432f8097286e1a1c0de8115031d17b62978f408adb1e442a2455d8a5647da13ec27d08d111e6280860c88d316b43b7436988d200d20b7c17b02de0da21e9c0af27bd0dc628d83138b5a0fc4290430f814e03a216ec6070a3507be195855d070105f6028948881bf140406f415587b200d209fc6190eb21c4c426407b80f616fc2da813f1d5e055454c817d035a07eca8f94d906de21aa0bec07b0b6a16fc09f815515323abc5a38db700f616d42df86191d361d8c3739201070e3ffc6ab415580f604fc0aa863282d707f492393e926523b542a5854907a60c4c187415586e253642df85b50c321d64389884d1cbe221474d413f80f6170c009807b027e05f40f785bf1516170c6d4861903f21d843b193290d021b9c1d0838705da05541b78c8302560cf40b5823d04761b0a0f7c07b027e05f40f785bf14ee07ec0d682132a3e31b41b78f1883df05f416e827b00f616fc09f81ad0c26170c1a582130eba11e4191836f267e0da442e856d03dd11e69d7885510b2286461781fb0c32491c99487610ec6151c2a5854918f21cb437392c30abe0e842f693b508f203fc176848109d91d762df85b50eba547c523475d83fa186499492470eb21d843b1854b0a921a3439686e7254e157c8fe80ff05da1d7478a42dd827e05f403d85bf05ba3944ac88a8a85bb04fc297827b00f616fc0be81ad0c260084109886f10e2) (ReplayFast.packedGroup 6 0x23b496a42f58c7e0d22170c32524f2095400342d19a9e1924693429ba79619b203ac1a700ea0a16005852f1eb509861ca83930b6109361ba871e834f0dd40c2407580ea517c3c7851f013205ae1e1816a830b002c7a2407580ea47e406cc00b042630b47914075834e0dd4295807d030606140f184d3019a043408780d9053601d4170855d271e30f42d041a78016084c7918cf7191228ca0b5c00b0c361d6439985791a9d05562f885f2827f355c2da8d5080c74f1496781f3015615642a3806282631f0c6264101827205fc9ba832707d60552005c1a7020216e40b5824d001604fc126800b02d604c40009527044509360008131020216e466f8f7302d5088e04c8ca482d704c408085bf050904c608085bf034e04c40b58e93110a04042df81311d4e16e40d384251522186473c934d0eae050c373864b0e3a149c294835106a6152c2a482f50eca479c6d7416b826204042df8e931a9e1ba472b8ea704462a440b580990c321d849e292d10e5a07cc3e18e268447186444a87590e2614440968007167e093c04c418586ea4b22098c13110c6416c0b1415b8c1e1e52098c1a7020216e4098800b027f35540ad8e988263069c08085b90042093412b95030c321d847568a971c5a36d439682d08203040409881a7030a3a7c0b18ebf110a04fc731418582620dd48fa8d5a820304040d38e9f1ab6056e04c819b21fa47bc1df41018262069c000800b04c2088c080852b00fa0dd4269936f030a0344086810f271e056c14d91f706521682111c00b026209841ba81a700fa01ec25b80010d5607f4994830d04461fa478c42618042069c098800b049b095c33c8375068504c609881a7049a0f8c96a8e9e849b04c425d8e9f1ab61f4404c422182fe147c130824c826304c47314169838e53ac079413180022a7467182ff0a5e18643ac89c50262163c3b0872d0eae1c7438981a7084a05a474186190eae1c743ac8713028614a42878403078615dc22c8f27051e3d020b4ce7b1b623aa40a185290a1e52ac1d58549044104c630c87630dce1d8439686810eb21c4c25b86ab0546144410194ab028604c499483a10abe05a42a582ed2a6e26c244ad35502c50bfe43182ff1cc5218e01081a70cf251e217fc2ff02c512ee25d8b4a8d5736c42da8db689772a7475986190ec21a043ac868d034e10940fd95771b764a9c08a42a39cf616d474041efaa9a2a4a0b5c00b034e05ac2b0802106ea07bca5692b907b619b20b5c10100160dd42df91f51a9d04065a58e630016069c03e8375084a356c75f89c51d6636ec741855502d62fe203dc07b0b7204020f7c25928cd002e0b1889503de16e40d384bb0546002a25dc00b034e1aac44a400b834e22540f785bf001612ec1f182e110c62cfa25dc4bb03dd22560b181ef0b72225472e93531689225682d8894912308cc498487788c24c6a0f7c1ef02c512de75485b51d5d0b86295898c83df02d40d3934d1d3e1b3c5a592df2692514a03dcb470b6a2d02005c07b0016069c0f785b90dd20a8e1f492d51d3107be03d800b03de42f400584cd1d3e12dc75941ef9d8a16d475f407b82c6069c03d928d00160b842df8b3f2a3e3a4c1518a9080f7058c00581a711220fa482690d08017058c0f7800b00f616e45a2407b80f62c720f7c00b016a16e40f7400b834e002c946887683df4d4c72e400b82c607bc05a800b0e02225458d85b9034e4f641198e5d1c1a2f2c86880971177113477741ef816a4d4c44a85b90c321d643898b4527b207bc2874895912a02d245bc00119ba16d4670474f826e144225bc74f096d22562df870c8017069c44a91ef0016225417085bf034e0f8c96a8e92912b002c0d386f911230b8425dc5bf0c321d847538daf167e389c396842983fa1f0a170c4cd0c321d846dd8eb316961cb483b400b834e002c8f788768017069c00088772a4e43fc87e82530786125c00582e10c0e4cb425d853d1d3e16e42144877816a16fc386803c816b02d473146d58daa140c90a46f987d243fa170c2e1235a42e225bd2c3096e1be2439c25b07d60f64127865680eb0fac295807508b921c601a83d90f2d21763a38fbf032620f40744853966e07e46d347858aa24b0a386ce5726a62cfa33cc609064e0ca42ef858489a70dd426945d786661e122e3c8d1068a160e1f583d90cd915ee1a482550e3d139631791c289a701f429581850306078c10a44318a564baa13ec09704f910a630c87590e26143c72e43f9832e1afc0e383850386048c052939f0bad069e00985bd0b8a069c762435ba80205321abc0ab07f10cf66ea85b91bb1093612685ac834f004c19e95270b8a3acc19e81a70ac251142e28357013218645a58dbb1c661d840fe872d29ed0d6612b952286af17146ad43558c321d8c37387610e5a47f40fe838907164ca42af84e509a61b0219ec5c30b8a3afa180cf6f08523f042198fc8857b53fc7da843122c10a160008cda834f4c0ca9381a71bae069c2e28e6284fb04b477041a784fa4c0c12b81a7260509f600985c5016a171404c8d5a83df08cc1e190d0834f3e5486840b582c601ee9a8813716950006010807b0c22000405a856324fe43b41fa864d0c1a50d42d640b5804201ec00080b5034e091c12c85ad07d2147a0d3c07b000202d40a7c3e90b1902d6386807b016a08cc44585c6816b)) (q (ReplayFast.packedGroup 6 0x1d8c37387610e5a1ccc1ad82932aa644ec4a38e4f1cae38ec0fe91fd0af208e40a385590abe0e242a480251c190d6e00586170eb21ccc1ad8e270af20f0c96a8e1886b7002c30b875902c61d843968733060a0d6c96a92df078614ac2bc801310f63a9a1adc00b0c2e1d643639553067648fc02187570da241f43b186e70ec21cb43998e6d1d163a4c4ba814703fa47f4a2385790472157c1c48549004b0f140124305967e0bfc596425d84ba0c144808cf6860b018c0b1800b15ee4d4c6c5903504ba35ec03a800b0c2e1d8439687590e0a369c6cf92d502ee0f0c6dd91410f8606d4247425d9af636bc00586150eb21ccc1788d8b0af224146cf406380ea002c1ad86170eb21d8c36386e700c61efc0b1825d053602c40e383050ee64b444a18d468ee702c44a18e8a860b0c1469340638fa2018c00586170eb21c4c3b9887302c51dce00586170eb21c4c3b948ed8c2e1d643898873a92648fa031c7d111da3884497800b0c2e1d84396887300c63462476c00b0c2e1d6438987d111da414475348ed8016185c3b0872d05e2268c6a780631d251f4603a88ef0fa2246472747d18016185c3b0872d0eb21c14476817702c648fc119952f0786244c68c87d11c31244e48d89130025246e6a387d11d15244e8a094f72892123a477c00b0c2e1d8439688ef1292244c72749199292002c30b87610e5a244e72280631a4d23be4778e27001623d62ce85011c3123be03a800b0c2e1d6439988f50af23f8c47748f59a9e1f4474948ef878644c400946a989ba521c3e18f630bfe421417781d30d510d6e6ca8da71b7623cc47a88ef035a01d40ae800b0c2a1d7c3b086470e5a244c6bd80b11286362c1ad956507de555c12f879686b736ec00586150eb21b1c03a94b7053635bc0b184e30fc60c341ad49138f8613747b1948703a617fc2a482ef0d51097612e83471226245e304947e922709749b383470cae182489147c987861f22487d5271b111dce12e877282b715840ad47818c120ca4193858b07be0fcc01a47738f02143a14dd45f112a0a6c1a294b70ee64bf40bd87b0921b03f490f44c5a88e131485f4909815e0f9c02941478716051c1a84907a54e0d52482c3c325a91e061e187808493092432b490184ba001a47fc3ef25a923b69b3825d0f024b4c87683f50cd91f2611987c8880f1404a868406827316b43058139055a09949b4837e91cb08ccab248e183f2234a1d2ca8709ba29720fac38b03ea0e9246ec77f0cea53b23e4c7c90299236e9aa8a3291ab50346a7429385262cfa439c00b1d26214e1788e188f1f138c5da476589c6387a142c42b1f7101d603a828483130c940c4862723851ba697890fe8cdf02646a7466984ae540a329c2fd04fd078e85a81592112078c09dd0731fb6059487540d982b24c1c06881e3027501d600580d900ea08840b5c3771e8901d606c8075013205ac0a2816310a6353a0a2c82d0a3d01d606c807528be21cc334413da82a1d9209cc5ad055a4eb203ac1391972194c09c813d06ee01d400586150ebe191c37e8cb5198e19bc0a28b7119c646bc2718cd6828b05141e183ef19c644e465f466f8a66421a329c13900ea337a0a2c2532a5d04f621f878e8273004c03a814502721e3c03a800b0c2a10fc1bb816327b2214c11986530ebe191c09e95650cde1024472814313fe297c3748a9c8cdf2f5474186e91c2504f63ab86d10ebe191c5488e7917de3afc0a1949f027a0d4a329c00b1d72559446a8ec52ae238b221fc82d075f14cc28d422184ae088209cc01300ea04e40a2c00b0c2a1d5c38e88da827b21a41d7841e82731e3c0d68075001618543b186e70ebe191c37e87590d8e143409c816306720cec11980430f4e2374470840911ca050c0a2813d14be2a7433784db0ca617fc90e843e91cb1d5c38e852891c339b43e88d3291bb35543e88e9882731d7c37e80750016517c4168139049e147c003822107860d0c6aa81cf1c4e39e489c8ebe91b736546da94dd081214a246acec5062a2fca469caf904062ce2465c75f0dfa44e40094781a6ea1e042c586091fc11e3e00582130a6630b4875477b8f1e4f8c87d8da48537182c14d44e5a8d213920c4d35903111946015877a84431944a2f82208b8f517c2e348bd8062285a437c56510dd14de0428536912b140c7d244ef9d76174202dc05b09dd015e02b95348f0f023c3c3477b803a1dea0f3c79903cd1db6a34876c90eb51a443a4781a6ce1e023b8d4690ee11da6a34876890a7002c3e7885290c7002c66d87cf16e1214e04c8b868f1f2bcc4ef820316651d964eb8ac48dd3136c8d746ab98a240dc5aa407580ea19a61bb81848ca3517c334429380162c341788b1a834f09e418e829280eb069c03a417f81523fda03ac075049e001c0bf45f3815e0b0e17382e5063a0b0a2f8c279063a0a520bfc28500ea093c0bf80752a4e05aa2aec3eb07b2195a03acf7300e9149e2038ccc877f02b4029407580ea0efc1ba855d23aa08cc29345b187c614ca2aec0751ab50efe03a855d0a5e356c04c83be8abb01d400586170eb21ccc74f82ff1d7d149e00591b91d7d134e29a8f5a8977058485a42d184aa0d2203ac07505a247e404c8533077f084c790865110a64a12168c07505a2004a1a1c60b1f4a0a6a168c2d10eb24a42168c73300160b446a78d3d05ff) (q (ReplayFast.packedGroup 6 0x3e747c54527a6461752168c2d101220ec438f451da39e4c9481c4513a34e38dc73394e51d6d078e0f18fda88ff48cc40e446f860e0aea22dc5d10ba6024407d4439a312461421c8fc4885b11bc2a241e3a0e605840f1441ba5ba0c943ca440788361bb2180c30108590af615e8406887713d4376440b8a4645a2203cfb922da10bc8b343698c120f021adcddf160e376c6f98a53197607ec9ae812d282d0d6653c8e7503f62c9a1aac4d91c6d0a8608784fa853745a4884859522e50a4e852909d0bea4242077c4db01dd05de1e4843a827316cc28940ef8792102421d40d587de4302059d56512fa0fbc87693df009a1e5caab80b301aa041c23f86ea813f4c24150876e80eb4b7c2d892d4804b01d404f8359013e05dc012813915b2058c9a98cc307de4b54666409f804a01d466d809f0016186c3ac80ef194904d61e19388813f05dc240802519ae04e456c8cb50016058c3e79353198607f443e88810016186c95f87590ec21d8c346872d0dce157ca2383a7095203fc2a381dd05da197c32c809f026a1d1495281870a4d05de0128cb502722b6466b81fd197e0a4c0bb829b16e207f400592ad257e50dc1c381870e8e329214dc00b0c36220c3b0872d29ee4b4c33c8cb882ef0a4c0128cbf196a04e456c8cd700ea058c9a98cc303fa18643b0872d29ee05dc65c4293804a336c0058cbf05e2330c66682238a02167209cc02519ae002c30a8293197e0a6c11180b102720d6a14dc02519ae002c30a87630dce0a4c65f807506aa088c058829b06b7250c6614355804a32d40b188630f7a4f62149c02519c6335c26e800b0c2a33343b0872d0abe07cc9e28ca484bb08cc169422f83a2487a0dec547125904e61f78fd90efe43b496a943c813f186c3ac868d232e3f440de4063993e328c1788c9c804b018c012835900e9018e012806300ea002c0b186170eb21b1c3828339046604e4117809f15ce2e1c6a39181062a356a117c00b0c2e1d64363813902c600943898339046608bca488d26845f04e44618d3d0016185c3ac86c702c6009419c82332aca4b5445e83f5045d04e603a8063004a058c00586170eb21c1436383390466026404f87570da241f43b186e70ec21cb4346813905260d54aa9913b128e393c8fe918104ba0e2c0c7868b288e38ec2a4915a86ab00940b1800b11da2c6a15fc4dd235d0a4e00586170eb21b1c0b1807500c600943b0872d067208cc04c8705013e04e4ab28293165a386404b858d26da3bca149c1630016009430b87590d8e0ce411995650f324b5487683f5080e0684117c76b045d09768c082cd254908be0b1800b0c2e1d6436383390466161c012413997ce2acc9a98bcb2aca2eec0bb848e813f2e646d38af726a6362cab28d7b012e367c96a81770786541c6b74025804a027c0318075027208bc8fc8d4e845f08bc00586170ec61b9c3ac92fb170e2b9c6a381fd074e0dd41638f191e621fa415f422f8016185c3ac80ef801603bc97d413980c602646a78075004a002c30b875908164bea012c07500c6027c0b181390016185c3b186e7004a02641178b3f17de3a9c0fe90371d7d08be00586170eae1b4483e87610e5a1f3c40b8be715664d4c0fe8bcb296e2ea49d48354804b018c0b1809f00ea04e404c80248273002c30b87590d8e23545c3409f9b5e027c67b800b016b4aa4003409f845e018e12e800b0526185c3b186e70eb21a340b1923f046640d405a809f0272018c09b8e4f23fa46041c3830d1a4e0b9c04980af254a061c1c089170c59018e03180b502c6027c09c8b1b0016185c3ac8713247e08cc28783c30b1615842b28b45164a47bc22d852d083e0c162048f4e852702d40b18063013e04e4005835b15ed04e647293d8813f018c05a8075052604e40b1800b0526185c3ab86d120fa1d8c37387590d1a48fc81a80430466027c0938137128e395c727823923fa46041c3838b061a349c1738093015e4a940c3862d075218e4344818e813f2b9c005861702c62cfc58d9035025248fc11c86610eae1b4483e80430fca002c30b87590e261204162815d0a1e4dfc59683c7160a18dc31c807d0c9e196c34486b10e0601bc04f818d054a118c7698ecd1d9e3b6415680af03420da209cd4b7060a002c30b87570da241f43b0872d0eb21a3416281390026351c0fe93a9120d04e60b1800b0c2e1d84396801302723a9c0fe855f09c63afa09cc00b247e08cc0ed88950c2e1d5c36887590e6615e42ce83c30a020f4c09c43058016185c3ac873306090a4e0b1800b15ee36bc149835b81f2362a149c00b0b3a14046cf40b5816a09761148074816b0a4c031816304ba002c30b87590d8e0d6c05a8b0d2276383205ac00b0c2e1d6436381630ec21cb428e913b1c9e07f43e180b48a3b002c30b87590e261ba458d435b80ea09740058163247e08cc30b82930a3a1d84396806306b62c347108dcd03fa157c2718e3286b701d412e800b02c648fc11986170526147403187610e5a1d7c37e835b091e264c7398e8b1a8e140496a90ed07860fd42038eb30c5e068446585f71d59123e0fe848e8a3b14ac1f4858b0c0e1472247d4f700250d6e00587e7164a2cdc596850125aa43b40bb83c307ea2b9c203862f160a06842fb91ab16890a4e031825d00ea009600586170eb21b1c0b1833b247e010c3ab86d120fa) (ReplayFast.packedGroup 6 0x440485a9073229a46748cd821d05d6010c08980ff0112129237ac5512a150516378800506ea04040a2447188e213ee2f485ce820302d4378879f049e040429987b088bb5624ac340058ee6001405a83750de21bd4148831f0a5e10d422e8459097213ea3b9c005016a093c1a38329000e0dd499f83c30dea0a440ab82130a5e3dc430c87590e26143c5134005816a093c1a3860b000a147a0b0c79d20ae3e440b0907a800b02d412783470f3e160c1ba853300091bd605a933f049e0b9c43b95548de302d499f8025049e4ad205ac0b5111602d412b867ba56a009233cd00320463d948068feb0cf640c20d8cf71036227622bdc0fb0ee600d22aec45b011e03ec417803486cb18441cb827706c90606308847d0722060225bc3c3016f13348f140b5816a000405b8f44827f517c2bd40b5827e183c01285e30ad202d4439413f804a02d405b813e83f333742dc8cd8837334fc5bf8cf115c216ac69c41459a76347c09682f11a2104fe7a2812d8de204fa05bc0b7025a05141ba836f28be1f6401280b5078614cc30c85830eb21d8c1a387330dce08cc2bf81b8836f517c0a283d90b0618fc1a3412d86de009405a80b706ea04b43cc81b711da4b7c96a855d0a6506de30c87630dce06e430c81b7120a4e220dbc5bf027d04b6109812d122e28fa0bec27f02f904b630c87630dce34fc5708a2b0ffa2dfa05bc36f004a0dd405a80b701c34d3437381b8816f0dbc1ba8025016a04b405b8a35194e1e6c29780e11a6902de9a686e7036e0dbc1ba8025016a04b42df934b0c3608cc3ac80b7144e2dec69094c119d902de012937f00261eec05b41b786de009405a8375269a1b9c0db81b9945e33d46a88d4329822e0a0dbc36f06ea009405a812d0c321d6438981b71a36414469441b78c321d84396934d0dce16fc9c481f906ea06dc46583cf0f86080c51341b796f2344ca608a24825b04b401280f3269a1b9c0db8cf50ef6354481b8b82836f06dc2df81b903f333b41788cea837316fc0dc82f1144e2dec644903683732de456e8d13144a07ec81b41b79a3634a409f82f0825b04b4012846d0a5e561477d86790de23d6a096c02501e6347c69f8ae114561bc4acd40f38c1e178c43e40b5a3ea02d400380f3022b09541228325295e4b743ec814528421a0a079c00711da0a3c1198325016a52bc38a80f31d2a490c74d40f38e2a23bc9a58715022a0e1c1c0837f02a60adc53d852f1ee212eca7580f3021e18ca08aca7b0dea3a2205ad1f5064a07e41c3838106ea054c109812d016a06dc0038233051e23b40dc85450b6a170c03d84b70d2a26d408a41b9a4862a620dbc32507020dd40a982130ef62a4c4d28ea9168226a430c81150ec2109439685590a8e001c3ef828f0c66151205ac32503f20e1c1c080b5025a0dd40a982130ef6001c147828d11da22044fd8bed0b721512096c37502a6084c0968cb7148e2be46d481fb1dfa050c6cb412d830e0dd40a9812d042616fc0038233051e1514426412d8ef62bcc52187d5255a06dc0dc812d0126366c2eb81e71b0d21ae3bd886a83f307e48fa484d948e290c48385bf236d07e61ba890111ca07e4426891b13a64b02426c21315261dec4fd884d062a3b8c1b08f1691cb23940fcc91303f2238496049138ef64b020fcc5bf271a4afc99b81f91559239610989131236274c4728a80923716fc99b89f9189e2752489c2130ef629ec472c8e51e3524061ba82131202244c3ea80b515f22e6c6d48d7d03f6025c771940f000d1f566d8877b1b4a1f546bc491989ba026a48bcda11b322bc46cd85bf03f63c8a489ca47148602d62df80b4920f291c9938a4292030dd4109832512020e040a989071e363c140af8ef8920f291c52185bf1e912406472800704663684477d34b1b3523b6141936a91cb189c01c48d5840607e459d48cb87860f3c0a28d208d631ac446182031675230e52486b115f5220e0cc80fa91030c5478b40b7868e0ca4193877328be02dc01a8077077d21f62b488738ba23ef42d44401880249442e740b786520c9c304945f08de11b405b467995d234a40968a348cd719ac55045b18cf2279a2a2c5b10a8a3dd205bc0b7009e0182289c5130dda4612431cb2108122cf217dc2fb0641149e2b490af0a4d03469f6849e816f0ca40308661291a02dc06881aa8b5f2a8454a8a6f140629242d78012903b066c28384750a850da63058368902f181434b47d1a74a14d4338457b8af61ede2b78773aade196a2d7c3150b5d1d1615b865a8ddb1bb43a28e5a8e8f54ec73342fd80fa4d7c17e82988dd3182c19486e8821f043cad04653853a194c14c446f8baa11bc2e7474587920f3471546ed87960f3470846e99ed2024423a824c8b3b469c2ce42f58f32105417a46b183f607e46d546898b662a8233cca8d03fa292217ec2fd064119ae67381431d0d101e20380128cc30c94336956f08a5105601884148cbf038c0688320885b153c216449b94de2a5454d8a6313e62a82229c6090cb619b220ac4751ed10c3e1eb864508a6108c20a830f0935196e23585d48cb316e474845f78a9e14f22fad13f2126440c3db866a897741cc25d8fda8b63325c0b2904e886b13d41fb8434887310049d19038886f00c41fe4435802610ce21c8437086610d47ed44379fa610dc8ce459d9c0e373c26e8df28a8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d94067405580aa016406080ce80ab012400280b5064e0d0402c80550f3e35045b081690be619b202cc0b5068200140678d5d00920dbc30785e30d36544c18d9295136611cc23a8058819f001402a8048816b0124002834711da357202ac0f31ab9012602a804920a60c94a578180809301540028049016a033c0c48ea0819f015405a8049013102d6002804900aa03d42aa832525f211fc1098a9f1d0a339461680ce80930154024810f016a093c058949c822b029c24f40b580aa01240878325295e1e6c05a8115000a001c12a82330a5e06ec96e91f528e20a3c0cb80fb0c7e196c13384710e8a0dec2ec861d10ba0c3c1708809036216ba08ac325022a0d1a087c05501ea093c00340f580aa47e405a805501ea14bc109800523ea001c147828d08fe3dc450189e714922a8454681fd110103d60248055000a47e408792dd000e225428f85050c7d02d602a804925ba02d202ac00500aa357205ac2570f020d1a02ac0b50092030409f836f00a90306127822901e9015602480b528be0304002813f06ea14bc6af8b890f36015410e8375000a05141a3828f051a12ec8a683151491051630586050c120ca43308697015a11b403040c1800a012405a920528be20b49e588950cae0d0c31f8191049a05640ec8d40817718440a840b9a722127a05ac0b504aa091411980490176001405c8d5d119e2bac67c8d591aa6357c6a5846d0f2216cc97d80c10a7902e600282570171043e1f194cf0c66043a05ac0b50691043e10980130a660514087919483c70fcc2c540b5816a012412780051a8235740b4c46d068e182c1948f68828b14cc87540b5816a095c0a240b5816a05161ba8005028a33e205ac0490cd20dd4ab2853106de00146af835b1a822d8420f80b519f223145c440b58cd20a4438791c10ce2181c24891c90a79012617580051aba01540f180b500920d2446885c7105a08841278255068a0b440b4881685eb136c3b240b5816a0bae02491f485b318a42e7427d9c7a39842048dda83c700146ac8d1d1aa6357c4f98d2a81bb144472d40b581ba012405a80bb06920d1412a86e8836f0fdc009852d09ea144a0b4c6070ade0fec28f41578baa173c2f59322816b02d406ec0051ab902d60db816906520c8c0ab83270c16001405d8f69012211d431f8035256a037403b80b4839723e41d89272836f05a4194860b00920bd405d416980920d12087c3591186102443f40d9979e384404b8b1e81734ad46ae404981720dbc1ba80050092093ca7e8007068e182c1948157036e14bc24d8d5f01b2087437a90b520e612ec84b815f21d503660028049049e072a024c0b906ea036402483250e29012605c80d906ea0dbc3cd80050092095c147834103b206dc297849b05b212ea024c0b901b20dd41b7879b000a0d1c305832706521bd40db945529fa012424d852f1ee255fc0b440d981720dbc1ba800503c6095c12a828f0682036405d81bb022a126c06e852f1ee253ac08782168397001c6a041b786ea06dc21f40dd8a62037205cc0b9049e0d1c1b7827d06ea0ca40ab860921fa00143cf82eb039602d2175d2d525be160c299427d8172093c0f1c0070175072e14893fe81bb18cc00983f70dda462205cc00501ba0dbc05c837503c609f40e581450a5e084c003847f051e3dc213ecaa11406298c54d8a9513ce16cc03641e3800a03741b780b906ea095c0038a370396235436141cb973a2bec6bf827d1b1d05161098d5f043a28dc46a8f2281bb078c1ba836f000a084c0a292d525be1e6429980dd089e11341ec81cb047e0b6610e8d5e847f001c2eb863e843b354c2d98d5883971514550923b1ead05161ba8213000a0dbc05c81451c4a072c3358bfd169e1a746af809708fe3f920e5c375042600146a08007051a072ca9f8a9a839708742d98db903962fda10ecdb303962fc20a2c213028a38dc5fe8b4f0d3a025c80240bb800a350205cd40f06c21a9405c80bb052e034c00e827e83c7095ca7e41cb91aa22020d8c5351ee105a6297849b1ee206fc10b80d30576401c5c441459b463a3c5988be31c3a0c5426e872281c70aec8f480e301ce17ac2a9863082030fac96a40b584261d5424d40a18ba2174c2b78476800b02d49b280b5267e009400285e30f3e093c050826726d60a1c17380af0cad028605a933f004a0014ac2860f0f3e093c9b585a710460c6c1db805980b20a1c17340598bc6544c1a386570c1602843e285510fbe4c1429f4005816a4d94002837500b202d412780f582fe02c40a6831d02d2072202cc0b5267e0094002837504261bc43cf824f058a0cdc080852f00b20a4414380f5000e0d1c19481571212114c1af82d9036103d6319910121d6446c7ed803b047e03d40f18641214d016605a933f004a00141ba81010a5e093c0bf86f10f3e55548d682ab052e009417380af00fe09041a386570c120ca41d4846b08e20f5c0ab80e906d2072c224812d00b1040605a80050f3e093c1a18346800b02d49b280b5049e001c05a933f004a00141ba81010a5e06b4378879f049e0d1c30586090652055c0a28291063a0c7c10e86f501d211cc2fb421d886a1094012821d09de17542118458843b0b1416c812d09761d420a2c0b5267e093c1a386090c160094002879f05ce555405280ab0556195c23880e90dea051202cd11b00b2) (ReplayFast.packedGroup 6 0x32445af85ab18fd0b060fe84dd24c506c602d800105e233b400093e507864b54678405b800a016c0d885bf0b863144587801326a6547c7078a61110a386a0d8c05b000a0b043e7802505d240d49f283c3063606c49a99181061a0c9496a842d04823442192cbaf048234320d8cb0f15ba2a9c120830d0eee06c405f431b9612385409b92d51c110ba6577935327ca35d41e192d51aed0b060128c211896314455f81fd0c2e30343b186e7074e40dc186824116a9016e002802500b616fc2e1801303560b04a0d82e92a3e0c6c18e8d3f110a28d218dca01110a2f82174c5bf156a0c7457442c1804a053c2df81ab28360b049fd8747179a081c69442c180f62c7455a8971040e31aa0d5c5bf004a53646418acd185e063e0fe80c1a48e4b0404ac547070e1f7a02dc005004a4f948dc83c307a20f3c1e583c50026016c30b875f0eae191c368907d01821f3c11c81ab05d2025416092d515560c7457040958c2e1d8c37387610e5a1d7c32387590d8e1a34aa9918103fa4a9c8fe863d0c7618e41c583890d8a1a2c0c792a5012a489c2429237290e12d42ad42c195522b7c1608b1c85d31f3c30b87590d8e10a417492d5063a2f62174ce51162a24f45e29553048218e418687770fc602fc270838b138d06ae0d582e925aa33c418e8b9285d3363467682c1171d06ae6c28cf3063a2e52060c6170ec61b9c01280c105d20fe418d843f03fa0e9c1868241035610c463c903716b106ae0d59037064910fe561843115810c6e62b843118e10ba61098377027a3c62060cc2f184a309c6118abd08620304503405ba7ca46e41e283cf07a20f0c012843f08a640d402d8459063607f422b85a708ba4b54174445d876e331222bc3b719c10c6e6608cd525aa0c6a02dc2390f9e00949fc87590ebe1d8c346873d0dce115c22c81fd024e4a9c8fe805b0e4e166c02e863d0db24e54923445995a64b5456a445796da330418e842888a700146038c05157211260fe83b6887f32b496a8cae886b1fb4120442d8f9e2eca215c64723a510a669c92d51a41106e2da85bf25c2506c5fa44158a9e11cc22e43f9868210c460841f9800207e21fbc23b28b10fd61e593e487931f3c55343b789fe1f0a1a0c341181d0ea602592d4847f1b1cabd823e8733140420a43758ade11c21b7c50708590db62b7874486d315bc32d405f8a06017a1afc8950ff10d6e00290b886b3517c4754357800a49620a4c799029103262e0802280e34d64064403980e200e21a4c1ad19010d1630b875f0c8e350c6a894871a290d061788c0c835706ac628432596aa0bc45ab432395ca03e4691431d85625564122801b003e4b54170860927e24a8a170d1210d0a11da160c80523a5085e5a093531cb106c61c385d92a5906ae1788c5e83230f3c60741898796004a0b7c3c927d5053e49880b4821b19d445f40b5829e43fc0c480b5021a0fb433d8611029e4ad42c3860707b60b04326943302dd062605a810d0cf649ec23e81970dfd053e086814f0b1a088405a92b5064905be69e88bd2a3606c2086c67b016a4ad427a8323021a517ca9783f507c2085c32686110682062428b860d0ace1dac16185330a2e0644331816f06e653cc856882483130fd4a2f83e10c9a1844339802f04e60c743d18189035505be308950f02de0e5c313862513560b84074421788f60ab415b410d8b1a02d419182210cf64ad4086948b06ae0b0a086c2c50c2206b419581bb251202ac02582e70392043410b815d0a5a01a2191c0b506464ad433d952f0132184469e834187c20fd43cc864d117a1dac23c4323a56a02d4002867b0132306419188db1a4d0c961e180990c361d6496b8d26858300ac04582c2816b02d419282210c360d0416092df25aa0fa429942c19c320b041a2834787d24b521a0c2210c361d8439680b50682346467b8d5b1a8e10a457343418442186c05a867b0c220c9493d83411c320d163b0872d165a3a7c74584291b3d0d061958ffd08f20d043b5434387221dc4258434187ea4b5205ac67b0c220c94aad86af0ac60fd41f0864d0c1a11e42d681cb05720abc05a42c18026084c27a8c2d1e3e136c160432984e655f2193c515204a29944ee4325864a4ad4002852f249a3bea192c67b04420c02191c52d063b0dcc7a0430f86e645ba180c3731e890bae2e784c10c610b86a6792ff09950b4600d80608583450475942b78c5e19cc2d683f90069096e15c868284af00140b142298ebe191c3ac8705045109565e6913b15690306060861a849f0ac4277424d88da4f2486782af006a1e442a189bf023e1692124c74124f90916aac804f293908a639f948708be08a211fcb63156a4d2450042298bb240e2110d2b5001508763bc90390576039c9cc41d98602115c00941ab835651520dcc2af09dd06c63b5879483130e641b640e381c60b020c0c5e30ef105a6aad810e82b315a4257415188ce03a20a2c2b701d104fe9e193050fbd043e2f585e901d103d6a2f825b07d60f641248034819f188c2ae40699fb601a481f40c183f6246205ad34d0dce06e2059c46d2082150430386232791016647f80b280ab3aac5a181fd1b6501262158f50800f49fc0054005800a47e402a40058092183c02a91f508fe001402a800704aa091496e8049083615ac11f400580aa001c00291f5009223b4750405580aa)) (q (ReplayFast.packedGroup 6 0x13e41a24223826a16fc0d58025044656142368d3e844716d42df8d56826b06ac012826104460ba430b923f046602a411f81350c2e1d843969035025604dc3e78b93178627dca5b801327722f6209ac75f0c8e04d211fc1ab004a088c130923f046602a430b87590d8e1f3c2ba881b047e0954a5b8be10693225428092d527960b52174c6170f9e48fc3ac875f04661ccc32380a9156a2aac23681452b0a0f0c8a78ab08447088c130802503560ba41a48cf1206a185c3b0872d025604dc5158d1f296e004c9dc8d388693185c3b0872d206a04dc1a493e50786478c216842886934f941e192d519d90ba669f8261206a06ac012846d2b0a31dc6ab850104e1088e01281ab15d22b8430b875f0c8e088c2668ae30bf217641a491de84c3098430b81ab004a10fc174844918f2185c3b186e70eae1c743af8647090246e411980a9184a20fc41d8b59266e527c8d7903707120e2c25580fd03fa199c38887250db613ac2a685e1240e318a229c3330f1511263b0872d0ebe191c2369585089204d609a814588da478c9be951d099a041c2fc85d90d3256242e9854f028911266178c83192207f40e784b70abd0ba621f86170ec61b9c3af86470356009455e8ac3159a11b427c958515460ba48d784b7039d10fe01281ab1576304430b87610e5a4f941e18c13181210c68f1842d83fa1df2130c42d0f9e00940d58431087e46e4119844916d602a6158949d015e02a41b4808b0c5e1da44648261021e119c2e94449804a06ac3e7903527ca04dc1e192d509f22da221fc1ab004a2a9427c8ad488633284216903527ca2414568442d804a06ac6008c0717fe10b45a884f9180510b618a8ab9230230121fcc30d04820f46119923e8793527409380af0c5d0f1615c876886c74dfc00943498a8e1a621a2c00b0aea11b4ac2841a868316d42df8e9a864b08ec42b42c1a5f6304415fc23b16fd088e9c483c323c62b9a10bc0af07ce4df20d5c005035606c6826805a835706ac0c8d2a900b700140a7805b00da389c0a7806d00b631340c8861100022c2c70f8d7926a6382c0fe9247257e151c70b8387258618c42ec85cb08f60d120c8c14f00b601b46bc8b0b1c3e07f40128191248e4b042a383870fbe38920c8c06d029e016c6bc8b0b1c3e00949a98e0b03fa185c3b186e71a2a0c745db90371c5101b6002805b029e064400081b1042e185c3b0872d00da3a9c3868e93167e547c43d92df152214ac6fb406d829e016c0c881b10002185c3af864722fa088c0368e8903fa0edc74a406d829e016c0c880010362085c8be86170ec21cb43af864704464d4c15f903502564b7c03681fd10f60edc009852b152501b60a7805b032206c410b800122fa185c3af864704464d4c15f92d51a8601ac03642bf9c961124263422396662b940358aaf057e2d0210bc00118fa323c1db8c8a836300045798c291b4a18543ac87611b3633d46d787050e261cb419583910e9e4acc6d88d87172e3d8c280889d0915064602d814f032206c47448b2b03fa18643b0872d0f863a520d8c1b1029e016c0c8822326a6085c16083250c321d8496f872d0a56004c2e2887b1d510c961bb886a8583053c02d8025032206c41119353042e185c3b0872d25be4b540b5852b002621ec6a1831d00db2f949b6806c842f392c30c81fd0ec21cb43e182168447053c02d81910362009456b8ae50c324d343af864b0c8e088c18e92df25aa2abc1608b4100f617142d3801308324a72160d2df166605ac295801309b246bc5a04223966618643b0872d0ebe191c111821700f63d8c307936b0bc6151c40a863084472b94599821723a60c541868241155d06c60a7805b18fa323c30c87610e5a1f0c6454191829e016c0128af31b2630a46d28cb30cfe18649a98a430eb2361c6cd8cf50e0a140418e851b25aa2e5c29583c3254255b2035c32b024d016e002819100d6016c0d8800111e906c602d800100d6088c0d88191063a4f941e192d50859088e0d8806b0322016c0008c21157e312c0fe917d02c60c7435541b180d6064402d8001044634420c8c00500d606440b18b0d26a638320c8c06b00b600040c8832b07224acc0d882c11842312c5aa8c5103fa0d8a0c8c06b00b6000456e819106810b063e79035026e2eba0d8c3c9157d064681a81371a19049e9599209048101ae002812700d6016c00093e50786064481a92d503622cb4095926506e629fa0d8c12700b600049f283c303224b543e7806b063a2aac5c98bd903fa0edc5f0419182c6016c00093e5024e01ac18e8191120a30946388c7916b20c541604191957a2b145518acd062a062626e87e2824f06c402d8001237208e411e87cf00d60e44195903527ca0f3c1e583c5031206449598b1b0256049c4a28947064a492a0c8c001206a2aa4400880311fa04ac0c841b180d6016c00093e5079e308c0b18ac10002317c0d882c118ad06c6186831504822d5a0c8c127064901ae0d8819100b600049f283cf07960f14009834900024f941e1903525aa46e411c823d07a204ac0938a2b1a72229c454918106e601f431b8ed50c9e03dc03543d1a5aa2b821a4c01300b600048dc8239047a000481a889b113e2b7c095812706920c9631b837300fa193c0378ed4863715a43b7419180b600040c8800127ca0f0c96a8c10832306449f242e99592) (q (ReplayFast.packedGroup 6 0x16766138c83062a2d6a1d6c3ad1919145e28b83fc858f001460a416182c23de41638f7c8b1b00041bb45838a5a421a2b5c63320d1159e81c8e2f0cf9156e1c8847d08f620cc0cb83f30ab60ae4156809887e70fcc35794748ab71daca3f86be848b158c7c682b10d5e093c86782448aab2c048d4454d9f524f9a217cf61202a10bc80c411382264192113c2272b01151630691d1023e1dd229ac8d303f623846d445318116024424e4515800246e2289c0d7044a0014131449b85fa11b47ec849a89ff4a8c304912089e30fa435744ef89f2158c97682b122460da43b4862f254623248d994e2895f49fc1ef84ae89d70aac1724437803610da259c4b509664592265c4cb09b2136c5f444cb8f1e2ef205ad5030169130eab280b4898316b43cb844f0a35048e091816c897b48ec55044bba86600d412f85ee8963181c88e85ac895f158c891824c8843108c21094cf093112961e182330d5d126e2b186af08da055a23fc46d1ed111c627a918c88c7158ca22445d87864692175c5d905d611662b193c8883714042b184790732084432643d7969a04dc73243bf9cc204dc5a440d181a213d2196c56f032e03ec3c580ab29390c0e196830287730f9c056937c845b0cb413991d1045a47821a0c3cd06810eb664c85b319250d6e19592b286ab01346ff43418026457c2e095928653167475b83551c0d0c4e195839125650c0e121923485f7153c07442d188da478c9be846f003a37fa160c32b065108362048f50813f140410693cb0656027a152c321238a54c20dcc2af08c90186898888528560fac1ec86070a0a16b403081b8852302ac16841c780e6071a106c50116c20ee43f841c7815e0fc402941a78156094403b83eb00a506362d6942a82b3063441e8467041d02cea6383fc80d302b48964047815a44aa01fc13502b202c40128005008e170c00985b5090200fc1bb806908da4df4a76844d0882458c8b586ad0dde0eb2034c159026a009400280470b86004c1a080b307c64bcc034877e816704d4002804702b202c42df80b30466001430c875927ae069a059c135004a001402385bf02b202c4a4e8d3e807f04d40ac80b1004a001402385c30026008401f821726fa0f5c0598883049900fe09a8025000a011c2e18013296e056405885bf00420d0430c87590d8e069ca00814d007e0a1c9b541a798be250c641403f80fa02c41a6814d034e4cbc157820d29da3f64278803f07ae0f9c0e3420d8162119c235820f0fda531c0e3c20d006905660128575026a0014023841b0ad205641bb85c3002616fc01081c707c6117430c82fb0eb21b1c1488233054a0ef40c983952b0a035c235862c854b001419c8c1a85230f8c1ad829d04ea01dc3cb428f88d600d20e3c00502b20ddc2f64159826a009400280470aea106c1528025000a011c2ba80f3083504fea5283fc80d3111c2d34047808e05aa024c17925f9011e01281350aea011ca5b8049016201a40e3958512ee04fa024c135004a011ca5b9481112a03b4024860f0bc64f0cac280f302b2096c1818467041e531a076c5010f9a11b49e59041137e066407d93c90c521a5a024c135008e52dc44a841f00260094a40861b05820124039868304aa096c2b8806f8c4a1742024d3e500923b7a034c06900e601bc843828f05220532037d30b25f901a605882c502ba12040d6806900de08aa023c0db02ba04d40d6842500fa03b402382c501621d44037c17b25f9011e03e842502ba009409a804708da561417e91b90c361d7c323802500de0c4c1e191e3099a2d4c60491af183501be012846d09021f3c11e823927ca40d43fa8b7b0fee0f1c09486390c6e1c0c327846300de3b62023c07d0c361d64954804725f50a9634d85690c1e178c9b5882304f2083c0c6d4c708b20f12023c42502ba04d4238861b0ebe191c01293e5078611fca8e804716b231c46128c55266e527c99a83870bb202b41338254808f009409a93e5078654740238481035a1f3c11c90351786202c40383c702520efc31b863b0c7a18e4327868b0d6a1c0c037818d054a118c7678ed31db2065c2e585cd078903b603e815d090204d407682c5016208ae7dc8249205d03b6012813501da0bf4954822a85fb066c059422b8c361d6497d807d084a057401281350456183c2d3882305fa45bc223929d241908ae23f822b16d6506c601447f98f21f3c5f0422b8c361d5c368875f0c8e08ac9f28ed5008e31d45ac8c63184a20fc0a3949f235e0b2c255869e8457186c3ab86d10f9e08f411c903520fa4f9476a8bc3101601bc1e38129261d03b6012857508e211b4ac6822b02ae08940768faf26f911c630d82c185821d62115c07d01e6194c14c822b2ad51196885807088bb13cc9064459832e070a22bc54f08c9112623384bd093110fe2d6816c885b03a43229464878b099c2e882b900690ef62f381518ba2173c41e8150868b11b40ca85408627073c60b406185c2018416d85d50ba2130c1de42e9821e54b2130c7610e5a1d7c32387590e0a4abc3544255878a1afa10cc19b0432529496a423f8f9e2dea111d1b50c2904d600281350b7e088c2da8025035608fc12a82071d35095612a81ab004a04d411185c3002608fc2df802106824f0c15c941b156a4d4ca8f8bcd140214ac189942a84ab06ac0128135044608fc2df8c78847f) (ReplayFast.packedGroup 6 0x126c1c387df0a8e3d8c13d803f0356295c10c8a24893706f4295813d0f9e183c21585690bc616a413286150eae1b441a7827b13d6081c50e440384ca18543b0872d0eae1b442018387069e09ec5104403ab0a1f7c2a389771ec629ec7fd8a5a837b126c215852b000216fc1938a2126d6169c13284030c321d5c368834f070e06f43ef449b885615a429585e30936295425785bf064e29d2257c4dd0fc628a495b8a3d062a27d224dc7a914e110ae295842b14be01d453f442b801618543b0872d0ebe191ca438f630bb2151c012929f14650c9e1f48006827b10ac50c8481140e286c24d8a130cb6282494886610ec61b9c193813d074d0c9e2158a19140e286c240849b1426196c3308657007a283450492910eb21c4c3c68663062a1abc4f484af064d195e2158a1b0936284c1f78656885710ac25b8a128857286450d8667141a282c50884dd0c321d643b087130e5a143c1e18007085641dc503432787860c9a25bca1b0937058c5078a19140e19a44f485bf09360c5450593e5096e1f8a334ca190cd20c4c5024669807e282c24dca1b0b7e281c240866b142a19a492181cf02c65334508875f04660f3c50484dd0c8e016c50691af290e27a42ec919f23be069c24d8a0e8cd7286c2df8a071422137401e8a050fc6081c18a89e88cd34fe450d442b9416053c3c48a110c2a09843af86630855199e33383e925aa283a333ca0b029e28242e284db0c2a1d7c32385ff140e198e18a825313d1198650492910ebe191c33085d902c61164507466183ce27a42e2949f140d196e50583e50caf49fc0b146559c0a1024742464f8a024b1a325c0251d41161e84185868beb17d47d646418aca162a31fca6322a2279a102d4b10a3d077e10281df0abd13b60f385f28953094c122425fa2aa053a089c1630226032c62f8f9524fd092e2b191210496097caae84750069126e2a38464884f126c7e341dd83ce171a089c11318f2322c0658c5f0c321d64389905118a2109c0b1411398f230bc64580cb18be18643ac871320a231443b0872d159a143c1e18c830862058a065c0cb0226016c11981dd095246e464544a98196044c02d825302262b340658c5116c6025c02d940f1de60776065811300b62b346418c51000204d4645800707d2310c27a84d904a62d8c9b694508227306c089809918f214044dc86270431044e0898c8b019617ca089cc2f190618643b0872d02262864101855918f2151c28089b91835044e30c87590196314408993851885044e4428c788197215442c8c83185e032c325834b0002186c3b087630e5a1b9c0898acd03fa511c95f855f074e077417684a901fe4922089c641019731e40658113004a109e17e8c1a822718fc065cc5f185e320c240885510b22b340fe8c7918da564430c93e9248e4ca43ac87570ec21d8c1e185490a961c4c38e872d0dce144483b83a1099a03fc17691e3019613b401291d7084e0d2c089464b804a00fc2318c8a8c831904012803f19160fbc24d8c788c8331e431fc833183514a685494468227044c29443ada5c20eb2171c0ab05c518f61198fde859f001462b8e53059e2f147278d21040e393431e8e4b048a08cc72882eb8b7248fa167cd8505d6394c012800518ae394418a863f059e537c725463f8bb2178c98b85b91c990b3e1758e53004a1de414f8e3f08b2053c11982ce85d7394c0008d210656393c3088391000a315c72887cf062a392c2b1860d1c7e0bac98b463d9ca2393c6908e3f298a2f141898e530c5a04d20f8c15303e252c429f429b85363caa31dd1172342165c8c74639a23216548c8429b90d20a6a10ed297043918de31b9543152918de2da868888bb138c22e45f7912248fa2f9c253029d175e0cc85092081171e17e809883730b9c16f80ab037114d6119822089cb4a3442d44778062441496a8476897714d44e943bf9cce36fc64c8b4f0cee3ada161d1131931079ea73886f0162094c0ed943309764d3c16140379b7235642728b4903ce00dc7308eb1000a324c1df8ec7227619dc366830d0d26452404991e4851b08cc0028a4f192500de74e828d03ce356427292df006e50a418e8ec6806f13941468e311d922d246dc85c7070e00dc75845c783ce3564764828d1c6213945a48db913821dc4019803110e2380426d8eb109ea07f479f8f1f0b5f05ec109428d83ce356427c8ec683cf00146498bf709ca079c1df8db909ca2d2419d86c70dbe0a340fe8eb0851b36e481b8ec883cf2fdc6dc81e7062a3b220f3c0051926079c2728b4917ee38c404b8e9d1d8e14040eb8ee71dd20a341fb85d683cf36e42728b491ab23a74763846d0a02150c7588187034207f40f383a701264fba272c5af1ab218dc04c8e9d103a066c2e38bf70bee3af4764823b0be60e1c10c84e50caa035ca528f248b8f356431b85c7013118de6ac8ec71d3a18b60cd8fd68bef3b1c7648eb11ab236e47c6856317ee0c542fb92730ef2117c2ec862d1c6213742fe874b0ea61b1c38286e70e7e0e7c1e183870b163efc1198339192518b62e38d588bef0a7c7648d591f1a2fdc6dc85630bee1b8c81b81f3278a3a722fbc6bb219517ce19b8db917ee534ca5e45ef89be1b022f6c0a52a9226aa023c645008e23722f3c0030671175e95a8ebc8b8f0bf474e45af800a324a205d171081642922d2d03716b9)))) (q (q (ReplayFast.packedGroup 6 0x13bcaae431d81f20b3a0aac163013e0c7463f820702a90c760fa83bf190907d6641809f03ea30ec0aa831d18fa100c625816302aa13e4638440389b60f2c91c8eff0e721ccc2ec870b0e96058c2ff82b1061a174c8a4845f0126122218ec15529ce058a10fc1e709dd07d60aa8c8503ea31f410f91ef1895087e0aa84810be507d60aa809f190a309c1628841039e4fe492183c30eb21d7c3b0876304661ccc32386810dce0b2c18e8c4b00b64d5c167913118ca058c09e83130562090460283770f360c340a1920b0fc607d484785db2a6e087a18ec0a902c505566428163063a100c63e815518fe16d464181cf248616741e182330fc631c405b805a8807058c0aa8c7f0806320c2ce85b90c2e1d7c32385fb0bb211646384403863a2b145ad8c4b029e503c04b8ef302aa31fc1dfc5b919050e962dc83478c2e1d643af86b70c8e05068d48141293d0c76641815518fe2d6c2dc86170ec61b9c613809f206e07cc9e28c7082ab055463e831d184e00fc6258c0516b6163c4208845190616742df93370fc64c5c1c4838b09a21384a92431da76a058a140c0930941055664185610c1e058cac285e30cfa12fc18e8221000e513c2d48441253a0a040aa431d82c64f0c14f8b5b063a08cc0a787a918e10c766418c272352512c30b42718bc643e2126c5e304cd09168f1810726f906ce5b0824c8353092c12241799b7e1a740028ea31abe3b2c64c84f9074e0efc36f80270639027e0028c13015e027c6a18d4b004a413495a409f813e05246a5409f9a92001460980af013e22cc28681790f26350c6a585bf026a00fc214941b07862e0491f81cf00c208cc69c8d4506ee140430785f1104617b437a80e882f302bc0128d4a8293352405782cf0b7e00fc1788d12815f352c6a48cf3000205e40028c13000206a40a482cf26aa06cc68980af0466053c1788d42836706b404f88ad116206cc6a1928d03ce45f46a28b81062a40dc05f93170fc6074417c85db121906ce8be800518261f3c8dc87bd1701052604f81a90a1a34e4214814907860fa47f68d4483530014609809f15c604dc09582cf037a40820bcc005206a304a04fc09f1a9602be00293d91825027e119809f256a351a04fc0051826352c9a88cf31a06350c6a585c3000a0d1c609840315c604dc04f83c30851027e6818d43000a304c1a38d4b04e20e9451685c3080605e45718137059e34b430a87592af62e0444a834b1166351c2158d450ad20c0c234801b07e202bc04f81a9036510ae2e186150ebe1cf437e87590e661024a1291a50afa417c943843c82f3170c2018ae3026e0b3c69686150eb255ec5c087630dce1d7c39e8895116607cc1d392bf061a0e1c91f823306e610ac1f8864d1a8e3ea41818d4506e210240bc954f20bd10ae28f87ad0a41100e67987cf0c362e043b186e707a21e9a1d2c0051a86352c68185c3068e304c67987cf0c362e043b186e7237208cc3d3951f15c50d1e6a58d031a26350c176c3cb051b170c9f242719a06170c01f83f51a25088e69b8a37028632a2102ce8f037a08141018da2840b001463d8ea31d1e08145f182231c3a1f0c3948ea10d8e0ce4119823b09e23a5a111c20517c63a8c11186c70dbe40dc6d14223800a31ec5f18339046608eca818e96840b3a8c0de852b04460f8c73780051d4235041898cd106ee0814a314223800a31ec7478e1d0f861ca439886c70dce35046d183a7061a3a8440c83388417043c29c41bd8a5605ac0de8075146e082c54181012b05082e51b8a9f0c5a2a0a0dec52b07c605ac96a8a82835705ac29580750a8e2a0c6fa8a3680eb05ac2958a8d13ce06f428080750a8e2a7c4df84bd1492084c0fe91751e3d01d60de850102d614ac55081ab152a279c5468a790f66082c501807514c612f431f81d71ec63bc477687290e5615442a7889308a2113438287210a4a03a47798ecd1dd6122c25680eb0b664a4a03ac52b00e9082e295816b153e06f40b5852b035628dc5508a95151a13e418e8a6304663d8c394872b0e663f0c103828c837b05ac2958a82835705ac2958347150505ae29581ab02d62a4c00281bd027907be962814e837b0fa411193d880db1204036416b82d60d2c29581ab14ee06f40f786150ec21cb43d587af148e082c4f284bb288e157c99492bf0a92152c07f82ed2491082e105816b065614ac0d58715150105ae295816b03df15d410581ab0a5607bc0058005027a506c1038a00844708cc86884c2841714ac0d58a3482d700140b541bd835614ac54541ab8a5606ac544852b03561e4c542954b0b7e29cc30c87570da21d7c32387590f4a1e841118233000a04f4abd89f9145a090418980a9063a0c3450f8a59148206b490580bf265217fc27081470712176c90f41ab8a5606ac00286190eb21b1c19c813c8357186411981bd0a5610ac12f81ab25aa29ea0d5c52b03562a3c2dc83e3089a082c52d41bd8eb21ccc119852b035616fc0de83c307c611348a783a51ead06f6295842b035606f496a8a2a837b16fc002813d0eb255ec3af864704e206f44fe824101520c348e98a5c84e327bc12080a9061a474c51d41bd8b7e001409e87592af61d8c37381bd25aa27da0dec1270c1609c20d5c00508561e4c0de85690a56178c30781ab080616a20d5c60f085615a42f185a9037a18543b0872d0a56) (ReplayFast.packedGroup 6 0x15c09a81970356009402182fb28be00fc14085750c321d643b18bb30d8e1b9c03080f518920cec1038015089506ae09a80250086015c17d945f007e18643b186e703560a2c1588147040e3a6c2da844a835704d4012804300ae0bec01f828103560eeea4683bb07d6182c898947087130e141c4860b077506ae30c87610e5a4c1c5f084dd1ec61f0c3f081ab03e642cc4fb438987060e141c3833123e6138217dd45f0201051e2df84dd0c2e1f8c3b0830d0e5a0b8c3f084e080af010c012803f026a0a0402b8147013e2df44528061095e186410187610e5a1f0c69a414780ae010c01f8025026a0a0404f86190ec21d8c39686e7028e2194430886716ce018450e82030fc21f0c92384cf09be48041d3854b10d9051e04f8057026a010c01f80250502051c17d802501e62e1217dd45f00c20b7e1bb84af0f36518a0a3c6190ec21cb40e783c3226212bc10187c325aa34fa02bc03f1a1e00fc1408b79026a009401f8043028e517c03083770f3632744078a248087010c02b8135007e0a045dc85bf004a051c3168e0f000a18643ac87130a1e15dc9ec8c48828f00fc8ed40578b7e16d402b82b31a51015e1598025026a0a045e6862d040e390a021c025026a0a0402193e5237245f41e78233059e185c3ab87610da21cb402b843316d220044018bc11786051c9e281f325821f0c923855f074e0e242a485ee80af46e411993e5079e009409a8b7b1a3e228402b814985be0b9c0dc82ab014a154417d4057861a06246944043800a00fc2278c0d007e186c3ac87610e5a1d8c373844f0e261b1c212833b0672010c11c8d0d029222649aa812903be12bc287807d078e015c76f444f800a00fc30d87630dce1d8439687590e261b1c21281350502112c5da87ff175e2d549aa897103be0ce428789f1008604a411c83c700fa015c5d98ed504d63b72225c025026a4aa4219c2b10482527409381db061a04140558333017e082c1c394e084b7467c0dc88f708c90406080881d0336096c3178384880f12b496a4281a836001414085bf09110f662fc8a4d0aad0aee24c84a1015a0582140c3d90c361d643af86470d6e00149f283c3057630446128407189200fc23d8489053e46bc95e84cd0501101e30d87630dce1d6400282f1270a31540099131096e530424442bb800a058c9f283c30c360aec3af8647080e10cc61082f125aa308a219c3d90c361d7c32382bb27ca0f0c0028163080e1d8c3738113235e40dc26e81f3278a3032203c00505fa478c604848318350aee1ec861b0ec21cb43af8647000a0aec162813515864f9428a83c30466058c168805a87b30014a0d8154857706b409a80010f9e0aec119805b27ca0f0c0028155000245f40d682c50c2e058c3af87610c8e1cb416884890b563092168d08d0912181c0a282d0857706b428a813481df322c6338c5901de3132157d2a70f710a8e5888d7f03fa388a068c0b101a21dfa147c377042643740a981350ef50a2e01985710515057e047815e85170abc0af4277806a18bc97441e98abe1cbc2bc4165867212220b0c091051d057e2e8912f0ba9054e35885b0826736fc75b91e5169d04be22a8406824b19c4a67843280bb17642e84045800a122200ac517000a0eb40958133002a01142928539024a017475184ad1abd049601b85250b663aac09280370b6618cc1e183e31c4a1f0c26e87290e0a121c6a9845f26863a5a092d2d51d2d017696a8ea2808b145c02e80450002495c28b805d000a1634781405d824a16fc02e88b6824b04940fc81431ced04962da85b903f201760a182a2808b145c00283ad000204ac03d81531dfa005628b8005075a04cc292812f024a04ac0f9815f02ca011403d800102a600540f4909e802b18cc0f9800102a6001428b816125aa00542da85b91d290056319800102a6109428b80210d2a07a47b5909900ee112c22884c12136427410d805d0756129c00a41e9800a16320b0c1f3089e16347b540458c6607cc01b8539008a05840f4815382a6070a0f4c1f30a2e18cc0f492d5089e0ddc7b541e9840a18ca0b0c51b0a4252c40b04045806e18cc0f9851703d2011429081619f0e427c1458534808b18cc2ce8633006e00840b081c3034e081496a819908860f6401a8f8304e601120b0c633006e15f47b58021088611341ec83e307d63e0c7c2859520123dec139827705060a1c34182bb02c11676227857da5aa08120f4c1f303d2070a29cd539168514d67c3908b088a165485545258e8e54f4aa045178c6e2a64547850d8b7e00da278c793004901be0cb836901f601bc3b444e1837a19ca1bbc00506ed13460008616897747b43ad83390a6a185a257ca37097628bc30c87590e2612bc513852f0a1e0f0c0038f5a897f41340a744af897628bc002813d097a28dc82684ae897728dc002813d097612f4a6d86190eb21ccc25d8a2b25d60f0c51993b51462453c51a44bd837a14ca25dca270c321d64389874f20a22764512803f00021f3c4f680b1266a027a257d213029d12b628093431372066c24d83b129363f5ca53449ba5a2171a0d4d55b03510ece1d98516858315c416040b5926202d2244c113193109b62f2826c84b7023c12d403b884a1f42007c03b001d11a62dd9138821b4d64086442b853e46a2214c233080724c426143bf8ac6556c8908f8d0eea)) (q (ReplayFast.packedGroup 6 0x125405e800d06be05d41bb800121990036040832d057200d424a81a905be02249c9837b032e08240068001228e45ec1ce90e6817b06a4042808921864e4c1bd819704120a32008c081065a0ae401a82df0a3e0f8c16a851b049e02140448083002240a47f785cd08ce4a740cb81190c1a409c7f4861f205a148c932803f12ad0046040832d057200d428d824f00220d7c29b81750b9a0d741bb401181020cb415c803505be093c34680890106065c00680010c2218342e6903a801b06a416f803f0fb64a9c4c4400980d6147c040832d05a62b2c037832d01060224043901708ce06a428d851f0102093c94e956507c60b548df8acb2022002407d8035034a08c40f581e1050e404c7fc839d201d00260438083159649547f393dd033a00247fc8215021210bc0094009810e020c36392450012148c2a9901c80130b7c05e800d018e030c0628083010e002400884130b7a407a169c089010e1254799424f8c1622549e5862e83bb06a43b186e70d8e0cb404082b103ba0da4a0083c883bb0cb436382df03ba18b4125d40100b507760d4806b0ec61b9c19693d70466049c3058609049e147a035c32d04960bb40358921113e13e449c806b84960bb43b186e70d1a0cb416f80850106021c169806b03ba0bcc4b58005107e22a495d82b1007e1f4c00080b1203d0bce119832d09f24f5c170c005104d0776042868d065a020c492800510624aec44c862d0f9501ae19682df00d6016c492862d113101ae0ee896b065a0b7c0d488a900d600fa0eec32d05be0224041846d09f2001445c882703ba00fc058800120750b4e17682d30aea0cb4170892485a7079c002832d0ac6020410f82d285db0bb41a882fb05e6021404181a90d6e021c95e80050d1a09641c68831124a4aec12e95830f950e361238259010a0cb42b1868d0102020c4bd885908da1e4495d846f29aa1faa17dc6b70352020c0438803257a2532176c6b70106021c17d82ed05f60b7c14082f38ffe0bcc042880b0d1a0cb404192bb0fee0bf43da4351a56a0cb217dc6b70352020c043838884971adc16f81a90106021c24082fb04960d440a7838990224af44d443518d8e1adc11981ab000a0ce43f9424b89020d44119824a86a30cb416f814f00b625ac31688b884971204363800506720cb40408849107e092c41342fb85be0bec07a42ed90063d7c17642fb8e0a0bec19682df00020bb43e7889f0626200a196c2df0352009400589910c361d6434692a712ea1f9441988c085f7022404192d883bb1a34042808303b909763fb86b70106021c12e42d3904e1b1c34682df010a020c3e08339257608cc0f7889e83bb4aec3e041ab8106021c16941a9835606a4446832d0ff60b7c00080850106021c3e788e705f61d6434686b705a608cc0a788f30ac60772196c8f3111a0c4c0d442fb85be13440d4c1ab05be00940428083010e06a43fd8dd311ce158c25d868f0d720b4c4468233029e07760f788d725761f1c0ee88de83530b7c012808105f6239c196888d09de06a446f432d9f1a223217dc2df004a04d4446862d11bd0bce00287f285db001441a42e1913206a449542df91f6274416f87ef0106021c176881f257a1af434982e085db272c4c089d10112020c17686910e12233427c893525562662176c8fb05be1fbc170d2a713310b7e4c088cd05be20cc44442df85be207c4e588cd0c5a260216fc8cd13020b1404c834b01020214044808703363c3c7858f0d08e620f41bb82b3841e070a146d15321ae0e7489a428b88460a6a137c49325cd086695182b106660e0c1ca820a83570014415404380860a0409a80f5007e06ac5bc82190a8e37d45d94219850200fc0d58015173e2ed426591de835704d407a8015007e00942ba945f028e147c882925f043206ac00942198432213c3ba949c84330ac413786250ba506ae09a8025007e03d4a2f8147002a086400f80ab05220ea4a14851b09d607242f68533041e05ec23992c30356107427b82bc843304d400a80f5007e15d4012945f028e147c92f91050cea03ec2e785d91a1e509468b81abab0a00920a3c6070a0a1404281828b05c20a4401a40f5807e03d4167801529920a3400940f5802a004c3248043002a00fc6e085c31c1e13d49e6404385da004c00ac015008600fc14080f5171a0acc5c740f5807e009409a80f519d618b46bb40f5804a04d41598ced0c5a360a02bc0051845010e00a86190eae1b44021803f004a04d41408057172a238c65880611482050c1a88387013e08646cc4057826a0054012828100ae0bec5c9813528be009417d8757002a00fc0308caf147e04d4a2f8025007e01841bb879b05621b44021801505020e240a1908f06a20d4c1c382f321c609bc35989770dae42842a5838c80af04d4021801519e2326c44282de80870054012813505022e446c8862d19dd005600a8135004a010c02b82fb28be03d4664803f197a04d4012803f05160ac40a38cce81eb0a045b54015826a0094021805705f60a0400a8bd90356015c09a8197002a010c07a8155026a064ca2f8025065a4f643428233086906ae00a8135004a010c02b82fb28be0eec0d58e6887770a045ec41ab85624cec1c44015826a010c02b945f007e009414081ab002a0fac30c87570da20e2415883ba87d72ec403082b114aa0e0c10194ba802b) (q (ReplayFast.packedGroup 6 0x856309839104f61532104c27b1f52210a102c52d087507de27281f700020f440a741f7800a09c40f7c03d022503f60e884ab01fa07861c781a58db206920eecd23047e303a0dac233001f000491f40098012003a0d5c00910a106a60049220834b0024332419d80120c620c8d111013d06262b0861303120084498827b148a4ec420b88a283131584a03937b088645ba0bad15d050a459a02ed33329d1000e001805d1d45049e04b91ea823b390407c8b2a81872f0c1408e4080db0eec744405d9a7e030c02e806d23de004a036c0c300ba00140098c791d2a00fc000831300d9030e02e80050186021674a80850211030e02e801322fe3a7a02ec0c300ba2f841408e94821331e45f087cf1d29030e02e80c306263a7a061c0431d2901760a78233000a00569ec8c788007000c02e8015018e004a00ac00300ba030c00a8e891a76042470b8e93040e3a442dc83f90311042669d8e930152081c11982eb1d21005600980c30b7e005408e831319e246e48be903527ca08cc1e181091a3e0bc49a98d110f4e2b82084c5bf19e246e411988ab02121e9c013812b15c1042608481470a3d047669e80150b7e01b408493e5078604742df8e1905e2391208ec47b055a0e44a3481a70f2d04262df819080db11ec15482ad08fa0cac1c89469000a01b4932903527ca0f0c0848797112a0f4a084c373249903161898e8a80bb37ac00180c31d42368c06282331a82539c74b82b1040e090401b830d0b66042439d87330dce1d2c09385fb0c120172084c207006e16cc0548e1d229e4d5c1e18e49040a1482062c33929ce3a5c36587371f8600dc1038d4080db06ec0cb80468007030c0368deb1b4603140848ea117c6000c3bc41099b460424750856324e649fc97b929682132f8c001c29f1d42000c2aa40c597c6368c06280c31d2e08eca0694c50d961b1c01b86bb0dbe46a481b829f1d1e4f0c0fe8099166101b606280c300da537c00981750bb204246cd8315023a000498b411da9be366c0128ccb0bc619640a54109816a08cc08e80250ac649fc2f192f703960a7c084411d8c220cac1c8951908f61724183860d256204743c34175827a184493d832b072211ec23e8175016a1bfc08c951882eb0004a6f8d9b1d120c548be9037291e07f453d8b2b06e620f41528f34827b537c012813d1b36332c18a814b0b723a442d3936b0832544c132829f033a0e1c0ba92bd289618620cec6dd069d05d604995850fbe25dc8e681c526a24ca40da8b2a8297002418a94df12ce48fc05f90350c2e4c5c3f1823505f20e2c3ac876309561adc373903703e603f433286b5054e4af404981b503922caa09ec025016a158c81c877904664bdc717829f0b4e042625d923f0d7216e48d48d9c80db030c5d0806d17b6042400585b9000e2f741f2860f0bc6159a084c3d1016901b65c980c50212010c0048391065618442df8ba10c2e1d84396875f0c8e0c4418b80c3237208e411e823317b204f45ee81cf07862f7c160806d0702065c0a585db26c20e740fb8203105227dc03e83731f61052ea4385f91766133415d406d80122f6430b87610e5a1d7c39e87590d8e201c0618aab00da07f4aa9935326c20f541d58598827b4ed45ef41098b7e45f41d3839f001207442df8807262e1f8c17c84ab01fa199436c838f0696010a062cd41018634040628b7f29be34ea06ad2b51d4103166a080b51a7a091c2b1927f02ae0f9410e40c3800a31ec61c80c5184a030c18a8b59018e31cc021800501aa058a063c25301690316002800b0b7e16e40628c7318ea4a343078566818700140b1800518f6185c3ac86b718721f8c98b85d9184a031c639828116b2030c624803f01ab0c4c60840c389ba030a063c0b529ce1de4119842b16b10316002800b0b72178c63a40c3800a055205ec009062a515c8d79037059602fc07e84d5045d022606a81ee810f080c2718fa302950216000803e809b01341374083a7b23052040d3d9091101ae8a1814e806729240198a8280bf12949fa403380be29bc5468005027a14bc01984af10660ddc7a0405f897a4b7a019c9e7042641c2013c1bd25e500366298acf012e2d92004c0090eb20032004c009001b186416f4009800a003400486b70352020c04387f3257a2162006c00d00121a3419681a9000a0554157862d107d0036170800980d61adc19682df0106021c004800d0fee3d7c45c856304ba07ba006c00d001201ac19693d70466009c45c83ef0d5d009e0358009001a0cb416f8733010200fc181802707860fc41ee85ad06361a548a788c6804f4b54454400d8d8e0ce4004806b113200343fb82df0e0a0cb40408089010608cc02d8147285d003635b832d05be020c0438f5f035622e4119856303dd00263639401004e00240ee82df00d61adc0418087029e0032013c00903ba0b7c38286b70112020c04383c3004e053c0198f5f091a1ffa019c7050112020c246892a80131b1ca0080088023119c22485ce801301ac19681dd00120fc435783f10d6e020c043800da5aa25ac7af880a80130204035824f065a002401980310a06017c133846b0ade0f741e0843f0932168c22384208013077403586b7065a0204ab280090b5a0b040d482df0106021c01f8388801301ac16f95650102093c0ee868d065a0214044851b0a3e002415c80350022) (ReplayFast.packedGroup 6 0xce48e98233061a053c0a481dc808f011c27680b4808f02d412f8833008e3a4c722800110a5011e05a825f08f60ab441e883308fa065c19581bb24f60e4426887610e5a1d7c32387590002011c009828d1d3e0a96031937f04c20b3a146c0b504be20cc749426189c60f6212fcd4f04be13443af86470002093c6ad425f8002353c9f28d27079e346205ac099016a2e1c1408d4e816b134404c825f0ebe191c0008d5b19ee2e1c91f80af28ae08cc05a801284bf001460c4141800208a40a08c1084b71714001402b80560064aad82628497143c02b4229a47e30420bbcc2518ea0e945ac4141857e34ea09cd2f7067a1d742e28e5e81df185c3ac875f0d6e191c06dd23f01b32d5c0a0848880c7184406c802501ea018c07780db054a390206dc0d900c618643ac86c70c22036c07a80ef067208cc02d8d23081a3902077c0d901b612fc30880d9004a018c11782cf0c1e18041528e4701de16e42e292f71ba903be30c87610e5a1d7c32380ef0abe46bc0fe8bc303ce2c4a077c4e30005036e06c80630c32184416780f5004a183c300800518b2316c24485b901b6311c1528c5481b749c411440638c22036407a80250c1e00140bb825f0c321d7c3b086470e5a04e403192e102aa321c6148c4d290e474c7b187c301de176418683150a8e07cc647800304b62d72031c0d90c2203d409c860f04be18643ac86c702ee018c752809f0b72092c20680da80c7036430880f502724d4c12f86190eb205dc1468713004a4d54a4b800304c20a9c031840d15ad0a9e3ab86d120fa06e2130c60f025a103403d41b98ec21cb43e181f31ec6151c26e875f0c8e1d64363826123a60ce412591af061a08cc9e281b917050a3630c87590d8e092c70b840d1a29097e09c80d9000a184407a8e95098e10346a841778c22036407a81770c02001412f8489122209f636387130a1e490419c425f8c2200941528e9482ef184406c8025054a03d430781391d2216e406dc003084a036a09cc0d90c321d6438992f101b2184493f802481b304e40bb80d9054a097c6ae840d051504e60bb80d9054a399206cc60f006e03641678e231d6e04e44f98eaa827303641678eb50c0216141e182cc81b3097c0bb860f006e036413e82a7055e10340e681391d860a34715413987ae38d409c8eca854f183c01b82a7055f34746af89f31aa50a9e3078037000a1034153828d1c562efc1928b10854f3b0c5a7944110ad0a364f986c9168509f612f860f006e396c733827d298a2f3a13ece651a5607363008605051903661538e6524fe183c30882a71c22399c26e827d256a091c185860121fa05dc01b83ed055e110c22682690c52119406c81cc855f4ad4123830b055e11047968f5b0b2a3d3a157c4dd1ea909f6296827d0a3a11c2153c2a7055e0b36287871b0d9e179c12f42af854e143c38b870902ee180487e8d5d081a38d47658bfb169a1374ab642a782ee0f0c12f927f0c0216241198857169a10346ae41779cde392474782a70c1e00dc0018e1d09b210240bb85bb1d450a9e7508ea31c9239bc1538e970c1e00dc30092f70a5a147415742cb80062f8c6d18b3109c60c5439142af860a000a153c0c90005097e3078037000a3184244825f191a27cc629816318f60a963008603279218a44df4237846e143a12fc0050912183c300816318c2217c0aa8c1d054a4ad493f86ff25ee091c12c83c318a622bc96b84dd08be1ca463d85570a8e097a152cc6f006e14b428e83051889008e2db8022851b4acc31592b685170f5c8944287851640e2134c2690c750a16212800281730dac05c427189a21d6438980012712143c691426f8b723d6a134c6390b261644886410da7fa043212fc1a10ad90976ab2852c847f05545af8c91047e18643ac875f0e26191c12e8c5b0a1e0f0c357800704660d1c615425d99222d7c3c98c3f0b8a515c615423f807a32420dac23f1cee06d4129823f1cee4ad473f423f847e06d469883131cfd08fe0218036836b2f4c7408037000a31a4a6f8e77058a39ac9ec8233029e39fc698800518d2171c21383ef0d0d015e6c6823f1aea08d46c784d10ebe191c0008057036a362416794870bb233b41348d8a847f015c11f8d87036a243a127d1b90f924f9211fcd8f1b1a08d42688ced0ebe191c00093e50786360c0a28d8a80af08fc6c38d8d171e363ca6f8056847f06d46c4823503ee363a0dacd8f049e001461185d9047e361c6c58235036a053c22c8d82849f363c11f8d87049e08cc05a8d63284a3602127c2350002001491f8c22847f00146118d8d046a363ca6f8b8f1b160c4c67642359b1e08be11782351b0d08be1178d63047e363211ac235004a12a4676423580ae0094127803f1b0e08bc6b18d8d046a36242dd856304ba4c5c2ec93c91b050976012824f007e361c1178d631b1a08d46c485bb247e08cc3578b8f0c2e1d7c32382cd04ba138c167425d8ac610042fc85d920721de49728491235a402c2cb9032849f08bc6b18d8d046a36242dd86170eb21ccc6ba92391b0e00140a783d1184508d66c682351b0e08bc6b18d8f047f171401f83f51ae908d602b8d8f1b1a08bc6b185c50bed08be6c7822f1b1a2364012825f0466001406386ff04b2091c611923f0b72360c6c4823181e60ccc0ad422f9b1e010c6c3421d87c219020f1c1e3029d))))) (q (q (q (ReplayFast.packedGroup 6 0x13f415d402b884a006402380250082012c0049481256a01cca5283fd076a19441d8843706ea0db4133808509fa1274159803a80330024023802500960104039800523ba035c13181c3003200c41ba83df247a0aea00cc0090082012c8ee804700e6001406b8263004a158ca4080630d7e18bc1ca86250c1a14b49c7815128ba5152004c04b008e0104039802500c6001400482330056477400c856304b20144034803100de19d40e59039053e000c2ec80810b8a186c3ac875f0d6e191c9ad8d77247e46a45aa406f808e009493f801880d3018c02380250082001403980090056012c8ee80190ac60964028862f0c1a0a149634051903a18bc3ca40198096010400491dd008e01cc0028faf259e0292004c04b008e0104039948d008e053c02080a500e6012c031801d003e529432180190012194c90a826b06ed002601285690bc6002200cc013040a473c9378fa08013190c0e1801b003216a413c91c5053a0ddc135873502ba083c7888f391eba3b747938f0709460bbc07b81d50011012e037804b00a209640a74051809601040cd80a4809701bc00f801d0082064c0cb819b008e01cc012805107e6020c02583e7016602e4056883d072601a2056c01f07ce02cc02580ad238a02fc136835901870ddc14e40bf803a05f205cc0250bd6178c8e286a081070094028819300a7014ca63406981061742028c0ad0326065c0cd808d00a201a447b849f10121d0c087883d07260544041c609292901be0208193032e0234023802500c603ec0378083008e00940468041032e066c03180a5114649fc1b5837d0395029602380b8810701040cd8047004a020c05280b98172000c07a8c408173011c07a80031c8205bc70b40a5808e0104012808d032e03ec0c9806300df0f1408780a700dd0216053816104fe127431a810b052d01be0cb808d00de0ae41be80b90069020e046819701f6053c2c5806f07be0ae41bd86be80e70094036c2b100e60b948a4831f04a201b427f8091043101b6158807305ca09448a4831f011a01b2039c08b014a02ac10c806d832e064c105404180da011c07a804100e6009430c875f013e34543238d5104be474c079812c80db011c012806d010a442c9ac807301ea00140208063017e11d406193c301c6020c11982e502920294055890b021e0ffc01a86f508464eb414481d8810703d404140e3a21618c42e8845b0c0e0b8c37a93128187172c1558631073607ac0f240bf804a4d6400285410a7a065430385cf021e30549ec82330bd9021604f804701ea010430c87610e5a151c0398d151ec63542039c047008201b4012806308da1ea42eb86190ec21cb403985470a9e021405f85cf0ba6181c304808f02da02b41dc9338817f153c2a885eb01d213240469578810b11b40538245093a0f0c26684f30aae18cc9f582ce80e711b49ac89bf0d320d1428385eb021e029c122849d0ece13cc059404180da011c07a80250ac6556c2768073090211b43d485d72792109c867846f02ae46b437f85e90786086c110852d0c2a1d643b087130e5a143c167822f010a15041a29307260a05a407580a7093a48f4266865d0216157c2fa8679073a010487b40858ac64f2423685470aa2155c0b484cd014e1272039c04700da13b4012955b0ac6053c0ab84751146442c2a3814f046600149ec81550912477c26e8c0c80db01b4276808480db011c07a8d3b008e00942b1800500da018c0398221000e03cc1199323166a23e497b875d016b4f6411f4073813e186c3af8647008e01cc1178e470006515c5e14073808e00942b1806d00e6162c050c3c327d501ce002802504664c8c91f818102ee1222036c047004a018c00285eb00da01cc0428779056a038a042c04701ea34ea039c0e7233e0aac9bb80a126e61dfc1a680510de501b607380d3050a13f2023c047016a0e441898833017e01cc26887610e5a1d7c323800100c60014036808504c2000a039c4d10ec21cb43af86470eb20004031800500da030c084800326fe0bd41ec4053837e014c0399096817f011c23d82b9107a11f40cb927b0656018c05f814f082249fa05fc56308f60ae423e8197065606ec93d80630ab6104400880e9014e20240e440b5808e13443ac80b5017e079c2b181a903be162c1e192d683bf02d402380bf03ce00142b180010466055c0eec46d045106a66948057059e13443af864700022deca2b917f19f902fe05a84d10ebe191c0008005017e06a4694824f1a4506a600081dc817f02d400281a9017e30541408b52817f001405f8154835300049aa8301095d02fe0009386816b001405f8233016a4f6460640b5816a001405f8233013e011c000806305e204a411984d10ec21cb43af86470002001404084dd0f86521c1ec81f30bb20e5c3bc932305b60722094c001247e305205fc0b5008e053c002809f051a076c0948149061a0abc05f8d1b26963452094c0011a220bc469d40bf89a21d8c37387610e5a1d7c3238001055e346c6758c0d112e34542fd81df017e0e9c81a8239047a4f941e385ff09560be40e8812903510abe268875f0c8e00048e982f11aa10a3604f84d10ebe191c000828d054f34546a8825f23a50a3626887590e660004140935716f1097e5c18d51062a33d205ac04709a21d7c32387590d8e000400282cf1a3e22846948c0f1a1a) (ReplayFast.packedGroup 6 0x66214923e802300440078e64802300140b1828b001f0014007800b0022006407c81628033002400880230502003c01284d10eb21b1c399800b000a00640158b2d26ae4f943f38ab308fa11ec1548233161a0f0c1e6819f002605fc2164011801e002458d800f004a13443b186e7000a002402b82cf03fa0e841c383a70ec21cb43af873d0eb21b1c005801100c600647318e5d06564d842cd8265007a547c9158a6a8047003c004800500461c340b14023801e009426887630dce1d84396800900460b3c02b8e63163607f481b8bcb018e4ea46eb4023801e00240118b4b001e00140048023007a4d544f1800f004a0dcc0c24023801e0014011800b000a03e40894023a6a600f2007c0090022001401680470002134418987590ebe1d84323872d001e0a04011815509122d7c5ab89652702073c5aa800307860b42011c023001e0a0402384d10ebe191c0168313000200240089353179a2f240e7851500820f0c119814500b5008e0078281008e13443b0872d0ebe191c3ac8733005a0c4c1c88001001200440318aa915622ab455a82f1229e008c55383d9078602dc001400f808e13443b186e70ebe191c016831300020d2c004800f00220014037806b167a2ccc57987d716822abc040949f266240dc27484d70bba07440f0406f81421222035c31d26a6015c72c85ab178d011e004800f002200140358009026a011c002800f002200b430c87590d8e01bc0548251056208cc1b48769070e0ce41d68c8f257e30a2037c00f001204d400280110c321d8c373875f0c8e1d643898047098e00b403780a5012a2c5c03d8af3155e527c2ec850f027a0f0c0a240a5826a028664785a51851025604a9353045e40dc5e34095a6a607f4117408195e646bc557406f801e002409a8005002218643b186e70ec21cb43af8647098e004c31984e3051e157c0ae8c8f00de2cf457987d7017a2aba023c005001e00240088135008e0eb42448c4d00f3323c1db404780b608cc03c923e805b00240078011000a00b4023406b826a05541678ea916663a9409b9430808f011c035807980f64d4c292406b808e04d41914047826a3052016c009001e0014016805b0466011a016c005005a08cc007804680d300140008228805b13443b0872d0012003c01682cf00ae34a40348271078610c456f4069801e34ec020c069000500b60048005005a182c197847f0002304407c8ae0805b00b4303806b0082023482088aa80d713443b0872d000201ac21293eb0786000c846809e80d700042694041805a181c007801106e602ec1b2804108ae0a142c14041801e120400080e9008201e41b9815d111e0a6448181051f7a3e24115404186e600442c1402daad213443ac8713001e143c1e18511002200b41b9858301760d94212864523c6000a016c009001e00145338281079a23f40098003042e06ca007c563008213443ac8713001e00b4978858a805b00140048041000200b403585630466091c12981dd08dd01ae02d823304a648fc2448c09068e2d4a007c563283e0104002806b001e303a035c057008213443af86470eb21adc00080050626003c06c404180120014016801100820b3c11786190eb21d7c3b086470e5a02042b1806b181e4d4463b8adf277233f2040c6b70466094c69280da808300142b180110082088487e8233016a16e40404041814249fa016c02d0572002403185632832433c123805a805b00142b180632ab600440169273256a161c2c2922904660f0c1df862f0f2a23e430c87590e26092c287813901dd00b695a8233000a0044158802d0a5a4f64040826f047d00b6aad856300c610942c3878706661e54001401180c6004402085e3207200b48e7867c810b09640f1402d8302178c0168931251a4dec112856707da177c1298230810707f4028d2bf012a4f82020c01103ee0092008c0090022004c0208025001613443b0872d00a2020c59f806f800a002418e935300de015a041c00503dd014602080250022004c02880691cc50146020802509a21d64005801106c50106008801300820004268875900a24dfc1408069179a0c4c694406980ae0b3c26887610e5a1d7c32387590002002427182a50abe0e440fe8ade80a3010426887610e5a00440098009000a020c0288155191e01a2041c009000a0b3c02b8b1700df07f4034c55f09c6131a028c041001200440098971026e0144557831315c901460048af3166613443af864700020014a2b84c6808301440028009026a0044020801280a30014004813502aa323c0608c288083131c2e2861b0eb21b1c19c823300b61ea408e401180120044020804b8c321d843968005026a016c119808127b20554647813080834ed402040478a2a04a2020c0090022016c119800511e100ae0078162802300240028011004a13443ac86c700320cac10a40199832317419d4011884a1ea40014009808e0094020800905fa000c0238025084a006495a84250012012c0208047004a0044126813f049a09b42b49481007601a41de84fd072a1a9c2504011884a006402380250082012c004807300c600aca418069290200ec0088031066609540dd838506120e4c028832102a20a5c14a860700fe05c40914069814e20240e24051821e172c08a4011a90203ec1e285eb002100ee19891368023520407d8011010a)) (q (ReplayFast.packedGroup 6 0x161caad802f0a121e543c1811f061614fc92d862305350026004864f0016158c2c38015019e01c200ad2b5227a474430e877880170024327856324fe100400992b50466161caad802f00621c7c005853d0a7e442c086854502321874308862109ea174418582d71e560a6c15e8037036a118430c840b01e21d6425982f70d8e17840b286a3052606ac64a400ba9ce49fc00480312ab6158c2c3802f0e3e193c00992b50c46189c30f85d10b9e1db42a2922f1f7a529c06987e928120a1c4b68037168e01f456440098ac6161c95a955b08b2433c11287910c4626fa003c003000e549c2b1800b001243b42c392b5286a005429391cf0b4d0056aad862f02b5002e2b18587256a556c437846d0a4e50d43b68791007100262b192e32b09001e00185630b0e49fc95a955b07b60624a1a90fd0b4e1e440028443088a00242d1859f000e18bc1138fb7095d00263c8951326d616843178fbc800f1834336862f044e060a001c019000e005427680091b3e00640018007002a002401284d10ec61b9c3ac800b1d2646e411987a7270a386200ac009002a009c01e8bdf0032537c749403d802a002401e8019004a13443b186e70eb21adc6cf8bdf1a7a4cc48d4832b260100f601e8018804f002412b40159d3e002600c8005002a002474a80270212170c00140278012009c1898d3e804f002400a8e9500860062004c019002a0014004805d000a001c0368c1080130064023803f0f9e000c0038009004e01444068b7f0086134419582c10c2211f43ac81bb032e4e1421f8bb307e2014a028c00903b601b4148804309a20c0c3ac85ad0745011e01f80151a7600146398d9b0032001c0368bdb029601ac665403f84b60062013c01904b608cc0238233003200540028051004e134401f875e80a3001400a8c730032312400183cb263d00fe9c18c72804f006401f923f18e500560028019002a36840138c24808f48fc00c403d8466100c00740158032001c2768005000600242018233002a17141a3923f16b1005600c840304660052013c07d0005006600c80071d4201b46a04019800a31ec0138e9717c608ec00c8e1d1d46000c1e585c10b01009e013825301a9009e7508be31d46368c18a80191c3a000c26d84250ac63a3c27a83790e1e3cda00cc0071a8200645f1806d1d4100660018ea31d1e138c6d18005003231ec18a8027217a3a5a013c5c103fe526200cc005003200cc0018e4918f63a8c6d180871d1d00667248003084a001c751801903ce0d0474b40199d46000c724801901923a5a00ccd41000e02644c180270c4a188c00c40278ac6173c0ac87788033350400380990ac6000c0028e8f1d46368c5f1831509c6392463d87df007a17fc13e874a800f001c69f800719e200640038ae103fa000c0418d408033027c003c00700a2192a003c00500f2014400c8ccf1d463a34089802126a612a425d80471c8e2f843838007064e118c1e18e1b1b8a55b200cc00500f630946d18caf26a6008411a8027003101ee001807b19920204668408389c6456203dc003010601ec0108e971d1e17040fe84e324c60c3418a8be3040e090431e80368107001463d81550103171430b81fd09c6026a03dc00300fa01ec36f86c70bcd01f600785c5003101ee74781fd095240dc5f1407980a200145618af115aa2ca45978b31004a008425d874d09522aac00185c528ad01460288ea300a23a3c02883911d420d6c165406f8bb217f2028c05106263a7c03c806f1b3d01e6062805080df000c26887610e5a138c9e8855e80a3000c1c8800f09a21d843968001000a01bc6d08e8d165e04240fe887b0ab2157c74f8e1b0a8e1334028929f0dd61bdc23d406f800613443b0872d00de2e4c5ec93b9155501be001861109a21d84396875f0c8e000403582611b3101ae00184d10ec61b9c3af864700020d2c8d7949f206e4cc4a2b84ab09ce0be40e8838f12c6069202ecb59050231ca013c5c5004d011e00c80f91c8d009e193801280430d2c09a8021008e016c8268026808f00141a5813500422bcc474802518524d4c117951f148652dc6cd834919e9009e0028c2880430d2c010804700d6003c002802700ba04d4633858f002610842049167232a0ddc0bd8c8f21c9009e1a58135004a0084023806b001e48fc119805d004e39ec4ac8d2f01520d240a58bd0804f0d2c0078047004201ac02e8135004e2d04007804706960094010806b112a48fc11981350c2e1d5c368907d0ec61b9c3af86470b1e004c20f840922ce0ddc0ae80bd155e02a45724027801e225430b87590d8e163c9a480270026107c106406b801e00142c7834b026a16e42de801307c60eb403d951f00d62a4a023c00f00b608cc1a58005004204d4023923f189a032c03c81f4808f08cc2c793d907590086023834b004a01bc010958526d60d2c13a85a7000a04d48e7842500fa2b1c9ec823300b611b4001407da39e003c002818f02aa547caa5816b110a0dc4717406f869604d40028c87001e2cf431981b107c6547c547806b82d601f436a4047869604d401286170eb21b1c023923f0466016c035899f167a4d2400780271a9a0d24748406b8696009491f823300b6003c0b3805da96e0a3a023c34b000a04d45638c87004a020c0aa404181fe08042af403d8b76171401b402d8b661432011c05d02a9) (q (ReplayFast.packedGroup 6 0xac02180090002003c0398d4e8057000405740098052016c1198001001e001404f80b900d220dc0158611083500060148043058a000402d8253005e00c401c8009145d00e601780290002016c12980210086328a018c0290002016c1298043005e00f400788851a7500be02180290002016c1298021005e49ec43c402f80aa0ac401e800f000200a402d8253004209441218043031a21c4018847b040e1da4020802f15ae07e401c4055804a00a4000805b04660014015403d801e0004014805b0466001400a803d013600aa01ec00f000200a402d825304a2015401e8043000200a402d82531a750156014800100b6094c050403d87320fec96a4001801e008c0528001007a094c02a8043005214cc3bd821321d501560308055001e00f40528003112a3ff43c54061801e029401e8253046613443ac86c70672010c1634055801e02941b9803d04a608cc26887590d8e00a40028043011a022c3ee884b067e03344d7403d807a003c052802303b601841f883dd0c9a0154309827b00ce0ecc202807106e620e2038c00f004614cc033c00f014a015403083dd00460b74a8a4055801e01841f8802900aa0294000802300ce01c4187807e80e3003c0118421058a01c40078023014a000424082c5002600a40928fdb092e084c81f813b0491019e00780230052029421081db00c20fc41ee864d00aa00f416280670a6601c600780a50002008c0098481005205741b982bd092e08aa033c00f00460fc41ee83c3014a13443af86fd000200a4009804300ce472c03f843d06e605cc431856b21ba103c0d78611068602ec42790c506ce189c090406180520154007802300c2473c24c84b909f901860ed800f0a42003c05280010046004c2998373038e05d40b9851f0f2e09cc3a4403d801e549c2614029810a010c0148071001e02dc1ee83f100c2268c03d8bef1a9e1a0c121803c80f702140218029058a19ba024d10b000500a60078061002a1844007809500e2003c2408061002a00041168029058a02c4a2f83710a6605741b98049045500a60078061002a08b403880b707e202140029045005201ec05e402980e202140078061002a0004021808f0052022c409853108b618d416440bd845a05b4195857a816f007c0074085801e42f4038c00f00c2005405b861100e213b4201955b0ac6021412385ad016a18340ab864d010f11d400140718006018400780b700e2021c28f910528be005418186f5017a4b0c2a786230fda15741288148817b213c23987750fda0b9a038c00f00c2005405b8071276a010c268875f0dfa004c05785010a3e0f0c05c8e1f1d523a942348e70817313443af86470002010c15340b7816e000c0078061002a010c4198d4e816f003c2018005046601840158014816b0cac30640618086003c05a86f9016e353c00780b50df202dca2f802300c202f405c800f016a069c18184650046517c03080870c461e8c2ae832f110d02f600780b500861be469d80b7800602d43168833004902d605b80b5008634ec05b80b5001e221402180e081730ddc02181f11e0612bc6978143194502de05b800f28be040400140b78132028405ac005001e1e4c0128403046600aa057c0050281002626887610e5a1d7c3238001008602bc68a88b500123542059c34b000213443af87630c8e1b9ca4f91af206e4cc417c80fc815b067c1c140a7a2420ac429d40a580460052050c0431a9d026e00783130029002626e87e1001102562808002810f1404281860702be051a041c833000500f60a6834d055a00f43bf811101a100f61ee803c810354743cb407d88da000a03dc5d7000501e629e80028087010c00084d10eb21ccc00782ff000501ce28087990c22008c076846d137e410496f85330f0a4a3c0d183730c4e0d9a038c019001d01ae96f800280ab05fc02d4041826a0084659403f800601040198eab007e00146468b43025636cc9a38f671cb6140419d93bd0989010601f804080a314ac24740419d86015475580411c56014402ec4f500a7137478f8f3f02f63d52028c051110a000a028c051007e2d0a028ce5b000a323409b8db31d56010471593f71ece4794242818a808f3d9c09340419d56000c01f80550082008c0098ec309c6157c39586fb1d8239f43d480370c66117496a404180823b0427c8d52807f354c01f8ec08083011c0208b42808f06b402a8e5b000a323409b8ec317e236cc06e938b206d01066a98099007f01b45f88db300060bf47558e2b1d8600fc372872d278a07cc3e1403f833640dc0f981c2807b0fc415b4039870e4e82004cf63290e474c25a82ef001100be0108a20804f058c7658bfb231636f2011c3e3003f4b54001401d803a007c2b94015802a13d40138233000a004c9ec8489004617147ab4015802a118c0124027804a4ad400ac043002a32cc010800f0006101c67a4015802a004c669802716de3e9c66e4027804e01cc651402799a62b5c0fe808319b9005600a8005001e004c30c87630dce1d8439687590d8e00840d6802500322e0c6a8809f182a22d42e287bf1a2a000ca7b8203037100662038002802b003c012801300420b14001879901da101c0c8825f1eda3542005d42706ad00267b187c30082074c0ce40078006001c00484730bd240e2004c0092ab61bfc93f800907d2003c01b80630ac6) (ReplayFast.packedGroup 6 0x3b8c26e83150e1e03941508f368027000c00d800500f60214040807500fe034c0628315009603841d3809500d60344372851f037a000439680130abd006e00794e70002035c021809f007a006c03993b5006d01ce01c89f3006100e626e8095285a453c03b873908be1cb403c85471ec5006e00080d70086027c01e84dd003600dc0398031012a00e42ec942d1dad00e601c803700e600c404a800500c2027c82c8233007a137400480830b9e174c03c80e70ade0aac8d681ed019649dc07487ed05ce041c1344083812a117ca168077a6f2453a039c9f30079006e00080d7008600e404f803d0bc6183c2b49585233e01cc22f801b00620f3c457401b8012001404a860d066a046c00d8477031a03041bb90a28073027c01e80af005a178cac2898f26d6117c1328039003f0f0c1e7801f006100e601c84dd090e22bc38380310da602541a9942b018101ce07184fa80270f0c00980b100e20fbc9fb82ce80db0cdc02880a523b2015a034c0df01cd016603e84988097022409b807280930ddc10980bf21b1011e02c8049000208ec01e80030156011cab9940f1e25011e02c807b00d2025c055804b0116011c7718ee90b5e01aa024c06d009201a2036c08b009601ec02c81ad012e045c0238793016213d47764047835a0cdc00880bb008d0126001803c80771844423403582aa03542444019800a0192003d2b50001000e03680990032001c06e803b0092000c03e80e3084601dc0488035294a070c32182a1041e14bc0974077907a5672001c0dd0006039c313809c8093036c04380e6800f01b404c800727860ae441e95850d36006404180dd00fa021c0718513017200d403b81c3238a083c061403584aa00d43138048800f01b404c936b12620a0c003406d80da003a001c0dd000503be935801681c302040958072814703ac7a740a1a56a003a010c0ed004205540fe806101ea03bc01280a102c603c403e848901be038403c83150c0e036c2ea85cf060e0ae40878103014600d2077c02102aa07f40768025010250dc34986e501dd03d60aa80ed004a061c0b18489062a03c4040800d09ba02b60568f370e023b9a078c07d000503be81b848881db035c030401389c6004a075c4090025000e2a0800281cf150c00140e388e6000a070c19f0005037e0d0800281bb066c00140db8a0e000a06cd55b043d035e00780a7814e000a06ac4dd010102b632f80050042003403281fd06c24e5ca599000814f0ac40538241293a076c082862d015a0ba40878393082a03a2056c3950159029e0e680d52ad24484053847508a5035615886090ade412c1c281a10f15034e040807f018a0cec36394bf00f5034611d8a4f0dc240dc03d40cf800a0082066c06703fa0142065c54f0005018e301851900c503268a4800e807f06640014001800200fa006c001001900ce0008032818f000409940c580020a8a060c001044502fe0008152817b00040bc40bb80020b0a01bc001006d02e600081b6816f0004a2040b38002444a058c001065102be0008ff48157000434e40a580022452050c00110bd026e0008d36811f000467c408d800236aa045c0011b7d02260008e10810b00045df40818002314a03fc0011afd01ee0008e3680eb0004711407380022c42038c001167501a60008b4e80cf000455b4065800230c2030c0011839016e0008bce80b300045fe405580022faa028c0011739013e00088208097000475b404380023472020c001171100f60008d5e807300046544031800234aa017c00116e500ae0008afa80530004575402780022f5a012c00116c900860008ace803b000458f40118002399a007c0011b7a0054010832b07220e041048001004a00840078027002200541c8832b06fe0ab41c08611139a00a400181a108f20074438402980023b2c013803f005a00dc0108015065618448c186551ea1009e000800502c60054010839106560e040c3800f169a3ad40fe8027208e3992013c0030002009400a802107220cac1bf89cd055a12c4765802f0df20eba012c001001e2d3475a81fd000a058c750802707ae04ac0128028804300040028163001e00841458e6480430004002816319ca003c5a68eb500423a1433f80331d9600ac001802f800200540078b4d1d6a07f4821801309c61c8c032830d070e094c10e82e725aa013c3b8402b800200140b18e85001e2d3433f8ea10053000401f8ecb169a07f496f92d500ea0f0c009850b09c607a2010c001000a058c5fd8021004b00045fd800f169a07f400281631d423b2c013903702561b9402c92df00661cb40288e348043000401f823b281a3a843658737120a15fa00ac0011ab9003e0008d5d0006066c0e18001000a058c04c8ecb1d6a066c4e681f3080e4b3c24d8e65015638d445e934704ee00cc1b782a100a5002646780018002002400780890002002400783ef287e096404040098012000400a832b0052003c02d824704b249ec1c886110b5a5464306856510e9005600784f10029000601080090086000c01580011b5e0024010802b0086009475f4001801200840218003005600045f7402b801e1e640118348804b003c01080a50046004c0218fa7130a02ca010c02900b60084000800f000a000c30880de804300a402540098052003c0218009002a00943c98021194500260078009217a)))) (q (q (ReplayFast.packedGroup 4 0x56147ec8037078608da006c003000a0182005c07d2072158c2ea83070b16016424f932300060d52004c01b000a002c01e80610082027c047802f001207f401440098016023c04f800500c200f400d80410086137401781f3062a0024007800d0002158c0098f370e1e3cfa009c56309ea4ad437f8157009a00fc0e0400d811e00f404f84dd00820014030801f27aa03cc016400b8006006c002800b004a1224032800d02aa00d418a80ac8017004c001800f0036011c005808d00e2015418a802701de0ce2005c01b008e004c001800f09ba002c033802b0066000411d94c50aaa00dc14f93c280670c5400780a104660ce42aa86cb053e191c0378778805f003c81b86df0d8e0ce4013c233002f08ec003400b8026006c02384dd0006003c005804f00a203340c5805b012a005c01b80390002158c3c990ed042213d401d80530091005e04a8027001e183c2b480b5005e19fc019942b00b9002e00d80470026000c04b804b000208ec00b800b03f604ac8744047808e003a00bc097001e0c5400b89730d7a00b438591770915002e000823b012e022c03684dd012a50e40eb870707ee3bb4ab6800b09ea0f0c0de80628097004c04b80030036003c08b804b0116137477684f5117649fa025c00f0ac6000c00d81170026025c0fe80471dd2) (ReplayFast.packedGroup 3 0x2940158057001e002402893f70786002c000823b23750036003800f014e023a003c00f001200340018005002601f40149585006e001c19c8fdf0d9a000438c80d925e2002a003c00900fa561401b8029046602a403394c5000d004e00286c9001b00140078031001a08cc00480a9002e016a006c00d000a000c00e83390d8e1b7ca1182ce801b00c4002800f061a0c5402d8241040e12a411980371fbe0002002c003019e0064002800301da00840128547062a00342948154801b00140fe81548007000c006803d0026003c07980090f6e010401b94c5000245fc21c809b0a5a028a009c0090062079c000801500fa)) (q (ReplayFast.packedGroup 2 0xb6400140058002025400480010046003ca408895279618bc0b6807d00d1000e03e809500f1000600280450002000c00280b31ece00f405e80c7061a024c0644001800a0114007800700020cdc00280b7000602cc8dd8010800f000c00280b3002246ec00180050166017c0084005800e003400283370006) (q (ReplayFast.packedGroup 1 0x24001800107de002c00740038002002401180050c66108401b8003013603ac7a8400580060004004802302ce0052001c00900020014007860100fa) (ReplayFast.packedGroup 0 0x400180230011000e0018005000200244be955709624974129825c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33176 : (runProg 6 (evenMask 217) (s33176,get4 s33176 0) p33176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h74 h84 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4213,Z6941,(R u1 Z4 1)⟩,⟨Z776,(R Z4781 u120 120),Z776,Z776⟩,⟨Z1764,(R Z5314 u96 96),Z1764,Z1764⟩,⟨(R u121 Z2955 121),(R Z5700 u124 124),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,(R Z4355 u53 53),Z7195,Z194⟩,⟨(R u84 Z997 84),(R (R Z4880 u45 45) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R (R Z5399 u53 53) u112 112),Z1924,Z1924⟩,⟨Z3437,(R (R Z5808 u107 107) u120 120),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z361 71),Z4474,(R (R Z7562 u44 44) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z4996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R (R Z5524 u29 29) u45 45),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3663,(R u61 Z6191 61),Z3663,Z3663⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4643 u45 45) u124 124),Z7800,(R Z595 u74 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5228 u29 29) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5608 u96 96) u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R Z3967 u124 124),(R Z6754 u28 28),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4248 u124 124),(R Z6982 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z4807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z5341 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R (R Z5734 u53 53) u112 112),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z285,(R Z4384 u29 29),(R Z7254 u28 28),Z285⟩,⟨(R Z1044 u29 29),(R (R Z4901 u120 120) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5423 u29 29) u45 45),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3491,(R (R (R Z5833 u45 45) u53 53) u124 124),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),Z4515,(R Z7641 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5023 u107 107),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z5544 u29 29) u112 112),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3719,(R u61 (R Z6335 u44 44) 61),Z3719,Z3719⟩⟩,⟨⟨Z644,(R Z4678 u53 53),(R Z7848 u116 116),Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5250 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R (R Z5629 u45 45) u96 96) u120 120),Z2655,Z2655⟩,⟨(R Z4021 u112 112),Z6813,(R Z4021 u112 112),(R Z4021 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4285 u112 112),(R Z7038 u74 74),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z4831 u96 96) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1845,(R Z5359 u53 53),Z1845,Z1845⟩,⟨Z3327,(R Z5762 u45 45),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4407 u29 29) u53 53),(R Z7355 u28 28),(R u7 Z306 7)⟩,⟨Z1074,Z4942,Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z5466 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3545,(R (R Z5858 u53 53) u124 124),Z3545,Z3545⟩⟩,⟨⟨Z500,Z4570,Z7713,Z500⟩,⟨Z1316,(R Z5044 u120 120),Z1316,Z1316⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5564 u29 29) u45 45) u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3799,(R u61 (R (R Z6555 u28 28) u44 44) 61),Z3799,Z3799⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4704 u124 124),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1706,(R Z5268 u107 107),Z1706,Z1706⟩,⟨Z2678,Z5653,Z2678,Z2678⟩,⟨(R Z4067 u29 29),Z6856,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4313 u29 29),(R (R Z7080 u74 74) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z4856 u120 120),Z910,Z910⟩,⟨(R Z1893 u45 45),(R Z5380 u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3385,(R Z5781 u124 124),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4442 u96 96) u112 112),Z7461,(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),(R (R Z4971 u29 29) u45 45),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2046,(R Z5500 u120 120),Z2046,Z2046⟩,⟨Z3616,(R (R u61 Z6031 61) u74 74),Z3616,Z3616⟩⟩,⟨⟨Z548,(R (R Z4614 u107 107) u124 124),(R Z7749 u28 28),Z548⟩,⟨Z1381,(R Z5204 u53 53),Z1381,Z1381⟩,⟨(R u121 Z2535 121),(R Z5587 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3863,Z6719,Z3863,Z3863⟩⟩,⟨⟨(R u71 Z733 71),Z4746,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R (R Z5289 u45 45) u120 120),Z1746,Z1746⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z5680 u45 45) u112 112),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨Z4103,(R (R Z6891 u28 28) u74 74),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4222 u45 45),(R Z6957 u116 116),(R u1 Z12 1)⟩,⟨Z780,Z4787,Z780,Z780⟩,⟨Z1773,(R (R Z5327 u29 29) u96 96),Z1773,Z1773⟩,⟨(R u121 Z2962 121),(R Z5710 u112 112),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4363 u124 124),(R Z7217 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4885 u53 53) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1947 u54 54),(R Z5404 u53 53),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3445,(R (R Z5817 u45 45) u112 112),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z365 71),(R Z4483 u45 45),(R Z7596 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5005 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R (R Z5529 u29 29) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3675,(R (R u61 Z6227 61) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z620 u29 29),(R Z4651 u112 112),(R (R Z7813 u44 44) u116 116),(R Z620 u29 29)⟩,⟨Z1558,(R (R Z5233 u29 29) u124 124),Z1558,Z1558⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5612 u96 96),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3985,Z6761,Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4262 u96 96),(R Z6995 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z4817 u29 29) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5346 u96 96),Z1821,Z1821⟩,⟨(R u127 Z3254 127),(R Z5740 u120 120),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z289,(R (R Z4391 u29 29) u45 45),Z7273,Z289⟩,⟨Z1051,Z4927,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R (R Z5429 u29 29) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3503,(R (R Z5840 u112 112) u120 120),Z3503,Z3503⟩⟩,⟨⟨Z450,Z4530,Z7667,Z450⟩,⟨(R u121 Z1271 121),(R (R Z5029 u45 45) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R Z5548 u29 29) u120 120),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3759,(R u61 Z6407 61),Z3759,Z3759⟩⟩,⟨⟨Z650,(R Z4683 u120 120),Z650,Z650⟩,⟨Z1659,(R Z5254 u53 53),Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R (R (R Z5635 u96 96) u112 112) u120 120),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4030,(R Z6829 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,(R Z7046 u74 74),(R u65 Z62 65)⟩,⟨Z895,(R (R Z4836 u96 96) u124 124),Z895,Z895⟩,⟨Z1851,(R Z5365 u45 45),Z1851,Z1851⟩,⟨Z3337,(R (R Z5766 u45 45) u124 124),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4412 u29 29) u120 120),Z7380,(R u7 Z316 7)⟩,⟨Z1079,Z4947,Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R Z5481 u45 45) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3566,(R (R Z5866 u120 120) u124 124),Z3566,Z3566⟩⟩,⟨⟨Z514,(R Z4576 u53 53),(R Z7723 u44 44),Z514⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5049 u124 124),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2406,(R (R (R Z5569 u29 29) u112 112) u120 120),Z2406,Z2406⟩,⟨Z3825,(R (R u61 Z6595 61) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4714 u53 53) u124 124),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨Z2758,Z5657,Z2758,Z2758⟩,⟨Z4074,Z6864,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4318 u96 96),(R (R (R Z7135 u28 28) u74 74) u116 116),(R Z162 u20 20)⟩,⟨Z932,Z4863,Z932,Z932⟩,⟨Z1902,(R Z5385 u107 107),Z1902,Z1902⟩,⟨Z3412,(R (R (R Z5789 u45 45) u107 107) u112 112),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z333 71),(R Z4448 u96 96),(R Z7481 u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z4976 u29 29) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,(R (R Z5509 u29 29) u96 96),Z2050,Z2050⟩,⟨Z3620,(R u61 (R Z6063 u28 28) 61),Z3620,Z3620⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4626 u45 45),(R Z7753 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨(R u121 Z2544 121),(R (R Z5591 u96 96) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3875,(R Z6737 u74 74),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z742 71),Z4768,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R Z5295 u112 112) u120 120),Z1752,Z1752⟩,⟨(R u127 Z2865 127),(R (R Z5684 u45 45) u120 120),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4110 u120 120),(R Z6907 u28 28),(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R Z6972 u28 28),(R u1 Z16 1)⟩,⟨(R Z805 u96 96),(R Z4792 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1788,(R (R Z5332 u29 29) u45 45),Z1788,Z1788⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z5715 u124 124),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4374 u29 29),(R Z7238 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4890 u53 53),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1951,(R Z5409 u120 120),Z1951,Z1951⟩,⟨Z3455,(R Z5823 u45 45),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z370 71),Z4495,Z7615,(R u71 Z370 71)⟩,⟨Z1191,(R Z5010 u124 124),Z1191,Z1191⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R Z5534 u29 29) u45 45),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3696,(R u61 (R Z6279 u44 44) 61),Z3696,Z3696⟩⟩,⟨⟨Z626,(R (R Z4659 u53 53) u112 112),Z7826,Z626⟩,⟨(R u127 Z1592 127),(R (R Z5238 u96 96) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2619,(R (R (R Z5617 u45 45) u96 96) u107 107),Z2619,Z2619⟩,⟨(R Z3994 u29 29),Z6782,(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4271,(R Z7005 u44 44),(R u65 Z32 65)⟩,⟨Z859,(R Z4821 u29 29),Z859,Z859⟩,⟨Z1828,(R (R Z5350 u96 96) u124 124),Z1828,Z1828⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z5745 u124 124),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z293,(R (R Z4395 u29 29) u112 112),(R Z7283 u44 44),Z293⟩,⟨Z1058,Z4932,Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R (R Z5436 u96 96) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3521,(R (R Z5845 u112 112) u124 124),Z3521,Z3521⟩⟩,⟨⟨Z455,(R Z4542 u120 120),(R Z7689 u28 28),Z455⟩,⟨(R u121 Z1279 121),(R (R Z5034 u45 45) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5554 u29 29) u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3764,(R u61 (R Z6455 u28 28) 61),Z3764,Z3764⟩⟩,⟨⟨Z654,(R Z4695 u53 53),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5259 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z5640 u96 96) u120 120),Z2665,Z2665⟩,⟨(R Z4042 u124 124),(R Z6839 u28 28),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4299 u53 53),(R (R Z7058 u28 28) u74 74),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R Z4845 u53 53),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1862,(R Z5370 u120 120),Z1862,Z1862⟩,⟨Z3353,(R (R Z5771 u112 112) u120 120),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),(R Z4422 u96 96),Z7437,(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4952 u29 29),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2033,(R (R Z5486 u45 45) u124 124),Z2033,Z2033⟩,⟨Z3572,(R u61 Z5971 61),Z3572,Z3572⟩⟩,⟨⟨Z525,(R (R Z4590 u45 45) u107 107),(R Z7734 u28 28),Z525⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5193,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u127 Z2443 127),(R (R Z5574 u29 29) u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3830,(R (R u61 Z6647 61) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4723 u120 120) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,(R Z5279 u107 107),Z1731,Z1731⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5665 u112 112),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4086 u107 107),Z6869,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4334 u107 107),(R (R Z7165 u74 74) u116 116),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4868 u45 45) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1909,(R (R Z5390 u45 45) u112 112),Z1909,Z1909⟩,⟨Z3418,(R (R Z5796 u107 107) u112 112),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4454 u53 53) u96 96),(R Z7518 u44 44),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z4983 u45 45) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R (R (R Z5513 u29 29) u45 45) u96 96),Z2057,Z2057⟩,⟨Z3645,(R u61 Z6091 61),Z3645,Z3645⟩⟩,⟨⟨Z580,(R Z4631 u45 45),(R Z7767 u28 28),Z580⟩,⟨Z1423,(R Z5218 u53 53),Z1423,Z1423⟩,⟨(R u121 Z2551 121),(R (R Z5595 u96 96) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z3919 u29 29),(R (R Z6744 u44 44) u74 74),(R Z3919 u29 29),(R Z3919 u29 29)⟩⟩,⟨⟨(R u71 Z749 71),Z4773,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5301 u124 124),Z1756,Z1756⟩,⟨Z2884,(R (R Z5689 u53 53) u112 112),Z2884,Z2884⟩,⟨Z4190,Z6924,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u53 53),Z6977,(R u65 Z20 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4796 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1797,(R (R Z5336 u29 29) u53 53),Z1797,Z1797⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z5728 u45 45) u53 53),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z268,(R Z4379 u29 29),(R Z7249 u28 28),Z268⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4895 u120 120),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5415 u120 120) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3469,(R (R Z5828 u45 45) u53 53),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u124 124),Z7626,(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5016,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5538 u29 29) u53 53),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3713,(R u61 (R Z6311 u28 28) 61),Z3713,Z3713⟩⟩,⟨⟨Z632,(R (R Z4667 u112 112) u124 124),(R Z7835 u116 116),Z632⟩,⟨(R u127 Z1598 127),(R (R Z5243 u53 53) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R (R Z5625 u45 45) u96 96) u112 112),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z4012,(R Z6789 u44 44),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4278 u107 107),(R Z7023 u44 44),(R u1 Z37 1)⟩,⟨Z873,(R Z4826 u96 96),Z873,Z873⟩,⟨Z1837,(R Z5355 u45 45),Z1837,Z1837⟩,⟨Z3321,(R Z5756 u107 107),Z3321,Z3321⟩⟩,⟨⟨Z297,(R Z4399 u29 29),(R Z7297 u28 28),Z297⟩,⟨Z1067,Z4937,Z1067,Z1067⟩,⟨(R u71 Z2010 71),(R Z5450 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3530,(R Z5853 u53 53),Z3530,Z3530⟩⟩,⟨⟨Z460,(R Z4559 u45 45),(R (R Z7693 u28 28) u44 44),Z460⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5039 u112 112) u120 120),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R (R Z5559 u29 29) u45 45) u112 112),Z2336,Z2336⟩,⟨Z3782,(R u61 (R Z6519 u44 44) 61),Z3782,Z3782⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4699 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R Z5645 u96 96) u124 124),Z2671,Z2671⟩,⟨Z4059,(R (R Z6846 u28 28) u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4303 u120 120),(R (R Z7072 u28 28) u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4852 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1868 u116 116),Z5376,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3373,(R Z5776 u120 120),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),(R Z4432 u96 96),(R Z7448 u28 28),(R u71 Z325 71)⟩,⟨Z1105,(R Z4962 u53 53),Z1105,Z1105⟩,⟨Z2041,Z5494,Z2041,Z2041⟩,⟨Z3611,(R u61 Z6007 61),Z3611,Z3611⟩⟩,⟨⟨(R Z544 u107 107),(R Z4600 u107 107),(R Z7740 u28 28),(R Z544 u107 107)⟩,⟨Z1373,(R Z5200 u45 45),Z1373,Z1373⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5579 u29 29) u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3859,(R u61 (R Z6691 u44 44) 61),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z722 7),(R Z4737 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R (R Z5285 u45 45) u112 112),Z1740,Z1740⟩,⟨Z2825,(R Z5669 u120 120),Z2825,Z2825⟩,⟨Z4098,(R Z6878 u44 44),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4348,Z7189,(R u84 Z184 84)⟩,⟨(R u84 Z950 84),(R (R Z4874 u107 107) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1920,(R (R Z5394 u45 45) u120 120),Z1920,Z1920⟩,⟨Z3427,(R (R Z5803 u53 53) u107 107),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4462 u96 96) u124 124),Z7547,(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z4988 u96 96) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R (R (R Z5519 u29 29) u96 96) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3653,(R (R u61 Z6135 61) u74 74),Z3653,Z3653⟩⟩,⟨⟨Z590,(R (R Z4638 u45 45) u120 120),(R Z7778 u44 44),Z590⟩,⟨Z1484,(R Z5224 u29 29),Z1484,Z1484⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z5602 u96 96),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,⟨(R Z3943 u45 45),Z6750,(R Z3943 u45 45),(R Z3943 u45 45)⟩⟩,⟨⟨Z770,(R Z4777 u112 112),Z770,Z770⟩,⟨Z1760,(R (R Z5307 u53 53) u120 120),Z1760,Z1760⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5695 u120 120),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4202 u96 96),Z6934,(R Z4202 u96 96),(R Z4202 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4215,(R Z6942 u44 44),(R u1 Z5 1)⟩,⟨Z777,(R Z4782 u124 124),Z777,Z777⟩,⟨Z1765,(R Z5319 u45 45),Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R (R Z5702 u53 53) u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4356 u53 53),(R Z7198 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4881 u45 45) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R (R Z5400 u112 112) u120 120),Z1925,Z1925⟩,⟨Z3439,(R (R (R Z5811 u53 53) u107 107) u120 120),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R Z7584 u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z4997,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5525 u29 29) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3665,(R u61 (R Z6195 u28 28) 61),Z3665,Z3665⟩⟩,⟨⟨(R Z596 u74 74),(R (R Z4644 u45 45) u124 124),(R Z7801 u116 116),(R Z596 u74 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5229 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2596,(R (R Z5609 u45 45) u96 96),Z2596,Z2596⟩,⟨Z3974,Z6757,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4254,(R Z6988 u44 44),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4814 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5342 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R Z5736 u112 112) u124 124),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z286,(R (R Z4386 u29 29) u107 107),(R (R Z7255 u28 28) u116 116),Z286⟩,⟨(R Z1046 u53 53),Z4921,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z5425 u29 29),Z1977,Z1977⟩,⟨Z3495,(R (R (R Z5835 u45 45) u120 120) u124 124),Z3495,Z3495⟩⟩,⟨⟨(R Z436 u74 74),(R Z4518 u107 107),(R Z7645 u28 28),(R Z436 u74 74)⟩,⟨(R u121 Z1265 121),(R Z5024 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z5545 u29 29),Z2207,Z2207⟩,⟨Z3722,(R (R u61 Z6343 61) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z646,(R Z4680 u53 53),(R (R Z7851 u44 44) u116 116),Z646⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5251 u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2656,(R (R (R Z5630 u45 45) u96 96) u124 124),Z2656,Z2656⟩,⟨(R Z4022 u112 112),(R Z6816 u116 116),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u112 112),(R Z7040 u74 74),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R Z4832 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1846,(R Z5360 u120 120),Z1846,Z1846⟩,⟨Z3328,(R Z5763 u45 45),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4408 u29 29) u53 53),(R Z7356 u28 28),(R u7 Z308 7)⟩,⟨Z1075,(R Z4944 u45 45),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z5469 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3547,(R (R Z5860 u120 120) u124 124),Z3547,Z3547⟩⟩,⟨⟨Z503,Z4571,Z7715,Z503⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5045 u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5566 u29 29) u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3821,(R u61 (R Z6559 u28 28) 61),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4710 u53 53) u120 120),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1712,(R Z5269 u45 45),Z1712,Z1712⟩,⟨Z2680,(R Z5654 u107 107),Z2680,Z2680⟩,⟨(R Z4068 u29 29),Z6858,(R Z4068 u29 29),(R Z4068 u29 29)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4314 u29 29),(R (R Z7103 u44 44) u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R Z4857 u124 124),Z915,Z915⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R Z5382 u45 45) u107 107),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z3386,(R (R Z5783 u53 53) u120 120),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4444 u96 96) u112 112),Z7471,(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4972 u29 29) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2047,(R (R Z5503 u53 53) u120 120),Z2047,Z2047⟩,⟨Z3617,(R u61 Z6043 61),Z3617,Z3617⟩⟩,⟨⟨Z551,(R (R Z4621 u45 45) u112 112),(R (R Z7750 u28 28) u44 44),Z551⟩,⟨Z1388,(R Z5205 u120 120),Z1388,Z1388⟩,⟨(R u121 Z2538 121),(R Z5588 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3864,Z6726,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z736 71),(R Z4747 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,(R (R Z5290 u45 45) u124 124),Z1749,Z1749⟩,⟨(R u127 Z2862 127),(R Z5681 u45 45),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z4106 u53 53),(R (R Z6897 u44 44) u74 74),(R Z4106 u53 53),(R Z4106 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4223 u45 45),Z6966,(R u1 Z13 1)⟩,⟨Z783,Z4788,Z783,Z783⟩,⟨Z1779,(R Z5328 u29 29),Z1779,Z1779⟩,⟨(R u121 Z2963 121),Z5711,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4370 u29 29) u96 96),(R Z7223 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4886 u112 112) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5405 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3446,(R (R (R Z5819 u45 45) u53 53) u112 112),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),(R Z4486 u112 112),Z7607,(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),(R (R Z5530 u29 29) u124 124),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3677,(R u61 Z6247 61),Z3677,Z3677⟩⟩,⟨⟨(R Z621 u45 45),(R Z4654 u112 112),(R Z7821 u116 116),(R Z621 u45 45)⟩,⟨Z1559,(R Z5235 u96 96),Z1559,Z1559⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5613 u53 53) u96 96),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3986,(R Z6762 u116 116),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4263 u96 96),(R Z6996 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4818 u29 29) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5347 u96 96),Z1822,Z1822⟩,⟨(R u127 Z3255 127),(R Z5741 u124 124),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z290,(R (R Z4392 u29 29) u45 45),(R Z7274 u44 44),Z290⟩,⟨Z1053,(R Z4929 u45 45),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5431 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3505,(R (R Z5841 u112 112) u124 124),Z3505,Z3505⟩⟩,⟨⟨Z452,Z4531,Z7668,Z452⟩,⟨(R u121 Z1274 121),(R Z5030 u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2283,(R (R Z5549 u29 29) u124 124),Z2283,Z2283⟩,⟨Z3760,(R u61 (R Z6411 u28 28) 61),Z3760,Z3760⟩⟩,⟨⟨Z651,(R Z4684 u120 120),Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z5255 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4037 u120 120),Z6834,(R Z4037 u120 120),(R Z4037 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4292,(R (R Z7049 u44 44) u74 74),(R u65 Z65 65)⟩,⟨Z897,Z4839,Z897,Z897⟩,⟨Z1853,(R Z5366 u112 112),Z1853,Z1853⟩,⟨Z3339,(R Z5768 u112 112),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4414 u29 29) u124 124),(R Z7381 u116 116),(R u7 Z317 7)⟩,⟨Z1082,(R Z4948 u53 53),Z1082,Z1082⟩,⟨Z2024,(R Z5482 u45 45),Z2024,Z2024⟩,⟨Z3568,(R (R (R Z5869 u53 53) u120 120) u124 124),Z3568,Z3568⟩⟩,⟨⟨Z515,(R Z4578 u120 120),(R Z7725 u116 116),Z515⟩,⟨Z1341,(R (R Z5051 u53 53) u120 120),Z1341,Z1341⟩,⟨Z2408,(R (R (R Z5570 u29 29) u112 112) u124 124),Z2408,Z2408⟩,⟨Z3827,(R u61 (R Z6615 u44 44) 61),Z3827,Z3827⟩⟩,⟨⟨Z705,(R (R Z4715 u53 53) u124 124),Z705,Z705⟩,⟨Z1724,(R Z5273 u53 53),Z1724,Z1724⟩,⟨Z2761,Z5658,Z2761,Z2761⟩,⟨Z4079,(R Z6865 u44 44),Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z163,Z4322,(R Z7153 u74 74),Z163⟩,⟨Z935,(R Z4864 u53 53),Z935,Z935⟩,⟨Z1903,(R (R Z5386 u53 53) u107 107),Z1903,Z1903⟩,⟨Z3413,(R (R Z5791 u45 45) u107 107),Z3413,Z3413⟩⟩,⟨⟨Z334,(R Z4450 u96 96),(R (R Z7484 u44 44) u116 116),Z334⟩,⟨(R u7 Z1135 7),(R (R Z4977 u29 29) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5510 u29 29) u96 96),Z2052,Z2052⟩,⟨Z3632,(R u61 Z6071 61),Z3632,Z3632⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4627 u45 45),(R (R Z7755 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1392,(R Z5214 u45 45),Z1392,Z1392⟩,⟨(R u121 Z2547 121),(R Z5592 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3881,(R (R Z6738 u28 28) u74 74),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z745 71),Z4769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R (R Z5296 u112 112) u124 124),Z1753,Z1753⟩,⟨(R u127 Z2866 127),(R (R Z5685 u45 45) u124 124),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4111 u120 120),(R Z6913 u44 44),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4232,Z6973,(R u1 Z17 1)⟩,⟨(R (R Z807 u96 96) u112 112),Z4793,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1791,(R (R Z5333 u29 29) u112 112),Z1791,Z1791⟩,⟨(R u121 Z3059 121),(R (R Z5721 u53 53) u107 107),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z247,(R Z4375 u29 29),(R Z7244 u44 44),Z247⟩,⟨(R u84 Z1017 84),(R Z4891 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1954,(R Z5410 u124 124),Z1954,Z1954⟩,⟨Z3456,(R (R Z5824 u45 45) u53 53),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u53 53),(R Z7616 u116 116),(R u1 Z389 1)⟩,⟨Z1196,(R Z5013 u45 45),Z1196,Z1196⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z5535 u29 29) u112 112),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3708,(R u61 Z6295 61),Z3708,Z3708⟩⟩,⟨⟨Z628,(R (R Z4660 u53 53) u112 112),(R Z7827 u44 44),Z628⟩,⟨(R u127 Z1594 127),(R (R Z5239 u45 45) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2620,(R (R Z5619 u96 96) u107 107),Z2620,Z2620⟩,⟨(R Z3998 u96 96),(R Z6783 u28 28),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4274,Z7017,(R u65 Z33 65)⟩,⟨Z864,(R (R Z4822 u29 29) u53 53),Z864,Z864⟩,⟨Z1830,Z5352,Z1830,Z1830⟩,⟨Z3317,(R (R Z5747 u53 53) u120 120),Z3317,Z3317⟩⟩,⟨⟨Z294,(R (R Z4396 u29 29) u112 112),(R Z7285 u116 116),Z294⟩,⟨Z1060,(R Z4933 u53 53),Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z5437 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3522,(R (R (R Z5847 u53 53) u112 112) u120 120),Z3522,Z3522⟩⟩,⟨⟨Z456,(R Z4546 u124 124),(R Z7690 u28 28),Z456⟩,⟨(R u121 Z1280 121),(R Z5036 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z5555 u29 29) u53 53) u107 107),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3776,(R u61 Z6471 61),Z3776,Z3776⟩⟩,⟨⟨Z657,(R Z4696 u53 53),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5260 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R (R Z5641 u96 96) u124 124),Z2667,Z2667⟩,⟨(R Z4044 u124 124),(R Z6841 u28 28),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4300 u53 53),(R (R Z7064 u44 44) u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z903 84),(R Z4847 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1865 u116 116),(R Z5371 u124 124),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z3355,(R (R Z5772 u112 112) u124 124),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R Z4426 u96 96),(R Z7440 u44 44),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4956,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2035,(R Z5488 u112 112),Z2035,Z2035⟩,⟨Z3575,(R u61 Z5983 61),Z3575,Z3575⟩⟩,⟨⟨Z540,(R (R Z4594 u107 107) u112 112),(R Z7735 u28 28),Z540⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5194 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5575 u29 29) u124 124),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3832,(R (R u61 Z6667 61) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4724 u120 120) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R Z5280 u107 107),Z1732,Z1732⟩,⟨(R (R Z2769 u118 118) u125 125),Z5666,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4091 u45 45),(R Z6874 u44 44),(R Z4091 u45 45),(R Z4091 u45 45)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4338 u45 45),(R (R (R Z7168 u44 44) u74 74) u116 116),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R (R Z4869 u107 107) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1911,(R Z5391 u45 45),Z1911,Z1911⟩,⟨Z3422,(R (R (R Z5798 u53 53) u107 107) u112 112),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4455 u53 53) u96 96),(R Z7520 u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z4985 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R (R (R Z5514 u29 29) u96 96) u112 112),Z2069,Z2069⟩,⟨Z3647,(R (R u61 Z6095 61) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z581,(R (R Z4634 u45 45) u53 53),(R (R Z7768 u28 28) u116 116),Z581⟩,⟨(R u84 Z1428 84),(R Z5220 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2556,(R (R Z5596 u96 96) u124 124),Z2556,Z2556⟩,⟨(R Z3923 u96 96),(R Z6745 u74 74),(R Z3923 u96 96),(R Z3923 u96 96)⟩⟩,⟨⟨Z758,Z4774,Z758,Z758⟩,⟨Z1757,(R Z5303 u53 53),Z1757,Z1757⟩,⟨Z2885,(R (R Z5691 u112 112) u124 124),Z2885,Z2885⟩,⟨Z4191,Z6925,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4244 u120 120),(R Z6978 u44 44),(R u65 Z21 65)⟩,⟨Z811,(R Z4797 u124 124),Z811,Z811⟩,⟨(R Z1813 u107 107),(R (R Z5337 u29 29) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5729 u45 45) u120 120),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z269,(R Z4381 u29 29),(R Z7250 u28 28),Z269⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4896 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1973 u118 118),(R (R Z5418 u29 29) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3470,(R (R Z5829 u45 45) u120 120),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),(R Z4506 u124 124),(R (R Z7628 u44 44) u116 116),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R Z5017 u53 53),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z5539 u29 29) u120 120),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨Z3715,(R u61 Z6315 61),Z3715,Z3715⟩⟩,⟨⟨Z635,Z4674,(R (R Z7838 u44 44) u116 116),Z635⟩,⟨(R Z1600 u96 96),(R (R Z5244 u96 96) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2635 u49 49) u59 59),(R (R Z5626 u45 45) u96 96),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z4014 u107 107),Z6790,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4281 u45 45),(R Z7025 u116 116),(R u1 Z38 1)⟩,⟨Z882,(R Z4827 u96 96),Z882,Z882⟩,⟨(R Z1839 u44 44),(R Z5356 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3323,(R (R Z5757 u53 53) u107 107),Z3323,Z3323⟩⟩,⟨⟨Z298,(R Z4400 u29 29),Z7299,Z298⟩,⟨Z1070,(R Z4938 u29 29),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5452 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3531,(R Z5854 u120 120),Z3531,Z3531⟩⟩,⟨⟨Z461,(R Z4562 u112 112),(R Z7694 u28 28),Z461⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5040 u112 112) u124 124),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z5560 u29 29) u45 45),Z2339,Z2339⟩,⟨Z3783,(R (R u61 Z6527 61) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4700 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5264 u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,(R (R (R Z5647 u53 53) u96 96) u120 120),Z2672,Z2672⟩,⟨Z4060,Z6849,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4304 u120 120),(R Z7075 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4853,Z907,Z907⟩,⟨(R Z1869 u116 116),Z5377,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3375,(R Z5777 u124 124),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4434 u96 96) u107 107),(R (R Z7449 u28 28) u44 44),(R u71 Z326 71)⟩,⟨Z1108,(R Z4967 u29 29),Z1108,Z1108⟩,⟨Z2042,(R Z5495 u53 53),Z2042,Z2042⟩,⟨Z3613,(R u61 Z6011 61),Z3613,Z3613⟩⟩,⟨⟨(R Z545 u107 107),(R Z4602 u107 107),(R Z7741 u28 28),(R Z545 u107 107)⟩,⟨Z1375,(R Z5201 u112 112),Z1375,Z1375⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5581 u29 29) u53 53) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3860,(R (R u61 (R Z6695 u44 44) 61) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z723 7),Z4739,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5286 u45 45),Z1741,Z1741⟩,⟨Z2831,(R Z5670 u124 124),Z2831,Z2831⟩,⟨Z4099,(R (R Z6879 u44 44) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4350,Z7191,(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z4877 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1921,(R (R Z5395 u45 45) u124 124),Z1921,Z1921⟩,⟨Z3428,(R (R Z5804 u107 107) u120 120),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4463 u96 96) u124 124),Z7549,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z4989 u96 96) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5521 u29 29),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3654,(R (R u61 (R Z6155 u44 44) 61) u74 74),Z3654,Z3654⟩⟩,⟨⟨Z591,(R (R Z4639 u45 45) u120 120),(R Z7785 u116 116),Z591⟩,⟨Z1487,(R Z5225 u29 29),Z1487,Z1487⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z5604 u53 53) u96 96),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,⟨(R Z3947 u112 112),Z6751,(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩,⟨⟨Z771,Z4778,Z771,Z771⟩,⟨Z1761,(R (R Z5308 u53 53) u124 124),Z1761,Z1761⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5696 u124 124),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4203 u96 96),(R Z6936 u28 28),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4218 u107 107),(R Z6944 u116 116),(R u1 Z6 1)⟩,⟨Z778,(R Z4785 u29 29),Z778,Z778⟩,⟨Z1767,(R Z5320 u112 112),Z1767,Z1767⟩,⟨(R u121 Z2957 121),(R (R Z5703 u53 53) u124 124),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4358 u120 120),Z7199,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z4883 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R (R Z5401 u112 112) u124 124),Z1937,Z1937⟩,⟨Z3441,(R (R (R Z5812 u53 53) u107 107) u124 124),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R Z4481 u45 45),(R Z7590 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z4998 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5526 u29 29),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3672,(R u61 Z6199 61),Z3672,Z3672⟩⟩,⟨⟨(R Z598 u74 74),(R Z4649 u112 112),(R Z7808 u44 44),(R Z598 u74 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5230 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5610 u96 96) u112 112),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3976,Z6759,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4258 u29 29),(R Z6990 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4815 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z5344 u45 45) u96 96),Z1818,Z1818⟩,⟨(R u128 (R u127 Z3246 127) 128),Z5738,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z287,(R (R Z4388 u29 29) u107 107),(R Z7256 u28 28),Z287⟩,⟨(R (R Z1048 u29 29) u53 53),Z4922,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R u7 Z1981 7),(R (R Z5427 u29 29) u53 53),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3498,(R Z5838 u112 112),Z3498,Z3498⟩⟩,⟨⟨Z443,(R Z4523 u45 45),(R Z7647 u28 28),Z443⟩,⟨(R u121 Z1268 121),(R (R Z5025 u53 53) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z5546 u29 29),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3756,(R u61 Z6371 61),Z3756,Z3756⟩⟩,⟨⟨Z647,(R Z4681 u120 120),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z5252,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2659,(R (R Z5632 u96 96) u112 112),Z2659,Z2659⟩,⟨(R Z4023 u112 112),Z6824,(R Z4023 u112 112),(R Z4023 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4287 u112 112),(R Z7042 u74 74),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R (R Z4834 u53 53) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,(R Z5361 u124 124),Z1848,Z1848⟩,⟨Z3333,(R (R Z5764 u45 45) u53 53),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4410 u29 29) u120 120),(R (R Z7360 u28 28) u116 116),(R u7 Z309 7)⟩,⟨Z1076,(R Z4945 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5470 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3550,(R (R Z5863 u53 53) u120 120),Z3550,Z3550⟩⟩,⟨⟨Z509,(R Z4573 u53 53),(R Z7716 u116 116),Z509⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5047 u53 53),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R (R Z5567 u29 29) u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3823,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4711 u53 53) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1718,(R Z5270 u112 112),Z1718,Z1718⟩,⟨Z2683,(R Z5655 u45 45),Z2683,Z2683⟩,⟨(R Z4070 u96 96),(R Z6859 u44 44),(R Z4070 u96 96),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4315 u29 29),(R (R Z7130 u28 28) u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4860 u45 45),Z917,Z917⟩,⟨Z1899,(R (R Z5383 u107 107) u112 112),Z1899,Z1899⟩,⟨Z3388,(R (R Z5784 u53 53) u124 124),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),(R Z4446 u96 96),(R Z7472 u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4973 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2048,(R (R Z5504 u53 53) u124 124),Z2048,Z2048⟩,⟨Z3618,(R u61 Z6047 61),Z3618,Z3618⟩⟩,⟨⟨Z557,(R (R Z4622 u45 45) u112 112),(R Z7751 u28 28),Z557⟩,⟨Z1389,(R Z5206 u124 124),Z1389,Z1389⟩,⟨(R u121 Z2541 121),(R (R Z5589 u96 96) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3866,(R Z6727 u44 44),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z739 71),(R Z4748 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z5292 u112 112),Z1750,Z1750⟩,⟨Z2863,(R Z5682 u45 45),Z2863,Z2863⟩,⟨(R Z4107 u53 53),Z6902,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4224 u45 45),(R Z6967 u44 44),(R u1 Z14 1)⟩,⟨Z785,Z4789,Z785,Z785⟩,⟨Z1782,(R Z5329 u29 29),Z1782,Z1782⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5713 u53 53),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4371 u29 29) u96 96),(R Z7225 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4887 u112 112) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5406 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3452,(R (R (R Z5820 u45 45) u112 112) u120 120),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z368 71),Z4490,Z7613,(R u71 Z368 71)⟩,⟨Z1182,(R Z5008 u53 53),Z1182,Z1182⟩,⟨Z2136,(R Z5532 u29 29),Z2136,Z2136⟩,⟨Z3679,(R u61 (R Z6255 u28 28) 61),Z3679,Z3679⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4655 u112 112),(R Z7823 u44 44),(R (R Z624 u29 29) u45 45)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5236 u96 96),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5614 u96 96) u120 120),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3988,Z6774,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R Z6998 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z4819 u29 29) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R (R Z5348 u53 53) u96 96),Z1824,Z1824⟩,⟨(R u127 Z3256 127),(R Z5743 u53 53),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z291,(R (R Z4393 u29 29) u112 112),Z7275,Z291⟩,⟨Z1054,(R Z4930 u112 112),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z5433 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3517,(R (R Z5843 u53 53) u112 112),Z3517,Z3517⟩⟩,⟨⟨Z453,Z4535,(R Z7671 u116 116),Z453⟩,⟨(R u121 Z1276 121),(R (R Z5032 u45 45) u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z5552 u29 29) u107 107) u112 112),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3762,(R u61 (R Z6435 u44 44) 61),Z3762,Z3762⟩⟩,⟨⟨Z652,(R Z4686 u124 124),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5256 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R Z5638 u96 96),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4038 u120 120),(R Z6835 u44 44),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4294,(R Z7050 u74 74),(R u65 Z67 65)⟩,⟨Z899,(R Z4841 u45 45),Z899,Z899⟩,⟨Z1855,Z5367,Z1855,Z1855⟩,⟨Z3351,(R Z5769 u112 112),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4415 u29 29) u124 124),(R Z7386 u116 116),(R u71 Z318 71)⟩,⟨Z1088,(R Z4949 u120 120),Z1088,Z1088⟩,⟨Z2030,(R (R Z5484 u45 45) u53 53),Z2030,Z2030⟩,⟨Z3569,(R u61 Z5955 61),Z3569,Z3569⟩⟩,⟨⟨Z518,(R Z4579 u120 120),(R (R Z7728 u44 44) u116 116),Z518⟩,⟨Z1358,(R (R Z5052 u53 53) u124 124),Z1358,Z1358⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5572 u29 29),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3828,(R (R u61 Z6623 61) u116 116),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4716 u53 53) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5274 u120 120),Z1726,Z1726⟩,⟨Z2764,(R Z5659 u53 53),Z2764,Z2764⟩,⟨Z4082,Z6866,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4326,(R (R Z7154 u44 44) u74 74),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z4865 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,(R (R Z5387 u107 107) u120 120),Z1905,Z1905⟩,⟨Z3415,(R (R (R Z5792 u45 45) u53 53) u107 107),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z335 7),(R Z4451 u96 96),(R Z7508 u44 44),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z4979 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R (R Z5511 u29 29) u96 96),Z2053,Z2053⟩,⟨Z3642,(R u61 Z6083 61),Z3642,Z3642⟩⟩,⟨⟨Z578,(R Z4628 u45 45),(R (R Z7761 u28 28) u116 116),Z578⟩,⟨Z1393,(R Z5215 u112 112),Z1393,Z1393⟩,⟨(R u121 Z2548 121),(R Z5593 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3899,(R Z6741 u74 74),Z3899,Z3899⟩⟩,⟨⟨(R u71 Z746 71),(R Z4770 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨(R u127 Z2868 127),(R Z5687 u112 112),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4114 u124 124),Z6920,(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,Z6975,(R u1 Z18 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z4794,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1792,(R Z5334 u29 29),Z1792,Z1792⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z5725 u45 45) u112 112),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z262,(R Z4376 u29 29),(R Z7246 u116 116),Z262⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4892 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,(R (R Z5412 u53 53) u120 120),Z1957,Z1957⟩,⟨Z3458,(R (R Z5825 u45 45) u120 120),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z392 1),(R Z4500 u53 53),Z7618,(R u1 Z392 1)⟩,⟨Z1197,(R Z5014 u112 112),Z1197,Z1197⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5536 u29 29),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3710,(R u61 Z6299 61),Z3710,Z3710⟩⟩,⟨⟨Z629,(R (R Z4662 u112 112) u120 120),(R (R Z7828 u44 44) u116 116),Z629⟩,⟨(R u127 Z1595 127),(R (R Z5240 u96 96) u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2623,(R (R (R Z5621 u53 53) u96 96) u107 107),Z2623,Z2623⟩,⟨Z4002,Z6786,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4275,Z7019,(R u65 Z34 65)⟩,⟨Z869,(R (R Z4823 u29 29) u120 120),Z869,Z869⟩,⟨Z1831,Z5353,Z1831,Z1831⟩,⟨Z3318,(R (R Z5748 u53 53) u124 124),Z3318,Z3318⟩⟩,⟨⟨Z295,(R Z4397 u29 29),(R (R Z7288 u44 44) u116 116),Z295⟩,⟨Z1062,(R Z4934 u120 120),Z1062,Z1062⟩,⟨(R u7 Z1997 7),(R (R Z5439 u53 53) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3524,(R (R (R Z5848 u53 53) u112 112) u124 124),Z3524,Z3524⟩⟩,⟨⟨Z457,(R Z4547 u124 124),(R Z7691 u28 28),Z457⟩,⟨Z1282,(R Z5037 u112 112),Z1282,Z1282⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z5556 u29 29) u107 107) u120 120),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3778,(R u61 (R Z6495 u28 28) 61),Z3778,Z3778⟩⟩,⟨⟨Z663,(R Z4697 u120 120),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5261 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R (R Z5643 u53 53) u96 96),Z2668,Z2668⟩,⟨Z4055,(R Z6843 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z88,(R Z4301 u120 120),(R Z7069 u74 74),Z88⟩,⟨(R u84 Z904 84),(R Z4850 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1866,(R Z5374 u45 45),Z1866,Z1866⟩,⟨Z3357,Z5774,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),(R Z4430 u96 96),(R Z7446 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4958 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2036,(R Z5489 u112 112),Z2036,Z2036⟩,⟨Z3579,(R u61 (R Z5991 u28 28) 61),Z3579,Z3579⟩⟩,⟨⟨(R Z541 u107 107),(R Z4598 u107 107),(R Z7736 u28 28),(R Z541 u107 107)⟩,⟨Z1368,Z5197,Z1368,Z1368⟩,⟨Z2463,(R (R Z5577 u29 29) u53 53),Z2463,Z2463⟩,⟨Z3854,(R u61 (R Z6675 u44 44) 61),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z716 7),Z4734,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5281 u53 53) u107 107),Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),Z5667,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4092 u45 45),Z6875,(R Z4092 u45 45),(R Z4092 u45 45)⟩⟩⟩,⟨⟨⟨Z182,(R Z4342 u112 112),(R Z7178 u28 28),Z182⟩,⟨(R u84 Z947 84),(R Z4870 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,(R Z5392 u45 45),Z1914,Z1914⟩,⟨Z3424,(R (R (R Z5800 u107 107) u112 112) u124 124),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4456 u53 53) u96 96),(R (R Z7529 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z4986 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5515 u29 29) u96 96),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3649,(R (R u61 Z6127 61) u74 74),Z3649,Z3649⟩⟩,⟨⟨Z582,(R (R Z4635 u45 45) u53 53),Z7776,Z582⟩,⟨(R u84 Z1434 84),(R (R Z5222 u29 29) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2560,(R Z5598 u96 96),Z2560,Z2560⟩,⟨Z3927,(R (R Z6746 u74 74) u116 116),Z3927,Z3927⟩⟩,⟨⟨Z764,(R Z4775 u107 107),Z764,Z764⟩,⟨Z1758,(R Z5304 u120 120),Z1758,Z1758⟩,⟨Z2888,Z5693,Z2888,Z2888⟩,⟨(R Z4197 u29 29),Z6926,(R Z4197 u29 29),(R Z4197 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u124 124),Z6979,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4799 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5338 u29 29) u124 124),Z1814,Z1814⟩,⟨(R u128 (R u127 Z3242 127) 128),(R (R Z5730 u45 45) u124 124),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z270,(R Z4382 u29 29),(R Z7252 u28 28),Z270⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4898 u53 53) u120 120),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5420 u29 29),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3471,(R (R Z5830 u45 45) u124 124),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R Z4507 u124 124),Z7636,(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5018 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5540 u29 29) u124 124),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3716,(R u61 Z6323 61),Z3716,Z3716⟩⟩,⟨⟨Z637,Z4675,(R (R Z7844 u44 44) u116 116),Z637⟩,⟨Z1614,(R (R Z5245 u96 96) u124 124),Z1614,Z1614⟩,⟨(R (R Z2637 u49 49) u59 59),(R (R Z5627 u45 45) u96 96),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,⟨(R Z4018 u45 45),(R Z6791 u116 116),(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4282 u45 45),(R Z7029 u116 116),(R u1 Z39 1)⟩,⟨Z884,(R (R Z4829 u96 96) u107 107),Z884,Z884⟩,⟨(R Z1842 u44 44),Z5357,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3325,(R (R Z5759 u107 107) u124 124),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z302 7),(R Z4402 u29 29),Z7300,(R u7 Z302 7)⟩,⟨Z1072,(R Z4939 u96 96),Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R Z5456 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3533,(R Z5855 u124 124),Z3533,Z3533⟩⟩,⟨⟨Z462,(R Z4563 u112 112),Z7698,Z462⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5042,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3784,(R u61 (R Z6543 u28 28) 61),Z3784,Z3784⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4702 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5265 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R (R (R Z5648 u53 53) u96 96) u124 124),Z2674,Z2674⟩,⟨Z4062,Z6851,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u124 124),(R (R Z7078 u44 44) u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,Z4854,Z908,Z908⟩,⟨(R Z1870 u116 116),(R Z5378 u53 53),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3382,(R Z5779 u53 53),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4438 u45 45) u96 96),(R (R Z7451 u28 28) u116 116),(R u71 Z327 71)⟩,⟨Z1114,(R Z4968 u29 29),Z1114,Z1114⟩,⟨Z2044,(R Z5496 u120 120),Z2044,Z2044⟩,⟨Z3614,(R u61 (R Z6015 u44 44) 61),Z3614,Z3614⟩⟩,⟨⟨Z546,(R (R Z4606 u53 53) u107 107),(R (R Z7746 u28 28) u116 116),Z546⟩,⟨Z1377,Z5202,Z1377,Z1377⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z5582 u29 29) u53 53) u124 124),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3861,(R u61 (R Z6699 u44 44) 61),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z725 7),(R Z4743 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5287 u45 45),Z1743,Z1743⟩,⟨Z2832,(R (R Z5677 u107 107) u120 120),Z2832,Z2832⟩,⟨Z4100,(R Z6881 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4353 u53 53),(R Z7192 u28 28),(R u84 Z187 84)⟩,⟨Z958,(R Z4878 u45 45),Z958,Z958⟩,⟨Z1922,(R Z5397 u112 112),Z1922,Z1922⟩,⟨Z3430,(R (R Z5805 u107 107) u124 124),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4464 u96 96) u124 124),(R Z7550 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z4993 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5522 u29 29),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3656,(R u61 Z6175 61),Z3656,Z3656⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4640 u45 45) u120 120),Z7798,(R Z593 u74 74)⟩,⟨Z1490,(R (R Z5226 u29 29) u107 107),Z1490,Z1490⟩,⟨(R (R Z2584 u49 49) u58 58),(R (R Z5605 u96 96) u120 120),(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,⟨Z3955,Z6752,Z3955,Z3955⟩⟩,⟨⟨Z774,Z4779,Z774,Z774⟩,⟨Z1762,(R (R Z5310 u120 120) u124 124),Z1762,Z1762⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5698 u53 53),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4206,Z6938,Z4206,Z4206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4221 u45 45),(R Z6955 u44 44),(R u1 Z7 1)⟩,⟨Z779,(R Z4786 u96 96),Z779,Z779⟩,⟨Z1770,(R Z5324 u120 120),Z1770,Z1770⟩,⟨(R u121 Z2961 121),(R (R Z5705 u120 120) u124 124),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4362 u124 124),(R Z7200 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4884 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5403,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3443,(R (R (R Z5814 u107 107) u120 120) u124 124),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z364 71),(R Z4482 u45 45),(R (R Z7593 u28 28) u44 44),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5000 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z5528 u29 29) u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3674,(R u61 (R Z6219 u44 44) 61),Z3674,Z3674⟩⟩,⟨⟨Z599,(R Z4650 u112 112),(R Z7810 u116 116),Z599⟩,⟨Z1553,(R (R Z5231 u29 29) u53 53),Z1553,Z1553⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5611 u96 96),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3982,(R Z6760 u44 44),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4259 u29 29),(R Z6994 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4816 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5345 u96 96) u112 112),Z1819,Z1819⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z5739 u53 53),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z288,(R (R Z4389 u29 29) u45 45),Z7272,Z288⟩,⟨(R (R Z1049 u29 29) u53 53),Z4926,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1984 7),(R (R Z5428 u29 29) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3501,(R (R Z5839 u53 53) u112 112),Z3501,Z3501⟩⟩,⟨⟨Z446,(R Z4526 u112 112),(R (R Z7650 u28 28) u116 116),Z446⟩,⟨(R u121 Z1270 121),(R (R Z5027 u107 107) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R Z5547 u29 29) u53 53),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3757,(R u61 (R Z6387 u44 44) 61),Z3757,Z3757⟩⟩,⟨⟨Z649,(R Z4682 u120 120),Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5253,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),(R (R (R Z5634 u53 53) u96 96) u112 112),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4026,(R Z6827 u116 116),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4290,(R (R Z7043 u28 28) u74 74),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z4835 u96 96) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1849,Z5363,Z1849,Z1849⟩,⟨Z3335,(R (R Z5765 u45 45) u120 120),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4411 u29 29) u120 120),Z7378,(R u7 Z310 7)⟩,⟨Z1077,Z4946,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R Z5477 u53 53) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3564,(R (R Z5864 u53 53) u124 124),Z3564,Z3564⟩⟩,⟨⟨Z512,(R Z4575 u53 53),(R Z7721 u116 116),Z512⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5048 u120 120),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2401,(R (R (R Z5568 u29 29) u53 53) u112 112),Z2401,Z2401⟩,⟨Z3824,(R u61 (R Z6587 u44 44) 61),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4712 u53 53) u120 120),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1720,Z5271,Z1720,Z1720⟩,⟨(R Z2689 u20 20),(R Z5656 u112 112),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4071 u96 96),(R Z6861 u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u29 29),(R (R (R Z7133 u28 28) u44 44) u74 74),Z141⟩,⟨Z928,Z4862,Z928,Z928⟩,⟨Z1900,(R Z5384 u107 107),Z1900,Z1900⟩,⟨Z3390,(R (R Z5786 u120 120) u124 124),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),(R Z4447 u96 96),(R Z7477 u116 116),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4975 u29 29) u53 53),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2049,(R (R Z5506 u120 120) u124 124),Z2049,Z2049⟩,⟨Z3619,(R u61 Z6059 61),Z3619,Z3619⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4625 u45 45),(R (R Z7752 u28 28) u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,(R Z5208 u29 29),Z1390,Z1390⟩,⟨(R u121 Z2542 121),(R (R Z5590 u45 45) u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3868,(R Z6729 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z740 71),(R Z4749 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,(R (R Z5294 u53 53) u112 112),Z1751,Z1751⟩,⟨Z2864,(R (R Z5683 u45 45) u53 53),Z2864,Z2864⟩,⟨(R Z4108 u53 53),Z6905,(R Z4108 u53 53),(R Z4108 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,Z6971,(R u1 Z15 1)⟩,⟨Z795,(R Z4791 u45 45),Z795,Z795⟩,⟨Z1787,(R Z5330 u29 29),Z1787,Z1787⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z5714 u120 120),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4373 u29 29),(R Z7228 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),Z4889,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5408 u53 53),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3454,(R (R (R Z5821 u45 45) u112 112) u124 124),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z369 71),Z4494,(R Z7614 u44 44),(R u71 Z369 71)⟩,⟨Z1184,(R Z5009 u120 120),Z1184,Z1184⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R Z5533 u29 29) u107 107),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3689,(R u61 Z6271 61),Z3689,Z3689⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4658 u53 53) u112 112),(R Z7825 u116 116),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5237 u96 96),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2613,(R (R Z5615 u96 96) u124 124),Z2613,Z2613⟩,⟨Z3990,Z6780,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4270,(R (R Z6999 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4820 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R (R Z5349 u96 96) u120 120),Z1825,Z1825⟩,⟨(R u127 Z3257 127),(R Z5744 u120 120),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z292,(R (R Z4394 u29 29) u112 112),(R Z7276 u116 116),Z292⟩,⟨Z1056,Z4931,Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R Z5435 u45 45) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3519,(R (R Z5844 u112 112) u120 120),Z3519,Z3519⟩⟩,⟨⟨Z454,(R Z4540 u53 53),(R Z7688 u28 28),Z454⟩,⟨(R u121 Z1277 121),(R (R Z5033 u45 45) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5553 u29 29) u107 107),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3763,(R (R u61 Z6443 61) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z653,(R Z4688 u124 124),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5258,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),(R (R Z5639 u53 53) u96 96),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4039 u120 120),(R Z6837 u116 116),(R Z4039 u120 120),(R Z4039 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4297 u53 53),(R (R Z7051 u74 74) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z4844,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1859,(R Z5369 u53 53),Z1859,Z1859⟩,⟨Z3352,(R (R Z5770 u53 53) u112 112),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4416 u29 29) u124 124),(R Z7421 u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4950 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2032,(R (R Z5485 u45 45) u120 120),Z2032,Z2032⟩,⟨Z3570,(R u61 Z5967 61),Z3570,Z3570⟩⟩,⟨⟨Z522,(R Z4582 u124 124),(R Z7729 u44 44),Z522⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5054 u120 120) u124 124),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u127 Z2441 127),(R (R Z5573 u29 29) u53 53),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3829,(R u61 (R Z6639 u44 44) 61),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4722 u120 120) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5275 u124 124),Z1729,Z1729⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5661 u124 124),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4084,(R Z6867 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4330,(R (R Z7156 u74 74) u116 116),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z4866 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,(R (R Z5388 u107 107) u124 124),Z1908,Z1908⟩,⟨Z3417,(R (R (R Z5794 u45 45) u107 107) u124 124),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4453 u53 53) u96 96),(R Z7510 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z4980 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R (R (R Z5512 u29 29) u96 96) u107 107),Z2054,Z2054⟩,⟨Z3644,(R u61 (R Z6087 u44 44) 61),Z3644,Z3644⟩⟩,⟨⟨Z579,(R Z4630 u45 45),(R (R (R Z7764 u28 28) u44 44) u116 116),Z579⟩,⟨(R u84 Z1422 84),Z5216,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2550 121),(R (R Z5594 u53 53) u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3911,(R Z6743 u74 74),Z3911,Z3911⟩⟩,⟨⟨(R u71 Z748 71),(R Z4771 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R Z5299 u53 53),Z1755,Z1755⟩,⟨(R Z2874 u120 120),(R Z5688 u112 112),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4115 u124 124),(R Z6922 u28 28),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4239 u53 53),Z6976,(R u65 Z19 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4795 u53 53),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1794,(R Z5335 u29 29),Z1794,Z1794⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z5726 u45 45),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z267,(R Z4377 u29 29),(R Z7248 u28 28),Z267⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4894 u53 53),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1963,(R (R Z5413 u53 53) u124 124),Z1963,Z1963⟩,⟨Z3465,(R (R Z5826 u45 45) u124 124),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z398 1),(R Z4502 u120 120),(R Z7625 u116 116),(R u1 Z398 1)⟩,⟨Z1202,Z5015,Z1202,Z1202⟩,⟨Z2164,(R Z5537 u29 29),Z2164,Z2164⟩,⟨Z3712,(R u61 Z6307 61),Z3712,Z3712⟩⟩,⟨⟨Z631,(R (R Z4666 u112 112) u124 124),(R Z7830 u116 116),Z631⟩,⟨(R u127 Z1597 127),(R Z5241 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,(R (R (R Z5622 u96 96) u107 107) u120 120),Z2632,Z2632⟩,⟨Z4010,Z6788,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R Z7020 u116 116),(R u1 Z36 1)⟩,⟨Z871,(R (R Z4824 u29 29) u124 124),Z871,Z871⟩,⟨Z1834,(R Z5354 u107 107),Z1834,Z1834⟩,⟨Z3319,(R (R Z5750 u120 120) u124 124),Z3319,Z3319⟩⟩,⟨⟨Z296,(R Z4398 u29 29),(R Z7292 u116 116),Z296⟩,⟨Z1064,(R Z4935 u124 124),Z1064,Z1064⟩,⟨(R u71 Z2007 71),(R (R Z5440 u96 96) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3528,(R (R (R Z5850 u112 112) u120 120) u124 124),Z3528,Z3528⟩⟩,⟨⟨Z459,(R Z4558 u45 45),(R Z7692 u28 28),Z459⟩,⟨Z1288,(R (R Z5038 u53 53) u112 112),Z1288,Z1288⟩,⟨Z2332,(R (R (R Z5557 u29 29) u107 107) u124 124),Z2332,Z2332⟩,⟨Z3780,(R u61 Z6515 61),Z3780,Z3780⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4698 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R (R Z5644 u96 96) u120 120),Z2669,Z2669⟩,⟨Z4058,(R (R Z6844 u28 28) u44 44),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4302 u120 120),(R Z7071 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R Z4851 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1867 u116 116),(R Z5375 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3372,(R Z5775 u53 53),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),(R Z4431 u96 96),(R Z7447 u28 28),(R u71 Z324 71)⟩,⟨Z1103,Z4960,Z1103,Z1103⟩,⟨Z2038,(R (R Z5490 u53 53) u112 112),Z2038,Z2038⟩,⟨Z3610,(R u61 Z6003 61),Z3610,Z3610⟩⟩,⟨⟨(R Z543 u107 107),(R Z4599 u107 107),(R (R Z7737 u28 28) u44 44),(R Z543 u107 107)⟩,⟨Z1372,Z5198,Z1372,Z1372⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5578 u29 29) u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3858,(R (R u61 Z6683 61) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z719 7),Z4735,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5283 u107 107) u124 124),Z1739,Z1739⟩,⟨(R Z2771 u125 125),(R Z5668 u53 53),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4097,(R Z6876 u116 116),Z4097,Z4097⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4346,Z7181,(R u84 Z183 84)⟩,⟨(R u84 Z948 84),(R (R Z4873 u107 107) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,(R (R Z5393 u45 45) u53 53),Z1919,Z1919⟩,⟨Z3425,(R Z5802 u107 107),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4458 u96 96) u120 120),(R Z7535 u44 44),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z4987 u53 53) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u112 112),(R (R (R Z5517 u29 29) u53 53) u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3651,(R (R u61 (R Z6131 u28 28) 61) u74 74),Z3651,Z3651⟩⟩,⟨⟨Z589,(R (R Z4636 u45 45) u53 53),Z7777,Z589⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5223 u29 29),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2576,(R (R Z5600 u45 45) u96 96),Z2576,Z2576⟩,⟨(R Z3939 u107 107),Z6749,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z768,(R Z4776 u45 45),Z768,Z768⟩,⟨Z1759,(R Z5305 u124 124),Z1759,Z1759⟩,⟨Z2897,(R Z5694 u53 53),Z2897,Z2897⟩,⟨(R Z4199 u29 29),(R Z6928 u44 44),(R Z4199 u29 29),(R Z4199 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4247 u124 124),(R Z6980 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z4806 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z5340 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z5732 u112 112),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z272,(R Z4383 u29 29),(R (R Z7253 u28 28) u44 44),Z272⟩,⟨Z1023,(R (R Z4899 u53 53) u124 124),Z1023,Z1023⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5421 u29 29),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3489,(R (R (R Z5832 u45 45) u53 53) u120 120),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),Z4514,(R Z7639 u44 44),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z5019 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z5543 u29 29) u45 45),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3718,(R u61 Z6331 61),Z3718,Z3718⟩⟩,⟨⟨Z641,Z4676,(R Z7845 u44 44),Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5247,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R (R (R Z5628 u45 45) u53 53) u96 96),Z2651,Z2651⟩,⟨(R Z4020 u45 45),Z6801,(R Z4020 u45 45),(R Z4020 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4283 u45 45),(R (R Z7032 u44 44) u116 116),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R (R Z4830 u45 45) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1843 u44 44),Z5358,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3326,(R (R Z5761 u45 45) u112 112),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R Z4403 u29 29),(R Z7303 u44 44),(R u7 Z305 7)⟩,⟨Z1073,Z4941,Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R Z5460 u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3534,(R (R Z5857 u53 53) u120 120),Z3534,Z3534⟩⟩,⟨⟨Z493,Z4566,(R Z7701 u44 44),Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5043 u53 53),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5563 u29 29) u45 45) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3789,(R u61 (R Z6551 u28 28) 61),Z3789,Z3789⟩⟩,⟨⟨Z680,(R Z4703 u124 124),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5266 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R (R (R Z5650 u96 96) u120 120) u124 124),Z2677,Z2677⟩,⟨(R Z4066 u29 29),(R Z6854 u116 116),(R Z4066 u29 29),(R Z4066 u29 29)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u124 124),(R Z7079 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4855 u53 53),Z909,Z909⟩,⟨Z1871,(R Z5379 u120 120),Z1871,Z1871⟩,⟨Z3384,(R Z5780 u120 120),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4439 u45 45) u96 96),(R Z7459 u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4969 u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2045,(R Z5499 u53 53),Z2045,Z2045⟩,⟨Z3615,(R (R u61 Z6023 61) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z547,(R (R Z4610 u107 107) u120 120),(R Z7748 u28 28),Z547⟩,⟨Z1379,Z5203,Z1379,Z1379⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z5584 u29 29) u120 120) u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3862,Z6718,Z3862,Z3862⟩⟩,⟨⟨Z728,Z4745,Z728,Z728⟩,⟨Z1744,(R (R Z5288 u45 45) u53 53),Z1744,Z1744⟩,⟨(R Z2850 u63 63),(R (R Z5678 u107 107) u124 124),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4102,(R Z6883 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z189,(R Z4354 u53 53),Z7194,Z189⟩,⟨Z969,(R (R Z4879 u45 45) u53 53),Z969,Z969⟩,⟨Z1923,(R Z5398 u112 112),Z1923,Z1923⟩,⟨Z3433,(R (R Z5807 u53 53) u107 107),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z344 7),Z4470,(R Z7559 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z4995 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5523 u29 29) u107 107),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3661,(R u61 Z6183 61),Z3661,Z3661⟩⟩,⟨⟨(R Z594 u74 74),(R (R Z4642 u45 45) u124 124),(R Z7799 u44 44),(R Z594 u74 74)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5227 u29 29) u45 45),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z5606 u96 96) u124 124),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨(R Z3963 u120 120),Z6753,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩,⟨⟨Z775,(R Z4780 u53 53),Z775,Z775⟩,⟨Z1763,(R Z5313 u29 29),Z1763,Z1763⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5699 u120 120),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4211,Z6939,Z4211,Z4211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33176 ok33176)
