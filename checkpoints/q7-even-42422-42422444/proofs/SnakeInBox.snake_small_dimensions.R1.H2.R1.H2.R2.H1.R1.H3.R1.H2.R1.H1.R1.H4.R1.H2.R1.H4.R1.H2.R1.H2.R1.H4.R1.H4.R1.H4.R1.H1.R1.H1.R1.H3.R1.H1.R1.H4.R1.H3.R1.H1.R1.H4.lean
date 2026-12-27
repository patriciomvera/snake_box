import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 88521357631641) (lf 1053967668673806380) (lf 88521357631641) (lf 88521357631641)) (node (lf 1441187619047604256) (lf 1103478676869480486) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 7674755346455666966554) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 106507) (lf 954846692946640920) (lf 106507) (lf 106507)) (node (lf 15503646887) (lf 109964048269376) (lf 15503646887) (lf 15503646887)) (node (lf 13893165251) (lf 7305541231908302716936) (lf 13893165251) (lf 13893165251)) (node (lf 2040009) (lf 7674737338654227218470) (lf 2040009) (lf 2040009))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1080992567657365588) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 1253513) (lf 7822338305145354944536) (lf 1253513) (lf 1253513)) (node (lf 1396149973036613654) (lf 1103472078054785036) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14698569923) (lf 7453205264187376533526) (lf 14698569923) (lf 14698569923)) (lf 3244303))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 109963242962996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027619828400288) (lf 1103490772168654896) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 1071957877122252832) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 9150611986836148224064) (lf 1351817) (lf 1351817)) (node (lf 1646791) (lf 828747002958528520) (lf 1646791) (lf 1646791)) (node (lf 15906726093) (lf 7674755355251759988778) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295441555) (lf 1785867) (lf 14295441555) (lf 14295441555)) (node (lf 8781505959783715651750) (lf 15705309280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 8781541966586139164680) (lf 14966972619) (lf 14966972619)) (lf 16712130743)) (node (node (lf 6862900449933387776138) (lf 15704719384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 1103512759985618956) (lf 12416639157) (lf 12416639157)) (node (lf 2023623) (lf 7305703369191469744150) (lf 2023623) (lf 2023623)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 134706147819630) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676933) (lf 8191120070829955956772) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187975) (lf 131953878499339) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 6272631650169745866760) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090799) (lf 936853188446388286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519273106) (lf 131957099913328) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953460909) (lf 16443113520) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 6494001588452941152268) (lf 62128917192777) (lf 62128917192777)) (lf 2007277)) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 1103489671180615706) (lf 105015911276699) (lf 105015911276699)) (node (lf 2039961) (lf 7453376400973216923670) (lf 2039961) (lf 2039961)) (lf 3195179))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 128656552181836) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 1103503967784779846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 7453250308979743342630) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731789) (lf 1026930672914726923) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 1053967670821290060) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495237412451287052) (lf 6494019600652427411464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107185) (lf 7453376422963449479230) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 12349145096) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353737) (lf 7453367388276404027404) (lf 132506252353737) (lf 132506252353737)) (lf 3482023)) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 1103496268653133856) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 7231871359099246788634) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473717)))) (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 9150666019036560490540) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744825) (lf 1103490771497566246) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321377) (lf 828753601639006240) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155211) (lf 1080947482513244184) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 112163071557696) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 5682272789415183171592) (lf 1646665) (lf 1646665)) (node (lf 131407546245291) (lf 8191291208715307974694) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 1026937272333533268) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (lf 2023635)) (node (node (lf 1269787) (lf 8855355973274968883224) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 96766418878476) (lf 105015777091735) (lf 105015777091735)) (node (lf 22817710148) (lf 7231862349700968775702) (lf 22817710148) (lf 22817710148)) (lf 3162391))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 112162266251316) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1103503966308384816) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 8191237162221244547104) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 11543085063) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 136352327729216) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 8191047997842755108872) (lf 14027399305) (lf 14027399305)) (node (lf 16175177901) (lf 882806693846089776) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537345157) (lf 128657893621771) (lf 10537345157) (lf 10537345157)) (node (lf 35737416605713) (lf 1080992568731107428) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 1103478675795738646) (lf 106115288719513) (lf 106115288719513)) (node (lf 14161600663) (lf 882806692101259286) (lf 14161600663) (lf 14161600663)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (node (lf 10773348927598900822020) (lf 12483739702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 1103496270666399806) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 936849888569327652) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 1523851) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 136352864600136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 7453223270889304653832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317913796782) (lf 936856486981271620) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 16443375696) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298487312) (lf 8781397853597086302220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17249018049)) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 1103473178908606496) (lf 104466155454618) (lf 104466155454618)) (node (lf 14295834777) (lf 8191264178321450680342) (lf 14295834777) (lf 14295834777)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 15705260218) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 1103503968053215306) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175128805) (lf 7305703377987562766374) (lf 16175128805) (lf 16175128805))) (node (node (lf 3288473609) (lf 1080973870792310856) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1080992567120494668) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7453250292487068925960) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 7674737355146901635140) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780631) (lf 128655343943704) (lf 10805780631) (lf 10805780631)) (node (lf 6863008549520194945170) (lf 1103490769484300296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8265082710607389065360) (lf 7674737324360576057356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 8265006130714777223212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 1103475378200330276) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 7453250302382673575962) (lf 15101321435) (lf 15101321435)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 1103503965637296166) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821457) (lf 7305703374689027883040) (lf 17248821457) (lf 17248821457))) (node (node (lf 1155085) (lf 128653329661963) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 128657491755072) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 7010438362724686807048) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 891813892698193962) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1466515) (lf 1080980466318344203) (lf 1466515) (lf 1466515)) (node (lf 12819243183) (lf 131957100593264) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 1270031589404983306) (lf 116558433779736) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802505322647) (lf 1103489670241091596) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916741) (lf 828753600967917590) (lf 14295916741) (lf 14295916741)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 128657491656756) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 13154844740) (lf 13624729795) (lf 13624729795)) (node (lf 23891583044) (lf 7674755349754201849888) (lf 23891583044) (lf 23891583044))) (node (node (lf 7527046280383705464964) (lf 12080734260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 112163608428616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 7010483398720960593928) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8855504637150434525356) (lf 7453340386469849055280) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295441541) (lf 128658162089995) (lf 14295441541) (lf 14295441541)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750412365) (lf 7305586270103599759372) (lf 53331750412365) (lf 53331750412365)) (lf 3080313)) (node (node (lf 156132597514252) (lf 9150395794262824747036) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115288703129) (lf 108861718052886) (lf 106115288703129) (lf 106115288703129)) (node (lf 1745097) (lf 999900282413105174) (lf 1745097) (lf 1745097)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 8855464076158700388406) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1103492972534120516) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 7674728330355460833316) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433735) (lf 12885426187) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 8855392030659290234956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 6494001586253917896712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 936857586492899398) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256524826167014998022) (lf 6346382606463792283672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 1103464381204840456) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595533) (lf 8781442889593360089100) (lf 132505178595533) (lf 132505178595533)) (lf 1157561459784024256)) (node (node (lf 6375596055) (lf 1053967667600064540) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 96767761055776) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 6125039693076896153626) (lf 122610245066955) (lf 122610245066955)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 112159246352395) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 15033909344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167501956) (lf 1103512765488545886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040039) (lf 891813892429758502) (lf 2040039) (lf 2040039))) (node (node (lf 5436219409) (lf 13422911560) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 136353133035596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 7231916385199915925512) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177905) (lf 8191264204709729747014) (lf 16175177905) (lf 16175177905))) (node (node (lf 88520954929289) (lf 9150449835259330035736) (lf 88520954929289) (lf 88520954929289)) (node (lf 20669964324) (lf 1103496267042521096) (lf 20669964324) (lf 20669964324)) (node (lf 8855446076609772716176) (lf 6125012669280108625942) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3326217)) (node (node (lf 53328528777241) (lf 7822338316140471222316) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144299327646) (lf 1103489671851704356) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321375) (lf 8781442897289941483546) (lf 15101321375) (lf 15101321375)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 9150449850652492824628) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 869299194036617376) (lf 111062083518506) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1153045214564843680) (lf 891813892027105312) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81000834017446539126980612) (lf 918828891043889196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 1053965470992695360) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 7674521149379438624776) (lf 13490512069) (lf 13490512069)) (node (lf 1062978719843958954) (lf 7453367404769078444074) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013756563) (lf 15705260043) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 16644784248) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 8781532959386884407304) (lf 14027448519) (lf 14027448519)) (lf 2007253)) (node (node (lf 120407060603027) (lf 9150593950447406153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 111060070252556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 8781397859094644441110) (lf 1728663) (lf 1728663)) (lf 3244315))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 125356405981236) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 134704134553680) (lf 15235375299) (lf 15235375299)) (node (lf 15906676963) (lf 7305658340891777351716) (lf 15906676963) (lf 15906676963))) (node (node (lf 385035) (lf 116560715481099) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 14631370824) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 7674566185375712411656) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 7674737344151785357360) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295670941) (lf 15301640203) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 7674539165976971395084) (lf 53331750395977) (lf 53331750395977)) (lf 17249018041)) (node (node (lf 10537361549) (lf 1053947876390469660) (lf 10537361549) (lf 10537361549)) (node (lf 12953526425) (lf 1103512760656707606) (lf 12953526425) (lf 12953526425)) (node (lf 2040033) (lf 7453367393773962166294) (lf 2040033) (lf 2040033)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 12886425664) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 1103512763743715396) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 8191246171619522560036) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695919) (lf 954873077803057163) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 14631403596) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 7453232278088559411208) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 999910180299456586) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12282159251) (lf 85772107743256) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 1103473177297993736) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 909828289194442764) (lf 132505178579145) (lf 132505178579145)) (lf 3252619)) (node (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 1432179870104141854) (lf 107762877497376) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122060489244874) (lf 8781370839695903424538) (lf 122060489244874) (lf 122060489244874)) (lf 3309873))) (node (node (node (lf 13490069641) (lf 774702707851493400) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 1917114) (lf 12282290339) (lf 12282290339)) (node (lf 12027628456416746422278) (lf 6272523563778688778248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040037) (lf 7305793449980110340134) (lf 2040037) (lf 2040037))) (node (node (lf 14026940557) (lf 1026932874555457612) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 8191147077034557440008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174948529) (lf 8191291228506517274698) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393367) (lf 8265042148516679974936) (lf 12416393367) (lf 12416393367)) (node (lf 12416622757) (lf 1103464381473275916) (lf 12416622757) (lf 12416622757)) (node (lf 14295916691) (lf 6125039690877872898070) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 87045020344130017658339344) (lf 14631141420) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 1103496268921569316) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 936849887898239002) (lf 1843297) (lf 1843297)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 125355869110316) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 12349390886) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556703776) (lf 8191264180520473935898) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 8412634137495366893632) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 7453115184498247565320) (lf 15503777987) (lf 15503777987)) (node (lf 1117024664420122824) (lf 8191246172719034187814) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14027071633) (lf 13690830859) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 15705210964) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (lf 2007251)) (node (node (lf 1515673) (lf 8265060162915189489688) (lf 1515673) (lf 1515673)) (node (lf 170428463505446) (lf 1103473177566429196) (lf 170428463505446) (lf 170428463505446)) (node (lf 14698569875) (lf 8191075027137100775446) (lf 14698569875) (lf 14698569875)) (lf 3260687))) (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 8265006124671490523280) (lf 7822338320538517733428) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1597507) (lf 1103492971191943216) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7453340377673756033056) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 128654403534855) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 125357211287616) (lf 12416589961) (lf 12416589961)) (node (lf 1646789) (lf 7231817306008113594376) (lf 1646789) (lf 1646789)) (node (lf 15906726061) (lf 8191264189316566958122) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147990675) (lf 1026943869403299936) (lf 12147990675) (lf 12147990675)) (node (lf 1450033) (lf 9150666047623862812768) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (lf 2023655)) (node (node (lf 8043492070650799079562) (lf 131951596797976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107974297) (lf 1103469879702585366) (lf 101717107974297) (lf 101717107974297)) (node (lf 1630359) (lf 7453277321781414592534) (lf 1630359) (lf 1630359)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 864793395250855990) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1103489673596534846) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7453277329477995986980) (lf 15906676901) (lf 15906676901))) (node (node (lf 1302673) (lf 1523719) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 15705112648) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 6493992579054663139336) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 1071961177267748926) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087250788484) (lf 131957099724811) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11879686289) (lf 2007224) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 828753600296828940) (lf 53331750363153) (lf 53331750363153)) (lf 17181868268)) (node (node (lf 2214846487) (lf 1053954473460334620) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1103492969715548186) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101239497) (lf 7674737329858134196246) (lf 15101239497) (lf 15101239497)) (lf 3244331))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 13691732044) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 1103512763877933126) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 8781415882289246978086) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 1026930675532202056) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 9150611993433217990732) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920055308) (lf 828755799051681800) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17248952559) (lf 7674737351848366751806) (lf 17248952559) (lf 17248952559))) (node (node (lf 1261025489527685128) (lf 7379508360984463310872) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12282388627) (lf 1103486371437723656) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 7674728317161321299980) (lf 123709085524113) (lf 123709085524113)) (lf 3514795)) (node (node (lf 12819095703) (lf 119859251085356) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 1103503965234642976) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 7453232287984164061210) (lf 1826911) (lf 1826911)) (lf 3506485)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 106113677893785) (lf 131952938975276) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 1103492970520854566) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 7305658338692754096160) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1269899) (lf 1116976279532273688) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 1053958873922830400) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 5903633718300100444168) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900137643) (lf 7305703380186586021930) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 128658163056740) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (lf 2023603)) (node (node (lf 10404098780955983101962) (lf 112160387203096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107859607) (lf 134702523580428) (lf 101717107859607) (lf 101717107859607)) (node (lf 22817710148) (lf 7305649325995941199894) (lf 22817710148) (lf 22817710148)) (lf 3227927))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 981901279079596084) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1103512762401538096) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7453376406470775062560) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 7822338331533634011208) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399305) (lf 6125039683181291503624) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 891813893100847152) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147990681) (lf 15033491552) (lf 12147990681) (lf 12147990681)) (node (lf 62126769446957) (lf 15705342052) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 8781587002582412951560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3080313)) (node (node (lf 18143888236557) (lf 1053936881274028060) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 134702523662358) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577716423) (lf 891813891356016662) (lf 16577716423) (lf 16577716423)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 55531042021381) (lf 114361960628286) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 7453340379872779288612) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 918839886160166976) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 8265096220299510841420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 7674584199774221926408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 999906881764573252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238247673875) (lf 16107044875) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 16443490398) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 7453250294686092181516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952545)) (node (node (lf 4228112411) (lf 1053965468576776220) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 91270202834976) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950537) (lf 8781559988681230073878) (lf 16711950537) (lf 16711950537)) (lf 3440941))) (node (node (node (lf 1630343) (lf 83571943604235) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 136354073100408) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 1103512764146368586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023753) (lf 7453277330577507614758) (lf 15504023753) (lf 15504023753))) (node (node (lf 5435957257) (lf 1080973869248479243) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577765) (lf 15705145420) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 7674611221371986198536) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363505) (lf 8191246189211708604484) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893321) (lf 12483493912) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 108860778528776) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 7674755338759085572108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3227913)) (node (node (lf 1318945) (lf 1053947877464211500) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 1103478676735262756) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 7674611231267590848538) (lf 123710025195727) (lf 123710025195727)) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 106113677861009) (lf 119859251150900) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695665) (lf 1103512761730449446) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101206689) (lf 7453277327278972731424) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217805837) (lf 1080949679992307723) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515687) (lf 1080983770222166080) (lf 1515687) (lf 1515687)) (node (lf 1477224663142154308) (lf 7231799291609604079624) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458690250) (lf 909828291207708714) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1728659) (lf 1117009263874179083) (lf 1728659) (lf 1728659)) (node (lf 16040468655) (lf 136355147104376) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (lf 1108019663920054450)) (node (node (lf 102815008792731) (lf 8412724187497681911832) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 107761535320076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745093) (lf 7231871356900223533078) (lf 1745093) (lf 1745093)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1080983769416859700) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 134703463465030) (lf 14161600707) (lf 14161600707)) (node (lf 23891583012) (lf 8191264183819008819232) (lf 23891583012) (lf 23891583012))) (node (node (lf 7527046286980976582794) (lf 900819990092513334) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1342097980676988938) (lf 1053958874459701320) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1486230763019452426) (lf 7231844327605877866504) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1957999) (lf 7305793455477668479024) (lf 1957999) (lf 1957999))) (node (node (lf 14295670937) (lf 1080989263955099748) (lf 14295670937) (lf 14295670937)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412361) (lf 7453160222693544607756) (lf 53331750412361) (lf 53331750412361)) (lf 17249018103)) (node (node (lf 156132798865420) (lf 98966515908636) (lf 156132798865420) (lf 156132798865420)) (node (lf 136902151184565) (lf 111060741341206) (lf 136902151184565) (lf 136902151184565)) (node (lf 2040021) (lf 1071957876451164182) (lf 2040021) (lf 2040021)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1103496271069052996) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 8191237164420267802660) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695879) (lf 918844284206678088) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 999907981276201030) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856673923078) (lf 8412417942723020161048) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132504104607889) (lf 1103469878763061256) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 855785093665898508) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 6375858207) (lf 125354795368476) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 134702523744288) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 828750302701420570) (lf 122610245066907) (lf 122610245066907)) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 128658162794596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 5903588682303826657288) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 909828290939273254) (lf 1892553) (lf 1892553))) (node (node (lf 9731940489) (lf 954875280248963148) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 14631469140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 7305703361494888349704) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 8781560015069509140550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349911) (lf 105563317338136) (lf 101715631349911) (lf 101715631349911)) (node (lf 20669964324) (lf 114358336749576) (lf 20669964324) (lf 20669964324)) (node (lf 1745107) (lf 7305604289999667413014) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 1103490771363348516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 882806692369694746) (lf 14967070927) (lf 14967070927)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 8264866511433774596240) (lf 105565196386356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231119024) (lf 134702523875376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 909828290536620064) (lf 15504023779) (lf 15504023779))) (node (node (lf 95117487743109) (lf 918828887084204043) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450149) (lf 9150593972437638709312) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 8191029983444245594120) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 7674728333653995716650) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161240211) (lf 131956025982987) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1053967672163467360) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (lf 2007221)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1103496267310956556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 7453250300183650320406) (lf 1827015) (lf 1827015)) (lf 3277083))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 15704948788) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 13960151120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 7453232293481722200100) (lf 15369789637) (lf 15369789637))) (node (node (lf 647199) (lf 14631256203) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 9150593976835685220424) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 8191075019440519381000) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 7674755358550294872112) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295670917) (lf 15301959780) (lf 14295670917) (lf 14295670917)) (node (lf 12953460911) (lf 16442785800) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 7453205258689818394636) (lf 62127843418185) (lf 62127843418185)) (lf 2039993)) (node (node (lf 10805813389) (lf 9150449837458353291292) (lf 10805813389) (lf 10805813389)) (node (lf 16711688377) (lf 1103473178505953306) (lf 16711688377) (lf 16711688377)) (node (lf 1843353) (lf 7674728322658879438870) (lf 1843353) (lf 1843353)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 13423296584) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 1103492972668338246) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 7674755351953225105444) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581133446) (lf 954873081494143048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8412724216084984234060) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7674593206973476683784) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 999913478834339920) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12282224791) (lf 7084324427007554584600) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 1103475376321282056) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 936849886958714892) (lf 132506252353741) (lf 132506252353741)) (lf 3318163)) (node (node (lf 14966595743) (lf 981883686356418604) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 1103490771094913056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244826) (lf 6272631660065350516762) (lf 122060489244826) (lf 122060489244826)) (lf 3375413))) (node (node (node (lf 13490135177) (lf 102264783069208) (lf 13490135177) (lf 13490135177)) (node (lf 15503515811) (lf 16107651184) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 7674728331454972461094) (lf 1876169) (lf 1876169))) (node (node (lf 10805715081) (lf 128656551280647) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697804) (lf 8781442887394336833544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419117745) (lf 8781650089261079969866) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780617) (lf 8412616101106624823320) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 84671790792716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794259) (lf 828750302432985110) (lf 1794259) (lf 1794259)) (lf 3326221)) (node (node (lf 87046200935750735069642768) (lf 1053965469650518060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 114360215797796) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 7453340374375221149722) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 1103486373450989606) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 828752502127362080) (lf 15101321425) (lf 15101321425))) (node (node (lf 352267) (lf 1026904286984699928) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 1053954475876253760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503843527) (lf 7674476113383164837896) (lf 15503843527) (lf 15503843527)) (node (lf 131407546245347) (lf 7674755353052736733222) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14027202705) (lf 119860995194891) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9150666041026793046100) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)) (lf 2007219)) (node (node (lf 101715631349897) (lf 8412634115505134338072) (lf 101715631349897) (lf 101715631349897)) (node (lf 170428463505430) (lf 93467883945996) (lf 170428463505430) (lf 170428463505430)) (node (lf 22817710148) (lf 8781370837496880168982) (lf 22817710148) (lf 22817710148)) (lf 3293455))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8855355988668131672116) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 111062486171696) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7305793446681575456800) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 128654403534859) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515697) (lf 15705047104) (lf 1515697) (lf 1515697)) (node (lf 13490495625) (lf 7305604282303086018568) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 8781587021274110623786) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295474323) (lf 1026943867054456843) (lf 14295474323) (lf 14295474323)) (node (lf 35737416622125) (lf 131956428636256) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 8191264170624869285896) (lf 14966972615) (lf 14966972615)) (lf 16577781943)) (node (node (lf 8043618172539944263818) (lf 136349643374616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136901614297269) (lf 1103472078725873686) (lf 136901614297269) (lf 136901614297269)) (node (lf 2023575) (lf 8781442895090918227990) (lf 2023575) (lf 2023575)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 119859251167286) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 1103490773108179006) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 891813892295540772) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 1523847) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 9150666034429723279432) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 7231862342004387381256) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 891820490707484740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087519223940) (lf 136355146457208) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16174686381) (lf 16443228222) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192721) (lf 7305658327697637818380) (lf 62128917192721) (lf 62128917192721)) (lf 17249018097)) (node (node (lf 4228128799) (lf 1053958871506911260) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 111061009776666) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950549) (lf 8191246163922941165590) (lf 16711950549) (lf 16711950549)) (lf 3260715))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 128657089052756) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1103496271471706186) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 828759099599880230) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 1035937874518523976) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 125358016593996) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7231889363602151653384) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 7674755366246876266558) (lf 16175194321) (lf 16175194321))) (node (node (lf 153933775577110) (lf 98966247473176) (lf 153933775577110) (lf 153933775577110)) (node (lf 12550824099) (lf 1103489669972656136) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 8191237151226128269324) (lf 132506252353681) (lf 132506252353681)) (lf 3547567)) (node (node (lf 14966579351) (lf 128655344107564) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 1103512761327796256) (lf 106115691372719) (lf 106115691372719)) (node (lf 1576312652513787934) (lf 7674593216869081333786) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522869)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 136350985551916) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744817) (lf 111061815083046) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 7453232291282698944544) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 10201653272) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 8855392024062220468288) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 6124994647185017716744) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 7453277332776530870314) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237139) (lf 128657088217099) (lf 1237139) (lf 1237139)) (node (lf 11879702699) (lf 1117018066544164964) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 7453340364479616499720) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 10404098780955983101962) (lf 8412670144302153367576) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841255) (lf 12349177868) (lf 105015642841255) (lf 105015642841255)) (node (lf 22817710148) (lf 7453223278585886048278) (lf 22817710148) (lf 22817710148)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 8412670159695316156468) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 134702926594110) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 7674737335355692335136) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 918833289358835764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8265060189303468556360) (lf 1400875) (lf 1400875)) (node (lf 1646729) (lf 6493974564656153624584) (lf 1646729) (lf 1646729)) (node (lf 15906676909) (lf 909828291610361904) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474329) (lf 15033171979) (lf 14295474329) (lf 14295474329)) (node (lf 62125695672337) (lf 9150666049822886068324) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 8781650052977196253192) (lf 1712209) (lf 1712209)) (lf 3080313)) (node (node (lf 156132798865434) (lf 9150359765465805717532) (lf 156132798865434) (lf 156132798865434)) (node (lf 12416639129) (lf 1103489670912180246) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568218308758) (lf 909828289865531414) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 14631223350) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342723) (lf 1103512763341062206) (lf 112713432342723) (lf 112713432342723)) (node (lf 196819964190790) (lf 7305793448880598712356) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1695883) (lf 128655745875979) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 8486457149184428113996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 8191093033839028895752) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913600174) (lf 1071964475802632260) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 16644104312) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 16443621486) (lf 12953460881) (lf 12953460881)) (node (lf 114912858317001) (lf 828759097855049740) (lf 114912858317001) (lf 114912858317001)) (lf 17248952513)) (node (node (lf 6375596059) (lf 9150593952646429409308) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 1103475377931894816) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101141145) (lf 8191291199919214952470) (lf 15101141145) (lf 15101141145)) (lf 3506477))) (node (node (node (lf 40133852209157) (lf 105562176487435) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 1786042) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 1103503968455868496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 7674638259462424887334) (lf 1892581) (lf 1892581))) (node (node (lf 3288604689) (lf 13422362631) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 9150666036628746534988) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8191120055436793167880) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507191877809) (lf 8191291225207982391364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 8412580072309605793816) (lf 12416393367) (lf 12416393367)) (node (lf 20669964324) (lf 1103492968507588616) (lf 20669964324) (lf 20669964324)) (node (lf 8855446076609906966672) (lf 8191264172823892541452) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3260681)) (node (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084410014100092207262) (lf 134702523777060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 7305703371390492999706) (lf 123710025195679) (lf 123710025195679)) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 12483723316) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 1103478677137915946) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821409) (lf 855785095008075808) (lf 17248821409) (lf 17248821409))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 14631305280) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154248) (lf 7305586267904576503816) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1071986469458690218) (lf 7453340383171314171946) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 1917146) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (lf 2040053)) (node (node (lf 120407194837147) (lf 1053965468308340760) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1103490769752735756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 7305658333195195957270) (lf 1827027) (lf 1827027)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 14631206964) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 13289062470) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 8781559994178788212768) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980775231620) (lf 1035927978913873974) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342097980609806346) (lf 9150539933640156676168) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 113813212455107) (lf 7305631303900850290696) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897103) (lf 7674728336952530599984) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147990661) (lf 1080989262411497483) (lf 12147990661) (lf 12147990661)) (node (lf 11879702701) (lf 16108044400) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 6272586616372495335436) (lf 62127843434569) (lf 62127843434569)) (lf 2105593)) (node (node (lf 10805813403) (lf 12483526684) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 1103496267982045206) (lf 12416622745) (lf 12416622745)) (node (lf 1745049) (lf 7453340372176197894166) (lf 1745049) (lf 1745049)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 15704965174) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 114362363281476) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 7453376408669798318116) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 918844284475113544) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 116561923440716) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 7231871349203642138632) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 1071965575314260038) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 1053928084912439320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 87970057289736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353743) (lf 882806691430170636) (lf 132506252353743) (lf 132506252353743)) (lf 3195139)) (node (node (lf 10805829787) (lf 15704752156) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 12349341728) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 7453205266386399789082) (lf 122610245001371) (lf 122610245001371)) (lf 3244337))) (node (node (node (lf 9740205138888510980100) (lf 15704580107) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 15302344804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435608825923) (lf 6051162634893771505672) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712081637) (lf 936849888703545382) (lf 16712081637) (lf 16712081637))) (node (node (lf 10805715085) (lf 1026932874287022156) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 8412724220483030745172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 7453277314084833198088) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952529) (lf 8191291226307494019142) (lf 17248952529) (lf 17248952529))) (node (node (lf 10805780631) (lf 7527172385566955733016) (lf 10805780631) (lf 10805780631)) (node (lf 12416622771) (lf 1103503963624030216) (lf 12416622771) (lf 12416622771)) (node (lf 14698586323) (lf 7453178242589612261398) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 53328528744465) (lf 981901278542725164) (lf 53328528744465) (lf 53328528744465)) (node (lf 864796144030826654) (lf 1103492970386636836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 891813891624452122) (lf 14967070879) (lf 14967070879)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 7527172400960118521908) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119008) (lf 1103486374122078256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772459235) (lf 936849888300892192) (lf 15772459235) (lf 15772459235))) (node (node (lf 112709673787525) (lf 954857684640038923) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491657) (lf 123158187999296) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 8781325793804024987656) (lf 14027399367) (lf 14027399367)) (node (lf 16175177963) (lf 7453376411968333201450) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537345171) (lf 136354072715384) (lf 10537345171) (lf 10537345171)) (node (lf 16040452263) (lf 9150612004428334268512) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (lf 16712130791)) (node (node (lf 120409073901723) (lf 1053967667331629080) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 114358605185036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 828759098526138390) (lf 2023647) (lf 2023647)) (lf 3293467))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 9150666023434607001652) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 134705074077790) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 7305676355290286866468) (lf 15369789605) (lf 15369789605))) (node (node (lf 81605370723245044590002182) (lf 125356808634379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 8781370829800298774536) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 891817192172601406) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 810733705035399300) (lf 128658296594534) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16174686383) (lf 16442982432) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 828752500785184780) (lf 62128917192781) (lf 62128917192781)) (lf 2105589)) (node (node (lf 87971467575436) (lf 105563585773596) (lf 87971467575436) (lf 87971467575436)) (node (lf 9150449853405433594008) (lf 93468823470106) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2040009) (lf 8191237156723686408214) (lf 2040009) (lf 2040009)) (lf 3326247))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 954875283671515212) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1103496271203270726) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 8191264186018032074788) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 1008916276754251848) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1053965471798001740) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 8191102041038283653128) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194349) (lf 7305793463174249873470) (lf 16175194349) (lf 16175194349))) (node (node (lf 6715326495144419672198) (lf 8264916047727113371672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 1103478674856214536) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 7453340366678639755276) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 10671579287) (lf 9150395803058917769260) (lf 10671579287) (lf 10671579287)) (node (lf 1432179319744348190) (lf 1103492970118201376) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489179290) (lf 7453223280784909303834) (lf 122060489179290) (lf 122060489179290)) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 900803497418096664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 16644522104) (lf 12282355879) (lf 12282355879)) (node (lf 12027736546106338197510) (lf 828739306377019400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040049) (lf 8191237165519779430438) (lf 2040049) (lf 2040049))) (node (node (lf 11879456905) (lf 128656551280651) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9150611997831264501844) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 855785093397463048) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445818464107209818288)) (node (node (lf 12416458905) (lf 8855337958876459368472) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 1103469879031496716) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 7231844335302459260950) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 87046201075363972919820304) (lf 9150593961442522431532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 1103503965503078436) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 7305793443383040573466) (lf 193520556818512) (lf 193520556818512)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 15704883244) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1103489671985922086) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821471) (lf 7453223284083444187168) (lf 17248821471) (lf 17248821471))) (node (node (lf 614411) (lf 1035911486239457304) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 9150503900445091135552) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 8190984947447971807240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245323) (lf 8191264187117543702566) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7674638256168252833928) (lf 1008922873824018516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 999900281473581064) (lf 6376005711) (lf 6376005711)) (lf 2023651)) (node (node (lf 12416458905) (lf 1053954473191899160) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 1103478675124649996) (lf 105015777091751) (lf 105015777091751)) (node (lf 2785365) (lf 6493992586751244533782) (lf 2785365) (lf 2785365)) (lf 3326223))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 9150503893848021368884) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1103496269726875696) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7674728328156437577760) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 1080958476085461003) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 9150666030031676768320) (lf 1450121) (lf 1450121)) (node (lf 1712329) (lf 7453178234893030866952) (lf 1712329) (lf 1712329)) (node (lf 16175177933) (lf 855785096081817648) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295670931) (lf 1035951068658057312) (lf 14295670931) (lf 14295670931)) (node (lf 62126769446959) (lf 136354475212896) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 8781559980984648679432) (lf 16040714439) (lf 16040714439)) (lf 2023607)) (node (node (lf 8043618172539877081226) (lf 7084324429206577840156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526455) (lf 1103473178237517846) (lf 12953526455) (lf 12953526455)) (node (lf 14967005335) (lf 855785094336987158) (lf 14967005335) (lf 14967005335)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 128655344189494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 111063425695806) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 909828290805055524) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 1523723) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 7305649318299359805448) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796814) (lf 909834889216999492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087519273092) (lf 1916939) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751766673) (lf 16443277380) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 7453232280287582666764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249018081)) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 1103472079396962336) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101239449) (lf 7674755344256643710998) (lf 15101239449) (lf 15101239449)) (lf 3309867))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 125906229436549) (lf 14228602964) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 114362765934666) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 7231916401692590342182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 128656282812427) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 1053968770332934220) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 7305676339897124077576) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194289) (lf 8191264200311683235902) (lf 16175194289) (lf 16175194289))) (node (node (lf 153933775577096) (lf 9150404799263056248856) (lf 153933775577096) (lf 153933775577096)) (node (lf 12550824083) (lf 107761266884616) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 7453376395475658784780) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3178761)) (node (node (lf 14966841503) (lf 12483657772) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 1103473179177041956) (lf 106115691372703) (lf 106115691372703)) (node (lf 192420910841886) (lf 8781397861293667696666) (lf 192420910841886) (lf 192420910841886)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 8412535051706494795828) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744801) (lf 1103496269055787046) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 7453250305681208459296) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1663115) (lf 954848888546885643) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 116561118134336) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 828744803935240200) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8191147095726255112234) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269907) (lf 1080980467862077524) (lf 1269907) (lf 1269907)) (node (lf 11879702695) (lf 15302606948) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8191210127429340741640) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 1270031589472165898) (lf 1053958871238475800) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 105015642841239) (lf 1103486371706159116) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 6494001593950499291158) (lf 1745107) (lf 1745107)) (lf 3293463))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 134703329247300) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8191246169420499304480) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 12080021515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 9150503904843137646664) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 828750301493461000) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1071957878195994672) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147957893) (lf 15033524320) (lf 12147957893) (lf 12147957893)) (node (lf 11215908654132681342992) (lf 131956697071716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523156041) (lf 7231799293808627335180) (lf 44535523156041) (lf 44535523156041)) (lf 3080313)) (node (node (lf 1279039888305635340) (lf 94568469331996) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526453) (lf 1103490770423824406) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 936849887629803542) (lf 1843413) (lf 1843413)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 15369281699) (lf 9150593966940080570422) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 1103490773510832196) (lf 125907571876035) (lf 125907571876035)) (node (lf 196819494158374) (lf 7453367401470543560740) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 1053958874728136780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 6272640657369000624136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317645164718) (lf 909835988728627270) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84022336846697872777953286) (lf 16643981323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 1103458883646619656) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573325) (lf 7453277316283856453644) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 1103478676466827296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867118911640) (lf 6051252716781923729434) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 109960223064075) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 128657894359136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 122059750096976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974503) (lf 882806693175001126) (lf 1974503) (lf 1974503))) (node (node (lf 5436088337) (lf 13422878792) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 131955086458956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 828759097586614280) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177937) (lf 7674755370644922777670) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253527) (lf 1053947876122034200) (lf 1253527) (lf 1253527)) (node (lf 2523189) (lf 111059801817096) (lf 2523189) (lf 2523189)) (node (lf 8855446076609906933904) (lf 8781559983183671934988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293449)) (node (node (lf 35736342732825) (lf 109962706092076) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299327662) (lf 1103486373316771876) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321423) (lf 7453277323980437848090) (lf 15101321423) (lf 15101321423)) (lf 3244351)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8412580087702768582708) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 1103492970789290026) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 882806692772347936) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81000833945388945089052676) (lf 102266124468235) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 8412724209487914467392) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 7453160220494521352200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458493610) (lf 7305793452179133595690) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 125358956118027) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 16107913328) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (lf 2007269)) (node (node (lf 102814874558611) (lf 8855446045267516456984) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 1103492968776024076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 7453232285785140805654) (lf 1728711) (lf 1728711)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 123157382692916) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 13557497930) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 8191291205416773091360) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 7453205256490795139080) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897071) (lf 7453376415266868084784) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295474309) (lf 15301640199) (lf 14295474309) (lf 14295474309)) (node (lf 106114751783085) (lf 16644915320) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 7453178237092054122508) (lf 62128917192783) (lf 62128917192783)) (lf 17249018041)) (node (node (lf 88521223397517) (lf 8412580074508629049372) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1103503964563554326) (lf 16711622837) (lf 16711622837)) (node (lf 1843401) (lf 7305793441184017317910) (lf 1843401) (lf 1843401)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 12148121765) (lf 9150666024534118629430) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1103503967650562116) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 7674737337554715590692) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695903) (lf 954873081225707592) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 128657491853388) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 7305658325498614562824) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 936859785516154954) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12282175639) (lf 9150287705672744402968) (lf 12282175639) (lf 12282175639)) (node (lf 12282405043) (lf 1103472077786349576) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 891813890684928012) (lf 123709085556937) (lf 123709085556937)) (lf 3227907)) (node (node (lf 10805829783) (lf 131951865233436) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 1103489671583268896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 8191075029336124031002) (lf 120410684874907) (lf 120410684874907)) (lf 3260721))) (node (node (node (lf 9740205143287027277830) (lf 1105931) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 131957100331120) (lf 11745419427) (lf 11745419427)) (node (lf 56630151028807) (lf 6124949611188743929864) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974501) (lf 7453340380972290916390) (lf 1974501) (lf 1974501))) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 1053965472334872660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697860) (lf 7674638242969750470664) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248952497) (lf 8781587036667273412678) (lf 17248952497) (lf 17248952497))) (node (node (lf 101715094462601) (lf 7822320290746845429784) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170917) (lf 1103512759717183496) (lf 12148170917) (lf 12148170917)) (node (lf 14295916739) (lf 8781343815899115896854) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 53330676293657) (lf 116559775957036) (lf 53330676293657) (lf 53330676293657)) (node (lf 860289795624386718) (lf 111061680865316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 909828290133966874) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 8855337974269622157364) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231053472) (lf 1103489672657010736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789635) (lf 999900283084193824) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 119858310512651) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 1053967670015983680) (lf 1515685) (lf 1515685)) (node (lf 114912455614601) (lf 5903651732698609958920) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726117) (lf 7674737340853250474026) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147957907) (lf 1785991) (lf 12147957907) (lf 12147957907)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (lf 2040055)) (node (node (lf 120409073868947) (lf 125354526933016) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 1103503963892465676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826967) (lf 7231916392896497319958) (lf 1826967) (lf 1826967)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181763) (lf 14899675230) (lf 42336097181763) (lf 42336097181763)) (node (lf 125909316706469) (lf 7453250307880231714852) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 15704997899) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 9150611991234194735176) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 6125057697579801018376) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 909831590682116158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954848893111255172) (lf 1117019160485757030) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607919) (lf 16443031590) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395921) (lf 7453223273088327909388) (lf 53331750395921) (lf 53331750395921)) (lf 2105581)) (node (node (lf 1302559) (lf 1053952274437046300) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 1103478676064174106) (lf 105015911276715) (lf 105015911276715)) (node (lf 1646745) (lf 8781532967083465801750) (lf 1646745) (lf 1646745)) (lf 3162411))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 119860459159628) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 114362497499206) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 8191291207615796346916) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 9150593979034708475980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 8781397851398063046664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107217) (lf 7453367415764194721854) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 1053936881005592600) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 134702523547656) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579089) (lf 7305793435686459179020) (lf 132505178579089) (lf 132505178579089)) (lf 3449251)) (node (node (lf 12819095707) (lf 98967589650476) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 111061412429856) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 6494001596149522546714) (lf 120410617757850) (lf 120410617757850)) (lf 3424565))) (node (node (node (lf 1138699) (lf 918817895927611416) (lf 1138699) (lf 1138699)) (node (lf 15503581351) (lf 1053952276852965440) (lf 15503581351) (lf 15503581351)) (node (lf 13490512067) (lf 7231754255613330292744) (lf 13490512067) (lf 13490512067)) (node (lf 1974473) (lf 7453376409769309945894) (lf 1974473) (lf 1974473))) (node (node (lf 14026940553) (lf 1080976069815566412) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027648652) (lf 882806691161735176) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023669)) (node (node (lf 1319065) (lf 109961363914776) (lf 1319065) (lf 1319065)) (node (lf 34638307581975) (lf 87970325725196) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 7305631311597431685142) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028256) (lf 1103512761596231716) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 7453376403172240179226) (lf 193520556818464) (lf 193520556818464)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p29952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc08582d703220acc7facff50f353ffe0e5808300c20c1c1bf8da3192e366c69980e9045600ec16b82b50f861f043e3885310ca20bc3b5877f0fa61de40388075017a0cc41978095013207bc24485010da614d42698d811b8e040c2b547f3905e1fca3ddcf7903223ffc3dd4a4d8bba293282ece7306fe36b2407c7f5101d416e4318794a0b3020407182db0082025282bc03308dd415604581e1208d0e2e03481d707160572829c1d701b53f5e7eb82b4a0a30c643684f73817a1b547b9504f85b6038c7bb427180c209c2826c0f10a0e02f23c1c7830179412e0d4818aa01301848045049820a146406d5047820a411628d80da9f3f3e7c04c5043844e09ba820c33b01b50cf619e80daa07f1ff43b3503d9f261ffa79bc05d1e6d40ee0d48218a07302f4405877e8967109c259503786063de281ac7ff101721944055033811a0c3406d44cd811e13321a5c34b01b52006080821a801302f43be878110c6214c3b38801001211e2268c08f09a140be0e58083205d00260048074a0630dfc7c1502f82160dfc7e1502d856a00440c5502b80760262814cfcf0f853cde1998f371ef1409e40d85468f0f1e1c05e50258f164082811c0bd0efa218c3b38074a04301740b08150a03f1df405e4f739ee60cca80ecf7d04e11e3e3dd882f0f1e055280dc4290b2611a2809c05d20253e1e7c387c2a0333f3c3ea501782c2039c80ac05d00ed404e01e8070a023058407382fd1f05403e02e8f70a01b0fec1994fab8bf6152a7c1c05d1f5620bc3dd826f0022001c7c14fab80ba1dbc3c78faaa01701740b081528fe3211c3f8500982160724042837f0316053c7c6cfa10f311d5600b80bd1f1a1d52803c82f0f8d3e460468f90a003072c0419000a00b08bc1795003821a3f6a800c3d703161fcc7ffc82f0f393e7e7cf80bc9ffb1dfc05e4ffb8f5607e27fccfcf0eed053e085814e9fef0c441f942af810a0aba7fac8470f893fce04a8ff18f8e20bc3bc4fef811203dc1748fc09fdb21643fb475b8eb6208279ac5710bfd216642d88588f0b1e1405e482390ce208a3dfc7bf1e6a0cba7f5c28707293fa6108841e9fcf156c37e4fe583be0fda7f1c0f51f393f8628e80da9fbf14a42fb4fdd81e61d727b6c0c301923db27edc06703c60e240ae4fd9830a101c07d82189faf02f47c687c09fab218c3df4fd382c201c27e8c8530f6d1eae3d58fcf90a61daa7e6c16103f13f0e02f8fc29f970e9c1fb4fc98206184c1104fc781ae0fda7e2c36d1ec73d8c3964fc3817a1e043acc7590f1605527d2c7c11f4a0cc2796c0491e591dd643287749eeb3dd41984fc180a202b27d7c08500c208ac7d782b11f7f1ed47dec8650f813eee10884209f7301847d74fb7838206ac05e80971f3f1df443187728f67038c16d83308ebb022402380ac8eb702f43ae87868ea71ecc3dd87530eb61d9c4018f9e9f6b1e0405e4f9f9f3e01d27d9c85310013ec63dd882f10053ebe11582709f5b109c23e4fab80e200140a74fa9812a0cbc7d3c7751f4b21943e94fa3811e145c06d4fa190a61e2a3ecc75b0fb13e7e004847a9f3b02240dd8f6c9f37218c3c44f8b80be3e2a7ccc05f007a039c0b08f7180e202f47b887669f2f211c3cd4f9590c61eca7c9c8650f2d3e4611782d08ffb218c3fe4f8f831a02f43cb8f8d90ca1dfa0d2c08b03493e2e0858f89817a1e047c3c7590f1605427c2c10d02b93e0e0a780710f12218c3b34f8181da3dda7bdc08d1ef53c960478f249eff1d6c3dd4f7d8f7602f43ad87849ef70c5c16641a78116069a7bcc22b04dd069e08a81a69eef0cbc7bac0bd1ee71f447b8c8630ef93dbe14d84209edb013c0564f6b8186213e06283f68fd3164c0a147618ec2213a3b2c25f1e750fc604581a687df0fc406a83ee84731d943f44237846e08e43894f6983e217fa7b3c15707313d9605084fe9ec7215c3eec8670fb921a619183fc904b08cc01b47e790d21f9a3efc1f307fd1d7e3ef83ff0ebe1fda3c9c85b10491d8e3b187929ec30f241e5836505953d7e7ac87129ebb1e841a9c85b0fbd0cfe1a9833f01b53d6e36e87429eb300c4019862c9eaf028410781bc9eab08f418c82ca9ea7083405081bc9ea31c043a14f4f862e0b227a6c31505953d2e355845f09ed3d2635084bf09ed3d1e39585fd0ae3216442d88348acf159c06385709e8b007401984689e8708c411783cc9e830f241e6808d045e0c5c1654f3f86ee044409e4f1188623c4279ec08f0a3e10c42684f3b8e360ebc1bd4f3986623cde3d98f3590c61f42799c0c3018e17da3f5c8630fd53cc606380d704353cbe0358723090d3cb603280fb02f601f23c6c8470f193cae243865d8ca619743894f2986b20dea793c0cd01a600da119c23104661c4a792c52109a13c8e39d81870b9d3c8607d81d702e2086278fc52901b53c7628185489e3705fc2e74f1982d2088e086813e843b088c061821c9e2f183478ac51b0add3c4e18986ce9e23023c28f84c88c2f185c3a1460b8c161d0a787c51b0ade030c2fb4f0d8e9e1d0a24bc51900d6125c21484869e1715f42bf87110e060dec12ac26704aa00da784c7030e853c1e11a82c89e0b1cb43198f0390ae20ee433883a8ac71abc3a145538aa6158c06d45798236068a2bbc5770af200da780c32b0db53bfe11a831505093bf629d854115bd) (ReplayFast.packedGroup 6 0x5dc00b82b11bd239846748083039601843cb8e0f0efa05b474947e98c5200da3bec10d009e0fec17f806702ba030c749877d007a00fc71f8e9906f21fa23cbca4302e63a4a3bec0e90112168c2cf8e9d1d46144405e8f770efa0b4c43180b10ece01d4247848d1d4213c474c42b182ee005c69d82b10f2e34fc0b68df69a7f08ac04282ff03960ad43e088650fda05b469f8e1a8f2f05b473942b180ce1e5c030822b1c96329c6ea810d02ba37dc0f28e0301ae030c086804f07f60714074808505fe1e040d48e9510ca1f0415882d51bba0de40a18e7f017a1df443187a70fa207f480685f90bf61b4c7008edf8b6215ba74ac77f017a39fe28885a31bfd1e06061804f011204f47b680af06f21e02725c22b00c2021417f806703960ad43e088650efe1fb4086815d03ca392c07480bd1cfe0fec71985110b4638aa73fc1cb05fe0f62725c1cb05fe32dc69fc3fb07b11e5e04282ff00ce378c70681cb07f604340ae80c31a7e21943cb87c1056a1e64008904a9a7f1fb41ec4d3b802e29360b48a42948b05cc7394a4383ae1d760338f8482f703d404480af015a086c0bd821882ef05dc3ae478f80ce075c0b8815c8ebb0aa47564177802e1e3c0bb875c8f031abc178475d85523a4a0bbc2ff010a08ac3c0875d02ee34dc6ea82d70f6f0ac43e088650fa61eda0bbc22b05fe05dc6ac8e1b0f2b038c16b81ab0f7d05de115817705ae0b5414e8d3e82ef05dc17f8085056a1f0443287d30f86214c3d887b71a76038c3df80490f291efe04282b50f8e20bc3bc818b000a02523dbc2ff0f6d1e560d48d3b021a04f41b583791c0e0104122475d8f2a08ac04282ff03960ad43e3882f0f3a063c07981a90eba0b4c15487c110ca1f4c17f8e1b0f6f03b41fd832e8f530ac43e087c710ca20bc3e98779065e02541fc903a8f2b0aa46fb418b810a072c3ca818a8f1f39843c08e0d07f603b417f878f1ce51e6e04287ad0f52211c43287c50f2e40b23c7c085053a38ec11482d50f7e0ad23c0c06703ae05c47c2443f9fe60aca0bdc74f0ac5005e00b817b087d11d6725829d1d7d10fe1548ebe82f710fc6f78e6b1d1a368c04181cb02160184183822b06fe11d207dc2ff1cc2378c6cb8d47010a072c02f810b01c60b5c15987c10f8e2194417877f0fa61e7405e818b035206ac70680fb02f63cb419783f90432076c743904d0a223a1424f8e7e887f0bfc03b843f1bd2366c0e5837f1d26042c030878f00c20a748218e3e887f08ac04282ff056a1f0c42987b700c20bfc7bc82a920b9053e0e5806106fe053a1edc05f1f0d01de1548e72802f005c21f8e771d6237ec74a8d0d1b6a018417e8083045603a40e4807702be058471180f507b501de08581c901d208ac04182fd00c201dc3cd87811c451e6e07a8f9d05a61e6a03bc04f039203a4115808305fa01840d481bb1c461e24809807100ee290c725803f091203e40508edf1dca123c77084290c8a11aa3c4c10b03921d9c43187892041290e07480770912290c15887c110ca1dfc3d487d3017a07ec19885010bf214cc369856f1dc9290e0748071007e3b7c03b808905a602c426984f11dca07fc2478a431dcd1e063c08faf056219243e187c110a621943b5877f0fa601c403b80bd066200fc23b8a448f03058407482fd00c2022416982d51c96014405680b501f2134c77281ff1dce40944298781017a1414521c59b1dc11fbe01a803304d23d2c0a241ffa09a141c2fd877d10c61e9c40d81ff065615221edc1bb1f3a0f6c1698ee705621f04432877f0fa641341978ee507f2184c10e479b9f0e0ac23c5c0830fdd10fe00b843f1cd6398466c8de31b2e02140e5810b0f1606423ccc08501120ad4159822905a63f0471d478b81d2017404282ff0f321e6c42988470ed61f1415a82b3000e0b4c7f18fd31c191d6608581cb010a0bfc0c8805d010a1e643cd8853108e1e2c3e2814f056605841698fe31c1910fe00b8061060e10fc82e837f1aea368c64b8d9b0106072c11582b50f861f1c429882f0ed61ec43ce80e9010606440c78109000a06a4038815f009e04f41b583791b1a0b54122443f860e018421f8ca71bde37a46ba80850456073c8088f791baa1edc42987c31fc60b4c158443f860e0184041843f03960c1c7468d9b19d240440748e0f1f0603d40af81bb14860f6e0ed86090435005e1ed80168eaf182410e4475856a1d643e1443f84560ad43e188530f6e3de200bce771d6237ec74a8d0d1b6a357403082fd010608ac07481c9021600ec16b82b11f5e1f0c3e087c70c92214c432882f0eae1dac3bf87d30ef2005c03a80bd0662026421f8475148b14d476f8ee1092e3b921edcfff07b6378c6f78d371bd2018418380811f7d0f6e7ff80830396417c0e58083060e0f6c7468da30456042c3f7c1910f2b3fd415a43db860e01840e5879507f2418c08583db0eb21fba521c3cb148a1eee2bd85e08f2b29343ca83cb14851e5618380610396020c1fd906302161eec6748d4b1c1e03a47c1803b03b6057c304821d044206a4081818d1d421e643cb879510a62194431876b0efe1dcc03a80bd0a5e025a833c5f720cb15ec2ef47bb860e01840e580830f75418e18380610106366c6998fbf9ef20b5c7df82b2a0c31a8c1794fff9ffe378c1bf8d749fff020c0e58fff20bf39ac7308d971a8e)) (q (ReplayFast.packedGroup 6 0x3e1432486d30d6a349c69fc31f0d9d319e044822b00c20bec0428fd70a02141c28285091a4a346c69381e700d63d3a5efc17d04311d5e5ef8fab1e9a03a460682fb002e34fc081875702be3c1c3b38071007605f46ac475781d208ac17d87571dae356416b803b055e3e143e190071f9e1de403a853b10911d5e074822b05f6101c3b58f070ee61d9c3ab82d7007621247c280750a76319a3abc22b00c235ac69981c90216021415a87c51f7a3e5c7fe818d0a0e06a43ab8d6c9f4b01c401d8d589e0f08ac7d24d3f9f563d340748c0d04560bec00b8d3f02be05f46ac82d700763c1a69fc1d901d208ac17d87a91ab207641158061010a101c3b582211a66072430986091ad635b42838fd68b5316a469f47a981d20bec04282d700761ea27f8cfc11e513d567bf8f549fb3129c2e74d9786fa365c3e04fd388121ce41de4fc183523efe0c68ff505693eae5ef8fab002d3ede7e780749f5f149c7d6c429090d3eae7d58187186d3eae7d58c36845303a417d82d504513eae07a81d9080e06ec10c4fa98ece3e967ea82b49f3f1c6c38a83bc9f3b18543a141178712045a7ccc6a305e13e1e0f1875c82a3072408581509f0b0bec7d282ae9e9b3d345b74f83885212642364f798d421d0a7aac5110f093d3e18f80da9e9b0aa461b4f4b8c8a11b279fc0071e6f3f3c0384f2b885211b2794c04f028e04f405680b5006203e47a582689e2f042c03887671f362142114c229007a3c1e157902900e13bfe02082291dcf02547f882ae87b70f6c1574ee18206086a758c42f085a1c4a756c31f07e939de0be817a822f3f6c08b83cd07dd0f5e03880778ece3e6c0a84017802e01dc1eb8e8d1d6208ac18280fa9cc30bf471dc0e300820b6c75643d787ae3062706c1030ad1365e3dc878d02a9351e3e18a459fa21f023f7c6090c263a8c2838ea082f7013c0dd817a8fdb0ad47de87ec81f70df407d47bf8e4e0e521cdc30505650e4e1c9870b07351e6613987599f6211ea1ebc07705fa005c1be82b3845603ee3e087b51f7a0ad203bc01706fa378c73b8e611cd60c140e580771a8e0b5c07182b30f861f147de90071f9e3e843f887d30ef21f1c1fc83fb1c1a39cc0be80fb19b200ec4248095035208946cb81d70432040c74283310a7601d2112c10b02a903ee6a380e31cc20b5c6f180fb053a3c8471d81a904521efa03bcde31cee072c73083051cd6005c1be808900ee33643ac8d9700ce291470683fb07ae1fb47de804f021a0ad41598225002208a41698037200238ec0d48799016a03e43f783791ce529166f187591b2e29146f187591b2e075c0e581bb01ea0c1410c879907f21f143f883d683ff03c40ff47bf860a1efa3f7c0210fdd3ab60408fa89d2b02048274e7f81023e7a725c0612039353e0708fb69a7f01ac7954d3b85fa3cda3a9c0630ea5290e0e18f9883170c140c548678a0e3eaa432c2ff201912ce04384b290c70c1c817485b8a1a3eb2429c06b209121460e190209097070c8084849810240aa423c3031f5d01d602e807480e30174038407380ba01ca137c06104dd02660408098831b020c0c641918106064223dc06308f50256040809488f3018c23c447d80c611f20c7c083031d09d6030827484e70184139415580be05520a8c05f02a1054e02f81528963021c25840978102025a41ec53d09b90ad604282b485670214159438b82e60e2a3c8c85b0f2120e642d883c9023219c40847c990ce1f223cfc8670f3d1ec642987b09013218c80f47fb90c620223fcc7fb0ff11f963fd87e48f9f1fec3e74837907220da414c8391051205e41c8816900f20e440347a590721e92422c851108920564288814900b2144402483f90a220fa3fac7f5109520c63fa883090431fd4410482f905e2122416c84710591eb642387ac8f5f21943d7452f81ce017429747c783960c141eb47c180c240da3dbc1d91fb11e760468f548f2f02347a64795811a3d3a3c0c0551e7d1dfe0818f168993023c26440b5811202d2058c0890161132e04784ca899f023c267428580d20a12168c08d05a10b2604682c88597023416542cd811a0b323bec08d1e0d0b3e04682ce890f01ac243415d80ce057203ec06500f902be04480ae815b022405640b3811202ca323c7170c8d0dee38d837a8af3022c2bc41a38116068a0d0c08b03411dae0b6900285631c6c794417780d23bfa00bc017188d02f63558742802f005c0bb82b1017a37bc7358e8d1a9e020c0e5830704560ad43e3882f0f3a0434756843f1c2606ac0c7443f80ce075c0b9815c817b0bfc52680bd1bc634dc6f48dd501020b5c11587b6817b0bfc04181cb087e018405e8ce9182e352c70780e900760fec0d58fa905a60b6c71f852f1d260de40af8055021a019c0ae80c90b4616642d281430466164c13480370c3e10ea297cffb00e102f603081cb01060bfc033822b1a7e043415a815d0f861f043e380c301ae07944298865105e1dac3bf87d30ef21e0407480bd0a5e1df43ca452f81d20184041879500760b5c0d5807520560cc424484d30a5e1b4c2b58e308f2b35b428885a31acd1e0617f8cb70f2a320a3bec2d70f7d10fe04182ff1cc233647068d4701d206ac01d82d7087d0ac600b82b11bde39ac746808303960c1c11582b50f8e20bc3ce8ead02da0434041806702ba1e040d4818e8563) (ReplayFast.packedGroup 6 0x1bec68682b50f861f147d087f1029e1f1c64b81d702d2086237dc87b060608ac15a87c30f8a3f443f881710f8e3c820b8c2a320ba1f020b6cc0d060608ac0b681710c1a063e15a87c51f2e063a0b8c16d181a0c0c115801702e234346419009056a325c3e281d702d21fc40dd87c7043105c60b68c0d060608ac0b88d5d0316402415a81091a661f0c3c781859fa21d5a0b8c185037605c20c2cc0d037606120b6c017181a0c0c115808500c205b437d860d054e34346418089043e0ad417687c31f7a3e847fe814f0a02325c03380db03ca349428385151a46349c37687ee90f70a8c75f46fb82da06a460683030456021403081711a1a320c0e58089056a1f0c7de8fa11ffa053c2808c97093f019c8294171981a0c0c115808500c2005c032849f1aba072c15a87c31f7a3e847fe814f0a0234cc0eb817101b60f2c43d449f860608ac7ee82d3055e1f0c7d083411e420a8c75f814f1b5905b60d48c0d060608ac00b8313030a127c6868c83043e0ad417687c307961a5c7d08969029e325c0b68d02893f18341898303045602140308a470df635746b78049056a1f0c7de8fa11ffa053c2898d331ace05ac24f807c948f0c4c181822b00c21bec72d8d6a8df706a437d460d83960704711421f8352013c0564185802e0c4c06a8303045602140308e5d043e06143068a471a1a349c69281cb0a2a3f5a523c0170626035410f860d1e421bec6ae8d6f1ada34cc28a8862830b035410c8017062602140c28e5b0df634347218d268df70cd47ee4185802e3b946918d6b0df63c840c282ed072641741e58a469cbb0cdc2088d591fba340a72dc0851aba35bc721c1cb0a123f5a37dcd231fba35aa379c6fb0de61d0a709c0df007601c2707c60d043d1f1e1fc84110f8e0df4526905c9b4700443b38071000a001c0c54011860a416c7ea8da300220ad26f7c1d908160c446cd4db9830e184c39d85ce9b47072c0c64d9b87e60fd46c6c35f079933d635482f4948f1a5c5234ce987c6036a612c31103ce411a60bc1e707ad2f0e09f814702220dea3f7c6cf0d9a1ede31186988f131afc06d475786fa1f0235aceb108d90e462948d3e871f0e441c7871287af0c7c78f42478c3a1a620ffc69d0d3105463e08f551d9d045e3d581fa802f30dc00b8c2480ef0b6477f401780ee005c60682fd022e03b40a88de91a6e08ac16b82af0f863f3c3b58d750552329c01d816100e105460ff8c1905fa08ac5cc803b02a107fe0ff82a919d108a626d809683ff07fc154876b192d07fe11582fd0552042c0e08c8303563efa0a8c0ed03560b5c7734117981a0bf403b8017022e37a469b8dd504560b5c07181d9055e1f0c8038fcf0ef20544653803b00e201d44248f8502be14ec3d481031c01054614e87b71bba06a477f4117981a0bf40308077002e1d5c6a58e0f01c60aa4674811702a2057c20381d9010607247e48d4b00763a840ff88090ece01d42448491091e3a6474e80570852164c234846d0d5613ea0ffc1d90a021fbc28390671d45045e1548ce901c6045c0a8c76b1b35045e01d80710ece3e6c0a84077802e0aa403b8e6b1bde33d408b8e1303fe058411441ff81ce07040ff82298ed6368a0ffc10b07ae00f414f8e42822f37bc74681171b46072408583030456101c0ec8fc101ea2f7a0b9c6f50dde1d0a03bc2a9002e07fc60b8de919d203a43b58d9b0392042c73b8e0f00ee0a7c71f407782c201dc8094117880e05cc08b41ff978a07fc5e180ed181a005c35a876b04520584253873b048e0b5472e424784560bec15788471f0a1f0c32486d30f621a0c317829f1b1a00f412342298ed6013c0e080f9045236e416980b109e2397411480ed0f120a7c7274db981da03e4115806105f602141578f850f863ef43698fcf1f423ff403890150a02001401f84890ad613c44288db898cf08ac7f9453588121d0a0ffcbc503fe03d47fa8c0d002e1ad40c185348f1300fc78b45358382037411580610ed614d43b5804f01ba08a47e98e5b18ce028414f82291b1a1e240389015007e12242478e4f20363952633c2d30ed6013c0e080c3018a08ac17d8f291b1a042c425837d18cd3ca61bc8f289cb71dac7e982d30452070411582fb1cb6371c1bc810b1fe13fee78387669feb1d5c6ea4fd3838203b4115806105f60abc7e987c31b8e3e8408588509fe7042c7df41ff8552005c5e181ff194e1dac6ba816104520a7c6ee41ff9786303400b86b5009e0704076822b00c21dac0ff853582c2371c29a8e5d853e363229ac2fb010a0b5401e82af1f0a1f0c7de8fcf1ffa14d403a41ff8456018414f8229038203b417d80851cb636347e982d30162134c3c481ff202a3974247859b1ca93f4e17d8085055e3e143e18fbd1f9e3ff429a90149787005c3ab8bc31baa39de0ec8e769f5720248134f4f806209a27a6c123049a00da35ac757181a1ad407980f91a4603b40e0822b00c20bec0428fd70a0e1414692859b1a35365e0d4814498cf0fdc1e68fbf06b20d9c0d4813c8d6b005c606875703820aa435a815f0ed6325c085804f04560bec63382d31f8202b2633c22b05f60f6a35ac017181a1d5c15480ed038208ac03082fb010a3f5c6338d230ed6325c0858b6d009e3d3466483790d6a0b4c05884f30e86365c7e946b58a0208ac35a4f4d8a0208ac16a86b5908e))) (q (q (ReplayFast.packedGroup 6 0x20cc411858690f707dc3014803887a18c23f8c6210c3e00da3f6c5750bb11fa60cd834b8af6176a19cc33906951f1e3978fed07fd083e107820501b50b7619582dc8f8720643e782de8f470afc34a47a1857e0f1a3cdc22f05951e3e04380810f151d5e3ab87a08f1714f426f4779810602040f981ae8eaf2164397460d8a36159406d4475862e0f0c7f243d7902a1e8a006c06110063ecc7bf8fb5001a09c2182c0870a1e2022174c08901ea036a15ac053015d0ace0818e0e848f11ec0f4d03f00e907960f28c9103a6326a0f2c1cf03a2343a0e5c1db020641120d2c6230d25063e2f9818b8af617620bec1dd022a06820b6c6af09f905ae2e9857882d3031c0628d3f0c461b320a8c3fb038a14ba0a7c57b0bd2176207dc10f03aa06d40d040bb81ca010c26d8098816f1a7c12340178342069408d85d88023005c0a78011002e11d405b80dd02d2039c07580df07ae054405d815f1ab21e6c7f181bb009e0bb4174821d17861c6430b40bb81f602ec69b40fb88220c0c11580bb02d603ec699416b82be042c3098221043a07640d4818b1ab902ee181822b1fc606ec16982ed055e02ec0be41519ad63b5c632815f08223f8c0dd82ed1f3a087205bc475060608ac0308085002205a405b81511baa05846fb8d750ed6167c6fd8e03038a168c6ff85111fad054605b816908ea0c0c03080850022057c00b816b02da063c0e5810d0ed6078c0ae8ed91c360df42d181c702a1072e0e583d6831f079c0c7416d802e004423a8169016e07940b682a51d7d05b60b5816d03d21834181822b00c20c1415a87c31fa2168c15987570a2a144477947579de2144c77d42b38dda0aca1cdc0ab03790ace06b8f130c9209c20ebc03d00e905b60af82b30c1a0414181822b00c2075c18282b50a02401c3bc816d02c2372428a85111b96370418986ed10a6126c044856b1a66134c01d81ab012d079605b860d002e004423a816902d6041411580610a360e6c0f281d7060a1e3c0b086050b3637042898dcb0dda129c2b746fb8c561fa21cdc15f07360ace086815d06fa0c0c159439b8c1a05b40e5c161054a36b20c7c6050a36419a0b6c22b06061d5c6c0416b83960e6c0b5876b186d05ae0b6818f02c21e2c0b5418f831e05aa1cdc59f02da1bec0b541cb8c1a0e6c0e581e5188e08ac03083050b461f163e285070a223bba3e2cef90a0a3bc20e5c39b0c1a08ac03081d703d20c143c781611b8e14140e5478f84560c0c15a87c31f423604085837f02a90e6e0af878f021a05741be839b188d1e3e3068303045601840eb83050f1e1d5c3c5478f8456075c3068061060a1bee37d816117651bee71885050b3638aa0ebce2302c236d20e5c59b1b81063e71885071c6502de00b80b7002e11d437d818f06221e3a0c7c017002211d437d82a5031e06fc0eb830304561d5c6d6418f8202057c10c81a91d7e0c0c11581cb031d1bee181822b08161bea3e0c62d0e251bee20886fb1d7d1e6e2088fe30376013c17682e917861c6414c478f83b2366a3c5cdc70a0e37223abc10b0f151bee3f687c68a4b10d4219871288eb39cc1528016860b02141828fd68023005c008814f854a3a4a008c017002202de1528df6802300440b480df002e02dc1528d58816f00440b480e701ba005c05b83d7081607640dd817f043102de008816901d6039c60680b7002e0f5c1158fe303760b4c17682af0f863e847e887c106fa29340a7817d07b7417475f417d882205f410e8f9f0c2d053e772814f1b8d0f5e1528e1a8533105c3a141718a32121a0b4c017054e0a9468140fb81f6293205dc37d1a8d00460088c1880ef0d5c1bd4011981a005c008807702e202ec1528298817705a46f780f7011207340e080bb037e0c44181816d1c66019c10f83d7184a149471a8e311c56192c24787531f710a8e24c8486830b141c4044169830a05a214cc3031e0e1d9c7d2418586063fec0c2421f80ce078c06d4185a02601c400282a5060608ac7238fc11fdd01de0088077002e30340b8cdf7060608ac7d49013052e37720b4c303045605a203bc0770396311a03bcc0d00220c0c115807702d30ad4181808500c21f0c7de8fcf1fa23ff403890151f72140401f803b091211dc3248d611f5a359a03bc017181a004403b8c4682131a8434c4077860608ac04280611b460ad40d487c31f7a3fbc7e78fd11ffa404c03890151f72140401f848908ee19247278fad1ca900466068017002205a403b80fd01ee04046418cb7035604240e0817080ef0a9c03b8109992e1dac68140779a060c0c0c28c83021232dc0d58077052e3322084c40503b204240d48bde830b042c0e4830304563efc08581c9060608ac10f82d307b505c61818c6682db07040e48d8082d70c0c115808500c23f5a084c303045607247f94011981a0c0c115808500c2005c08480fd01ee04040828ca71a1a32dc641860d1a4606ac3cd8fbf056a00440fd80051f7a1dcc7fe8531012d042600b810902d3329c1518df68213303400b816d021205a45b7830300ee0a641518e4682d30c0c11581a9035632dc7118049056a1f0c7d087b1029e3604086816b053204f4703836b00820b641224109860608ac0b481091a1a402415a8c970f8606145264109860601dc23a83030456062c15a81090f863f440b887570f1d05a6181822b0352) (ReplayFast.packedGroup 6 0x1a542688d248eab122c24785330a72052c06980cf00ca1d5467f8d1711ba17dc0328b651a2e15d446f85df0e86112e06980290895237e0328b6500d233542ea8d13084e12c44068fb31eaa3d6c68c48dd8912235e0c185ce9167109c258487d83923e2a437c029003220ca3aac029003212243aa88338cee11b23aac4890a6e190638c87428a8b090c31b453780520064353864108d5112e353869d0995110618482fd1a121b9c677426d8ffe3402123c015000e091a135c6a70d4225020a5d07102961704340867d210e21f20a5c0250032057c0a59083045316cc0a1414b8b661cec0328029003208a433c88330d0211b40a588dd120e112c491414b8d0200a400c90710cf211b439d806700ca016c338875510de22cc46b88df11ca19f4136826b11d2151429b8c8f19fe05340a584408eab150433e8065121e24cc225c44719fd110622584410ea920ce83880eb045219e439d8067005200642de846d1b2221bc46e88b311ae237c338867d11ca23a4136826b0a6e20cc035806700b600fc22080751c121d9c3fe8479176138260a6814b0ea920ce6d48dad02c220ca6c8c06b0fff123c2488ec484531cec83885bd211a08a40348029003241b4737422981d6057c06780c100d601a40338491007e364473881610a0a10947048479043606ec3ff81a91a861dd4114508f8ece1ff423c508d80d20194669508b80520064320846ca1131ab43a15087910615044445085a0261d9c1368808a1071c841d29072a1034064198507f82c2387a800c0d30182400283ec0c101a641ee0b9856e9a1f019c0328c9b06fe343a83cd0790e8541c639d9070a0f3006401386ab0d5e09a283bc36f06a620d2838c68120e141d6035806700ca36ac68081611c31371e6e3837aa0e701a40338357073141c633e80d3018215bc61d506f80ce01946d78d0502c23872836c67908d9401e06980c1200d12ce40584b2a0d70bf4006506985fa392a3a9c75304e1418e1af83c89f6f0c24138481f9f6e207a023c04701e601f282fc527090d4176311869aa0b713ac82bc42b0991174e2e983f0844b0724112505380be07443c2504f880e0f1a423c57d08721c4a13ac30304e90c3e18782e3046a0b2a3fac1b9028d1ef625b818e8d73192c196c0870456392c13888470f7a0cb43fa86b8a09b119402a8646a09707dc3e35049842e157430c5047841e1862822cdad10ad410e2b98dc98e4e1c4a415c5891b9220aa81fc57b0bb237742d6503b888a18c281bd037107e18ca81bc7e106e140be2238daca05b06f402780b0a05712fc27e50298e7e184427f50278d5e02ac1795025889e117401b5021803a415a3dbc08f011a1eda76acecd1a12123476a501f99a639bc2468e70a03b0904319501b8fba0dc2808c089011a1ab413182f49ccb3674732837f1d4d403629d86d6a013023c04585dca00f1b942b750038ce20a1233ac08f011219d425384a309f119d606680bf011e0224017801b0cea11b427c84fd20031bbc2b74675819a02fc04780890d5619d47d24fff84860dc27fdc21508413fc6047808d016e0224017801b0d423fc27fac4490c613fce34c869b0d3a1b3a7f2c6a71fc93fc627e84fb0aae11b27b1cf6306dd3f7641f87e0905f02240458fdc8d771aec41787849fcb023c044855b09f53f7610881bc9faf023c0458fc09fab0dbc3f2882a9fa702247e4c08b03793f062ba85de8ca319443894fbf8d520bca7dcc25705e908e61c2872f047221827d6c71b0e853ea662385869f4b15bc27d4fa1811e022c8324f97847608f43894f898e2608f41e64833906617fa7c2c08505f61e12151c42905453d5628784270c9611f279ec0870a1a202279bc30703a63ed2639c0e301da31ca122c22704893ca602780f705c602c2790c1df0786068278fc10103b2036a78bc10103b6036a170c30d05c23c0e11782c88097012c03e4efb8c6e3c0c3964ef98afa16ac21a871291eb3a7406d808b0799234e77c88d3088e23d277cc4490886237a10ccef9077a3bec0ec821907de06d470183cc9e0f1b6477fc76110b93bee1ac83ee9df307642dc82209de71a6c35084c89de319c42434eef8076135c04b4e638602398a773c0550285199633282849dcb03141104ed98392042c0c64ea39e6e1dda750cff901293a76046831701b53a6679e8f111d271a8434a4e8d86220fd273bc11907e139ce02f8f88855f0b5c11582ae9cbb016401b4e5b8c4a1c943894e55818e03143664e4f9f4e0cc2723c6d50665377628f8ddc87db077c1e1831707d9390e1e18794948f291c2fe4e3587e60f046cd42ed85da03dc05847f786a61fda719c3df06be0f1a718c31107ed388e41d86329c370d042104e0f84ae0dea703c7490e85051e08781a08283051c00e81409c070c5c1fa4dfb8d3a1d0a6f7c0f90ad93776218848688e31d143a1446788ce00842384dd581f202c26e5c05309d610ac2344dc98fca0db26e3c70f0c8d370625f814e9b6b0d641e64dad907618c26d1c081010a0b726c0c811106535be0ab8d6d8e4e16b26b5c727072d359e3a587429ac3117c3234d5d8e4e055c1cb4d47857e0f32699c5e30bb5343630e86929993084420e4c91897e1762633c19b0bb515c62b8872e988f20a442f872e984b1d341a78420981b0c5c1f94bdf90ae1cba5d9c71701792dbe3a68742948f)) (q (ReplayFast.packedGroup 6 0x332c62b8ecb0306050c0b9874306f215ac27986af0d42394c6b2887905960a9416d82d91d1d332e014801908da2ecc2344ca381ce019c01280191dda3b6c6e685930306070c487813f1cbe06a408bc117202523a6244806b00ce00a400c88e90b2611b423487170d561d0c30a86110c0e323c0b08dc5091e3732647ce37091e38ba474c06b00ce323c2478eeb1b6e18244744c8f991e3bb46dd860902c2389a647c6050c2636f40b08e2898bf39440b086ba9763034c0608bb0906720cc398493f8cee15ba499c18d1255223642b87dd06dd21660b0888c9067215c411858c8c03422c3a1418d8bf220cc0c6848901a6030403580650c0234745b4907a8f23217439546018c021e440c688331946122406980c100ca21642b7893290b3019442c8933853e332a42cd0010dea317a300c7910296063441986010912034c060806900ce01946828cd3191e15bc0e185cf0b26401c37c8cff1a1233bc21285130c9603b4499479182960634419848901a60304034806503063414669856f200e24fc68446018c0220d43c8816710b20194398888b030605fc6574ca980d2019466984b319a9328e24480d3018220cc651856f02961be4654824100d201941554cd985b639fa62fcc5f1963009400c8fad028524fe325866f127d201e403885e99470634491c06516e520ce0c68489029601a403388330966060c2e78ca31246123465880e719b239ec6dd822702c2404c4358767054a3e5475a82fd148611dc1384cd98e3241f265ec0831a9d32c60a581830b9e1c642598cb102e61aee0c180cf018201a435d4cb18306034c06780c100d215bc35dce271cf60a9435d821b03763ad41fc81a91cc2358a491c14b0306173c06980cf018201ac0348923196215bc7408e2d054a1aec10d81bb1d720fe40d48e611ad132c60a581830b9e1c6406980cf018201ac6588ef51c5a086c5b581b50896419a658c14b1953060c2e78c5f8e3205ca491c719124605cc0358c5e9247052c06980c100d6019c2b789231b85328e2448833031a328c246829f0296060c2e7871901a60304035907b1cad328e244814b1066060c2e784b3031a328c14f883299471c6406980c120f6394264ec80b0f69325e1839030976319bc2b7492382c2248a5b5cb6f0d7524fe7a3893e8d77033c06086ba9293070c6e8494180763dc2419c18d106605fc244814b00d6173c2c9871920fa241a419c4890296019c419815f20ea12342e78593127b36a40b08e16926741ac23e4833831a052c41989239e8e222a483ced111bb12347644833831a122403480670052009400c80270b6a2374246883318723b6c73a8daf1c3a3b242ce859501ce070c236890f0c5e18ec7248713007a404c11387670ed23e6c3d7885102a60924085837d06fe0dac6fc836907823b02419c48d0912034c060856f0ad240044838832921f00a400c8f4a9067122406980c10ade123401480191066034c060856f00d2019c02d8e6f1b52385c80386f901ce070c7668ea900e2144c184864b1f9e3ed4007d06b001e11f2483c03b007a241c61786f50e85241e014801908da13c43228d3c91bb01ac768826b81a603042b7806b186605ca0c6c489029601ac034806700ca00a40128019004e150c0c6826b186634047388dab1da61ffc2c985cf1e3611b40af859d0b2a3864317863b0c8a070c3898e45007a404c11387670ed23e6c3d7885102a60924085837d06fe0dac6fa836907823af2182c309060922d601d8ea3012d09ae45a8491031a14cc29c85430a8212240a5806b00ce23740af826b096636dc474c1611c4909ae0a580cf018201ac03480670052006410d8221036a105420388e90b9e1c643a1826b08d636dc73c88639dba218c6fe48e98e2e1d0c35586a511fd2396822873091bf12fc34948dd8306223245ac06b031a01945b547558d5e02ac27f418d8a8206344a446f78d060a9414f864919e23314334c22720d112ce0c185930b9d09d606880cf06fa0fd4687418d8a8614e4299848f0eaa1d3437186f70912150439f8275031a22d433484b2916b033c060806900ce019402d8cd319ba323466f8cd10baa0c0466c8087084e12c44078787038632ac35dc187044119a62bd806700ca1aec2ea8669193a21bc64b46bb81a2033c035806700ca34b42d6864b0e4e1c8c1fa8d0f116919a60a5802900321aec2da846d0c7619a434988dd0386237c325893c91bf019402d8cfb1a4e0bf40438427207212c246ec06511ba192c68481871979237649f88cf9e6a1cc235dc0cf0182019411086bb197a32dc437c4271eaa40d425846bb911a07dc46744b38916123c29c852d0296033c060806519fe345c46e85d50b6a13dc110887f119607dc659418d8912150c299848f09161d543a686e30296033c060806900ce01942598cff19aa324c68c8ca311ba0c242da8221031912ce2c9886e831b0344067806500b6020c08581c910c63e2c7fe8fc31f260df40c683f503e232c213ac0d3019e01a4033806500b617dc66e8c9b1a5a0c2432582751952020c0e486ba84eb034c06785f700ca01a466e8d2d0c9601ac03382751a1e12cc2d687270e4622d2259c06b00d2019c384870d0e22199c1ce88b484eb009406783f100ca01a466e8d2d0c96034c068806b00ce00a41e183f519da0df4393822b04ea16b43da870d0966) (ReplayFast.packedGroup 6 0x2c2c48613001e05845ec447789a601a4033805b1b2635f40e388d309e634bc14f82a51b1211dc6cf4589801e057c48f848f091a002c24480670b121aec0b0886b1b751aee44480cf018221ac35d8e271ca2088420a837920f121ae06980c110f215ba2c4c48900d6241c617907c801f247c247848d022e1444005848901a60304035806900ca016c44381d10b12241c737886b0ade401c37c8ed51d52192c074800f11d121ae2dd88808b13060c08b848900161234247891f110e0744288858910d601a402d88791cf623a41528eb490f322240b945898016123406980c10912045c440856f0bc606342c48878910316e42d7888b106622022c4c06b00ce1c8c2d6858f0e761624623888a910f034c06080671b5236ec39d81831116221c2b7873110ae208c2d785898306162444048878306019c0348d930ab61b946df864b1762221a49fc1610c26385a48fc48f0016122406980c100d6247c0c185bb0ad2241a48fc48f091a002c244832d18a921e639d848f091a019c6dd84890d060a7c3238c5f10f1243e247848d00163152196c88901a60304196485180ce01940e381d119151ff620987428eb71d6c2a444ef8e6a1e1a0fdc22704dd002e00581170bc6009400c8593030604fc48f87e91189063603580670e1a055638385ac801712240aa80d3018200a400c800b09de164c236893f02a718443a14013901612c2005c59300ca045c244806900ce016c0fd851118f234146d78e7503a2243c0c68e4920de387401e80e700e21d9c3fe8f9b02a621440058013210a11f263cc1fb091e01945b04735906217920fdc117091201ac768818d1c3217ec0fd418d82fe063430a87350b9d07ee032806b1a0241d40fd8e1898eb1c44499c70b0b59242606880cf0e9e0fd2474c0e905fa20247398767000a01c2436cc5d0922313a29bc24306e63f7431b44ef81a6030427785370ad51ee6074806b00d238e46a2803d05b63a8c424478d85fa070c02d837f07f609bc4368f7c8de300646ea86dd8d521d0a23bc2fd044e0b6c73f809908ee1ddc7e882708c0301a403282fd05f6333a13ac0d100ca009c16982c904ea31d416a8c7884eb0b5c16d8cc082ab00a400c87190e2e11b208bc9330912019408b81550c0a184c3088d071976019413a82a519f109d603380651936070c076806516ea034c0608275065b05cc2b54275830601945ba818d1a2e1d0c269806500d2337417e806b1a3e034402d802710fe1abc35084f31a4a0b2c643850b19da010c16b8e7e831b164c3784155822e24cc244806900ce019402d818d065a34a46838cdd1936122c28281831a2e164c474829f196233343a78615044e09d465d81c301de0a9467c82fd04de1ee47e8878d1f6a002c0aa432d9266045c0c6848900ca1824303832d09161b740c185c716be180467f46dd80ca00a400c89090dba349c67f490980d2019401480191a4e3352378c8e919611b7636e88d300061414060806700ca00644748c9319661cec0e180ef11e6339422586f70d561ab432180b1198a010463f444b8606019422546dd80ce019446988e9192632cc0e180ef0e761ae6282806500b623cc6728085060620243b98909191e1bdc225c6dd08961bc468c8d130d7233c2647c0d30182019401480190d561ab432180b10996331463f8d1305b2135c04c49098d3a1a7c37b48f381a2019401388f305961a7434f868b0dee021c68948f38d5a1aa417386f7010231fa474c5932115234e3a18889804a006438d871902850cb60c6811700ca24cc68285af0659221669184d9190918e60cd9062865b019c0328c990c1232e40e1818316e2181c24480250032050c3a183750bd216742ca908b0e26345431c832d0f5f234c479844512110cb631c806900ca336c06980d10052009c35786a10d4e134431682cb0d9a348c3248ceb1a560a942858303065a33da0c6c91f022e019403589330bd2347a08bc933031a1ebc2d7811690ff034c06086ef09ce15aa08bc48d092210f424480d3018201ac03381170c0a184c3088ed31b8a38bc630818302c222043a18173088e15ac3558884822f01ac03380250032241c77a8dc3030618240a1813f1c5a0de40d480e702c2070c08b8e568f5f24cc0c6848900d600a400c8c8f0c0a181c43f81830b8e2224236908b04931c5c3a141fb80520064244846d0c5e039c035806900ce00942478dab1ce2070c4878e45007a089c80987690eda1ebc3d6824903f60dac6cb487f9266063464786070c0a12240358029003221fc69388898ffe3b2243fc933031a323c30286090c0e332c47485af01ce12240358067004a00640a1813f0e360de40d48743211622242478db710fe3932444c0e700ce36ec728887f8386045a43cc0d10182006401386ab0d4a1ab434f887f111202c443c82cb0a76358c74d82d91ca1332e244806b005200646518cdf0b2611b423481831995337e70e848f1c31328e712848f1c4d323e244806b005200646518cdf091e323c67d8d0f1a4f164c2368ccb08d1343e0c1817f1c3d33ee77686131c51323e30a8611191d337e035802900323bac7698e2f0b2611b423481830c2a332e3558cb0994723a40358067004a00640738ca31dd63b4c6e285930306070c0a1813f06f206a408b8e58994723a4244848f194618442d780d301a203040128019004e)))) (q (q (q (ReplayFast.packedGroup 6 0x122c63f405b99e2122c67b40438102016c17e80e304ea3dda014c06b00d2019466b8cf319023984663400d801e002c08b80d1019e01ac033806500b6009c2fc8029012e0634277800d1a2232d464a81870c263e740e88d1d02f6141c64080810086039426d82a519e60bf43ad8e7f0daa0b4c16b8d2119ce1a24165400d89de1224067806700ca14440068c931966060c0e886131f3a34540bd85b918fe020407286b911e601046728cc50896190c37b400d80ca0a5c309800d054a32b2006c2970c261cec30884ef09121d0c17e806510a214442f1805b04d601b443f8c730c9232dc006885a852f122c28884ef0bf2033c032805b0f2232e40c181d102f632141528cf70e6a020417e80e30f0d063604b800f001601ac0328d0119fe32bc24586131a09025e01485f9001e002c08b848900d601940e3818d16be340467f85110916341414b8097065a31f204bc77b01a60304032805b004a020407080430f0e110418383030ad633f467184d3012e06a40d58f2119410a5e032806b1a02144439a418d8052003c0058117091213bc0c6806b00ca34442028c81008603840e381eb0bc6124c3088173052e1d0a249c06500d6320468886191a3a1cfc3a7874b09b60a7c27f82a511fe232c17b8cf306562262202c06500d6019c64a81eb0bc60cb430c8d1d0e9e141c077829f054a331c679822705fa1e34685890906fa0e8413785890f6a06a47c981b91db23292196c61104d61d0a14bc0d301a20304035806500b6009c2b584d30d5e1a8427382cb1a36339c28683031cfe0b5c16c8cf3052e331a0c6c5af031909ae39f80d3018213cc378856a831b060c08b85e303d6002c007818d0e7e18642448065080a0cb4279826b18fd10160c1800f022e00a4012801902860dd409f85e303d6063439f86190a22071c06880cf0182009c300855b0d5e1aac35084f309ce124c16581bd029e0fc41e387a90f5e10141aa47af83d6019402d84770f0e31cc0708c7a88ef0bf423b47a98a22071c2fc87348c03122406980c10ad61a94300479180ce019464986bb89163262300c4890f5d063608b85e3031a002c00784ef00521d0c3088025030600642d7814306f2191c3a587390a22071c032887716e6122424580ef0ded13be01280190e361c640c1814284d71cec005800f00ca2d9c08b800f00520a7c24580e10102071c28881eb0bc6122406980d10182019401382a504d62d7467b8cc30c22089c0b987430ad601b435786a10c920b2c725847786063382135c0e1010214440e385f900b60bf4277406f8dca1b3a036c0d301821cfc3a0861902e615ac35586828053003c0058117091201ac034806700ca335c6698c8d19aa14440e8848b19b6184c3088cab00ca01a45ac80d301a2030402d80270e8605cc2b5829f054a134c35786a109e632fc66882cb18ee0114076860119b1003e24480d3018201ac0348067001e01b424880291ce236547408c09030621ac30986111c1605843a181730ad60a7c15284d309e61ee47344029801e01ac014806f04d6184423b8c330e8516260128019028a171c09e44778c22060c469426b80de1224115800f091209aa115c18310d501be014806d0922003c00581170bc6122406880cf00d6019c7688dc310da060c0e8873b053e0a9475c806f0b9e163c0c685ad0c8e1c8c393868316de2dac1fa8e2d1dc60dfc425406f85fa03a4033806b1b8603440678f9d1c5a18640b0884b0e9e40c41be83f51dc500a60368491001e1224035806f005208ac1138477053e395a23bc0d301a2030403580270dde15ac14f86af0d420b2c71e406f80da00fc248800f0016045c24480d301a20304035806700b6009c4838dab0dde21fc2c481d10ad63b3c83a8e190d5e1a84043850d01ce0b2c74883031ee100a639d818300da00fc248800f022e122406980d1018201ac0338027053e0a94014806f0dde21fc2b584d30d5e1aac35084f305961a0c249864908ee36847088e8b1d6e074407383030a1a392a23bc06b00ce03a417e82710f6a3e547bf87750ece01c423b8d8b013234c223bd05302c21434715406f80d6019c6e188591c5900a60368491001e122403585891cae3ae4036849100ce003c03584890b12370c01f81170bc6034c01480e905fa01bc23b86490cda09c43da8f7f0eea124c829850d0a2a1f1477b86870996134c2768d6901330b6c04c45898c264002249c873088a21c4350887480df034406780c100d6006401386ef0d3a1a9c354806e88ef034c06880cf018201ac00c80270d061aac34f86ad0ad601be16580b11d3e1ea46b4406d801e002c08b80c100d601a40338ec5189e36dc73c818303a201b477480eb0a0e01bc23b8e250c2a1d0c2c482a51d660bf4249826f06fa0dfc76e8219880e08622c4c06b00d239e4113829f1c99124e03580691cf20bf402d8fd11efe3ed47c280811d2e357c1738fe288ef01ac762818300ce36dc0b0888080df01ac774850701d6060c0338db700de328c2fd8161110501be03580691cf2019c6db80cf0182088410d8407036a218a036c06b0016003c7628183091221ac005800f00d6019c6db86131c4a05842968ec50306124c39d88050f22222a007c00b00d6019c246848f001e16240368907127e36a2036c90f0b121844309891f001e01bc036815f091a002c08b8477091a) (ReplayFast.packedGroup 6 0x22ce1208fc4914f07cc0d9484d909a1b5a440c3411101229638f8712914310dc01987150e3e16b4423835f02b9227e2bf8712913b15fc0ac8d6c8fef0dbc3fb840281830304201489b8e2a11c244cc5510a46162244bc34705ed224e38a8e0691230d0417b47df9fda1f7a447c45b09fd222e23182650c8d221e12d864691070d0420c488184b60bda43fc1f112d90dce7ae837290f307cc0d648778dfe1d0a11ac235062a0b4243ac10f028921ce7ea858c90e30d0c17b486586322192435c3190d99219e38f875090cb19bc368486384ba3d3233acfd70ce9216e0788e4690b3018479b430381d234ea04cc6a3060501060208098832307340c848518e32410a424c3111e3d20660778866900b03b443247cf80c6216a208c1e1082106360f0818c8ccb0c7433247c583ce3ab2159c1db05651e7606f88488efb0d641e3477b8d3e343208dc1e1023505ae0f0816a8eaf1a343ce44e1862a1df226fce9f1d36123467543d78eae1f140584353810e020426f8b9909be0d4c34e83d70d3e24d4457877b010e021435188a704862304269808309c237a471f8051016a066c48d44e189be0d4c34e83d70d3e24d445780870d46229c12188c1058e1e5c5fb44df86a60204042868b170a0d4c345869d07ae1a7c49a88af0ef6020404380850d46229c12182df0f9a205c270844511d6112448888c10106137c48d85d51bb63d0c3cbc05104d1137e04380810ef6021445382df0f9a205c26f88c10f4a134c2e187970f9e1ec448d47cf810602040428893016a06bc02885fb1c811f2e337867f090d1f1600f80210596036426542478c96091a3e1c19b0bb91ec60cd87af8bb61c441e64757818a031c165803509950d4e1eb88af010202144a187570d4a0d4c49847a98a520c6406d47939eba0dba3abc9430d5222921ebc3d7128d172e29e85fc87af22bc3bd808701020214351869f07ae227c48b87af0486112416f87c509c10f5e45783d70b961a8c3d4877b09a61cfc0438081010a17543c98c1917321ec4059875701ea03dc1e1841e8f5f1a7c3518081010a227c48b890504861f0c3d747c58f9e20623d8c8af0ef61a7c040808709c21e3c3cb87af0d461ec4485889d0f73090c81b47af8ef61e3c2d787968f531ea44a386a30d3e020c04087af0f9a1e940d888948f531ea435180830102021448c88bf03362ef41738b7a8f53251c46887a91b461a7c2e5889f03361f123d4c69f0f9620e42e58793113e245c12186328f27066c46345cb8106021c0428bc50d162ef21ebc8af0f520f5c3dc877b0eae1e3c3cb87930d3e172a3abc8190f9e20122e5c77b010e02043c784e10f2e16bc3d888b887af1dec39f8083010e02041eb869f10b2214427084df0a5a14ec30c81eb0b5e1ec42e5888f12261d5c0d7485187ae1a7c351885090b30f5c34f86a30ef61e5c3c7885190321f3c3d743d78ef6224446687930f2e1e3c1eb87788f271dec2d7879312191ee63f489208f6311243d847a9915e1dec3d487970f1e20643e787b8900b201435188be900b22fc34f87c48f731ee44a3869f0f5f020404288ab0f5e24e23e2c081010a22f43d788968f731a8c4a347a98f5222ba3d7c24305bd1ea63bd85af0f521ebc3d8869f0f271e4c2db88e68f27021c04087928f63021c04085b711c21e4e29d84430f26137a3d7c77b010e020422484e10f27204c3c985848f531dec39f8083010e0204042890d0d461a7c44e890b04860b7c3e687a5102e137c296861903d608440d7888e8f2f020404289290d461a7c450835312491e4610886188f1b066c30045cb8b961714470844911b11dee3bd869f0d5623f23bdc77b11ee1a84498477b8f1a1dec35186af11f91e36042808106a7090c16f87cb06a60db23bdc89b0d4222923bbc35f07291d4e77986948e6b1b6c77f87308def0d641e446f181f202ca36ec52306321a3c3654247848e1d4a364c5290d8f079c2fb45d380aa0512225c03b0895046e08d85d28d73089c183826e8c0315d42ed459583c2051a2c7c627006d16263a686fc8a5f0f341fb44ef8cb2417a249c2350f2d112e06f8ea100e1110608d85d707e1104629085d50bed103e3508629097a1a4a202c74b0db9078e0f183f4845b08b4142432d8d8e03643644303857e0bc214bc053015902ee212850501761ddc7d9847884eb0134252807c84d7192c7db41e583ca1d9a122c7230d0508ae009881c83cb1fec258418d8baa068a0bdc7030dfe16b208bc5950e25034e28588b281a3103c3a140c19fda1cc204bc2db044e0bf471d809707f21ddc3d88fd1048a09bc1b5837d0779025e16d809480b70cac20140298e3236e2007c1cf192d00360e1852e80170034005800f091208aa007c0d3001a0304244800b0ade003c0328b5f02e5002e007800b00d601940148d0119fe122c68240298016003c006811700d60194014805b012e34742fd892a812f002c00784ef03061cec24481170bc601ac033800d0b9e163c2d68723012e00a402d806900ca248c24585fb19aa34643258926812f034c06886d10d9e01b634e86e30e85016e0358065008732cc65c848b196900a608b85e300ce003c032800b0306033c00680c10442101c0f2821b037606d40d4841107f2122403580690e763c8c2c785ad0e160f2414f80290a22016c03680431952122c66d406d990a)) (q (ReplayFast.packedGroup 6 0x3824705cd0b0bbd38262ec85db099606647934e07832a176a701c7251b8a1c4a6fec4291ba137a606280c307e5227e393889e9bb71a6436082c89bab048c01b4dd186b60d7401b4dc586c237122d2c5a50b321c4a6e6c0c5018e1b426e2c363006d36fe28d856891d301844744dbd83ee36e629c86029b6f1c9c2bf83630e2536b63938f669b5702ac27d4da982ae0e4a6b7cd6f0b9d368e563853915dd365e088889e8413031c06b8220840308241004c8f82fe06f2512c09f0379221e2c185da8f5f17c40ad85ac8cd7187435182bf0d2a19ac443819b0f5e0f2c18f81e71b35221e6478886943f289429c8a1e991f1a8c15f80ab04b60bd2335c61d0d460afc34a8699011e365c44387171b2a0afc30e86a30d321a542918d930156409c64782f51e2619ac322856f09fd365e6c9871703361ebc1e58b6f182e0e44335800a910f0afc30e86a30d321a542918887099133a61f08ce89b2b1a8c7864d93813e0d1c1794ccd999a0dea6b4c02b1ad1139e2738742992736ec649848f1b6d36460cd85de9b17031406183f497b309e41cc48f5818a2f622b2c5550aca23d2612c3af184936266a7837a9afb15f4423843a8abb11242ae4d698036050a6b2c027162a1fa62f487e8947b28241218a3c9ac70a341cc4cad832632b2687c3b3083915762238aae829715742a780da804f343c595814b004e357e5b98a06804f009c1ac8a3a9a7b1d3419f842099bf1c8c389858f8c4a163a3fdc19b0791009e3fd802716292ec61d3874d17611fee3fd87271a7a1c642b98cdf1a4d276e0cd8d630fd11fee0a58f631a7a052c6af87fb0f1a066c6b147fb8ff6276a6b1c5f50f05357e09c8d3c9a9f093412e8036999b06d47a04027999a009a6a2c2411e7534f65818fa90297052c59b402783360f347a08c990926066c1e6823d006a0f241f187e90af617cc2ef80271ea6132a69dc3b9184934c6242866699f31c9c67c4d178d4e13fa686c57d0c4a31ea518c57d1cb51fee5b98a308ee71fec3b94ca581e21b541808f74955b111447248358892111c556477786be32943bb414b962a052c6864229907220d20a5cd170b821c7c3a4871503363e843f4857b0bc617cc2fa85df1a4e052c1b382291ea6036c1f083cb20660eec20d4229899600841144d178e920d641d98d1706f606d47b74d2f86ce3262696c0551e9d34366868b149a57400c1554d298d4e226a686c7150336343438f87e90af617cc2ef8d2709960d641b380210b6617040a14d0d83361c5438f8fa10fd215ec2fa85e30bbe052c25d8d2706be32fc0538d0d02523b940de4d279f123262426c541205e2132692c19b1f81345e1ac83b31a2d137629d84dc9a4706f4690c04f0285347e29e887a9a3b035c2b44d1b8afa095268cc57d0e25345e7a0837a8f070f3470183c886530cac36c432586520c943c14d0f8cf2343a688c73f0841343e65a8b369a1b0fd47b04d0b8a42132a65accb519fb3ea45814cfb8a5a178c2fe4cf9875a3d9a676c3a91ab933ae0fb840299cf38cc2498cb187be32c2672c01f006a11a2482c6ab0042029c231890499c320cc5794cdf83362c5266ec6770ea132b60648cac99b3022404780bf019a3e92011c08b00463312669ccbf078d009e013823f0582036a666c08b005a3262665c1031ec9331e310824f0c8d287629e8541143932d665a8139147533161e483cb011a32fa661c08b011a0f2a660c0bf019208847e94cbf86ca0d9c01b48f391e616b2482c90509f932ee19583fc996f10ec01b4757878e1d5c3894cb58b663d8c59b4cb38536191a658c7270eed32b606a81e71ec11d7e3af836c92db0f7c719872712d91fde0f9832b0fed24d60ae85ac86e70dcc58a48f783e617fa1b9c9350b5e19f449a8cad11ee28ec3c689d50aea176c0c4871916de1a943548aeb140e2cac049824306e606c247bc8f7126932b649a8c9711ef1e3459085750bb606245528b3713aa1cc447b8856995706e46cd4ca9809e03dc0564ca589260f1a64dc0a708c213fa64cc3cd07920c5c1654c978e32323e3538b6e991b1c3c1e34c8786be2142642c05708d53206544809313d931ee391871284f709ec313823e98f30d7c1f483c698e703b43344c5f87ea0f1a623c35f079d22862e088a0983301642364bf7889236b249cc28112712f6601a82ca978b0b2c1e34bbd8e420eac1ca486987a221a25d8c34f08352e661af8b858e4a0e625bdc5d70e252dce1218fc496d7066c4a1496d892625b25b3c091036516261a785889327156c30c496d874e1dda19ec351067920ae224882a92873c242ed4935926a2c0a49fc35f07be0f2249cc7250eed24d67d489318cfa2cda495cf63147524a602880ae924f0d141784925887218b2491c24106d9247e28b85230df9246e2c1819f0bb524662248872922f145c265491388922392488c53909b9147e218851f0995243e12d82f0910f10ac443490d86be0fac1e3490b878e077c0d149098a2e15ba483c1f303de264a482c4d10a2e13fa43fc87f136d23fe06b83f491df07cc4aa400b801623ba47bc79f10f123ce06b815c9197035406b88ca91d7077c1f948e7806600840a148e18e2a1d1c3a148d98afa00da469c34505ed080610080da8b17162c466c8291081232e168803509a123061cb88bd83ba04540d147df8fbe1cba45cc1030add) (ReplayFast.packedGroup 6 0x1abc01350cd8e7e432e27b84fd01f303e40564dab8d5e36aa864c70f0e0e0e52404c50703a62022863c15f02813cd60878f349f6b03b47da418581de0612862c32d0d9e148c34c50c38112029c737400980ba0022268c2fb09a1151e01f84910a8d3b662478ed89f6b0c047da4fe19bba1a4a365c61d0c8d0a8e32c82a309de1b2c34184350d3e191a24cc429093109be0828fe0800f3c8c003826e905b0dfc13745e7905a179a7f0c3131fc11ae61bf86b88ddb1bb42b750c19f2e0b4285fc101093d42f618f84ef0a4e00bc06d45e5838e17927c6c1c505fe202272eceb11cb93b66075807489a30b54198447b8a42134200ac64b0a263ecc7e8847b002a09aa3ebc3fb038a1f5a32bc6090b5908961128f8d1db1194632b86508933126427750bb86f6015409f50b98b42165c3894fcd97f22fc426d8b80927b039c7e6481f927a33fa2a3c0eb103e151a237c05908dd0516027814489d7014c38b871909d508ae26a822b0a8d42de02b814489d710ac275454789aa151a016c02d05e942d630985ce9337014c4cd50b3879a077c1e350b184820262857c5f71c82036a856c119034103fe07f8ee8a15700d423650a98ae631ea853c08f011a07fa852c53d0c05427e355909e9f7302240468fb8a13f117c76748818d5a220267ac089011a33d2016c01b005a427a851c74f1f5936d606580c907ee36d2850c089011a418284fc34504d1390606680c9011e022c720509d8112023439f82f4a1371a8c3db50998f9e232282ec08f011a4172271c09309c53efe044808d1f7d425e3f786969b1b02340458d8c9fe70334065808f011a3fca81ec59308d936d666188c88f9f02340458db483231f3c81e8190a12b00d40198368a1271aa444d5091806616044dec5df137a1762171c2e306220f340ef80daa11b422c15d8cd2a11700dc0cf8cc4a10f12dc2f585d8a10b023404780b6a1070afc04c82f501ee02ba840c31f0d293fe62918d3e8f3b3fe43ce507f891e2fca83ec4b90d2541ee38b871505021a0a83cc6670d0541d607580e9184d41ce0cd893ea0e313a407c85170ad541be15f8e32a0db0a4420d506b86120bf46154271844e0bf41385043853e2d7a275c4eb08dd40e614282aa93371c5c38c8f2a900303c44cd475783aa20020b5c3c502d61d5a2e8c09f05ed134621b85d109a140d66cb80368b2b177c2ca85d8a0630aec1e6502b81d2404a811c04f0169401e1208f04913f227c01b5003897e1f0a723c1e11c8d360e0e481c1039a360a645c05d191532e607480ed01e232e2645c05f00c632522fdc1c90382322a0fec5fb03f938ee1fd82ff1c752dee5bd83cc831b1a8c15f83cb078e1c3c08c818d0d3140062948fc29fdb0e8403b4fe38ab613da7eec6bd03493f5604683191dc5091e28982468f4f037c03a4305860a1e9a7e1c31f0d991f5e0fe87ad0fad3f06018813c9f6f3e5c1644fb183be0f0c00b4073838605840394f7385ae0bec1974a9d860e20224e7c0c301ae15aa4dec1e10341266e1808f7292e701240a1495992b22a744b981f1137925664ac89cf03de266a4acc1f703e625627d2c5150a1217f27cec04705553e4e25f85de9f1f176c2ef8521085633a46624f8b81d2420403a4d3b841634ea2a3c5030a8d3e2602c82689f0b047c01b4f7d8e1a176c2ef84391a15395e38d8e569edf1a84449491f923e1afc3494f67868202627b0c25f1e9d3d7626385d89eab0ea410584189e9f0e7c03b4def80b238aa002c4e91bdd00060418001000a3e3a7a6c3c90e0a0f2c04687430d421abc7b04f4b858a0adc0134f3783aa068279ac1b9034511e602e9022862b023418a80da884f142c2138478859b0b34164823d0d2521ae347886a9e4703a403a4db18c461e8a683c19b0e220f223d5cf5d03591d666d8907f1a0d07e628982270eb101ce07381f90f5601ca790c5b100153c7e39383a120e53bfe387870707313bde3d182bf19191e8e35187a290b70c0442d416d815605b23c8c74f0f21222e357888a9ac31aac6b0404181c6010277ac6a12055025e06f809684e7192c7aa8fb104e51d66325875904d521f6041887c9de705bc08a4eed9ace009a1a3c347066e036a775c0571e8a04fa774c04900f93b9602b84689dc7040c7f04637848218da76ec29f05ed225e04f88969db7035406b86cc9d9f022404784fc9d9b022c04785de9d9737740b884f6872f05641cc4289872e0a241ce489f9b8a227a762c0a109f5008e045808d0192032c6cd80229d83047401b428f851e0e7275ec70f0e0e0e5a751c279047d3a6e35282489d1f079c1f94e8b8bb2177c0c781e101b504b60968cc09cff049401b4e75837a043c7734e7380ae050a738c35f1a3139be01b8197198939862be843a9cbf0d7c6d640cf81160fc406780369a331c9c68c4e599b9a1bf2726c1bd0246393272bc3571cb5394e2f4834a9ca3121c2fb85ac9c9b022c01b4e4b811602341e64e4987e206f2715c08f1c55391e0f383c89c8b37146e4422182560882443c199110d37262bd8dc89c83419c2ee4e3f861a0c4c34a4e3d861a0b2268ec0c31a3938e611782ce822b077408a815c9c6f1074717c1df07e138ae21580369c530c5c1684e25886e132268dc7171c221c5c44f8d1a9c3f0c7c36847bf86ae1efa708c3571b9133de67b8eb5091a3ae2704c5830332))) (q (q (ReplayFast.packedGroup 6 0xaf434a4d779bb236140e08d769bb307240e18dd8a15b0afc83047a9811a1ea21e0c1df078242b27b8c0e900ba0c042898f70a25b037c12350358186035c2b74cfb9e9233ec648406580ca012481a512b87de32fc3c15129819a13142ee85df182e1c3434d4105820a15ba2c5c4490b163fd214bc4fb052e13da893c25b21b53a8e15e862b1d4508fe315823ea24b121c2d651238a7a1b6a7d3c0411f4e1eca881c52309913e0e04482ee834b1b140d2405980b219147c150a98496096401b499583823292477c8ef1532272c0f789949e6f394c2f48f370c3134ce2cf817d82fa0d2a416c1891a6504c60908131006d0abe17e82ae860f0c1c416500b8386402a848c71921513dce25d909081c7038c7b9493d838624f248fc69d123d38260188e088ddb041437651018e9a44227f1c6af1f5921ae3538fe28f4f00ec3d340058a2e001218ac52310d501a60348314804700bc01144a98376440207fc4a901fd3f760da910283bb1a747ee41a783ba069a05dc48b01753a2e2bd8e8a9bb71a746ed4ca58a123292450c431114109ce18482729c1300747044ccd86b23332011c01b00451ebe39387aea0931d3c82448998d4e2262412c0551049448602f81cf0f0938be1e1810f1c5d447e0ef8e9c881b10343a14f258baa3c92727c0e31c9e02523ccc3090f3109b61368ed0a23b04dc092858e91df23bc0f881f7137123be477896ea23715c47b446d9907640ea35bc3270d6e1b62855c51f0fd942262f1878ca07b0d341068420a00312842774fcba05e2f7a7e4c73b1c393c1e783872c9f8714a43664f1f82be1f5a72fc43d0b19395e38b9088919b23343184e438e32359a4c9c74b1325019e0768066921f1ab41a0890e9c231b240bb83c69c0f016485582689a7b119c236805309f5346e35584bb08a613f24a0c08100ba037c4a046ed8a3a1bb23ccc5130c961e6265bce8b098a036c462c5f51c0d222625f85950b0604fc02b804f1de9213634c869306321b3a3ebc59322311b8602b903c8dbf0b1c11f46cb85561b2618d82848d13077c1fa43a5874a01da306c3571a35169e1ef835f1ab90ea634f86ca850715ec64841ff8486388a08dd0d10e1a3e4a08bc6fb03fd019e3eb8804803314a418f81e7037a022c00c810f00ce3f2408b871b0e32046c19f8d3d05061834083818312e50a0e294831f03ce06f400c80670236022c69e8fdf03363f2a08dc1170e7a1c643a0871b00ce3f2418f81e7037a0064087808b0a52046c14184110fde13f427d84751ce604141d4842085071c5c38c87410e36052c2db85bb223213fa08dc1170e7a1d040338fc900320c7c0de8529023610443f78475074e05a208dc7190e821c6c08781e7063e14a42f483f107861fbc88d84c8822f019c7e4831f03ce06f400c810f0116046c1fb819b07821b242d38f0d0e46045a0b4c34d0841046e00c811b0e9a3d6a08dc1bd0032043c1ef8e2f0bd2175408d80671f92022c3598391200205a432c86511c220d8414186df025216fc01b843b0dc2390c34488970c8a29ec53a8a5b14ce213453846e1a1a202dc23346df92e639cc77a86df069a041a36fc4a70acd0a0e09b8593196d019e0f381bd00ce3f7c0cd88c480cf00643a780670722169c373888903061082033c6730015006618f81e7037a1f141f9819b032e1b2414180190b5e019c78f814280cf0c7c0f383f305061f14393806706be01a41d683988b4f14a41c890fd1c3d0a0e18f81e7037a0fcc0cd86c90a520f0c0cb808b05060e4470f874b0c1a37ec34e86410e361c042dd8e730d32239c27f84c885073f243e281e7063e06f41f98727032e0d7c04582830e82045e08b858f02d2012436f86e1020d0a0e18f81e7037a0fcc0cd86c90f8a14a41e1819706be022c7e1862310a21a6472b814b09fe015c7158283047e169c1d691108b4f1c9c1af83991cbe169c0a1871b0ca1395e71284c91cae446e2dd88e69f870c7c0f381bd07e6066c3648fc90a52065c0458fc31ace183438d87190b7625cc1a881069f933f2460b400d82c20032375c6eb0dc21d0a6fec4bf0b29343e3a48d0e80d701ac6fe4d139a2a135c689511980ae239c2365117803e00c409f5115826a048c2c7511380ae1ad2888c3791dcd423e07a80b29db312fc46f8f4909f61c3c02986b483d312340f445059db214148474427809e06f20f4c1e9084d443e02e82fd1ee1443613c8dac91b3044c46c4da9875a09f41f28da8a0a3414470f83c6a2170edc70751098d521902883c7f104c6436a882c10f0345440e08781d50345440607a90ff809e02ba87ec74b1bf50c4e06c8313061a1d4a82dc69905ea148c82d45ed8bda381a46fc6a111bd0b3e01a82c9059e0c6420750fb8c56434207fc18101fd43e635182bf05e943de29e86d6887310e426750f58d4e359a469c6a904b2234a879c6bd1b611e263608788a1e301547a743a386ae0e8c6ae50ef83de1f1a876c73102ca1d8c42f50eb86ae0e8c6d64feb84ae3fb21cfc3571e9e0e7c7f5841aa1d300cc010813ca1cf1cfc20d50e583c20fc2871cd6b07260d7c1b183f103aa0a4420c4cc98e9e3322870c8bd1ad541b6311861d0d052ef63a4906d1779437e0ea821aa1bb041478a50db8d5a191a86cc74d1f59435e35182bf0d31435677a845121a700dc31582c721a312fc08450cf8d42) (ReplayFast.packedGroup 6 0x2c7c74e4580163e12715c00b1cdd37460058ec08403002c1004dc580163a2a6a7c00b1cfd341e0058e2a99d3002c7224cc580163932306c00b0c1932fe0058ce8991b002c6e8414b8016052a2b2c00b0ac931be0058dc498cf002c6a74c4b801632fa60bc00b19892e76005902496d7002c8194ac780163c5a560c00b1d39212600588488673002c19c42e980160ba2107c00b041d072e00581ca90c7002c4314abd8016305a558c00b20a90cfe005833e84ab002c12a4a8180163c2a06dc00b01b5154e0058552806f002c01b4577801615da510c71b21e927061208b929237101487e8d6491e311244ba48ed86b20ed470748cf8ac63de46b24017802e1772435c00b01ae273c82347df8d5e224a3bec241112111c635780ab05e9063630e871711be1b8c7bc416b82d619dc0c6424588c2434a0c6ca5b02d60634561869d0e3209143ef886b0efa28847b18471159121ae005818d157221ac56184c714b609140cf816b0d3a2b0447882c7057e00dc4f7889b02762b245b98a2090d7296c55c824503362b0c0c687ed02d6178c4e0869d0e322dbc5408e4311362af456481f3119d1f7e52d8ab9033627040b5818d15861a7438c8b6f15020f44721889b157a1f7c564424594b6091437b8a210796296c0b58ac315820afc4f78b730cfa2b22122cab9158606343008a5b02d61a7438c8b6f048a0f343c6c70f06be1f1434a42458c02079c2ba85df0d3a1c645b782c5077e1a446e483f4831b2ae42bd8ac302d62ae41228ac111e2296c36d843d0cfa063236dc00b1f26067464884bf0d3a21ac7a4855f224e1e2416286968d17002c7c9819f192212fc34e83c3022e1a5c60b855f013b027427d45c5857e323486b4245956e2b045588449158605ac34e889b031b2394564416b8016296c55c8ac3048a1a2c2e2869f0c3a413447886db02d6131c2ea8cc482d7002c2ba869f0c3a41343a3818d0e3202dc3bd85df058e0b140b58529033e00dc367866308aa10ea3a3c00b033634942638cc48db71a2c55c85c515861a7c30e904d048a23c452d891b0f860d9416383c68b8b2ae43458575048a2b0c4788a5b0b8a12fc6488f931a4a06240cf818d13821b6c048874720ce013c37d46db801643542308ef48b8b1a2c5638ab10b8a2af42b3853d0db623b42d9878c91db2ac41228ac314b606344e089ef0126408c5ce478d95922ae41228a5b0ff63ec236dc2450b8a159c5588ac7157a14f46258ac115721a2c2ba88ed14b617643c68c6f095e27040e985b315923c14395885710ba217c4088761106e1e2c87b86db214a145418581f31d29171655c85e90b891d1e564872b10ae1e7c0d845c595721a2c1228ac311e2296c48d85c515923d8c510877d02762daa345c68b0cf2319a345cab90af61a2c56087471eba296c5618245157212fc683818d13de3b643dc8a209db3296c55c8ac30d161d1c5638abd1eba319c12284bf1a0e063483387071f2627bc4e087150d421df47b7816b15023b640f9832b0efe43745e850679f261c5425f810911be0b1489a85290e3a1b3a683cd071b213d76561828315711a2e55c85e90d16319e5648fa9156d2e4e1da82b0957f34f47a446f1957e0f0c7c942458de216cc1224ab58a52419a378c6f10cf20912378cab50de22b0c55c8a5b0e8e12fc55f83c320c92afe35084bf21a21a5c3118390956b09142d986f114b62ae4561897f048a19e43a3497f9922400c3868ab48e8f2b0455b8abd158e2ac42b38467157d1bc655c85e9048a1714122868b956e296c55c874715861a2c4e0871511c23de434f86a315622b0423389ef0892024c5c9908f0de21862122c24514423d8c56442459eba2af412285e318ce2adc09c89c11592233c0f885b512fd09160058a5b06b21c6c7ae8ac3157223c46338ab70c021fb409d891b0786131c37d8b7b048a1a7c12a8641056210243a8515381220ab416e4fb19ec628827aecc670b5e2ada633cfa915913156005819b18ce04d489c4abf8a7a315255ac4bf21a23ec42ee455d956a157455f4b6b858e1f0e0058d791eba00da345c7c316d61a2c3d850d3801611ac7c9819f21a5454638986fb80161bea8a7c11f1b11453609a8dd49b13002c6c4514b801609346a786291afd31562248c54a2931a8c3a14dd580161ec463382bb1af1344e00581351ba931fe6898c7ea28f123473d512d85360dea1d8c309225907e621281f8842b0ec43a78215083945163558f0c84c7098c17b50a38d42428a8a1c6a70c813eee3a78fba847305340e98238a28337ec013513f8d461a5286cc6a721b138b62468e2ca27b3e543b38f229aeb021c0418d749e4317a481f494d8156245635782f680173c8400589148ff70d643fd400b9f522534340800aa2771aa47d64a25841a289289cc7111af244de16383cc9d5b0afc6a383cb0e1e0d7c0f38ead0f4544d638983c51f6d44ce1469078a2631a4c34c83191f6d44be06c83f6a24f15442af90ae804b00cc01288631fd9200628488009bb31cf42104d378102021c69b4dd781921f3c1f9489f9a32227a6bfc7131af3160c2c080369ae305240e18d8303a2375a2a5c5090daa152a080c10108160d520d2c61d034a213264fd0d70a461e8a0e4c61d224d07060e081c91afd25264a481c1039235e24a4c9491ae132262fd8c9f038632226c2c6a30c56)) (q (ReplayFast.packedGroup 6 0x173a326c5af035f19dc53c8b2b0e5621843fc8aa502ce100447783ff07a2100c49588570dee06244ea8a070f3e388c16d81ae880319dc0b3892b027245dc2008a730fd22c2a200c71b1aca43d43278a6482cf1aa4200864d02ce1c6c12b867712de255433f90f50e56215c4dc8aeb137e26740f78b66937f20ec5fb8acf20762aca4dcc9c513a1255612b86a912a925be0b382570c9a100435491a512ab23bc5b389d48ff726fc4aa89cb1b7a270a326c3451f7e19dc0b38257129a04e4581864d14e6193e4898a608c9b1fec585891315ad059e39588570fba1ca451d836d048219bc0b344018e56215c4118677153e1004545858d088e19fc53f4401868a1aa44b7872b10ae1f7420089b906de28ec12b82f701221e7c8d28a9911de446c2f181af0312180454844018cde19dc54f83450e56215c2008257129a2a145fb8139151510063948a3b1166059e1de81658cfe254a004c1f702ca059c30185ff029a03ac28380090c9e19341bf8ca50801254e1a286a912a53e762218584952f1ab412d90db198e187c09b8d4e90d70354435495385e20bdc0bb8f9c920f358484f916490ff254c483887f152d0fae1ac914e83c30fac0f04f178f9e3c5a6ead0091ba931568048c548a9703c42a541fd81de07f2080c311020138260198e089a6f020c69b4bbda0b61a521d5c3ab177908ae281822a9c9b3b3472640978076025a808c0e9221d0a8e29382a29f1b0d5c85d42e381120b8a65bc57b196d1416247850483d300fc0f445958af61652003c2fd000d3e160768f8c830b071c0c24e9d99863a72760c6a32105091e184824683fb071c0fe4cd3a0223e124e4ccc31d8126de6618cd292a726dc4a981f7139146a629d8f00a34f015c5e149c59386244c4e251a58d52390a438c6af014621c262fd0b318bd468e391870f234632328a0c2f705ea0cd416844cb890639820a3d1350996035c0a391409303111c22289808c37186c848519d880646744b551758f9e0d648ba4dd78196375a8d1c4830ccd46867d0857b19bd467e1ab872507420a041cc871b02b228c4633519d83de26d24e3c9c7151d466e67e8a790f9e0d6484891998c4a189c88351978ade13e28b7c7cf22dd46567298a689a8b1c3c6a28632938f271c6ad89f6a17b42f4158518f876a32348c751938ea219028c8c211021e06f282ad055004d463e72280311b11463639f82f0a31717a449a4b678e5e030442b83230f3e2d9c17b514f876a453a8c4c34120cd461e0f8860283230bf47c5410b821606422f0c19d0bc146160ce91830bba1c447235183833a177a8c0ce470f0545fe09287f09a5f067c697517d83be051a8bdc86322f124d6462857b110e24d28bcc37b026a32328bbc02714f11a261ac82b122ee1a247a0517786b20ac43cd83c68c1b18341785175824e3b1a8b9c455006d06c60c481b0a2e311542a1c35b220d14ce30185430a663dd2763c7191d8d45be1da871b06b20ac4126825d023e163c63d516d8422009a8b5cd97027d45a612f8feca2cf0d047dd424f84c2093c01b42638d5a098a8b2c61f0c42441a8b1c7511cad3cee2298f3aa2c31c5c30e8db68c1b24a4179425584aa187c306515f8abe154406d515d82e213e27accf591b2d3eae1ab90bb1ed33d646db41b38e5e21843fc885f106e215c3cf81f71ed2180c06083ff0a0e03c40e982ff1eea3eac04981b2a2b70d1404c5159804e18a444f51579f2e0bc22f0cd790bc12ec61ef8bb0a2ab0074058514d8ae616b28a0c6010a4244d2462c57b118944e6101841c859b0b3434b51358aea1652895c9d31406024c57251298e3215d438951279ec628a288fc04f05ed44761f483eb01b5441e09d9106a22b36bc0b08d04a213079c06d48c186be0f7c460893ea20f049c01b508787be107248bc5eb0bb2421c3c884c1098a245a86ec3df074e24e279dcc6f113d3c5e1ac8f3b049a097482a871b11b231ec66f8f170c46049c08f90c298f7236463d50d58afa337a0b4c21702d1430e1ac8f3b217b09747a090af821e04fa854c4bd21993e0626390d6847308e47c0508d8772173a845ccbf19a5419e1dc8ffaa0ab0d641d78e0ea09b188c84849db86b2276a3fdc19b06b21fec8a681e70f05412e0ec884f0435411e2638692a0830d047ce88909fd31d3c7f44ffb8e9e3fea361c6c30d8a036a0f0c35f03c20f22819c09316fd0c8613e83209ebb442438c91409daf0f448254ec78ae6337a6adc1ef00b5320e19a834301b531fe0c9834689b71bec34d44d989b2136c26b84d51aa9136e76384db1ab1221663f888509aa136c64144d99ab63b5c26c8ec883eb07d47bb44f38192035406b81df03b221ac7ae84f303793a2e1a68e8a816703dc059400b801644e23d4c00b0f5135fe0058d7e9af3002c6bc489f8016227a412c00b1049409600590a88263002c0984fd5801644a27d8c00b22553e8e005911c996f002c65b4f8f8016447a19ec00b0679045e00581169f0b002c88348d9801623627aec00b208d163e005858e99bf002c66f4f17801644523c4c00b0f113c2e00590bc9dc7002c8614ed980163e8a72ec00b1cb937be0058dee84df002c13742e380160b8a760c00b2119380e0058e029d3b002c84547f180161fc274ac00b215d3a2e00590409cff002c7ea4cd38016334a1a3c00b068d39be0058ee29c9b) (ReplayFast.packedGroup 6 0x1e0718007075e45a43418f4f06ae0a048cf90eb170a088c826919b1289038e07182a30a0a16cc2e08671053609741d98f31138a121a282c3af0b6617041588bc3004202ec77844df9c62343a151c0e30b66001c2b3867908ce0ebc63b40fb8eba16b2071c00701c60a8c07d829b1bba42641d782b106f6005434183a90b2a29a207dc0fb0546038c1a0833b2132001c1d7871b05361a0c158837b15021c2c1ae835b1f6e173c0978b1b14f10ec60b785ac8547038c00383af07624264241843906760a6c14882a306f6468c23bc12f0b9d10e68cc854321210ec600380fb0ace0ebc336830388ce31da07dc3af000e159c07540e3800e038c07d822b845608b612f868284570ebc1bd82ab06b61b2478d841881f7038c07d41d9890609b207dd0990e3603ec02a8377049a073646c8cdf023e173a07dc723075e0dec155871104fe198478d84190b9e05bc2d681e71509038e2da8007075e038c1ad8377055603ec0b1c6c913120a1207dc00701c60ebc09d9099191a159c24180eb82d6164c13640e3824e04ec84c87651d8e1a0a003c67d000d02ee5038f311a1d001e1a7800680d71c8c2c78666802b015c0354007875e001c3a6817f0841001e3a683af083610840ec81eb0da60fe438d8ad71e62086c1748e0d017e03742e7857301760df47a790f106ae1c9c1ef88510466164c07d812723321fc437d8f7d087218b421a913b0da23dec2fb8d3708460a346b6814902c60174116800701d62b840e680150456038c4008d48845739ac1158e66802b39ec74281e91d01001e00a830305fa0ccc3ea8fcf1fa2001a181c3031d66151c75b4303848e141401d8d50802b0ec417e833306061f5475280151d3d0ec675d8eb503d23ae2116ca91045a123c2488e9706063aca116c4df060633da0b1c88515ca3514420876302c6262a05dcccf0e9a0ebc2108ad7083607641fb83af0e9a108420d81d90b9e086c06e80bf1e62383456b82e90da60fe438d8359056201548ba913b1bf61b441168f410f363f74126910719a2108c13680bb076211dc6a180e38f4e1dbc3ec833301c6398a23bc2fd06661f547e78f230f4e00fc6aa43b1876235047348e6d007614121d8ceaf1d560ec46a642af807e141205dc0bb08ee33bc19987d31f7a31f41578ce299a71c9c6b1433f8de60cfc3c84cd18b3642aa667c5931dd50cfe2f885ef067d32963118c7a992b377482f877a9927415c4264abb8922123c7594aaf806611b2542cf4f05620fda279c1e709e525f65628aaf0a7a2aea4bcd14308d51bde7ee86f692eb25f44ba853d12f1265e047842b220d260e35084fc8a77196c15545398a72265c29d89828d0f10ec34386668d77324c54286ba98ef09b40b546bb8d763252075ce831cfa3a24743842501d608aa4c4cad7083114e629c854113112e4e04784bd231d02ee05d8cd096cf1a8c44846cb8e9219c43654b1b8752341c05b4b1188ce341c08444db8ad6147476c80cd09b52c2e862869496030c641644af795d23c4c86286291e4d2ba634a8697011e1bea1d9c3b30e921082377c05708d9185e37786171dc12b9e1bd835b0d952b866f18de1045637924f2c9e51c3902ee66a8c7719b6335c66782d7017501c60748333203201c254cceab1d5212346774a9195222a62133c26714f12b760198021027d213e427856a95af031406a821a959f1aac2298dc69567054c0a586b0954b14640824a9999b633542458cd695232a44248848f1cf12a468a38e80951733c42458cf2950b12442468dc28d971b2c20d4a7f8e3604fc1ae81131ebd29de21088dda096106a3ffc13b00f905a63a7816884db09b43ff88dd1a0929ce387843a94df2694532cb2703e2276252ac53915d9288608288b908411ffe3ff848b19fd281e06c8fc693d3022404784f893cb124470b456d820615b2111c37b00aa088a4ead12f0add274602b89cb8dc22716019813e93871fc44e0cc6f10a126fe84f917e9373083c21349a194062cbc6ad899e933b15d4477842b0bbd263e72d858f1c05059e4c78167125623dc53c498f9656059c4958a790e5a215c4e08e22930f2dcc4f2496f888605aa4b4c19b1ef92556046808905e900b6354808d011200b417945d199ea0ce42e880da91ef097c5c9482d91ee20b443c48fd867a1bf247dc3cd21664412477c5751c1618023fdc1f113d1099e88b83590562326413390ae8d6f04dc8bf41af8eaa341c6d5416794aa059c55281af0d6e1cac43087f9166a281c4ea8d5b13411ade67e85af1256095c0d78aa50e56217c41b88ef0d6e1ab4483867b16ce1fea35bc1671256466c39485b10d0506be0d7864d9aca29e20d7c72b10ae208c0d7892b0c9a2c0c09181351cbe334a326c92b04ae06bc55281670e56215c41d864d16062cac4898aeb129a0c8c35b87350a5a200c3aa46b794ee1fa4588464d84ae466c169872b10c21fe4326894d06461adc4b48ceb14dd1ade12b894d054a0ac2326c72b10be20dc32686b7133a2ca458d8d1f15c11ade39588610ff2217c41b876310ba1d8442288571226261c47d8ae915ce23f456e86b7205e0022326c98f16022b3c68f8af6880312b425084a716c230d461d84250a0906be09c892a82cf059c4958aa5080219340d7867714f21cac42b88230f3e28844dc8359222e32640c48587035a07bc4c7464f8cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec19d80071e9e42640088f31149a2b1c385871102d100461a083af0676001c33982b106f60d6c164870f0e161c447a78007002210747c38a8503ce05a625085ac80231cfc5858a78800f004400383af02d23ba41538ffa80230ebc00840bb85de0bdc35190c08023001c00882a11e9d004605d8011025642648bd8021006602ec00380471e5a01f406280c3069a108420c873f150a0fdc0de8257004e3c5c0cd8e2f0df62c2a05dcc251e5a001a008c011000e1c6c84c876504be1c2c387835b00ca0604796804922d601f422a834d1a22191a008c0070542001c38d837b00921c2c38780110b8216cc8b54011a1320dec00380491e5a0ac414a82a70d06468c20c831f07ee030c0c0807c800f0ebc00380bb002233241f283e71f7620bc09183571e9e1c6c7868255067e0bac8bd81691a32036c31485ef15661e42103c67d0b9d0046008867d040d004605d8feb01763d8405d8727000e0ebc09c835721e23d3c38d86b5002200bc044808f017e03342b784f9042a09b446a88e30b16236a10ac727051a16a41cc4011817643c41ab8727000e0ebc09c871b0d6a048c7a7837d22f6467c2118d190a4a211c31490551c72085c3a4839f05360a341f283b3073208340da80d1093e1ac428084d315860cb476a901f00220854139880d148a3a4210ac4b1002102ee00380bb075e33247dd874f105e1c6c786833f09e6001c1d780bb1f76332418885bb105e45ec0b48215006615f406d876502ba17bc2408932842b001c1d780bb1f76332418885bb0b5e20bc8bd8169006615f406d815d0bde12043c885ad02963b6438384671cc102ee84c80070256085405d425184a2344a10ac007075e45ec12b8341006a04e410a40bb817619e4103c007027204ac2e740bb840e19f405d8207075e001c3a684210416099e09c85ce840f02ec84c8007075e081c1bd8123026a099c01386fb042e09fe09a871b0e3e0ecc38981b51e862362133c007075e081c09a813902460dec05d90990e36085c3a4871f0766106c35a8203041a06ec4ea889310c608ae2be88470e2613e431486b0842f1c6c34190d522f5081e003812b040e0d6c05d83af06ee085636585ce840f04e400340bb853602ea0e6caf508862b6a05dc3af000e4264158917906760d3405d84311b8a29b2071c445088e2b2a05dc3af000e0dec3859099027204ac15885cf069a0cec38880bb0406293406d85ad0be629b205dcd0f1f0e16b40f381cc802b293432b4007802a0ebc00380bb0e9e106c1ef917d1ca629b205dc015000e0ebc2d785bb0e4e0d5c7a78223050e0e6200ac3af000e08547fd874f0842081c5268217002a426438d90f501c6097c12b824d04ba236405d8617045616bc861869d0f121622115c007075e3fec3a78421040e106c1fb8a0702d60c7c37e869d199e001c1d78ffb0b5e04fc53f80331e5e09b210ac34f002b001c10a9099002a01541d7874f084229342dc825f049a236434180bb8e4602ea10ac29b002b001c1d780e306820052071d09906f61c2c388874f08422b9c52680bb84fe195a00ac3af000e005405d8007075e0ac48be91948177102c19d874f21462a144e785f10c31005619d83af05620dec1ad8e3d000e05a484c870f0e161c443a785b9042a107452682070cae036c2428ddd0902417c883869b0d060ebc1334007875e00542e0871f0b66001c7a783570545001e00a867d075e005438f87490b661704003871b01c602ec33a8f791fc61ef48618d33207e17d40e68ad7158e23720e6c4df076502ee00a8679002a16cc2e080070fbe27441d7801501c6001c84c871f0e9216cc2e0871b01760d6415890c30446445c12e829b11b245ac1d9841b0c523cc41f18e508177426438f87490b66170405d8a2104562b5c82586cf08360d3414d8ac7217e086c1bd91171eda0732115d0990e3e16cc2e083b31a1e0cec1a6829b1e2638c410f837b222e3db40f381cd8e221c3c71e84f91d3216b2071c671002b00547f5801506ae43c47a78007075e038c3a68c2522863c6466940e381c60054393835721e23d3c00383af0e3645a412681cd0d6a08ac7b48f8d21d60a1c21c8089011e02fc066919688731c9c35a889f124a433478d842084571c9c1ab91690e3643c435a86a10e8643345c985ce839b038c00a91691e9e0934393835721e2001c4288127039a24943168451219a0e7c1ef8a78839b1a8466c86fa81c700541d78f4f233e3c5c140802b011e43ac7c691351175005600a90d9000d00560718015045642640e68015075e09fe38d822d00aa0ddc126865318f508b633082aa802b001c07181cd213208b46ee833b068232a400a825f04ba3cac27c903510a500566ee83af06f609fc00a915c845b0ebc89681cd0906038c23b8c8c839b001c86c80e32132073400385cf025e463c116827f875e2b3c34141cd8cde038c003827f049a097438d8377039909fe3368f1702d61c8c1d7837b0e221c3c1ae835b1e36173c097918f07623dcc787827f068238f421c8b1104d909fe155841904fe079c1fb443986760a447e1806a81c7038c00390d90ae61c6c84c85a1024e10e4282882506ee149221cc4830871038e00390d901c608b4282c9070d05038e00390990b2615cc78b843923323dcc21d84bd14d1001e1d780e31e9e0d5c39380070b8216cc151c2231ac5) (ReplayFast.packedGroup 6 0x2e4c27384de859b29f416683af04be29d4533891314c5139e31488c91c89137e350810916021a4a25ac443088e2b8a205c445088e2b4a1d7c37b0e22012c097811f14fa00440b38a6d137a023c263918e863b3bf44be42cd8b6a012e02585b705990c4e2ab86a109fd0b36008821d12b22f5214ac1f103de2a6a09fcf051f522bfa09ac99903e625c2025c04b0b720a541ac82b104ba097c1268e0f0f9e012c38d8135027e043c7a08ca521fa1a0a14dc43b0b1e1a0a14ac135009616e419f8a7c83b3059c59b417182ce29f209ac5af009502d62468e18809742640258e0f06b204d2025c04b016a04d41ac90bc816b00440258167126202d209ac04b14f102d602580110e3602d41ac82b10d12093412f825d024e441c06280d501b202b41aa856f0b2604d442384bb0d62219c320413589f21ac42d99192816b02d412f81350e46102a09ac0b506ee097c126825d0aee102c38d91990e2502d61bd804b0e1e04ec0088167016a3ba402381351ac219e410e831d13cd04d672a840b01d70a548d140b586f6012c1ad91070022059c05a8679166d02d60b5837b0b2602d4205837b0e1e1c44008871b045a19c421d826d0ea2139c2b340b58e22164c38780eb016a102a075c567154a04d408240b58b260762025c04b1c1e095c35187110e161c3c1ac80eb053602d45e191a70042013c17b83430b9e0b34189867102e20ebc52d41719e2a05c42d643af89f2377413643138b9e159c52d826d0ce213bc7f042cd8eba40d42d18c768537095c337895281d71c6c774804701fa031405d40b580961a8c0088fad0b661d42025c04b0cfa03aa025c29b04ba0c4c25a80b50446097c12689cb00221c6c09f8113021e3e4c01986a10b9e1c7c65284f3059a16b47878f3300960eba25ac359191a0b3c142431381d619f414d825f002203ac12e80b5049a272c38d871f062612d46468037194a15fc08784f309be05aa279c78301ae391c89244df8542159c136859b1bba1eec53642cd890e417c6ee80d9059912d612e89c486270ddc11140eb8b9e02d614d82a106260a6c1269107016a1a7412e84850c5203ac263864109631b8c349448588a242a432040eb80220d6438d8629217203aa1a8c9e5195d03ae01983551a3a03aa05ac3130536093412e91070c52004410e849f097a02d4126816b0d3a00cc12e85770e360ddc24280c506a20b2408386e515d1127e34e8ddb0d25121631490b90b2610ec13684c3097a15a223bc033019d0c4e14d824d04ba097c189435583461e0a189d1070c5215dc38d8377194a1c4c38f868285370a6c103829b234e2f0c024802100220ac41bd835b0e1e1c2c38881110626031406382c906aa222423b84870ace0eba23bc6710b9d0d563a985cf0ce21b3a189c3131112159c2e7867106aa036424383af84da296a1aac35520710c4e1d7815d0b9e0c4c06c83551a550c4e2fb80db0b5a0c4c1168486875f035406b82c906aa1d4c155865b0d9d0a6e1bd829b22e20ea214dc37b05620d6c883829b0e1e1c2c388871b075e1a7489884c3097a1c6c1bd87110e1e1c2c158869d22623c44088816b090a030c23b448582ba17dc8a6447786f60d6c38d87110e1e1c2c158869d2262265c3ff856904d90ebe1bd811105620d6c883829b075e031406180c7059205742fb870f0e16453421884830d9e1a6a1d7c7ff06f60d6c8838011075e120c205c5b30d050ebe38d85b30b2605ac3a887430d420ab62b3826c8537131c89a42858e1e0a8c6464011802216fc003425585922c2a067c4c71379004600885b7000d0046142825500220ebc14d80cf07be18e415682870f7d033e53c80110816001c126825d04aa0a6c09183e50ce6095c3ca868106ee097c120871b019e0bae7f9889e819f18a437d8e41073e033c04486a1037a24bc0f5891d0e56215c42f883b106e351417586030a7a23e2205c2550e4e00441bb83af051a0e521cfc62915d23c9c36742a3897a042214dc25500220ddc1d7872705360a8a19fcfa914cd095612a82858cfe001a13fc6290d35095600882572132093412a8d1304ba2364242802704fe131c6c8427f84aa1214008825721320a141bb824d1a26009c314827f000e04e412f8241075e0ab4013862908fe128c73084af097a130c1cf8cbf00f20834253833f020e11dc0488af10f16204c41c840a890b095453680112132048c1bb8a7904ba093438d914b0b3a1f0a23bcaf915be162c58e440b8c662c3216fc4a31cc10ab637b841884ab42640088377049a097c12b825d000e236412a829b027e430c08783cd055a1a0408782df081610e67c98b1888172cc4584858b15e10b7e087824105be3e4c1cf43b3898a063a1cfc72b10ae20ec3198b0e867f2bb4596858b16090b7e120872b10ae20ec3e4863322560b7c501431d93b229bc8198af085d718cc597425580220a141d78a770e92095214dc5b1000d0a1614d801084e7105c0de425584be085653a82411c46215c3958a7c82c71cac42b883b104618d42c68afe826b12d421d4011800e12b4003867f000e0ebc1bd8f4f06b60ac400882ab0ce61b240bb8163050a439c09a831d06ba2ba453c4011875e0cec003837b21320d74158835b06820b240089179026a19cc1a6870f0e2211fc251843b14f232dc58584c3097a1cfc06d80b1040638dc0de4011875e)) (q (ReplayFast.packedGroup 6 0x57213fcddd1f5e1a4a0aec015076e0574341422b81b205945e2415d802a057400883b70b5e076439183750e36188c389857b035f06bc58c4221809e03e20aec015076e05743414217891605aa09ac13512ad085600a83b703b106be39888571046161c579415d802a0edc1da85cf002a00441db81d906ea4132095c97711e225ea07dd03b14c501be315806e81d7242427e406f8df60e7c0468ae8809712044264015809601bc00a80eb0e36246a075c01100de16e438d801521fa05c200ac06f0b6e005205accaf016a385a00ac0eb05620054037825f0b721a0a075c06f0b72085403785b9009604ac09c837b04be01bc07d917b1f423fc407540fb809604ac09c812306f6097412f824d00de00bc0ae81af01f603ae0758a7c835f012c095837b0272097c120822b02d505762f487c28257012c1bb812b009601bc388870b02ba16e400a870f1fe645ec1ae871b0b6e1a0c1d4869f159e10a43a18c930c0e23ca07dc44d0d4212f42ab84f681d71cac23b8856802b012c38d80150f9e0d64158917b04ba048c86a4015809603ac091837b04ba0934336872300de16bc2dc80110ce6085c046802f0112023c05f80c901960334662846d002a196407d40158b7205ac15080150e1a44cc3f786cd0d42136c136415d9d9a053c2f4917b086216ec49a40eb80de16ec0ae801100de16e402580eb22f603ee82e8167128903ae0ae801100de16e433686730b5e1c44391802f0042120c07580fb081e076207dc16b08ce09b430289cf01f50576339866d0e4601bc02586590cb60cb40ae85bb231505762dd8021005e16e41ae87110e4616bc38d81af02ba195c2d686070be23eb41f881bd09ea13b414d415d86ba1c4438d8115149a05740de80d51db602ac7db8284835f119c0b5870f0e221c8c01783030a4613343628687041e054c3a186070b5a04540de804704d904fe0cd8581098e177a037c06f00960d6470780270f9e45ec314871b02c604fa0b2c0d911fd058e2be88a4827f01bc158825f009604e4008824113b604fc58c406f809601bc8bd801103b901be03781630022012c0b28a79004200cc01a840f0d3a0b7c57484c7035d05963378164835f0b2406280d501620882037c16300de103c53c406f8096058c03781af002229e421a8021006600bc01a869304fe1a8c16480c501aa02c4110859b0f850c0e3888a7280df01bc53c421580220762037c021006600d40b1804b002218a4037877b0d2609fc35182c9018a035405882210b0210ec10a85bd060508560b1862900de1a4c351827f09c200d471e804b0ef60b240628021016211fc008803301aa08842c0843b094a0854155422187e2088223fc683004200cc017806a88ef29d45338bf714bd058e0258163065b23248bd4267848204fa0eec12b1981058e0258163035e00d421a826703ba19f4008817083bb077424f816584ae04ac0b2426782c600d433282670d02149c38d8483075e3c4c2e0871f1dd214941bb82aa84cf058c13384830659099e0b1842904ce0ec612f83a884cf058c32c847f0d0506be047843122f5058e025816304ce0ec43538fad0dd213ec27b8089014e45ec0d78a788763099c0b1804b076211dc338832c88ef19e423b8057027206bc340846c835f00d4019842f089a137c12b81af0dda253223bc6a11d9e05b48bd84338c520fae16782a2876300440b1871b0ea23de40b8426782c6099c694804b0022058c047917b097a059c25d8b1284cf012c008808f22f612f425d8033065a395476d82670ce211da133c3f109da088611081bc82c7099c33e82670d02099c33c8163060716cc233416384ce19c40b1830300950ebe06280c70d9d0c0e196871b06060dec126825d02460e7c7f984e722f50e7e19686fb0d1a1a14065839e86071c44387830284cf012c0958266860710ec7f9917a85bf18a424f4267809623248bd871b04ce1b8c7ad426782c60c0c196862905be099a181c67304cf099c02542cd882216b2115ca7514fa299c2238efa82c7012c047917b14f201be2638a6c80970b341ac871b0f9e012c1f581630a4a10cc1d78303006623b4008806f081e1a2406a83550b561762037c163059a1f3c02583eb06b21c6c77c82cd0f9e012c1f5816308660ebc2ec801100960b3447683af06061f3c1f5816308521c6c0978359006643342928663045613e4293835501aa01ba115c0ad1ef237320b1c04b0b760ebc18182cd0f9e012c1f58035025e004446c81630d02113421d862903b1058e1d782cd0f9e012c1f58011025e23b447b830304561c1c730843d0e3e00d446c803306b216740b185d906a9058e16687cf00960fac01a83af0562090447b8133025e17840b18b18875f0c0c16687cf00960fac01988ed06b204bc0088b9309761a2406a835484571f3c01a88d906b21c6c4238eb107621c4c86686290d1203143a180ad0d4e3c541154303875e19fc16687cf00960fac1ac83af11ee04cc158871b05420c0c2d08524860705cc18143af809617041d744e78e3e35f21d7c04b059a23dc1d785bf0d050ebe025916f05990d6e53e883314cd0b3602585c10022076402582cd1c1e1a8c7dc812f06b60ebc53644b582d629d453e8fcb14cd102e20584b515f911de00887511f590ebe8c78d7908ed0b3616685c100950b3600881d9059a012c1d7825d049a) (ReplayFast.packedGroup 6 0x95e0b3869f049b1ca42d79192844705e42d641ef8d661dea0eeca8f160e27dc56a91a9156d06ce253879082fb05f40b441ad9d6203020b1c6fb0d423b3a09dcddd20be1a5a08fc4b901b5030611987c0802b1aa42e840118e1a1a4a004c0150e46004400483a106ae0a041ca8dd7002a0d5c38d83a105022e1451881591b110056008871b002a0edc2dc80c103ba45ec16f835902c6442c14d40c1802a17040f780c1002a1c7c1db828d044503062d98014804b33dc55d8a8a802b030438d813b0f9e0d640048fed049a097444f8015004a1bec59b401581822cdc09d80090f9e3fb412e824d11b23fac00a80c1035a047c8578438819f0afc47d40158e3606cc06782df0f9e0d64158917b1c1e093412e8257002a16e48ac429b8c52009a12bc0cf03660b7c158825d049a0d643e7917b01821c6c00a889f0c522cda0a3c0bf00f9033e0d980c1019e0d641588e0f04ba051c7a08257215e170459b4257828e03042d98b36828f033c0d9801505360ac2067ca6d0366005409d8721019e095c111828d074904ee0608a7c819f06cc00a872714da0d5c38d81270276051c7eb8015019e3fb2111c01506ae088c1cc42af8816157213ec25501b2324a0d7c27904fa09520a3c147108e44d2060c0c11fd600220aecec1009e43e2099c53912e903060609169001103060d7866f001206cc16f82b106ae0abc7a081af02ba06241208011059204cc060415d8e4e1ddc1f48357056209340ae8ccd004e1d2c2b286190b3e358a16fc2af14f10b2600481b306ae07bc1468dad0e363eac157c1ef001206cc14dc29b04ba09341ab80110e361c9c1758399072a18a40ac8dd718cd0a6e14681ee825f1e2434a411f823e04ba14ac6fb07d600da097c12f06ae004438d83a321d6375c13c86fb113d08ae11590a6822f00dc2638116850b2ba404686fb208e00da067c24d1af2033c633426794c6162c53341ef9fda00220d7c00906ae06bc0f7919b0c462142060c72b10ae1e7c78289d3133e0304551404383ee010a131cfd704c506be0d981af04ce0ac20d7c011035d097e294884c835f06bc53c425780220e8c875827d1d1e23ac1a5422b8e1a3b320f7c1b30e521a0c25384ad0942128c61d8b61186a30c421282ae83670e8400441ad8f9e04ec88386a1090903060f781ac808707bc4d44009801219dc00880430012030400a83b714fa059c34e867f1c8612d2060c015076e004402180090da60ed412f8257068a08ac53e896b14b229c40fb82d3118e230c52483d307aa1cbc060885f106e06cc4da894d14c6180c29f85311ee906ce0fb8533036509de33f816a84bf00541db801100860ed411589e714e225ac53e8a5903ee292446388c307aa1cbc060885f106e17fc30185070bce0c92115c015076e010c53e80150022010c1da8a5914e21cbc43087f907fe07dc4b54215897e3b1465b41239e9229b2036c29504be07dc4e640438086004414282148087004410a80430272002433f8009002a0edc1da871b0d3a359c2e74043824600541da8011008601b41ac905101ae08ac291852900620a6c88b406d8086002438d806c808700541db8011076a002433f82a903b21c6c87e869d0085098e37d912880870d643e785cf024e04ec57486fb058e1a4c88384311a0e12f426383551a3a010a12fc971052a26ea021c21d02d625640218ca3092238b20aec0d5059642ca091c66f0013004410a8009024629ea004c123002a0edc53e812300120ec400a83b702ba04e421e835a82bb00241d8859302ba0054004866d0e5a21843fc8123054a187434f867b07620ed418982631b961dec42680d70a52005c536415d80222964091c015076e048c59c81230012097c008861d06b209dc84283b1002a0ed4396885710460b7c0ae82c9162d05764d1805713ae057487742df80ae421416f8d07006e11542168add1b222a4a16fc43d024e1634546412380120ec412f8057002218741ac8277050a421433d8015076e0ed409182df1a0e00dc22a842d15ba364458c42df824e044c08784391e8905761e883c9021e45cc857412380ae4214396885710ba218441187610ff205740918d07006e1dec22986b3065227bc80689f282470d64091810f07920f44196415d80ae10f4842815d006e115456e813f152905760938585151d00260088015076e076400a83b7001229f416f815d002a0edc00883030d4619042e18750865b0ff41ff832b12c207bc4d7431393ce0cac8ce4303801229ec0088015076a002416f872d10c21fe44f38a59065604e48ce42df801200541db8a7d00120cfa0d7c72d10ae217441d876114da279c53d8a6714b229d44728f011fea10f42968f4914c500261428009027200441428009059200541db81ae85930d640cd918118a90a161ac801104ae0afc04c833518bd09de36f82c704ee317a004c28502ba00541da83b700220a9414982a90b620d6438d80090592408c16f89d9141a2ce45548af10656024c5c442df8e5a21843fc8fa91322271c58342c9859242bc3c18f6d09460c4a164c057009e0c4a004c489043a25640048a0d16722aa41958bd0801325643a8821d0e5a215c42e885f10c221143b188370ff20b247bc90231c462dfc5e58bd116aa020404b806105fa0b6c6408a0512c2278400489fe8593274c4d08aa285371fb41aa42858ce6))) (q (q (ReplayFast.packedGroup 6 0x21ac4274257889a0bb41a482570e3205f453c43b5889228421a4c5af05db0d241768aea869318bc22683b5005a0d2424fc67f089a34ec242c7290b9d0d263378d3b0d520d243a6867f04223fa420287030dfe1c0448f821f112e027c73a421f825e036c10f81e711ce44920eec1dd073d0b8e15f809921f20a8c04480a9189626dc0b282e287d709041f544819ec628521dbc3b7142911fe15f8c5e88ef1cc442b902f13e9091612286da88cb0b1c4db445d8e5a215c3ee839906de277a22acf6313bd11360048f630899113e7208438889b113451d842d1162285421c8a34889b3d8c51d842d11ca10f451a82219dea08847a4444996e62782221ce231426090c4f1443b8d6636c221cc4bf21ae1714386835c885b401c1e9c009009a0f4c1d143fd850218b21e9c00907a6449a1f5c7a110d202621e9c00907a50f5629e873487a707c41e98f631366286c472844502d628d4396857510ae217c2e1879f106e20b451b43d39ec60b221dfc6231c050ede5b989e685930b2447243b58cfe0c0e1818bde825f1a7406a8317025d07c60f8804d07690e8e7b18a3884cf2dcc4ff41f19ec60e8c0048267146e28a44d983b7147e0efc0f889650e56215c36c85c902d50efe2b890a4876f002438c817d14750e8e02683a2876b3d8c1d8c00914710e964c2898d088625ea095c9810255099e2d7826687473d8c004839f1471099e67e8009009a099c7b18fa91459099e1d081dd0682026413343a180120e7e517891314510e665b98a34834b1a7c0d243958e323de2151c62905450dee1df878c86eb40243e1435d8d160d5e378897e834b03640d24335818e3f52171c0f705c50c0e41d833503fe0c0a19aca29207605aa181c9ef207627ca176c91316050ad6351809921f2225c04480a5056a32fc64f870f0df6065c6a342c9889228ba15ac2bf0b8a0f2c77b852318fd0a1635182bf0f4642cc3618b0a83bb2dcc0ee42578e9a3d72124c7e51ffd07764f9891313ed0736222816a82fb1d346fd40e381c60732026c66d00171ca4005804d02fa19dc0ee87511cae45da0eec7290cee1a7c02682490017002c53c817d0fd22c54005c00b034216ec1d480090cf63d14739417d82fa16c40ee8aeb050a01340ee817d0b6a1cc442f883702d6256412b42858b5e05f212bcdb9164107761ba817c834342141d4861d08ca0d720bec009125619dc0ee804d0e52458c00591610752077412e83570e4e17a40a78e530af605f46ee87af03410776192867b009a19dc0ee83a8809b19ec02641ef88ca11544e141a3a2aa068a057c21120590136057834103de013453c41ef809a25b400540af8cda02ba0d7cc7b006e1c4424185ac815f095c0d781ef015d095e026800b035e02bc35682f105ee0e9c12b8f550832011c0db82ab127e08d212bc3e507be095a057c0af009a45dc0d7427d87be38a20d7c00b015e013453c835f07be24fc4b686ad05ee0e9c6ae841901ea437a057c00b015e0e9c7dd41a38422464472440af8e9e013400583030d4a02bc5348727066a056479040af87be0e9c873404d8016187402683a908aa421423289c0809b0ea4005804d059242141d4867b1e8a339434f866d0cee18740578b67014a372c142825f0f8502be839867705d901361d4867b0cda339433b800b015e01341a0869f0c3a38fc38b825506be3722057c69f0cda19ec33b861d075202bc5b382b5018e324a057c3a91e8a339430e869f192609f406b81a2809b1ca433d835b0e2e002c34f83a90c3a19dc336827f1e8a33941d38dc90af60d7c6b785f3109a02bc6838891009a06bc15541a3834624fa1bac61d07521194842800b06bb11544e0435b8d3e0c0a19ace531e6e273c0d041ef8d5a07ba12bc2d10cf6339466341ef8c8242742c9833e801707bc58a835b04ae07bc0b3800b14f21ab444b819b066a3df486d8057133a11a42168e4c86b7095c0f7800b22ed0d661638d4e84931d4412441ef801219dc00583a90e5a10f4446872d147e28a40f78a3685db1a7c336867b0c3a0ea4672825501b206942158ee48017002c12b86ad0e2e3c340b3866b1ec60d52005c5af00162c54004800b04ae059c18182ed14f1002e00585930751002e005835785920ea2005c72b10ae1f741b7871704ae1a7c84283a900160d560048a1480173c340cd813f00ae305c00585ed1f610cfe35b90da85db009c1088e090336348c0de842705da060c7dd43359c1239040cd8f7d21b611742278b9d1baa272462582bb03ce0f8429741ef90ba1d8442b881103dd03f607e82f6865b1ab4181425784ae0c96004892a84af095c336867b0cee0c4c1d9869f0c3a213425783a9087a1cac42b8811064a2bbc592891102d50c963958857075210f4004881102d61374893431380123d8c51a42578d3e095c181c7171e190b2621e8ce084af059c34f866d0cee0ea416482570c3a005c1758a6c802f12fc46f90d7109a14a406b801685d70afc5de42df8f3a384a057c053015e0ebc14242c982ce0ea412b825d0e520024164867722c616ec863896a8593059c34f87290e2e19dc2d787510e850ac606380ae84bb3b0402990f884af19b433b8167075210f434f861d04ae338412e829b897e237c42683af0a3a0a5a12ec25702ce0ea433d81dd8e5621743b08857104610f42c281dc83df20f487b84af03dd) (ReplayFast.packedGroup 6 0x2ac004820b0246059c35087290c5e3fc410281bd021e3bcc10783bd1cea25cc73990f90eaa054c5e98bab16be05844b5420f81560b4c35081a902be17340c1818104e6054c5c5844b16bd081610286131b5612e41078c830572409a139c6a109f613fc25e86ee83bb082c2d78123001209cc0b58167041637040ee43038c5e1a0a14cc7d709fd09d6053888e84e716dc10541098d4213ec349810901421ea2137c4bf0d422afa12fc25f0d25082e004820a84cf12f401b42398ea2158a105c20b02461ca40b387510729082e091872904160ef42e7873110ae388c47280450801082e0af8123089a06a4394875104160b4c055856303062e2c225818116bd082e0918167089a11741db81f5856a1c3411c41dd8e62215c817847716e628aa080c129023a04020d1c44310ad048e0048018823f221c1ba40ed811609cc850407b8d4212e428e84f6803303b400c871900f61abc64b8f0d089a03b400c871900f61abc39688571076047c091843d053218dc4a64123889a047c076801900f605b43aa85170b6222e208fc0ed089a006438c807b0e5a215c7e98137024a047c2288591006e048c37d82bd1b0a409c23881090a463c4c118865082471abc0558a3b0efa406a08fc44d003203b403d8125026e3f4c396885702da047c25e8037057a099a08fc75502da145c05581bd1fa6047c0c98347129a0904181411f8eaa05b428b85b1020a15bc813894d018a3e4203dc01901da325c22681230422006438c80ed0c5e068c6b290cf119e034420a8cc300f618a409b82ec80f71c6410890cf01a2330c14c820d0416080c08f807b04ea0c5425e8137136d068e0d185930031068e076844d0246084410680190376068c350898309fe12e476f4123803216bc22680ed003204dc7e987190e5218bc2d8826f02fa048c0ee84510dc107762d881250df61a0c8268c4b097a132a091c72d10ae20ec40180ed00321c64226826f0b6205f409b8fd3024a1bec091903503ea06e40ee41f5837a3d4c0fa43099abe28ea137c44d004e068a03cc10f1ce50066317844d01da006403c826f0d5e02ac44882410e5a215c181d01b14750b0e21e8efa84df082c6b4820d04061abc05583411122409c15c80db097205b46d5854d1cde103c60c4079889a03b400c80ab037a01e423a82678682409a03cc44d01da006405586af0682224420c83b91ce9006600c844d00f245da0d1c987147504062078e93058e00da03dc6c3023d01e63948019034603b4350844d0c5e0edc03c820b1ad201ec38086290c56188c0688e2b0586116c341407b841635a41068203023e1b0c03d840702023fe413a407b841635a4101820d023e1b0c35082670d060c0c20b833b1d1609bc7a684b900f50c0e1058203041a1b0c3508275097a12e436e908b014e116c25384fe84eb1a8408482c71cfe05dc27b8f8904e9099e10186a1082a3de4382904f079239fc18a807b836e13ea03cc3b7034603b4350844d0e5218bc133870f0e023d4431586231c220c24204840d00f201ec02a826880f70aac03d906c80f31a843808309081a3d44204870f1c9618ac1a482ab20da129403c8303097232fa1a4c7971ce909d6155827506050c263878e4b0c5618a4715805705850c0e27e84f70956011a161c62b0c521c3c35083c71dc61a4427e42b5897e3642133c019089a03b41db823904ce27e208fc6a11d261a4c7a5811e84cf0064076844d076e08e41cc42578d4217dc7ef907c847312fc46f90030336461455a41f58d42001408484df0d260b0c28e86c30d9d077677a83f08347127c00cc44d01da006405586af0422462473a8890803311343268019089a1d3c07686a11e12068c398885703fe07740fa835713f10776398885703fe11343a786a11ea208e40ee81f484731d3c3508f091922278a0d1c44d0e9e03b43508f091ea20064395885d0ec2068c0fa81dd06ae28d20faccc9054a3fa20eec1e707ee0c5c18f8e92834711343a780ed0d423c247a8801904221e448248c910a5a155c2a78a330e6a1b5c19186b31fd23a4c3498f8f20e206f200cc44d01da08444c9855b0d4e20bc1a785891fd22af40508018829b364c65f40ed829a11343988857107603b453181dd15d503b612b81a30e62217c41b88550fce21743b088571022053416983f903ea08e413385cb214a448c3c790f70a2a071c18080ed065e3ddc3e8805f00c222dc3f583d90701099e226873110ae20ec0ee8b208473095c0a681f50e62217c41b885d0ec2215c40882d307f208e42e590a522461e3c87b8515038e0c0407688c31eed08e60d18a7083eb1cc442b883b089a29ec59a81dda03a0ad20a6c25703460fe4226823907a20ed4133872d10ba215442f87610fce20dc0ee85b509020c0c5b983831152282c45589f312c20e1487b853d224605347d2830903ea180a181ca29147e14f418190890bf908e60ee85b503ba095c0d1844d07f20ed4396885d10be1d8441b82670902009c142830316e622a450588ab13e6258487b853d22460c047d285fd0472180a181c39913bd099e1338a3685db11947154285826e1d1a0d1c5b70b5e095c0b5844d03460d047f482ed07c21cc442b8285205e2c0a142c82f0d46365415f87050e02364c14242ed84ae113417685e914d9068e2db8302815f02bc0d183f085db281c417874f0f22)) (q (ReplayFast.packedGroup 6 0x9be33b81f1017a0e6c045810f0e0e222c12d90db08a600dc15d820504730fc406180d7119636ac3088286840b08e430e888b210a094c10280368473114c13740bd84721c5c30a80bc847319dc13c87170cf208e2143cdab02da11642b7427f9d5a1ec212ac2bb058e35920f8c25b08e107ae15b82f2822f067c08b41c9874e386a0d0ca7d014229d20b2c7b70d85055e28d91088297164c73940af803e3f0200cca5700322942005c0af0cee19b412d908500560e9c0ab81c9001502be33d86790d3e18748428717005602cc0b2872722c2052c0d0824f0afa02bc898414b874e42148b087270e2e007c01a823f0b32052a0b2c69f0c3a0e9c05986771b5205943368254815f02cc84283750cf619e4015866d1bba06841278def09860a3484283a70cee19b438b80af063a3a2c1c983a7005619e40048677034209042b3861d0e2e05241c782a104da10640f58ac921da3f144b141a18342173a0a5c03718de2f62057c3e50d3e18741d380b3006a346412a838d04fd00ae14383e7005616e41d7834f069a3a2c14c80af0b6e1a0a057c28707ce00ac1d7834d1d160a641d38341015e0d3c1f2874f01661a7c0a58bb307060b840f842998e4e188c1408298875f0e9c2dd80091f7616bc0a0402b8b76002400d802b105e04f2143c5bb074e33242d7814f80120502059c3df074e0fdc0598cc90e4e053c46040b381660f7c1d383d9083102ce05981b5127d02ce1af8bb107ee0e9c86e893f07be02cc8738419050e10040f883af0d260a3486443af874e10640ea83af19da086a200c2ed20de0e9c1ef80b30832439c143908f08290a1e1fb83a706be392c86e8bb11c660b1483784170d2610040e584fb01ea0a1a20bc2d1075e0a1a059c3a7016630fc1af8e4b074e24fc1ef8e4721c20ecc74542878d420a5a059c3a7050e0d7c49f83df016633b43ab4415971a2764506809315e102ce2f1834d07ee0e9c86e8bb11c660b1483783df05da107439f84010d260b4414b80b303e230dc61d8b8d09ae2bc2200c70d0e0e176446043f7880224fc1af83f70e7a38cc34883a707be41cc2d290e288030d7c1d383df1ad60fdc39e8e330d220d7c49f8dc911790a1e1438cb087ef0e9c1ef841b07b30a4465842eb841a036a132c4630752241212ec6ad0c3a19ac15f83a905d6434412e41478036051a129c26504a600da147c7070e1e0a3c75e43b798960f3a0fdc2fd03f50ad609181668537022404784fa845f08bc0048268802f1a8400b829a834b351c38790d682131a8425f82b520064614381870d0c16042205bc0b7034a3c0a1dac01d155d0eae42384c88733082445c43979aae31f42468d54872b01740318d00867714542898ed285a31474367427f84b6410213cc34104b6253212fcc0d1fee0bca105c57d1cc216b429085f68393082c38b861d0392222c79d41578d5a19b4393890f11020cec33d827902ae05946d485a70b6a0b4430e9161039209fc02984691a0e15f412f85ac84f30cec356825b208209e433c85cf1102243c1a0825b034209f4254841886772204487871701520e540b28da90b4e0cec1684395910202a412d867b0cf21ab438b904104f22cdc19dc61d1e760722177d02505dd0c0e393830283030a84323414b8b720d62057c74f04223eec81e8273210e0cec74581810bde02bc0a58790870718745854381a2be13ea1bac433006e093c23183a886b31c5c53e8b19166e0d7c30e8dc886af457c68b43499c7e2bda067c6291f02033a1a3c0a3020d03ae0758566863b0f9c0ad839286070d8c1cb42ed86be0f7c1d542c3908e133a105c36104150a663618d3083031d3c7dd827303023a2a139c3e7227108fe1b0827904663e5c11f426f897a05b20bbc363021a05da10fc05101f10856353915f042a37342c442158d4e457c06d8899052d083e18e8b2314aa2b12105c24b1d45068e3508c91097e097a0c0c57b122d05de1408b8482cb0d8488641638de613ea0a9c2bd023d04be046808905e5047600d802f08da3b3a080c08d1f05029e17882350555028622680a101560b4c0a9812302ce06a41a2894d215a0fbc05386d30dca05cc14f82a11882306c5af8b8b185a0c2c01d8e4e814f02840a9844d068a253412082c30ea90286053815301421ca408085590ab61bd48a185ce82031134091802302a602840b386e502e61c0408040a78246059c0a980a104161b9446f870102e502860a980a10246059c3508e430246002408e844d02ce054c050867f0c5e19bc09788e70d42058c053829882c71a846b3874b0e021c0c43b8fe508da0bb47b28165043d04be317812302ce054c004867f086609bc0d1411d8b760286091816702a6113435080a119360474536822b097e085483286c103321bec46f411d9eba008c371840f1a9e0d643158e928143083c242820f03021134050808b0112323a050c44d0252054c337812302ce0024350862f023a11b479580350866103c25e82a30afa09a437386e309f605dc43b88cf01420aac38287891c8e088a08ec44d0252048c396885702a6059c3508f4909ee3d9425e8443023a0bb46258dd1058e058c0978c5e841f19fc0a94079815601e40de420b8012068e0d1872c840b0af423841dd8e520c0a0a9c44d03ba02ac004820b0246059c350862f040a1c642e385c302a60a62102c44d03ba) (ReplayFast.packedGroup 6 0xfcc606825f1bd23fdc06580d9009e1fd436380370236049430642458d4615cc38c8e4b1a8e0afc098810f06ea209417a423d8d4642848748825223e04f209ac3450ea101b60368134847308e40048593028108e601985bf0dc21c5c31d8db6845f119c2368053122908ae0308a9c8447188c32c8f110d25086e152826c842b329c700848f1bfd07ce14f83a88087010c4a8895b03e62572021c0430ff6269a0fac009077907ae2d8816a81cb039477741d58166339a076c08901d906be0888286821304240fa418f8e4606ba0c6c2230b9d058e01e900e80df188c037414b807a44f40fd4145868224fc1ef83a721ce106c20c88910e9e06dc07a81d50b4e086a08bc36f0fc620a42c340f79ac20132051cef50aea0dd47c9409d8166048a034c3e3083d01060518009022e01a407b801f06be326402085d506e50106020809d0d4e1bd427b4117813a01043a58e410af61b6a07bc0410e8a1d340ec40698012027405180410e96092c03490cc813b01043a58e41013a11442ba845f08ae091423080a30e9a092c07b8037087a1d140ec8c870b6a08f44db83d1166e1cc442b895910761f1c3188aa2813b01043a58e41028a0274163811700a635e41ae8e9d0dc6103a0a2c0410e8a1d343a58e410d4e05148c2814b031a014c0b184fa831b010433b87450e9a1cf433f846d085e2cdc738816682c70d348af414b808205143a580a30cee092c0a586a70dea19fc14b88f508d9052e35380530dea13ea0a2c009014601043a2874d097601a41b9801f1e4a051464c411780821d2c72086a7097e02748c284fb058a457a07bc0311a5d01a6020874b0e9a1cf405183731c8215ec2fa84bf09763c946258d270e4e1e0a020c0a30d4e0104034824b0336042408b40698082028c034809d031a015411740698d4e028c0208fad0cee09a403480f71e4a045a0a2c35f03b1045e3a187051e8103de051867700821a9c7d682690cfe190435380f7183213da034c6a700d103de35385591832087c27e40418cee010404e80f6820f05bc0a5409d8d4e12fc115811b21f61a5c08b819d0d821e248af809c81ef1a9c051804102c60514337867f01ee325c5b7834f230a047438283c707c2085207bc041028a041c33786a70146058c07b855b0aa2157c37c86e51c824474623819d0642457a07bc6a709f603dc14b41638336058c77640f781ee39620a2c0410d4e3eb404784b709760dcc2ea816316de07ac0a2801f06ca09ec1db831d03ce0cf40c741eb86e6023c353870b079e079c19e866f063a063e37e867d0abe44740ec41458d4e01047d683730baa058c337814482c71c141e64145924a1a9c7d6837308f62dbc389835f020f059c49840418d4e010425f80a3020e1d0c4a184b70e0a3264160808d1c8e457c353886511f9041e2ea80698e861c6c1b940418d4e1d0c04686a709a61c0c8c185d9020e13ec27e85510abe457c0348b6b0f520be4369866f092e01045f58c2b18463004610822704a609aa020c14518162e0c6048be701a61dcc0204145828a058c7d38b9482c7089c0b187b50fa609ac3d98ba082c7202c3ba80d300822e5a0a2cbff17ea2fcc289886e820f1c0c2ef819f1b221c6438d814481471a9c0f58107230a058c74d8fe3005a0d140c782f705e2028c15b87a922be1bf20c7c1070d4e058c3a18e9b1fc600b421c918503d634a40c782b705ca0e020c7c3450e0a00b435382f3078e028c55e86fd0aa2447465f81d882c708e439e81070e9639040b1918503d6063c2278d290e9a028c3a58e95069b31e40ec429d8b6a43a2145caa9164e07cc4ec418f820e063a11cc1070e96390439e8163230a028c15b818f01b5041e0f586a70baa12dc083828b04721d0a145c705068a391c1e483cd1582028c2af83e484730d1408384bb011e1a9c812812185ee463405482bb006d041e11c84bf03d611ec25d84b70baa023c3538031003a0d9c74e8e47079a2b0419c82b70146157c17b8357069a1cf43a68fb1024233a43938159020e18fc060829d05162e62090c74b02410d3600e8e9b0cfe0d32090c3671c8e00740188e9d0e7a1d347d8821d024233a4393863f0b7e444a11cc1eb097612dc2ea808f0736076c19c894d204e3d0c02a82b7006e457c092867f047107ae80483d882c7461435384fb02c607ac8af43e58d4e0bcc17b8d17057637ba1ecc43900120dca1d7c6c31b610e4e2eb857884bb096c12e438f856e0f841e5438d8c3a321a015c02b14750e0e3f983dc86eb013c08781b9027909a601a802104d10d364bc8c18863b14a470f430d878638a2170c8051f0a1f42056c01d06ce351c0564299801204f2143c3770ba509fe16d82de829704340a5427981161fd40dc8f35223a1ef487f4253993a034a05dc0ab1dea094c25f86af11be361434b870d0e1e1c0438382b91f2609e472e80ba84df066c15f827e84a706642c18f92849707d40134239817a1d546d5820588561bba0f8c24b023d054e35182f71f3202940a940bd8e2e158c0f8826f017a0e6c0878205011602ac38b823904a6114c68d816d108e0f144658e76847319dc05e839b021e08140458287120a1fc486d8453006e0aec11c4287929a0c3405e839b021e09bc1028717033615ec860426f817a0e6c045870903e2096c4a6830d04de065413c84b7190509e66d58ab10bb1)))) (q (q (q (ReplayFast.packedGroup 6 0x2e635185af0b6601ac2d8856704da166c053834b044501f62d785b10b66000c38c817122921d4433b816b14fa29d40d0872b10ae20ec07d40779e5a01f407981bc80d716cc09281370116000c03b806b0b1e424453c808b026e04942c787230b6a04540cd81931896120c2d78593041501ae035808b0b62164c053ca970d0501de03581b90e321a8c8a485af0ea201dc2098edc80ef049404581370df61c648a486a300d606e42da8003022a15cc3a8807720c21a6417a8ae9066e104486287230466063a03bc719229201ac3a881b5000611d4441406b868a049488086a9027206e409b85b50b62000c02382f305ee19043a5874503ea01ac6f7841100ee0dcc0b84077811600dc21882bf048a131c0b583f101863474774826c80d71aa40dc82f7026e0494045804705e6440400186410b620b4c03586fb096101ae2da874503ea1d2c1f68137024a022c01b81b50372045438c8171078a34347088c030dc6059c0fa86d300d6029c6d98e2106fe01da053c167166607d4564864b014e3864150817308520d42053c06103ea1b4c0e280771cca0f6c1bf82a102e6021c287813480ef292c4b381f7149d01ae0308da71aa63afc7538e151d86070c04080e105fa143c7ba404980da113443f4047a00a0bda012c035003b1a8c31582bd01f9005601b8c4b2061000e2d88003053e1c642b98727003a08f41258003002a06b442885b3018210d4150868302e631da00ac00304b2000c00a8281053e0c0a00ac0150d5e08f438c8ec7053604bc37985af19b100562b9823d0e32396c3938003046616d412585af08d600544128f27017e15a414c813902fa330200ac573047a1c6472d801d021e0052001c5b50b62000a00ac8ef1629000e12585b300061aa43418281004a092c00186af0ae608f438c8e5b0b5e16cc642801510a21aa400e8651008e0124154814702ee01aa023c567008e086c0b5404782023e8c1e98b36804b092c00185b30d521a0a00ac01d00061abc6688b148007000c00f8021003a092c0279141190e18b417b80770caa0a9477f4003849608f400e87270ae61c644288003002a08dc1fe401580060054012823d10a20074125862d0ae61c6432e4025802a01dc393823d073a214400185730e32189c7cb848705ea0bc406c80c701ae09e412f8d9a802b01dc393823d073a214477f80030b5e092c2d9801d0ae61c648a681e70e8614d43a8801500623e5c17a918d062232ac14c40158cde18b2001c23d10a201dc0238593003a1c9c38c80350066108c3128435108e45343a180a71dfe0e7429a81e70532000c7148ff72319000e393823d073a0fa42d785b3229a1d44369801d063a079c645837d05a606a400a85010a3608241a282f1061a056411280250276021c05c8003042a3e2c6534025804a37c46ef87991bd904ee65c813b1eea0bf41808de68277252464481c30276373a0accc8b1aea1aec0ac8cb9026a35dc4a4815b0f3235ca0adc5fb048e07020accda51b3e36846c381f91b1d04d665c8f7505fa0c046cc40a78e3208f403b8727008e214421a8c8b229a211c2c985af0b6600741be82d3001243a40d4816d014e07840a281591a4a3cd404f81bb026a0f348318dbf0f52020c112830f070e36cc6bd8d9d132a36ba0acc29105ed04d683290630bee0e1c1048df7194237d46f98dd301ce07a2053c743046a463412f813480ef2554125823d0e4e15cc38c815900ee015c758846b006e3e5c2388009047101de2d7815b02b2092c11e801d0e4e15cc38c8077026e167c08280a7225237548d085d90c0224943fa8f9705e904163aa816d129a145c37c8104814f01dc09b80470b3e168c2d780a7054a05642d78077026e168c2cf8047014e3f6c09c823d003a0bdc1ba83c914d1029e0ad815912aa092c2d9823d003a1c9c2b98719131e190416186830dea1b8c1a2852b231a029c7a5801480ef007458a8159047a1c9c2b987190b3e34cc2ec884704a604f44e4838900ed094e38c8727047a15cc2ec88470c0244a4125801d003e013c31682f505ee0c341528938849716bc12585b31cae0e9c66e424b8d5a16cc12d824b0b5e19dc72b804f11221d42125c23d10a2187c356825b12aa270c2d781591ad60c0c2d9801d1cae0a4412d8621231a19dc13e8750847308e409e423d86be007453c417d811e02241a083a70202136412088f9206e22b200ec23d003a0d8c1b0824b011e00dc263817c8497164c11e801d06c20d8c351870f0d32023401b8e6100120d7c2d9859b0fda29ac39888570fba0dbc5094245811e099a11ec055009e1a8c2d786410b66234c5b3875081fb1a548818698808f011c07e807c82fb0d7c536413b81d20bf479c81fa803b2144314862b00121c9c00e813b0b6216cc1a2906c827715cc38c90a10262454409b823c803b16bc393800910a218ac31482450e3216c42d9817d04a6092c4288629209a1a8c44e801d0275094e0ac87271ad60a4c1ce401d8e4e0024428862b0c520914351801d0572413438c889d0b6216cc24380d704a605f60be906c84bf1034147425382b21c9c1f9828f05120bda00ec125047200744288629209a1a8c129889d0b62121c76582b084a704942d78727001221443158629048a1a4489a8f33024a08e42d788510d221a8c38c90ff0b6213dc0b98f148497079c314862b0d46) (ReplayFast.packedGroup 6 0x72e1528b4283832d7c0b08bd2836f143c4a041b596b22da43258b76835b30e42478c3281c3038451b41a79ac2049412740b9810a02e20d0c365226d04fe09f8c4b1afd060634f818083331a7c6594197983208ba07bc6b701ed040607885070201065651d8d5f1655064e459804c8317071428480ef07ba1fcc0804185836e0aca0bec7010e2e41e2002c005045505de00282e082c700140b14173800a3dc20b8c00518e505b6002912082cb0014808415b800a3e120acc0051f690556002818482a70014404414d800a403a0a3c00508f104ee0028668826b0014474412f800a1d6a094c00520a5047e00290688233001442c4115800a1e1a089c0051ff90406002878481fb00147ba40fb800a290a076cdf51be612346504043808601f443f40e1943a287a06ac093114d02ee01d819081731a040b5408786262c640438681157102960268265137e03da043c087013f0c4c58c40878b6619e45878af3010b111c466858c8107020c16c82db1829020e5f482d717d5020639e841f1f3d01fe32c868280f744441bc8d2c80d303541f1819300d206f47a68f29079501be814860706ea1802002c009115e3d8c00240478d4212e403d8692803b096c0a24005803a001407088d100de011c496406f8f261de2023c36b01f6253a002c0051129007600488ae800b253c0708101124200244638005004e0424468892d003a22aa012c19b027e0a1409b88c51f6100760438081010a0d4c44d894b05ba1f3440b80fc800b2484002807f01060204042801d033609bc69b81bd1a6a0aec15b80471c1201bc10485b300fe066c69b8083010a020469a82bb056e011c004807f033634dc0de8083010a020469a82bb056e3824037835311ce342c012406f840204a42608f26808f066c0de90cf017a12dc25d82011a2616cc01281db03963a547b285bd0ddd00960cd81bd110e176c773871105ee21241e4401d803a00144a386af212601fc0438081010a12fc05d84fb1a960c6433882d0803b424c002892d003a06f44a589031a6e020c04088bf0a7a13142b68d38803b22fc00e85d5000a1c548a4808701021ce46ac401d8d4606642d9800500fe062c263801d196e0ae42e08024803b062c26383b30af6001435181990b6601fc00e8025057a0d0c05c4025804a0bd200ec5d9098e1a8c84987150252047c02382bd1b0a3c4c00e82f4804b0944773401d8e3a2092002d093124200744968005129602ac012853d1205009638a8083010a37ac17387430e6e37e2002c00520c90076076873f0e8a007449081950332009404f80a500de1a4c34c82bd0f52047a07ec78b1205035e03790d6803b02ac208801d022900960cd88be803b007420880a503e2104405580250822069c78887150e3e31d42d683ab01ae1102012c0ab004a029403f8193032e228401b401d81da1d1439f807f025e007404f80a5015609bc0c98197057e02641d7802500de0d2200ec0ed025e007439984c7034e10c421b82cc803b01fc076812f08221d1439f80a5015604648c6801d023e00dc78881a701fa044c0aa401d813e02ac00e8d85032a13140b28f128233029438a82bd0d2200dc08981190e661c4a097c4110156045645f8193033622842674101801203ee1a988e081e71a8c15f814c81c303844a740ed8e2a1d0c004835281c300241a98892818f03b406340d18142038457d80d1106a2392070c0d102d63f2c05082b500fa03b407980fb04823f1407040fb93e2456c52e40f380fa03b406880a1155603cc32481dc81e70284397885d0ec227c415a8acd01e62b442a086d708762972079d0f314b903b655680d102d503860048a2281a3031c2d8867f056a034400482c881a301f44898afb13ee2c1c1ea8fc5064642c453340c782460ad4050844d00fa27cc531826f15b102e60a98055023d01f60638b730172002451b88e5087a01f2063c42d017204e45b980b91452239422281ea817302e45b98009073e26cc51d8a3502122852060cf050142090c1d040b996e63c141208009146e06a4472843d07a601f4053cfa9145d01f651a85750e62217c51d883719f501de38c85ce80d71a9c7f3405780ae32148698dfc8093023404780cb019a425a017c66f1bb900b600a80030b5e16d410e81f500922f5200ac139024a01ac09b85b5000601dc0178677220200b400a807d0c52435c15f8d471d5a10c41e58f8718e901f601791010b66000c0ec402f80ee164c2d781250b6601ac09b85b10e3201f401786af0736332c060407d8d46452403790d7057e327c3a8808f0796289465f402f8b662cdc09c8a3b0b6216bc2b3802f00ee164c092806b026e16d4001871911de01f2017c0030e62215c3ee8593005e029c0b381231655029e491833e80fb059c0918a25182e005426780891fa6034410c86ad09b223e203bc00300fa0fbc03b8a7880fb164c2d88137027204942d9800300fa440405c873f0682107c0dd8db5014e000c2b987190e463b1c1b490951f2e0bba05cc1370272049400180b901c20d0406340e19b6a163a05cc0031b6a16c488085930b66029a03bd1010b2616c409b8139024a16cc38c86a3229201bc076816b00ee031c05340778b6216bc2c9806b144a440435180c10e32452407685b5026e01dc3fe80b8818f000c2b987190e4642441b4823122ad030605580eb0ea9)) (q (ReplayFast.packedGroup 6 0x2fe40a0803d029606a41be81f501020fe43b58073176900ee5a18b3b00b2056c08f807f0e2a1c6438d803b181e050403a81a903762fe404b8b9a80eb072c83a87170e321c6c0a0807b035206ec169817d173500ee02c816b0ce6056c00c86d51686072c03f8b3b20ea017402c816b023e1c5414f81db00ea1d9c7ca803b18262ffc17e814b06fa07d42038c4d02a61ae4638859f177100ee0e5907500ea1da43ba87190e3600ec5f3810720b206a40a0403b839641d403a87690eea1d9c7ca81cb0e2a1c6438d8141035200ec04b80950106039436e8bf480771c6438d814103761c545c0822702960df40fa840703b900660e5807f167641d402c815b023e1c5c38a871b147e02ec00c82ab0482300c01d815f028e04a40c8403b839637645e981cf0e361c540f18a3e803302ec38a871b147e072c03f8b3b20ea01640ad811f0e2e1cf438c803b05fa05d41fc83a70772107c199801907a21f547e781d700ea00fc1b887db0fce0e1480b8bc717ae239c0a0807b00f211ba0bac15b00fe047c02c8b3b017600ec38a871b147e05d47cf837d029607840e781e39f8a2a9a0f0c29f178d073e38d8a3f02d63d8c38a89a503ee16dc5914175839601fc59d907502b6047c02c80bb00760bf40af90150ede1f6419881750e3628fc0e5807f167641d40ad811f00b202ec01d82fd02be40543b787d9039e0cc20a3c71b147e0bf480a876f0fb20cc438b803f007a0db43f0883f0a8a2cba01dc1cb20ea303c5e481e1028e060c01d414780ea1d9c3b787711f361f6441088051032301460881e3075a1f1460983010a12152c42d81ed028d078e7cf837d0712402c5d341e1979205ac0e5873d07f20ee420f803b00ea1dbc3b887d91042216c40c8c13182219cc1c8403b8e2e1c6438d8039007e00ec01e8c0717062f9c0a1814106ea01ec1cd902083bb1c6438d8141149a06ec5bc8307171d041e38c871b020e2e0a05dcb3b00b205ac0ad811f017607740ed8191167d076e25181da83bb05d438d8a3f039f1c5c5b98b2e81770a7c05d417d80763a843d341758e2e1c54596871b02e71ee451f40bb8e2a1c6c51f81cb00fe2cec83a805902b6047c38b82ab0482300c17e80bb02be40543b787d9066204a67e287b9165902ee38b87190e3601540a181411a5a06ec16980bb1715016659d807f00b22d22083c1bb02810166244815b023e1c5c38c8491091e041c6038c0908ce266c02c849909a62e0c5f38c1306021b547d34107891e1244083829f185e1c6402c8c32820f056c248848900fe1c5c38a87190d0604a40838bf102e310a437741298c920bf42478491039641d424482711f2a3dfc3b3901302e221b432c85a318b2166c5d685090252315a0b8c15f0e2e1c6438d911882b7072c5a0413b852630e208fc2931685042e38b87150e3607845504107a0fe2fe2081c1ad02d50366347849280ff129c38b87150d0601fc06c85e3020e2cec08181dd039619240858dd905562fb45e98c1b045a310483d831b007a039c0e383010676078c0e0814c8217040c0e581750526168c0858beb179e30ac6008ba90a2a41ac07d410b80ba03a40858bc717fe2f9c5d281c70a2a056408f81611e7d042e08585151699042e074810b17922e8c0e8813a821703a40e3813b18262e9c18080fa80ff03640838b3b03ba072c28e8d3f0a76147469f85e30dfe1c5438c870300fe196c0c6815b021605e47c3410b8a3a34fc324831f0206072c38281c502be419c1f783f518be0f0c0df831502e6042c5f98bdb1812316c2868170821703a4288810b174a04ec5d3410b8a2204d4605810b177505ce0e58c2117522efc0858c2282b70eb41c481c481b3041c59d81dd02e603640ad41758dfe1c54149817c81b3031406c856f0c0a2d2a0b9c10303ba072c38a871906fa41ec15583ad0712173c3028c2917c630444258bb682b7040c0e587170e2a056c0b98bfd18522f8c34182930c9230441388f950ece40ac0b0876b176d05ce38a871903ce181484683f482b7072c6ec8c3d03ce0fd2081c7150e32184c08181750b9d041e0838b3a82a30a4c5af4107894e041c0f481dd02e60542081c1030efe184c2b7851902f5054638a871902a2184c78d415183961bfc38281510cc208b41ce8183010105460e5816b038a057c0c1853b02a2123461941518396056c6108151189d056e0e5815b183a2f3c6158ba90a260c2c07d415b80ba40ac3b3815118862f5c62c851302b5054638b87190e36119c1da84f1216e06a481587690eea00f482c8b8f02a22df20e2c7150e32173c302817a82e71c5c38a816b020e1c6438d81730b9e184c2d187d7021a050469081a9038a12345a341c5839630846228bdb1c762e520b9c16b020e00f40f481dd0396057c0bc8175045a14ec0e78c33091a310c60f8c5917ae07140b941cf8e2e1c0438c87410e06119c272859f0d26176458a410783d2077438b87190e362fbc253816b03d62fcc2468bf108ce13942788bf51702142c0e781071749073e0e58beb05fe1c5c38d81cf1e3e25020f5c4a703962fac07487150e3219845f385a3174a003c0b0815f216a2f1a06fc1cb01d2037c5c341e98e2e1c54253868283c3090c50c41138026044a022c1db16ca01145ab41dd853e2d0a03fc7170e2a127403f41db807e00f45f841d982aa1d9a0e0c1c11755) (ReplayFast.packedGroup 6 0x2fca007c1cb184203a438c87170e82047400280190e7a1c5437e8c5d0026173c2cf815f175e00cc27d8c5b0a0600fc604800f026a31140e18abd01ea2f6a01fc2931865004e38c87170026081462d40138bf2317400c81cb0e82308407487170e32134c36984af0a063c7469e881d0846004a017c7170e321d0408e805d02d6001400c81cb0e7a123c017855b0c1201ac5f080331a7a3194211850b00b22fe401f81610b3e2ed202cc03517c2072c613800500321b4c38b871b1f120d1c0bb8abd189100fe0e58c2709a6079481540338e2e1c64102402f8e321c5c0b5848f09a600140e587150b9e167c0af802f184e2ed40198c65085613ac60c8b9b04fe2fe2019c16b091e072c00c873d0e821bf438b8719023a001428581cb184e41d40af87050276303c67c800f026a31240e187c5157a084c5f0402f800a146c00c8705005e010472385f6805f13c400287150e32173c38b83b50e3600bc8728c8f216d00be27880df09ca1c5438c85cf02be00142cf8717076a1d0408e84d300321c0c2fa89bd070206a417c802f116a2e5a017c0df02be017428580d3101a203c7e781151c262de40bf81c316f9001603987190e2e00bc02f8715000a0064233855b096500be002805f00e600a402c816b006600640e587190e3601dc246807b0aaa00bc5ed8bcf0b4603a43728ba317ca07441808515053e2f1c0b1815f012900be01f816b091a1c5c38a87190ab6102c03f85550bf21b4c38d86e5010200bc0af829f07a606a40338083012b239c3e54083975e1dac622402f8e2e1c540b587190816123438d802f175e05e47b1896481031b9401f816b091a01fc0a48161005e060c0e2402f807e020428a850d005e31aa040c1c702ca02041808293182502060e380e7029901fe0e380e70396308437285a318562ea428a8161029a072c8358293180101ee039805f0e2a1c6446b40778e2a1c6403b855b11ad01de38a871911ae17e403b807b0a2a143462c8c511bba1af428f407b80522f5c2fc807700f61b9462c407b8b462eb40b081c70396307c074830102c60a7c5f8407780522f5c0e381cb183e03a402e8c4f0dca144462c8301022a20c42f28bd680b301cc0b5805f0066001400c87170dfe1c5438c870300ee2edc2d1818d00b2318203bc02917c605840e181cb18521b94638830101d205ac03b8c57007e12340a68c610a1e00bc6344077839630a418087170e32119c27284f118d206dc5cf4073894e001202fc005094e017c019800500321c5c38c816b00e6156c2338c2f091a168c61940738e2a05bc03b405f800a05ec24d803300be00fc00c8c3d03961c5438c8bab183607443728c4106021454039815f216a0702039c1cb183603a40a6405f800a05ec24d87170e3205c46174059891a156c2338c56806700cc002852d00321c5c38a871902f611cc24d816b00b2156c2338b65055e1cb4403849480b3126c38a87190b9e060c5af403396ea001438a871916be00cc2d18fd916d2144403181cb16ba006438b87190ac2156c309846716a62d940e384250dca2ddc0ac8fb308fa0a4c0da403382f22d7a002c05916be01640198b510b462da45b88019000a2d942458276800b01640198b5102f22dc45ba85070076006436987170e7a1c5438c84a30b9e119c1da85f90c32134c7ed854907162d8c40d8b5903a6001202cc0330032072c39e87410dfa1b4c38b87150e32017483a805f00f601fc13b8489091e12440398467076a126426981ad18c230842e78fdb0a0e17e462280590a9101fe2d18c5d04ee31b42888c390396309c83a87170e7a1c5438c8489091a173c6298619076a0e2c7ed843f181e31241be81191fa207ec14f8bf880f7072c00c873d0e821bf4019805f0b7e168c0bc810280e7168c01e405f8dfe1c0c5da816902f605ac24c84911759016640d82ff02a500f66278c53091e2d92019c0190cde19fc0a486d302f6377402c803d006607446368b750a8e31a201ec0190da6072c6138b5d0a8e308a019c7410396006433f866f029205ec6ee873d0dfa01642778423004200cc0b5805f007a2dc45ba8b6d00761354039807585fa05445ac40738a0e044a01ec7190e3612446368c650a1a04ec607803d026901660e580190cfe1cf43a086fd029205ec2778021006612646298b65183e315c28381d100b204d46038293185d016638c871b007b057c0a1403b839641d40788b5c80332d0c01d818700b22cec0e5807f20ea00ec0af90150ede1f645a183b9075a05ac0ad811f0b9a006401e8073065e0bf459f40738e321c5c08580c11545006603f8b4902b6006436a807f00b205ac01d8b3b039641d40af901500ba1d9c3398327167a0fec0aa8b4d168a0e445a5403d8e2e1c5438d803d154240dc50c403d8e321c5c0688aa280772d0c14f803b1686006403f8b3b00b205ac0ad811f0ce62cfc38c871b02820bf401e86d5039641d40b587170dfe1c1439e87150e321d0438d8073178e2ffc03a841f01022fbc1ce83fb021a34840a18e7304ea3f345418f05150d01d65e3805d0ed60e445d28bfd03b2405a039c1a905fa01740e587150e36075c0a580970ece1db43b7837d0f5a1f640fa808107f21dac19782d500e624f45f28b7d179a1b741c88bdd17c63cf41ba8d7080e72e8c5dc815507222eda01ec1cb0e2a1c6438d8c0f17c2))) (q (q (ReplayFast.packedGroup 6 0x21c02c801d00e2003a00ec5b100b1002e04a800b00b2027400783a7003a075204ec67b012b016403980950016002404e80b303290276039805880270f4c12080250025002e04e802514f2002c53a409d80b2003c33d808c812f01640398095800601667b1805880b70df4396885d10c21d843fc83291e02016c65d830b031502360128a7480ff002401283a280b300240534017802e327c86b8e2521ae0afc02c407d83262852039c5b1001d01360528fd701ed01061418086805701040394025804a00ac00a844c804b0134012844d00560ad4063802f0d46012403e807f14c50136012844d00560ad4063802f0d46012403f891314cd00960268913012a023439688610ff201f4531802506be00ac1f58f04812b013403e891315d502360268913011a01f40159007028a2982046c04d0e5a215c03e809d17ee298a012c04d00fa0092026c07d089a299c046835f010e25a4026408d8056363403fc07f010d022e25b808680fb3d8c0048a3b00fa022c046811b010d0206151902480fb002450a802b0872021a021c5d9010d00ae04a8043013a279c021800902461cb442b81ff005601f2021c04316e60202048c601010d010e02189e68103010c1aa407186be049409b872704c5010e0218081018e1cb403e8091208a3c1421e8241010e01c431c896113fe3b5c4f64071810e08841e940438102031c39688610ff2217c41b837d0c5e01f40488027008626ac4af89eb114627ec1ff8403223621ec17f81d300e1020604080870b5e10b46e08cfc80af43a42d8857500ae028a04ac0090611024600485bb00fa1152042c08502d501c61c1810080670cb48b3821107761d3c0e4807107f216dc0198b3681071a9c3a6803481031fa4043407f83360afc13783cb144a0cd465f407b8caa197c00b4005800a3d6203bc005229101d6002823e80e700141df4071800a3652035c00522a1019e0028f7880cb00140324063800a43f202fc0050dd5017600290b880b300145bd4053800a158a026c0051b91012e0028d96808f00143fe4045800a3c32020c0051cb500f60028232806b00143a14017800a1c4a007c017054216bc00780350ace005c12080091f8a038414f8c3a801f16d401e8017006a0024007800100aa02bc3c0813d021e096c64c8a7880030014874845f213e1aac269816b0c3a0a7c130825b0cda0664146824f21963b2c54c8c031b2e043c08684b904da0e5417e80ed043e16bc07583971172031406e859d016a360c36781ab1daa0cec0008cbc807b003c00b8645000a00f401a800f008201141ad85670d3e18748428017001205ac14f8137024a0a8413685a30b2e166c85c85a104620da409f8825031e3c440254045801e010434f8035049901060048a3b1166005a01ec00f006a00f4336803f88be427c35b80470d56069c25e884c807b001400786ab02ce3c3405e9176802f00f4007804d002e02f48bb800502ce4514026403d810e003c30e8035009a434425f8017017a042426f823b0af6001446f86510345005e007804d006a0c9430e80870cda005a01dc04f06ea305a01ac677001f002400780a1006a1cb442b87dd06de0e7a01ac00f0b5e031a019c00f018e16bc0078033151e0284012c9131511003e019803514a624ec007816714ea00940434035806605ac0048035001e3d8c507403582ce29d4397885710462bfc7ce8ae502122c3a019cf63000e048c51c40318e922eca017c005080900a6223816a803318ac01882c706ca0684868890a801f1134007872d10ae1f741b78009142d003e226800f07a60904009cfc50761003e0048bdf06fa113451c800f02ce1f741b6824105c629d2007c31306fa11340b38a03001e010453a400f8d422cbc195872d0e6a3c1c42b852d0d661f2418984bf0d2e454c27d400596860aa4002867f003100160078b5f001e001438c871500262da40b5802916ca122c5b8860511ad00a600780050052167c5a840298e2e1c64233800f00262da403181cb16ba006439e8741005200bc278805309d61bf45b8846d0076410c03a8b5716da140c0e58b5d000a006436987010e8200cc01a8b5b0d32134418e87d902da2d8a01ac035000a14a426980190da61c0438282cf0632010472382cb05d2095c5a985f9038604ba019c00500321b4c0e5874105a621c417880fd037e1ea2017c00f0e2e1c6423384d303962d7400c86d3169e00bc5bb83011f4e410c5ab402f969e1c5c38c846709a6072c5ae80190da61d0437284fb085630640cb8b571f4e0bf417d8b5901b22d6a014c66f0031004e2cd8004801f00142cd816b000a178c38b87150e32003c0098491091a102c62e86051e8e038a009c16b0e2e1c6423380050e2a00f430285cf030630ba007c16b000a006436981cb09a6003c0098491091a317461086e518c6167c1808baf005e2fcc7d38b9509d2316c619850f005203ec5ed402f891a0a7c619401382d61c64002801903961c5401e8c1f189e181407486e50b9e31642cf815f0602144c5d6887d17822eb40e58c1f00321b9462c830102be134c00286d3002601145f8807101f63e9c1fc8bd7030a2e42009c0050e321c6c0098b9100a200bc0558874805f01440dc80f880271d04048841109f9003e269800503961c5c38a87190e3600bc610800f0c0a13c42e78b9502be0b7c16982db1c0e) (ReplayFast.packedGroup 6 0xdac000805b00b2040c005867b01ee161c52388270bc62054020807312de138a001c5bb00cd00062d98011003a02f42d885b5002a000c0008781007900762d98011000200b2008c003048216cc000800b0012003c3198843049201fa001c0090006008c2d9801d002216c403a80f700d5008e2e38066800716d400085b3005a000c2d980010046002c00e80110b62028c2d781f5011e087403680f701663812011c01d002214b42d98001001616c421e80f90b5e02944f48023002a024c07b808d0f7228da011c0030b6616d40fa80010b5e16c414e821d00da02c40578683195e16843298064803b16d401380010b66012c01185af0b66000c01d4011801216d4001801d0b66009405180110b6216bc01a403d81121a0a01ac1f5073200d2012c5b30146007401280110006156c2da803b843a07d401ac06d17a900762da8025003a1abc01a401d8b660094051829d003a3b3c057803500de014c1a082f7024200ec204803e806b00042d98108803b019c008802509ca16cc05b80a30ae603c40c480590176007400740278b661d34009869d006900962d980010b6200442d785670202002c0518073039a16d401240118b6a16cc03785b30002004401e8c3b17f6002c04a86a1004e011c121809900fd00fe2d980010b62325c34185730222043c826807b19321abc820403d8b660004001804b004616bc0534011801200042d9803d0021009605b808f00ae14dc050802509c636048c3403d8b660054037815d002500460058bfb001e001e121807e800319dc2da809d0022001c2d985b1054200f40938001002500f62da809d0022015414c4011800e1aac2d9809d00aa26fc008803d007e004a003c5b30b6202d42d780a50ace001c0928139013a000c05f80770c7a190c150824f0022025c84a805c817f0a7c04e40b58c8a0272003c09d0c8a02742da87810b6616c400185af0ace0294053800721d2004c8268c95016a0a7c04b40b183ea08740368e171c32085c07d80a701fe32ba053c1f5043a01b470e409d8b66164c04e40a38b660254026804a812b16cc009404b8b6601ba01ec0030ae61c8c30d804b007a0ddc1b44003800619e404a409d8752004a04bcec91a0a03ec7684095814e000e00485b30005023e0468537146d022682680128007003c001810680af015c05b809d20ee461a026c0230d3e0042022c009001d008e004800b00461ee400740278b62001c0074023806601fa008c0d90022023c05f80c9019603340118097008a3a52008c0350022009c02681a1012a022438880d107920f3401b8317137102263038086809b004402680df012d01360088027008a00d4019804d010e32b430781bd084e02241e680e31896031407380b081130f5c7ab80e71582305a026c0330e220f3412a8c98804f039407e4011806a00cc0138089009a03ac04b80f10a520042044cf4b079a0f2c3879080809b00cc0138095034202242138c4b006e0f3402680d101e21a442ce804a8113028c3a88033004e028c04482010c9d028e10182ea812b034c03880f0811304b406c809501e2068409b80711a9d01de044808f09b2028a019c0d901fa01dc0198ead002501de00980d9057e069403b83cb011e03ac01780f30ea103d606380e1010d038e1e683cb03ce38d2070c0e101c63a5204bc0d901e9024e0b9809680d301cc049807e80cf16bc0a7806381be16e4086806306b6002c089874f00ce042c7f487911f760e9c4178009022a01a41f08553001e01fc03981cd0a6d040e081800e822b3fa43c88f6b140e06cc2b541138b721d3c03b80128217042c1ad810d8b72004a085c5b906820024084c00f020f002c081c7b900fd02b605683a48203440401640fd818e021a07dc48d02d503e6248816a81ef15040b540878bb6021a07ac5dd010d03c62ef808681db12fc04340eb898a021a074c19d010d039e25d808681cb17ac04340e38be6021a070c5f5010d037e2f4808681bb067c04340d98336021a069c581010d03462c18086818f15ec0434069840601a2060d09b075d02d630e8180815b18bc09540a99252057204fc019011e02a401b810f015900be06086a9124e002401783d1002602f4120809f001e01f43af826f0169030615f8012817b1d3435480348017002c59840bb8016299205bc00b134901b6005806c816b002c14540b3801628f2053c00b06b10296005820e8147002c48040a18016289a04ec00b1359025e0058a08811b002c4fe407f8016283203ec00b155101d60058b3880e7002c578406f801629f2035c00b164d016e0058b0880b3002c4ec405780162772012c00b136100763d5836e8027002c59b400f9482002e005867700fd002e005800f00d601641c68324801f016433d800e8017004c0058025010e007402b8a9f00260074012805b1651015e0098025010e007404b8a00803b01647eb801d001216d402b405b80b201cc012893700b5004e00e801280d7007400580590e5201ac046909f0d56117c663808717663dcc098875100b20024037406b804a29d4004807c809b221c043401d80b2164c0268059003a003c00a85730e4e04dc0928cb50d423b3c03a806b06be0a5204ac575010d01c62638086809b01c40468059002a01c465a801d001e05ac026908522c2187433b81ef016e093c0f981810b5e10c41564071996a)) (q (ReplayFast.packedGroup 5 0x1c1dd80190006003600480010281000e001800d041a0844007916d01b20e3c07a400f81b203d41f082c5079500360068007000202e4533400d800e19e453a40058cf2001a001c0070e9210841a080070e92108415380070b82001c00180050e9240f400480010286043c8164003800e005400980050006159c3a4903d0ce210742108311035200041fc801f0036008401c80190cf20a4423380111f0e003440f800f18ee005c60180f9200237743ac8061195e342468181c703fa03bc182400d8002119c001856707f204cc0568d151c4e00346dd4011800e004c00080050cf2119c3a48421052200540018567207a19c420e82ed04e631dc3ca8f0b1bba168c77f869b0d620042002c00700621d2481e867100320004033871f001235a420e842106220014070801c800b001c7b7800900020014691401d800e1d2420e84210622077c06d80c70116010a00cc5c1000d005e2cd815718ed005669d80130002018c10340138d02001a008c893000d003e0038fc90e764452005c67d000f0114037800700fe004c007824106e21f8441f825d0c66002a003c2d3000e01ba007c00f1ece004a007c013001e00bc6618033057e3bdc3d083670022005406180810d520d1430640159dee1afc6618789067200748564011857e017c7cc400f8066004c007835f1a8e004487c810f00aa0052008c03300260044007401586be351c15f8c79121a1a8c02486fb01ae2c2c1c9802a80230d7c6a382bf18f21a8c024810f019e013c01b86fb00322c2c3928016801f00940118d8b0066004c15f86a30092003c04c860d00a200641518c4b006e03746a3400f804a00cc0088013002a002c0048fef001e0b8c02d891900e5009601180330026005415f90f9215a3a340d790b2804700cc00982bf0b8a3bdc1e58523004a0afc1e586a30092007407482bf1dee171429186a301823c4c076860c803b0afc1e3802d0b89005615f86a300920074387869900460f2c0138015005b026c0388c4a804f0afc387913f193e00968568f13068603a40604023803a1a8c1e0837b0121005600a80a8803b0afc351847f0f4242cc0628e8d063e18348568697002b12f404f401184ba004a003c007009a3592003c001008a004400e80070ab61a9c02d8873087a00540094007802219dc00580450002001a00ec011008a000400e86770016001e039805b000e20aa00ec011010601141b787e30f4a01fc02c807d00d6035443c80c7002601cc0c480ed01e100460088074802b03b427b401180fe01140088059002a01ac3c98013018e037c02180ed010e01a40d8401580b21fdc03e4011808a000c03f806b0026) (ReplayFast.packedGroup 3 0x380050032006c00f800f002600440058001165e03dc00b4001801e004c00580150032057c00f8001001a000c3dc811713ed000e000800f001202ac00187d70039006600980210032267a010c019000202144c8401f8026006c00780091472007c00c8964803f0044004815f0002081c5178a3f005203dc318822910f5006e009801a802b159c00a8c3a8007000c05580791cea041200ec6af09fd006e000801d010a006a00ac0150021000e0018398803b000c54740078e76001a00dc0031545005e83b887a802b03dc6d1401180120004003867915f628dc58f802910e5003e2dc80068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29952 : (runProg 6 (evenMask 217) (s29952,get4 s29952 0) p29952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s29952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,(R Z5299 u53 53),Z785,Z785⟩,⟨(R (R Z1631 u28 28) u64 64),Z6406,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7383,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5597 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z1802 107),Z6724,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7613,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5783 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,(R u121 Z2951 121)⟩,⟨⟨(R u108 (R u74 Z587 74) 108),Z4849,(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨(R (R Z1362 u25 25) u28 28),Z6046,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u121 Z2126 121),Z7196,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,(R (R Z5362 u63 63) u127 127),Z809,Z809⟩,⟨(R Z1658 u94 94),Z6506,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2542 121),(R Z7452 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5641,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6769 u28 28),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 Z2806 126),Z7673,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u74 Z470 74),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1177,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z6868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z646,(R (R (R Z4900 u53 53) u63 63) u127 127),Z646,Z646⟩,⟨(R u84 Z1422 84),Z6098,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7241,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5417 u63 63) u127 127),Z864,Z864⟩,⟨Z1720,(R Z6566 u28 28),Z1720,Z1720⟩,⟨(R u116 Z2598 116),Z7509,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4411 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5697 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1908,Z6794,Z1908,Z1908⟩,⟨Z2855,(R Z7736 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u74 Z489 74),(R Z4710 u53 53),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1219 84),(R u61 Z5911 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,Z6960,Z2047,Z2047⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z5001 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z6262,Z1485,Z1485⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7272,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5538 u29 29) u53 53),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1756,Z6642,Z1756,Z1756⟩,⟨(R u116 Z2649 116),Z7572,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4491,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R Z5739 u53 53),Z1103,Z1103⟩,⟨(R (R Z1949 u46 46) u54 54),Z6818,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2908,Z7776,Z2908,Z2908⟩⟩,⟨⟨Z551,(R (R Z4783 u63 63) u127 127),Z551,Z551⟩,⟨(R u121 Z1276 121),(R u61 (R Z5991 u28 28) 61),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2073,Z7010,Z2073,Z2073⟩,Z3335⟩,⟨⟨(R u71 Z746 71),(R (R Z5221 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,Z6330,Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z7324,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,Z5310,Z795,Z795⟩,⟨Z1639,Z6422,Z1639,Z1639⟩,⟨(R u108 Z2487 108),(R Z7413 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4038,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5607 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,Z6748,Z1818,Z1818⟩,⟨Z2749,Z7624,Z2749,Z2749⟩⟩,⟨⟨Z387,Z4566,Z387,Z387⟩,⟨(R u7 Z1148 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z599,Z4856,Z599,Z599⟩,⟨Z1373,(R u61 Z6059 61),Z1373,Z1373⟩,⟨(R (R (R (R Z2160 u10 10) u41 41) u44 44) u58 58),Z7207,(R (R (R (R Z2160 u10 10) u41 41) u44 44) u58 58),(R (R (R (R Z2160 u10 10) u41 41) u44 44) u58 58)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5372 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6522,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z7465,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,(R (R Z4249 u63 63) u127 127),Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5652 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1862 108),Z6776,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2813 126),(R Z7689 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u74 Z477 74),(R Z4659 u53 53),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1196,(R Z5857 u53 53),Z1196,Z1196⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨Z1426,Z6190,Z1426,Z1426⟩,⟨(R u107 Z2230 107),(R Z7249 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3824,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z888 u20 20),(R (R (R Z5430 u29 29) u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1729,Z6582,Z1729,Z1729⟩,⟨Z2613,(R Z7526 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4420 u29 29) u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5707 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1919,Z6800,Z1919,Z1919⟩,⟨(R Z2873 u127 127),(R Z7743 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4726 u63 63) u127 127),Z493,Z493⟩,⟨Z1223,(R u61 Z5935 61),Z1223,Z1223⟩,⟨Z2054,Z6970,Z2054,Z2054⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6298,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2283 108),Z7280,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R (R (R Z5562 u29 29) u45 45) u53 53),Z915,Z915⟩,⟨Z1760,Z6662,Z1760,Z1760⟩,⟨(R u116 Z2693 116),Z7581,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4502,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5747 u53 53),Z1114,Z1114⟩,⟨Z1954,Z6823,Z1954,Z1954⟩,⟨Z2912,Z7798,Z2912,Z2912⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4822 u29 29) u53 53),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1282,Z6002,Z1282,Z1282⟩,⟨Z2078,Z7017,Z2078,Z2078⟩,Z3352⟩,⟨⟨Z754,Z5240,Z754,Z754⟩,⟨Z1590,Z6354,Z1590,Z1590⟩,⟨(R u107 Z2428 107),Z7337,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R (R Z5326 u63 63) u127 127),Z800,Z800⟩,⟨Z1649,Z6438,Z1649,Z1649⟩,⟨(R u108 Z2497 108),Z7437,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z247,(R Z4107 u53 53),Z247,Z247⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5628 u45 45) u53 53),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,Z6755,Z1831,Z1831⟩,⟨Z2764,(R Z7645 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4579,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u71 Z1163 71),(R (R Z5832 u45 45) u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4867 u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1386,Z6070,Z1386,Z1386⟩,⟨(R u74 Z2171 74),(R Z7217 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5393 u45 45) u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R u61 (R Z6539 u28 28) 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7474,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,(R (R Z4312 u63 63) u127 127),Z296,Z296⟩,⟨(R Z1046 u53 53),(R (R Z5662 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1893 u45 45),Z6784,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2821,Z7699,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z481 74),(R Z4679 u53 53),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1205 u20 20),(R (R Z5862 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2032,Z6910,Z2032,Z2032⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4950,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1432,(R u61 Z6207 61),Z1432,Z1432⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7254 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,Z5496,Z895,Z895⟩,⟨Z1743,Z6606,Z1743,Z1743⟩,⟨(R u116 Z2640 116),Z7541,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4467 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,Z5714,Z1075,Z1075⟩,⟨Z1923,Z6807,Z1923,Z1923⟩,⟨(R Z2877 u127 127),(R Z7749 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z515 u43 43),Z4734,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),Z5962,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2059,Z6991,Z2059,Z2059⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5043 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R u61 Z6307 61),Z1553,Z1553⟩,⟨Z2332,Z7294,Z2332,Z2332⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3931,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R (R (R Z5571 u29 29) u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1764,Z6706,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7590 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4512 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R (R Z5752 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,⟨(R u116 Z2917 116),Z7820,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z577,Z4836,Z577,Z577⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),Z6010,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨Z2082,Z7175,Z2082,Z2082⟩,Z3359⟩,⟨⟨Z771,Z5258,Z771,Z771⟩,⟨(R Z1602 u127 127),Z6370,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2434 107),Z7352,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z5350,Z805,Z805⟩,⟨(R Z1653 u94 94),(R u61 Z6471 61),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2504 u110 110),(R Z7446 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z270,Z4210,Z270,Z270⟩,⟨(R u84 Z1008 84),(R Z5634 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1847 116),Z6759,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2770 u125 125),Z7661,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4635 u45 45) u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6862,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z632,Z4887,Z632,Z632⟩,⟨Z1391,(R u61 Z6079 61),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7226,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z5407 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z6550 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2587 116),Z7494,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4383 u29 29),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1053,Z1053⟩,⟨Z1900,Z6788,Z1900,Z1900⟩,⟨(R Z2848 u53 53),Z7713,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z4691 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1212,(R (R Z5872 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2041,Z6927,Z2041,Z2041⟩,(R u108 Z3116 108)⟩,⟨⟨(R u74 Z683 74),(R Z4987 u53 53),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1437 84),Z6230,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7266,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,Z6626,Z1750,Z1750⟩,⟨(R u116 Z2645 116),Z7549,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4475,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R (R Z5731 u45 45) u63 63) u127 127),Z1082,Z1082⟩,⟨Z1931,Z6812,Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7756 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4750 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,(R Z6995 u28 28),Z2068,Z2068⟩,Z3322⟩,⟨⟨(R u71 Z739 71),(R (R Z5056 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1577 u29 29) u63 63),(R u61 Z6319 61),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7306,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3982,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1787 u43 43),Z6719,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7605,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4532,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5772,Z1129,Z1129⟩,⟨(R Z1972 u110 110),Z6836,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2923 116),Z7834,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u108 Z582 108),Z4842,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u74 Z1328 74),Z6034,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u121 Z2119 121),Z7189,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨Z779,(R (R (R Z5291 u45 45) u63 63) u127 127),Z779,Z779⟩,⟨Z1606,Z6382,Z1606,Z1606⟩,⟨Z2454,(R Z7357 u28 28),Z2454,Z2454⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R (R Z5302 u63 63) u127 127),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u61 (R Z6411 u28 28) 61),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7385,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,Z5602,Z958,Z958⟩,⟨(R u107 Z1805 107),Z6725,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2713 116),Z7615,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4551 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5785 u53 53) u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u108 (R u74 Z588 74) 108),Z4852,(R u108 (R u74 Z588 74) 108),(R u108 (R u74 Z588 74) 108)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6050,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2128 121),Z7199,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,Z5363,Z810,Z810⟩,⟨Z1659,Z6510,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7455,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,(R Z4237 u53 53),Z289,Z289⟩,⟨(R u84 Z1013 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6771,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z2807 126),Z7675,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 Z472 74),Z4650,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1182,Z5850,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z647,(R (R Z4902 u63 63) u127 127),Z647,Z647⟩,⟨Z1423,Z6174,Z1423,Z1423⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7242,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R Z5418 u29 29),Z882,Z882⟩,⟨Z1723,Z6570,Z1723,Z1723⟩,⟨(R u116 Z2599 116),Z7516,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4417 u29 29) u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1062,Z1062⟩,⟨Z1909,Z6795,Z1909,Z1909⟩,⟨Z2863,(R Z7740 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u74 Z490 74),(R Z4711 u53 53),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u84 Z1220 84),(R u61 (R Z5915 u28 28) 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2048,(R Z6961 u28 28),Z2048,Z2048⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z710 7),(R Z5008 u53 53),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z6270,Z1487,Z1487⟩,⟨(R u108 Z2279 108),Z7273,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R (R (R Z5541 u29 29) u63 63) u127 127),Z908,Z908⟩,⟨Z1757,Z6650,Z1757,Z1757⟩,⟨Z2656,Z7577,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z4492,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5741,Z1105,Z1105⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6819 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2909 116),Z7777,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4787,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,⟨(R u121 Z1277 121),Z5994,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z7011,Z2074,Z2074⟩,Z3337⟩,⟨⟨(R u71 Z748 71),(R (R Z5227 u29 29) u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,Z6338,Z1582,Z1582⟩,⟨Z2401,Z7326,Z2401,Z2401⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z796,(R (R Z5311 u63 63) u127 127),Z796,Z796⟩,⟨Z1640,Z6426,Z1640,Z1640⟩,⟨Z2488,Z7416,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4042,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),(R Z5613 u53 53),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,Z6749,Z1819,Z1819⟩,⟨Z2755,Z7636,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z398 1),Z4567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z620 u29 29),(R (R Z4858 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1375,(R Z6062 u28 28),Z1375,Z1375⟩,⟨(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),Z7208,(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5374 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6530,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z7468,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,(R (R Z4251 u63 63) u127 127),Z293,Z293⟩,⟨(R u84 Z1017 84),Z5653,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1863 116),Z6780,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2815 126),(R Z7690 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z478 74),(R (R Z4670 u63 63) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1197,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1197,Z1197⟩,⟨Z2024,Z6877,Z2024,Z2024⟩,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z654,(R Z4933 u53 53),Z654,Z654⟩,⟨Z1427,(R Z6194 u28 28),Z1427,Z1427⟩,⟨(R u107 Z2232 107),(R Z7250 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z5441,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1732,(R u61 Z6583 61),Z1732,Z1732⟩,⟨Z2632,Z7533,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z4426,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z5710,Z1072,Z1072⟩,⟨Z1920,Z6801,Z1920,Z1920⟩,⟨Z2874,(R Z7745 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z496,(R (R Z4727 u63 63) u127 127),Z496,Z496⟩,⟨Z1224,(R u61 Z5943 61),Z1224,Z1224⟩,⟨Z2055,Z6976,Z2055,Z2055⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z719 7),(R Z5038 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u61 Z6299 61),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2285 108),Z7282,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R (R Z5564 u29 29) u45 45),Z932,Z932⟩,⟨Z1761,Z6670,Z1761,Z1761⟩,⟨(R u116 Z2695 116),Z7582,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4503,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1115,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1115,Z1115⟩,⟨Z1957,Z6824,Z1957,Z1957⟩,⟨Z2913,Z7800,Z2913,Z2913⟩⟩,⟨⟨(R u74 Z574 74),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1288,(R u61 Z6003 61),Z1288,Z1288⟩,⟨Z2079,Z7022,Z2079,Z2079⟩,Z3353⟩,⟨⟨Z758,(R Z5243 u53 53),Z758,Z758⟩,⟨Z1591,Z6358,Z1591,Z1591⟩,⟨Z2429,Z7338,Z2429,Z2429⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z801,(R (R Z5332 u29 29) u45 45),Z801,Z801⟩,⟨Z1650,Z6446,Z1650,Z1650⟩,⟨(R u108 Z2498 108),Z7438,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z267,Z4111,Z267,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5629 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6756,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2766 u125 125),(R Z7646 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4583,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u71 Z1165 71),(R (R Z5833 u45 45) u53 53),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z628,Z4883,Z628,Z628⟩,⟨Z1388,(R u61 Z6071 61),Z1388,Z1388⟩,⟨(R u108 (R u74 Z2177 74) 108),Z7219,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5394 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z6542 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7476,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z4322,Z297,Z297⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z5668 u53 53),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6785,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2825,Z7705,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z482 74),Z4682,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1207 u20 20),(R (R Z5868 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2035,Z6911,Z2035,Z2035⟩,(R u116 Z3102 116)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z4951 u63 63) u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1433,(R u61 Z6211 61),Z1433,Z1433⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7256 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R (R Z5498 u63 63) u127 127),Z897,Z897⟩,⟨Z1744,Z6610,Z1744,Z1744⟩,⟨(R u116 Z2642 116),Z7543,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4470,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5715,Z1076,Z1076⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,⟨Z2878,(R Z7751 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z518 u43 43),Z4745,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1228,Z5970,Z1228,Z1228⟩,⟨Z2061,(R Z6992 u28 28),Z2061,Z2061⟩,Z3318⟩,⟨⟨(R u7 Z725 7),(R (R Z5046 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R Z6310 u28 28),Z1558,Z1558⟩,⟨Z2334,(R Z7297 u28 28),Z2334,Z2334⟩,Z3546⟩⟩,⟨⟨⟨Z163,Z3951,Z163,Z163⟩,⟨(R Z942 u20 20),(R (R Z5573 u29 29) u53 53),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7591 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4514,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5767 u45 45) u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1966,Z6832,Z1966,Z1966⟩,⟨Z2920,Z7822,Z2920,Z2920⟩⟩,⟨⟨Z578,(R (R Z4837 u63 63) u127 127),Z578,Z578⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u61 Z6011 61),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7181,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3372⟩,⟨⟨Z774,(R (R Z5267 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1603 u127 127),Z6374,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2438 107),(R Z7354 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z806,(R (R Z5351 u63 63) u127 127),Z806,Z806⟩,⟨(R Z1654 u94 94),(R Z6494 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),(R Z7447 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z285,Z4211,Z285,Z285⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5636,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1849 108),Z6761,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2771 u125 125),Z7662,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4639 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5839 u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z635,(R (R Z4888 u63 63) u127 127),Z635,Z635⟩,⟨Z1392,Z6082,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7232,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5414 u53 53) u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R u61 (R Z6551 u28 28) 61),Z1706,Z1706⟩,⟨(R u116 Z2589 116),Z7495,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4392 u29 29) u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5691,Z1054,Z1054⟩,⟨Z1902,Z6790,Z1902,Z1902⟩,⟨(R Z2850 u63 63),Z7718,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4692 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1213 84),(R u61 Z5875 61),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z6940,Z2042,Z2042⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u74 Z689 74),Z4989,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u84 Z1438 84),Z6242,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7267,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z903 84),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1751,Z6630,Z1751,Z1751⟩,⟨(R u116 Z2646 116),Z7552,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4476,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5732,Z1088,Z1088⟩,⟨Z1937,Z6813,Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7760 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4771,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,(R Z6996 u28 28),Z2070,Z2070⟩,Z3326⟩,⟨⟨(R u71 Z740 71),(R Z5200 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1578 u63 63),Z6322,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7308,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3996 u29 29),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7607,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4537 u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u110 110),Z6838,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2924,Z7841,Z2924,Z2924⟩⟩,⟨⟨(R u74 Z583 74),Z4843,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1336 u94 94),(R u61 Z6039 61),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7192 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3380⟩,⟨⟨Z780,(R Z5294 u53 53),Z780,Z780⟩,⟨Z1614,(R u61 Z6383 61),Z1614,Z1614⟩,⟨Z2463,Z7364,Z2463,Z2463⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R (R Z5306 u63 63) u127 127),Z788,Z788⟩,⟨Z1637,Z6414,Z1637,Z1637⟩,⟨(R u108 Z2485 108),(R Z7401 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4026,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R Z5604 u53 53),Z969,Z969⟩,⟨(R u107 Z1808 107),Z6726,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2746,Z7618,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z370 71),(R Z4559 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5786,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z589,Z4853,Z589,Z589⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 Z6055 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z7201,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5370,Z811,Z811⟩,⟨(R u1 Z1663 1),(R u61 Z6511 61),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7461,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,(R Z4239 u53 53),Z290,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1860 116),Z6772,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2809 126),Z7681,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4651,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1184,(R (R Z5851 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z6871,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z649,(R (R Z4903 u63 63) u127 127),Z649,Z649⟩,⟨Z1424,Z6178,Z1424,Z1424⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7247,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R (R Z5423 u29 29) u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1724,Z6574,Z1724,Z1724⟩,⟨(R u116 Z2602 116),(R Z7524 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4418 u29 29) u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z5705,Z1064,Z1064⟩,⟨Z1911,Z6798,Z1911,Z1911⟩,⟨Z2864,(R Z7741 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z491 74),(R Z4716 u53 53),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1221 84),(R u61 Z5919 61),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2050,Z6964,Z2050,Z2050⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z713 7),(R Z5017 u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,(R u61 Z6271 61),Z1490,Z1490⟩,⟨(R u108 Z2280 108),Z7275,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R (R Z5547 u29 29) u53 53),Z909,Z909⟩,⟨Z1758,Z6654,Z1758,Z1758⟩,⟨Z2658,(R Z7578 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z4494,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R Z5742 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1951,Z6821,Z1951,Z1951⟩,⟨(R u116 Z2910 116),Z7782,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z4798 u63 63) u127 127),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z7013,Z2076,Z2076⟩,Z3339⟩,⟨⟨(R u71 Z749 71),(R (R Z5231 u29 29) u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z6346,Z1584,Z1584⟩,⟨(R (R Z2426 u43 43) u63 63),Z7327,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R (R Z5312 u63 63) u127 127),Z798,Z798⟩,⟨Z1641,(R u61 Z6427 61),Z1641,Z1641⟩,⟨Z2489,Z7417,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4046 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5614,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,Z6751,Z1822,Z1822⟩,⟨Z2758,Z7637,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4575 u53 53),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z1158 71),(R Z5826 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z621 u45 45),Z4862,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1378,(R u61 (R Z6063 u28 28) 61),Z1378,Z1378⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z7209,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z6534 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z7469,Z2556,Z2556⟩⟩,⟨⟨Z294,Z4272,Z294,Z294⟩,⟨Z1023,Z5656,Z1023,Z1023⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6782,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u126 Z2816 126),(R Z7691 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4671 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1198,Z5860,Z1198,Z1198⟩,⟨Z2030,Z6882,Z2030,Z2030⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4935,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u84 Z1428 84),Z6202,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2241 107),(R Z7251 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5487 u45 45) u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1739,Z6598,Z1739,Z1739⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7539,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4455 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z5712,Z1073,Z1073⟩,⟨Z1921,Z6803,Z1921,Z1921⟩,⟨(R Z2875 u127 127),(R Z7747 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4730 u63 63) u127 127),Z499,Z499⟩,⟨(R u84 Z1225 84),(R u61 Z5951 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2057,(R Z6982 u28 28),Z2057,Z2057⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z720 7),Z5040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6302,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2286 108),Z7284,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3533⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,⟨Z935,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z935,Z935⟩,⟨Z1762,Z6678,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7583,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4509 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,Z5750,Z1118,Z1118⟩,⟨Z1960,Z6826,Z1960,Z1960⟩,⟨Z2914,Z7809,Z2914,Z2914⟩⟩,⟨⟨(R u74 Z575 74),Z4832,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6006,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2080,Z7024,Z2080,Z2080⟩,Z3355⟩,⟨⟨Z768,(R (R Z5246 u63 63) u127 127),Z768,Z768⟩,⟨Z1600,(R Z6362 u28 28),Z1600,Z1600⟩,⟨Z2431,Z7346,Z2431,Z2431⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,(R (R (R Z5339 u29 29) u63 63) u127 127),Z803,Z803⟩,⟨Z1651,Z6450,Z1651,Z1651⟩,⟨(R u108 Z2499 108),(R Z7444 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z268,(R (R Z4119 u63 63) u127 127),Z268,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6757,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2767 u125 125),Z7654,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4586 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z629,(R Z4885 u53 53),Z629,Z629⟩,⟨Z1389,Z6074,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7220,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R u61 (R Z6543 u28 28) 61),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),Z7478,(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨Z298,Z4350,Z298,Z298⟩,⟨(R (R Z1049 u29 29) u53 53),Z5670,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1898,Z6786,Z1898,Z1898⟩,⟨Z2831,Z7707,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z483 74),Z4683,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1209 84),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,Z6920,Z2036,Z2036⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R u74 Z679 74),(R (R (R Z4978 u29 29) u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u84 Z1434 84),Z6214,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7259,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3858,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z899,(R (R (R Z5505 u53 53) u63 63) u127 127),Z899,Z899⟩,⟨Z1746,(R u61 Z6611 61),Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z7546,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4472,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R Z5716 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1925,Z6810,Z1925,Z1925⟩,⟨Z2888,(R Z7753 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z519 u43 43),(R Z4747 u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1232,(R u61 Z5971 61),Z1232,Z1232⟩,⟨Z2064,(R Z6993 u28 28),Z2064,Z2064⟩,Z3319⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1559,(R u61 (R Z6311 u28 28) 61),Z1559,Z1559⟩,⟨Z2336,Z7301,Z2336,Z2336⟩,Z3547⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3959 u53 53),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z943,(R (R (R Z5576 u29 29) u63 63) u127 127),Z943,Z943⟩,⟨Z1766,Z6717,Z1766,Z1766⟩,⟨(R u116 Z2703 116),(R Z7592 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4530,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),Z5768,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z6833,Z1969,Z1969⟩,⟨(R u116 Z2921 116),Z7824,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u108 Z579 108),Z4838,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u74 Z1317 74),Z6018,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2115 121),Z7182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z776,(R Z5269 u45 45),Z776,Z776⟩,⟨(R Z1604 u127 127),Z6378,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2440 107),(R Z7355 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z5352,Z807,Z807⟩,⟨(R Z1655 u94 94),Z6498,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2538 121),(R Z7448 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z286,Z4215,Z286,Z286⟩,⟨(R u84 Z1010 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1850 116),Z6763,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2800 126),Z7667,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4644 u45 45),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u71 Z1174 71),Z5841,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z641,(R Z4890 u53 53),Z641,Z641⟩,⟨Z1393,(R u61 Z6083 61),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7238 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5415,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z6558 u28 28),Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z7505,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4399 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R (R Z5692 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1903,Z6792,Z1903,Z1903⟩,⟨Z2852,(R Z7734 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z487 74),(R Z4694 u53 53),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1215 84),(R u61 Z5895 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,(R Z6949 u28 28),Z2044,Z2044⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4990 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1443,(R u61 Z6247 61),Z1443,Z1443⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7269,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z5532 u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,Z6634,Z1754,Z1754⟩,⟨(R u116 Z2647 116),Z7554,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z334,Z4486,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5734 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6815,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2905 116),Z7769,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z540,Z4777,Z540,Z540⟩,⟨(R u121 Z1271 121),Z5986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z7003,Z2071,Z2071⟩,Z3328⟩,⟨⟨(R u71 Z742 71),Z5206,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6326,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7314,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨Z189,Z4002,Z189,Z189⟩,⟨(R u84 Z948 84),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1791 u43 43),(R Z6721 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7609,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4539 u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),(R Z6839 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2928⟩,⟨⟨(R u74 Z584 74),Z4846,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1341,Z6042,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7194,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3382⟩,⟨⟨Z782,Z5296,Z782,Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6390,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7370,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R (R (R Z5309 u53 53) u63 63) u127 127),Z794,Z794⟩,⟨Z1638,Z6418,Z1638,Z1638⟩,⟨(R u108 Z2486 108),Z7405,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z5606,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,Z6728,Z1814,Z1814⟩,⟨Z2748,Z7620,Z2748,Z2748⟩⟩,⟨⟨Z386,Z4562,Z386,Z386⟩,⟨(R u7 Z1146 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z6845 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u108 Z591 108),(R Z4855 u53 53),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1372,Z6058,Z1372,Z1372⟩,⟨(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58),Z7204,(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58),(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5371,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z7463,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z4243,Z291,Z291⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5650,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6773,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z2812 126),(R Z7688 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u74 Z476 74),Z4654,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1191,(R (R Z5852 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2022 71),Z6873,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z651,Z4924,Z651,Z651⟩,⟨(R u84 Z1425 84),Z6182,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2228 107),(R Z7248 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5427 u29 29) u53 53),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,(R u61 Z6579 61),Z1726,Z1726⟩,⟨Z2611,(R Z7525 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4419 u29 29) u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R (R Z5706 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1914,Z6799,Z1914,Z1914⟩,⟨(R Z2872 u127 127),(R Z7742 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4719 u53 53) u63 63) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1222,(R u61 Z5923 61),Z1222,Z1222⟩,⟨Z2053,Z6965,Z2053,Z2053⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z5020 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6294,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2281 108),Z7278,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R (R (R Z5550 u29 29) u63 63) u127 127),Z910,Z910⟩,⟨Z1759,(R u61 Z6655 61),Z1759,Z1759⟩,⟨Z2665,Z7580,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),(R Z4499 u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R Z5743 u53 53),Z1112,Z1112⟩,⟨Z1953,Z6822,Z1953,Z1953⟩,⟨(R u116 Z2911 116),Z7784,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4811,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u121 Z1280 121),(R u61 Z5999 61),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z7016,Z2077,Z2077⟩,Z3351⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z6350,Z1585,Z1585⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z7331,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,Z5321,Z799,Z799⟩,⟨Z1642,Z6430,Z1642,Z1642⟩,⟨Z2490,Z7428,Z2490,Z2490⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4083,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,(R Z6754 u28 28),Z1825,Z1825⟩,⟨Z2761,Z7640,Z2761,Z2761⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4578,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z1161 71),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R Z4864 u53 53),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1379,Z6066,Z1379,Z1379⟩,⟨(R u108 (R u74 Z2166 74) 108),Z7216,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z5381 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z6538 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z7471,Z2560,Z2560⟩⟩,⟨⟨Z295,(R (R Z4311 u63 63) u127 127),Z295,Z295⟩,⟨(R Z1044 u29 29),Z5661,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1871,(R Z6783 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z7696 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4672 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1203 u20 20),(R (R Z5861 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2031,Z6909,Z2031,Z2031⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4936 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z6206,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7252 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3829,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z894 84),Z5492,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,Z6602,Z1741,Z1741⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z7540,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4466 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,(R Z5713 u53 53),Z1074,Z1074⟩,⟨Z1922,Z6806,Z1922,Z1922⟩,⟨(R Z2876 u127 127),(R Z7748 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z514,(R (R Z4731 u63 63) u127 127),Z514,Z514⟩,⟨(R u84 Z1226 84),Z5954,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2058,Z6986,Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z5041 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z6306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2294 108),Z7293,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3534⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,⟨(R Z938 u20 20),(R (R Z5568 u29 29) u53 53),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,(R u61 Z6679 61),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7589 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4510 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R Z5751 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1962,(R Z6829 u28 28),Z1962,Z1962⟩,⟨(R u116 Z2916 116),Z7818,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u108 (R u74 Z576 74) 108),(R Z4834 u53 53),(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R u61 Z6007 61),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2081,Z7026,Z2081,Z2081⟩,Z3357⟩,⟨⟨Z770,(R (R Z5257 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1601 u127 127),Z6366,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2432 107),Z7347,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z5346,Z804,Z804⟩,⟨Z1652,Z6470,Z1652,Z1652⟩,⟨Z2500,(R Z7445 u28 28),Z2500,Z2500⟩⟩,⟨⟨Z269,(R Z4199 u29 29),Z269,Z269⟩,⟨(R u84 Z1007 84),Z5632,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,Z6758,Z1845,Z1845⟩,⟨(R Z2769 u125 125),Z7660,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4627 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z631,Z4886,Z631,Z631⟩,⟨Z1390,Z6078,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7221,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z5402 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R u61 (R Z6547 u28 28) 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7480,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4365 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R (R Z5671 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1899,Z6787,Z1899,Z1899⟩,⟨Z2832,Z7712,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4689 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1210,(R (R (R Z5871 u53 53) u63 63) u127 127),Z1210,Z1210⟩,⟨Z2038,Z6926,Z2038,Z2038⟩,(R u116 Z3115 116)⟩,⟨⟨Z680,Z4985,Z680,Z680⟩,⟨(R u84 Z1435 84),Z6222,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7265,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3859,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z901 84),Z5506,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,Z6618,Z1749,Z1749⟩,⟨(R u116 Z2644 116),Z7547,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4474,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R Z5728 u45 45) u53 53),Z1079,Z1079⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7754 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4749,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1265 121),Z5974,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,(R Z6994 u28 28),Z2067,Z2067⟩,Z3321⟩,⟨⟨(R u71 Z736 71),(R (R Z5055 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1574 u29 29),Z6318,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2339,Z7304,Z2339,Z2339⟩,Z3548⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z3971 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5581 u29 29) u53 53),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1771,Z6718,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7599,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4531,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z5770 u53 53),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1971 u110 110),Z6834,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2922 116),Z7826,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z580,Z4839,Z580,Z580⟩,⟨(R u74 Z1322 74),Z6026,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 Z2117 121),Z7187,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z777,(R (R Z5276 u63 63) u127 127),Z777,Z777⟩,⟨(R Z1605 u127 127),(R u61 Z6379 61),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2451 u127 127),(R Z7356 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z5360,Z808,Z808⟩,⟨(R Z1656 u94 94),Z6502,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2541 121),(R Z7450 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,(R Z4223 u45 45),Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5639 u53 53),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1851,Z6764,Z1851,Z1851⟩,⟨(R u126 Z2803 126),Z7668,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u74 Z469 74),(R (R (R Z4646 u45 45) u63 63) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1175 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z644,(R (R Z4893 u63 63) u127 127),Z644,Z644⟩,⟨Z1421,Z6090,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7240,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R (R Z5416 u63 63) u127 127),Z859,Z859⟩,⟨Z1713,(R u61 (R Z6559 u28 28) 61),Z1713,Z1713⟩,⟨Z2596,Z7506,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4407 u29 29) u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,Z5696,Z1058,Z1058⟩,⟨Z1905,Z6793,Z1905,Z1905⟩,⟨Z2854,(R Z7735 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z488 74),Z4702,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1217,(R u61 Z5903 61),Z1217,Z1217⟩,⟨Z2045,Z6953,Z2045,Z2045⟩,(R u126 Z3201 126)⟩,⟨⟨Z705,(R Z4998 u53 53),Z705,Z705⟩,⟨Z1484,Z6250,Z1484,Z1484⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7271,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5534 u29 29) u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,(R u61 Z6635 61),Z1755,Z1755⟩,⟨(R u116 Z2648 116),Z7558,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5736,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6817,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2907,Z7770,Z2907,Z2907⟩⟩,⟨⟨Z546,(R Z4780 u53 53),Z546,Z546⟩,⟨(R u121 Z1274 121),(R Z5990 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2072,Z7009,Z2072,Z2072⟩,Z3333⟩,⟨⟨(R u71 Z745 71),(R (R Z5207 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,(R u61 Z6327 61),Z1580,Z1580⟩,⟨(R (R Z2346 u110 110) u125 125),Z7321,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,⟨(R u84 Z950 84),(R Z5594 u53 53),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z1793 107),Z6723,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7612,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4542,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u110 110),(R Z6840 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u108 (R u74 Z585 74) 108),(R (R Z4848 u63 63) u127 127),(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨Z1358,(R u61 Z6043 61),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7195,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3384⟩,⟨⟨Z783,(R (R Z5297 u63 63) u127 127),Z783,Z783⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7377,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29952 ok29952)
