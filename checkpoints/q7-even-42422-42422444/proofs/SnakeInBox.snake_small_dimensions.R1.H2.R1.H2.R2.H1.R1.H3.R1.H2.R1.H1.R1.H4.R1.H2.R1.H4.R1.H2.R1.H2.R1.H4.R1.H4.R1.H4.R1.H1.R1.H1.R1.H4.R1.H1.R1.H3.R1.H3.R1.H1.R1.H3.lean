import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553869918215) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 14698520779) (lf 16443293766) (lf 14698520779) (lf 14698520779)) (lf 13503584176538181550126)) (node (node (lf 352267) (lf 1117009265149542484) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 918834384642572342) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 6125012663782550487052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 206716307046488)) (node (node (lf 1220629) (lf 1143997876692123672) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 1026932871938015304) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305051) (lf 8191264177221939052564) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 1144019866924613660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624206496) (lf 1103503963624030216) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 1335435) (lf 94567328710700) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8412580087702768582708) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871693) (lf 1103512763877933126) (lf 130305886871693) (lf 130305886871693)) (lf 16175194345)) (node (node (lf 7527046280383705464964) (lf 864774695634042904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 9372062982216054931510) (lf 3288719403) (lf 3288719403)) (node (lf 14966907031) (lf 118756651761676) (lf 14966907031) (lf 14966907031)) (lf 140203773386943)) (node (node (lf 954846693886673028) (lf 9150611964845915668504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1026943867054456904) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 108861718052886) (lf 17114587355) (lf 17114587355)) (lf 3211569)) (node (node (lf 2214846491) (lf 1144026463994478620) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1103489670777962516) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 118760409858116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 1116991672963498036) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199971) (lf 8265060178308352278580) (lf 30239724199971) (lf 30239724199971)) (node (lf 16174915729) (lf 7231844327605877866504) (lf 16174915729) (lf 16174915729)) (lf 2023651)) (node (node (lf 1433759) (lf 7084360455804573614104) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 139646433034298) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 87970862596116) (lf 66526963769417) (lf 66526963769417)) (lf 3383707)) (node (node (lf 12282224791) (lf 954862082686615580) (lf 12282224791) (lf 12282224791)) (node (lf 532533) (lf 8412724216084984234060) (lf 532533) (lf 532533)) (node (lf 15101272225) (lf 108861986488346) (lf 15101272225) (lf 15101272225)) (lf 3211591)) (node (node (lf 12819095703) (lf 1144040757645852700) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 16442982432) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136905372803303) (lf 8560172060188781084734) (lf 136905372803303) (lf 136905372803303)) (lf 3416479))) (node (node (node (lf 581639) (lf 1026926277485690944) (lf 581639) (lf 581639)) (node (lf 15637815461) (lf 9371954894725486215220) (lf 15637815461) (lf 15637815461)) (node (lf 1728659) (lf 8191237149027105013768) (lf 1728659) (lf 1728659)) (lf 8523800631)) (node (node (lf 11879587985) (lf 1008889885857628184) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1080969471201968192) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554264) (lf 104463537258516) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260687)) (node (node (lf 88520954929289) (lf 112155286781980) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117023) (lf 9371972933313251541088) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603338648727339044) (lf 7969876233336327274528) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375445)) (node (node (lf 87046201075363972919820304) (lf 1144008871808286764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 1103503965637296166) (lf 40136939708425) (lf 40136939708425)) (lf 130857051963562) (lf 1008889888475185176)))) (node (node (node (node (lf 548875) (lf 119856096296988) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 9371765743541136310324) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 16443572328) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735783)) (node (node (lf 1400971) (lf 1080987064931844192) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1080963973643829302) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967054547) (lf 87970325725196) (lf 14967054547) (lf 14967054547)) (lf 136905708437720)) (node (node (lf 46732801187861) (lf 8265096191712208519192) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 981901273039798344) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 6125012669280108625942) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 981871590588432522) (lf 123151745351708) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1103478675124649996) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 118758665027626) (lf 131407277777095) (lf 131407277777095)) (lf 3375461))) (node (node (node (lf 1597603) (lf 1080958477897957420) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 9371810779537410097204) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 1103509466550960216) (lf 14832738445) (lf 14832738445)) (lf 16175177905)) (node (node (lf 647185) (lf 1008889885857382424) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1026926274868150330) (lf 3154468903) (lf 3154468903)) (node (lf 999917878626533526) (lf 7969876222341210996748) (lf 999917878626533526) (lf 999917878626533526)) (lf 140203706269886)) (node (node (lf 954862087250813060) (lf 94561892663324) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974220161174) (lf 1035953265466703944) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 7305793441184017317910) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 2080595991) (lf 1035944469373550620) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1103490770423824406) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 111063962566726) (lf 66527500755045) (lf 66527500755045)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 105562444922938) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 9371864822732938641460) (lf 12282290339) (lf 12282290339)) (node (lf 16107798672) (lf 7969741112153366380552) (lf 16107798672) (lf 16107798672)) (lf 1859763)) (node (node (lf 2214731789) (lf 8264952076524132401176) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1117009263874179130) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 7969714097152671875092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260681)) (node (node (lf 13745439023113) (lf 1035926877187244060) (lf 13745439023113) (lf 13745439023113)) (node (lf 434205) (lf 8486511196778003169364) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 7969876230037792391194) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 18144022470681) (lf 7084360466799689891884) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670172895966150788) (lf 1103509462792863776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145189) (lf 8560199085085080240196) (lf 16175145189) (lf 16175145189)) (lf 3506559))) (node (node (node (lf 1630343) (lf 116557292929096) (lf 1630343) (lf 1630343)) (node (lf 127555161342116) (lf 9371972909123995729972) (lf 127555161342116) (lf 127555161342116)) (node (lf 48933972254741) (lf 8560181037701221892104) (lf 48933972254741) (lf 48933972254741)) (lf 2040055)) (node (node (lf 1543675923) (lf 7822284261949826400280) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 9371900858127027437632) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 118757188632596) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 119307817394325) (lf 125351036928028) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287656622) (lf 9150666049822886068324) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108474179749) (lf 127554355527716) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 123705863954585) (lf 918828887084433452) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745221) (lf 1103503965905731626) (lf 57730333745221) (lf 57730333745221)) (lf 1941677) (lf 1143997877296545816)))) (node (node (node (node (lf 1106053) (lf 125353386082332) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 954862082686664756) (lf 15235080355) (lf 15235080355)) (node (lf 182524098150412) (lf 1103500669115629636) (lf 182524098150412) (lf 182524098150412)) (lf 17114718383)) (node (node (lf 80999653353768227677749252) (lf 1080989264223535204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8855392018564662329398) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967054487) (lf 91268860657676) (lf 14967054487) (lf 14967054487)) (lf 2007261)) (node (node (lf 99516071190675) (lf 9150539907251877609496) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566636692) (lf 1080980466318344264) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701915) (lf 87970996813846) (lf 69825498701915) (lf 69825498701915)) (lf 3260711)) (node (node (lf 18143888236565) (lf 136347495497756) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1103500665357533196) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 108863462883376) (lf 131407143526599) (lf 131407143526599)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 98965375107124) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 1008905279020531764) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 76974940848136) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 1187979) (lf 1116976278524887064) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 112155286896698) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568218308758) (lf 7969669061156398088212) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3252619)) (node (node (lf 10256632912558071889926) (lf 954857684640038940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959840795) (lf 1080990361923141704) (lf 3959840795) (lf 3959840795)) (node (lf 193520556769312) (lf 6125039693076896153626) (lf 193520556769312) (lf 193520556769312)) (lf 3350935)) (node (node (lf 6375858207) (lf 1008926169741606940) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943859833552900) (lf 16442933274) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755017) (lf 130855172161606) (lf 66527500755017) (lf 66527500755017)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 119856096297018) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8486457135990288580660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 108860778528776) (lf 6107603027) (lf 6107603027)) (lf 2007269)) (node (node (lf 3288604689) (lf 9150395792063801491480) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1117019159478976570) (lf 11879702701) (lf 11879702701)) (node (lf 16711885013) (lf 6493992585651732906004) (lf 16711885013) (lf 16711885013)) (lf 3195149)) (node (node (lf 48929945346057) (lf 100059450884124) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 8486529211176512684116) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892579) (lf 104464342564896) (lf 1892579) (lf 1892579)) (lf 3244363)) (node (node (lf 35736342732825) (lf 8264952087519248678956) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 1103490771363348516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960171) (lf 8560289157077627813956) (lf 16040960171) (lf 16040960171)) (lf 123154362793995))) (node (node (node (lf 9740205138888510980100) (lf 126452897726536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555161325704) (lf 9150666023434607001652) (lf 127555161325704) (lf 127555161325704)) (node (lf 1531270608053633044) (lf 8781623031379431981064) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114783927)) (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150593972437638709312) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 7453367392674450538516) (lf 121510733373595) (lf 121510733373595)) (lf 3326229)) (node (node (lf 7969714099905612644488) (lf 105557948629020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1144019320927797406) (lf 1103472077786349576) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9003056068993060733092) (lf 104464745218086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067)) (node (node (lf 123708011454609) (lf 1026915279751938092) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098123534404) (lf 1103490772168654896) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906676941) (lf 98965375057948)))) (node (node (node (node (lf 1597573) (lf 139647305891868) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1080962874132086836) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 1103492972668338246) (lf 13758980237) (lf 13758980237)) (lf 62129856913457)) (node (node (lf 112711552868493) (lf 1117024658312331376) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 8486529194683838267446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967005383) (lf 104463000387596) (lf 14967005383) (lf 14967005383)) (lf 69826438225983)) (node (node (lf 117108257235077) (lf 8855446045267516456984) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 1026940568519524424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 91269531746326) (lf 15101321435) (lf 15101321435)) (lf 3244331)) (node (node (lf 2214830101) (lf 1008918473160097820) (lf 2214830101) (lf 2214830101)) (node (lf 15235342531) (lf 1103472078591655956) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 118760007204926) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 981883684142137396) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1116991671688036404) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 82472499068936) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 1302667) (lf 7822194189957278826520) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 125351037042746) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 7010456383720266088468) (lf 53332287332377) (lf 53332287332377)) (lf 3449251)) (node (node (lf 10268893331) (lf 98959939239964) (lf 10268893331) (lf 10268893331)) (node (lf 532539) (lf 8265096220299510841420) (lf 532539) (lf 532539)) (node (lf 15101321377) (lf 8781370839695903424538) (lf 15101321377) (lf 15101321377)) (lf 3260741)) (node (node (lf 14966595743) (lf 1117015860944044060) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1103509462390210586) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 127557845188696) (lf 66528037642313) (lf 66528037642313)) (lf 3506553))) (node (node (node (lf 1105927) (lf 136348770959418) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 8265123228703135580212) (lf 11879637129) (lf 11879637129)) (node (lf 14295916739) (lf 127552476479496) (lf 14295916739) (lf 14295916739)) (lf 8523817079)) (node (node (lf 1187981) (lf 9371765728147973521432) (lf 1187981) (lf 1187981)) (node (lf 132504104607919) (lf 981890277923422272) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711884953) (lf 7231871355800711905300) (lf 16711884953) (lf 16711884953)) (lf 3326221)) (node (node (lf 48930482233353) (lf 1080963973643681820) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372719) (lf 9150666041026793046100) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859747) (lf 118757993938976) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 53330676293657) (lf 864785690750566444) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 16443031590) (lf 15503777987) (lf 15503777987)) (node (lf 130857723248842) (lf 8560289158177139441734) (lf 130857723248842) (lf 130857723248842)) (lf 83572212318232))) (node (node (node (lf 684626317392527492) (lf 981901276328181844) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234467) (lf 1116992771199549494) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237781) (lf 7305577262904345001996) (lf 121510599237781) (lf 121510599237781)) (lf 2039929)) (node (node (lf 12013723795) (lf 1008889885857742872) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 9372026958916594040896) (lf 12148170915) (lf 12148170915)) (node (lf 999920078253867162) (lf 8781532965983954173972) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277079)) (node (node (lf 972865490711117960) (lf 1026926274868150300) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691323553) (lf 1103489669972656136) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 118758396592166) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 1008911880453079184) (lf 9150503889449974857772) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12175202411205714526218) (lf 1103509463866605616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826572574823) (lf 9328607260))))) (node (node (node (node (node (lf 155655) (lf 116557292929052) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 819754092120686644) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 16443326538) (lf 14698504387) (lf 14698504387)) (lf 16175194343)) (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 954863182198407222) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 84671790792716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905775456473)) (node (node (lf 29139004497941) (lf 7822338305145354944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1035940071326974024) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 8191327227616722354196) (lf 14832853205) (lf 14832853205)) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 112155286896668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953452704) (lf 1103509461182251016) (lf 12953452704) (lf 12953452704)) (node (lf 65427854647335) (lf 7969876236634862157862) (lf 65427854647335) (lf 65427854647335)) (lf 3440993))) (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8486367063997741006900) (lf 12148056227) (lf 12148056227)) (node (lf 14832738501) (lf 1103500669518282826) (lf 14832738501) (lf 14832738501)) (lf 132507192074417)) (node (node (lf 918828891648401546) (lf 83567715778584) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719399) (lf 105557948629050) (lf 3288719399) (lf 3288719399)) (node (lf 16577716375) (lf 127552744914956) (lf 16577716375) (lf 16577716375)) (lf 140204243271902)) (node (node (lf 954862087250813074) (lf 9150666008041444212760) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505322647) (lf 1035951066443415624) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 118757322850326) (lf 140202699612319) (lf 140202699612319)) (lf 3244337)) (node (node (lf 2214846487) (lf 981901273039798300) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1103509461987557396) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 122058944790596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8412634130898297126964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16175079569) (lf 8560009900915381501960) (lf 16175079569) (lf 16175079569)) (lf 2023635)) (node (node (lf 783713206245867654) (lf 810731500642664472) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12819226791) (lf 954875276826345530) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 7010483405318030360596) (lf 53332287234073) (lf 53332287234073)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 981883680853491740) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532525) (lf 8486529206778466173004) (lf 532525) (lf 532525)) (node (lf 1013431976714764448) (lf 118757591285786) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227975)) (node (node (lf 14966579351) (lf 1117024657037197340) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 1103489671583268896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145191) (lf 7969885260326791331908) (lf 16175145191) (lf 16175145191)) (lf 3359103))) (node (node (node (lf 1122439) (lf 1035933476472012864) (lf 1122439) (lf 1122439)) (node (lf 15637717129) (lf 8486529193584326639668) (lf 15637717129) (lf 15637717129)) (node (lf 14698569923) (lf 8560172030501967134728) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 1319057) (lf 1116976278525132824) (lf 1319057) (lf 1319057)) (node (lf 132504104607917) (lf 1116998268757803072) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 107762072190996) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 119307817394327) (lf 116553870163996) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551833775) (lf 9372063005305799114848) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603338648727093284) (lf 91270471270436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391829)) (node (node (lf 87046201075363972919787536) (lf 864785691287486508) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745223) (lf 1103509463195516966) (lf 57730333745223) (lf 57730333745223)) (lf 1974509) (lf 1026904286984699928)))) (node (node (node (node (lf 286739) (lf 123154362794012) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 864790088797077556) (lf 15235063971) (lf 15235063971)) (node (lf 182524098199620) (lf 16443621486) (lf 182524098199620) (lf 182524098199620)) (lf 132507192058031)) (node (node (lf 1663115) (lf 1117015861950873696) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1116992771199664182) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352199) (lf 7010483400919983849484) (lf 14564352199) (lf 14564352199)) (lf 1121531563521933528)) (node (node (lf 83417800140907063963435012) (lf 8412670144302153367576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 1008922871206674504) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 7305604289999667413014) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 119857371897994) (lf 125351037042716) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033746499) (lf 16442818572) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 127554758180906) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 918833285130944564) (lf 12148121765) (lf 12148121765)) (node (lf 15906480269) (lf 1103512765085892696) (lf 15906480269) (lf 15906480269)) (lf 16175145137)) (node (node (lf 385031) (lf 1026904284635299864) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1035933474257109050) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060246) (lf 8560181039900245147660) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1148553160883421374)) (node (node (lf 1237015) (lf 864785690750451740) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1080989262411497544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018337) (lf 8560172038198548529174) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 6375596059) (lf 1080980466318344220) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 1103492969447112726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 118760544075846) (lf 57731273498697) (lf 57731273498697)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 9060286522) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 8043735278220454035508) (lf 12282355879) (lf 12282355879)) (node (lf 131956429389968) (lf 96766150443016) (lf 131956429389968) (lf 131956429389968)) (lf 1728691)) (node (node (lf 3288473613) (lf 8412526029114077249560) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1144030862041055290) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900403601361141784) (lf 8191075026037589147668) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293449)) (node (node (lf 48929945346069) (lf 1080962874132037660) (lf 48929945346069) (lf 48929945346069)) (node (lf 368669) (lf 8855446078252865290324) (lf 368669) (lf 368669)) (node (lf 1876195) (lf 8560172040397571784730) (lf 1876195) (lf 1876195)) (lf 3457353)) (node (node (lf 35736342749213) (lf 810742495758942252) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276964839556) (lf 1103512761327796256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712016101) (lf 8191327254005001420868) (lf 16712016101) (lf 16712016101)) (lf 83571943604235))) (node (node (node (lf 1122313) (lf 116557561364552) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 8855473082258443518004) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1531272257522516036) (lf 7969903241739952013320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130743)) (node (node (lf 1812111379) (lf 8412580072309605793816) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 8412724209487914467392) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 122055723565076) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227925)) (node (node (lf 119307280490633) (lf 131948912001052) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019871287656606) (lf 9372063007504822370404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 130307497435301) (lf 93469628776486) (lf 130307497435301) (lf 130307497435301)) (lf 3178841)) (node (node (lf 123708011454623) (lf 954857684640268332) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166948361) (lf 1103509463463952426) (lf 48933166948361) (lf 48933166948361)) (lf 16175177957) (lf 94567328481308)))) (node (node (node (node (lf 1138821) (lf 125351036682251) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 981883680853540916) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 1103503967650562116) (lf 13758980293) (lf 13758980293)) (lf 140203773452463)) (node (node (lf 81000833945388945089052676) (lf 1117018060974129252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9150539923744552026166) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577667271) (lf 7305658327697637818380) (lf 16577667271) (lf 16577667271)) (lf 1941725)) (node (node (lf 117108257235091) (lf 9371900836136794882072) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1117009263874179144) (lf 1499191) (lf 1499191)) (node (lf 69825498701903) (lf 7231844335302459260950) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 18143888236557) (lf 139646433034268) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1103503963892465676) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 118759067680816) (lf 127008828350631) (lf 127008828350631)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 98965106786356) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 1026919677798449204) (lf 15369412773) (lf 15369412773)) (node (lf 6375989323) (lf 81372987424776) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 1187975) (lf 1143997876691763224) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 116553870278714) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 8191029990041315360788) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 10256632915856673923078) (lf 1008900880973791260) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3959775259) (lf 1117019159478976584) (lf 3959775259) (lf 3959775259)) (node (lf 15101321437) (lf 87971265249306) (lf 15101321437) (lf 15101321437)) (lf 3178821)) (node (node (lf 10805829787) (lf 1026943867054456860) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1103489671180615706) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 118760812511306) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 123154631229498) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 8855392017465150701620) (lf 11879637157) (lf 11879637157)) (node (lf 5704933395) (lf 111059801817096) (lf 5704933395) (lf 5704933395)) (lf 2007253)) (node (node (lf 9731940489) (lf 9371756720948718764056) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 1144050653250650170) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368537) (lf 90169885884436) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 18143619751945) (lf 864791188308672540) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211759) (lf 8855464092651374805076) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 107762877497376) (lf 15504007363) (lf 15504007363)) (lf 3293515)) (node (node (lf 53328528777241) (lf 8412526040109193527340) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736542807803314182) (lf 1103500666968145956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906463915) (lf 8781695121958818873412) (lf 15906463915) (lf 15906463915)) (lf 83571943637016))) (node (node (node (lf 9740205143286557491204) (lf 131950724382792) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 100060390441014) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522401300) (lf 8560289124092278980616) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023655)) (node (node (lf 12013707411) (lf 9371810764144247308312) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 7969876226739257507860) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 972865490711134356) (lf 918839882200645660) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 107763280150566) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835)) (node (node (lf 864779649745617040) (lf 1035922479140896812) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663051) (lf 1103492971191943216) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 100064886702108)))) (node (node (node (node (lf 1204359) (lf 810742500255236140) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 1116991671687921716) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 1103500669249847366) (lf 121509793849541) (lf 121509793849541)) (lf 202317723713640)) (node (node (lf 112711552835717) (lf 774702701744455704) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8855464076158700388406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967005335) (lf 107761535320076) (lf 14967005335) (lf 14967005335)) (lf 1720444884563640414)) (node (node (lf 117110136316053) (lf 9150593950447406153752) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 1035947767908483144) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 7305658333195195957270) (lf 140202833862875) (lf 140202833862875)) (lf 3309867)) (node (node (lf 2214830093) (lf 1026932871938015260) (lf 2214830093) (lf 2214830093)) (node (lf 14161633475) (lf 1103473178103300116) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 127556100358206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 1008905281637974068) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1144013269854912564) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 8559964864919107715080) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 1433739) (lf 8264916047727113371672) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 126450682888250) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 7305604288900155785236) (lf 66526426865737) (lf 66526426865737)) (lf 3482023)) (node (node (lf 10671562903) (lf 864790088797028380) (lf 10671562903) (lf 10671562903)) (node (lf 483381) (lf 8486457149184428113996) (lf 483381) (lf 483381)) (node (lf 15101305049) (lf 91269800181786) (lf 15101305049) (lf 15101305049)) (lf 3293509)) (node (node (lf 10671579287) (lf 1144037459110920220) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1103512760925143066) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757368004680) (lf 130856380121176) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539321))) (node (node (node (lf 73735) (lf 139647305891898) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 8412724202890844700724) (lf 15637815463) (lf 15637815463)) (node (lf 14295916691) (lf 130851011411976) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 10805715081) (lf 864774695634288664) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 1008911876090298432) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493337) (lf 8191102047635353419796) (lf 123709622493337) (lf 123709622493337)) (lf 3162383)) (node (node (lf 88520954929301) (lf 1144014369366392860) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691372703) (lf 9372062998708729348180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 122056528871456) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 87045020344130017658339344) (lf 94562832302124) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457193447558) (lf 1103489671985922086) (lf 126457193447558) (lf 126457193447558)) (lf 130857723248810) (lf 954846692946640920))) (node (node (node (lf 1138699) (lf 1008922873824018516) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 864791188845625398) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 7969660049559096819724) (lf 119311307415701) (lf 119311307415701)) (lf 1693419988264484952)) (node (node (lf 12013756563) (lf 1026904284635660312) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9372062987713613070400) (lf 12148170899) (lf 12148170899)) (node (lf 999920078253801626) (lf 7969885233938512265236) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 1269787) (lf 1035933474257109020) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1103490769484300296) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616103) (lf 122056931524646) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 8265006124671624741008) (lf 8265096202707324796972) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12175256455500754599946) (lf 1103512762401538096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 69826572574799) (lf 105562444922908))))) (node (node (node (node (node (lf 155659) (lf 116553869918219) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8486322028001467220020) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 16443441240) (lf 981896882577490058) (lf 981896882577490058)) (lf 17114734831)) (node (node (lf 1155211) (lf 1026943869403299936) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 981884780365283382) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 7010456379322219577356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933528)) (node (node (lf 46731190542357) (lf 8412634115505134338072) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 1080976068271767624) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 8560262109091584475156) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 120407194820755) (lf 116553870278684) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 1103512759717183496) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 8560181054193896308774) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))) (node (node (node (lf 1335443) (lf 1035922481355735084) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8855301945472603127860) (lf 15369281699) (lf 15369281699)) (node (lf 15906480325) (lf 1103509465611436106) (lf 15906480325) (lf 15906480325)) (lf 16175194289)) (node (node (lf 253969) (lf 954846689523630104) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 918839882200645690) (lf 4228259887) (lf 4228259887)) (node (lf 16577519767) (lf 130851279847436) (lf 16577519767) (lf 16577519767)) (lf 140204243271870)) (node (node (lf 7822230218758660702340) (lf 9372062965723380514840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 1117015860944044104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587295) (lf 122055857782806) (lf 17114587295) (lf 17114587295)) (lf 3260721)) (node (node (lf 4228128799) (lf 1008922871206674460) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 16442900502) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 864791193341919286) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8855355988668131672116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16107962572) (lf 90169080578056) (lf 16107962572) (lf 16107962572)) (lf 2023603)) (node (node (lf 1187857) (lf 7822230218754297856024) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1117004865827602490) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 7231844334202947633172) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 1253401) (lf 1008905279020367900) (lf 1253401) (lf 1253401)) (node (lf 532509) (lf 9150611993433217990732) (lf 532509) (lf 532509)) (node (lf 1859683) (lf 127553684439066) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 14966841503) (lf 1144046255204073500) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 1103490771094913056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016103) (lf 8191246189211708604484) (lf 16712016103) (lf 16712016103)) (lf 3383707))) (node (node (node (lf 1237127) (lf 1116998270033264704) (lf 1237127) (lf 1237127)) (node (lf 15637815433) (lf 8855464075059188760628) (lf 15637815433) (lf 15637815433)) (node (lf 14698569875) (lf 7969885227341442498568) (lf 14698569875) (lf 14698569875)) (lf 17114800375)) (node (node (lf 1450129) (lf 1143997876692008984) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 8265096213702441074752) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 108861583835156) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 119307280507017) (lf 119852807700508) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551833759) (lf 8855473108646722584676) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425541) (lf 107763145932836) (lf 128108474425541) (lf 128108474425541)) (lf 3424597)) (node (node (lf 87046201075363972785569808) (lf 8412580083304722071596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964745) (lf 1103512761730449446) (lf 48933166964745) (lf 48933166964745)) (lf 1941733) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 123154631229468) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 98960878813236) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199564) (lf 1103509464806129726) (lf 182524098199564) (lf 182524098199564)) (lf 140203907735727)) (node (node (lf 1155085) (lf 1144037459715145824) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8265096208204882935862) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352151) (lf 7305631306099873546252) (lf 14564352151) (lf 14564352151)) (lf 136905574121688)) (node (node (lf 83418980732527781374738436) (lf 8486457120597125791768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134152566751380) (lf 1026937269984591944) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008927827197329612) (lf 8781343815899115896854) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3211559)) (node (node (lf 119857170497674) (lf 126450682888220) (lf 119857170497674) (lf 119857170497674)) (node (lf 13356277955) (lf 1103489670241091596) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 8560172049193664806954) (lf 135805324288199) (lf 135805324288199)) (lf 3424613))) (node (node (node (lf 1089541) (lf 819754097556504628) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 954862082686779444) (lf 11611185285) (lf 11611185285)) (node (lf 121509793800333) (lf 1103509466953613406) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919587504)) (node (node (lf 647199) (lf 1035911484024258584) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1080969471201902650) (lf 7449468971) (lf 7449468971)) (node (lf 1108004269683425430) (lf 82473304375316) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 94562832187420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 1117018059967332424) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556818520) (lf 8191246163922941165590) (lf 193520556818520) (lf 193520556818520)) (lf 3424567)) (node (node (lf 4228112407) (lf 1117009263874179100) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1103509462121775126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 122059079008326) (lf 66528037642343) (lf 66528037642343)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 9328721978) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 16107962512) (lf 104462731952136) (lf 16107962512) (lf 16107962512)) (lf 1108019663920054450)) (node (node (lf 2214731785) (lf 8486313005409049673752) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 1080989262411497530) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987383320) (lf 8560009907512451268628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326217)) (node (node (lf 18143619768329) (lf 1116991671687872540) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 91270202834976) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 35736342749209) (lf 7527082324569524437036) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 16443015204) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 8560262135479863541828) (lf 16712081641) (lf 16712081641)) (lf 9328361479))) (node (node (node (lf 9739988966106397196292) (lf 123154362794056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 9150620987438333214772) (lf 127554490237064) (lf 127554490237064)) (node (lf 1531272257522515988) (lf 8191327221019652587528) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114783975)) (node (node (lf 1812127763) (lf 8486367048604578218008) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 8486511185782886891584) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610379350219) (lf 127553281785876) (lf 122610379350219) (lf 122610379350219)) (lf 3277077)) (node (node (lf 119307817394313) (lf 136347495383068) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287591070) (lf 9150666050922397696102) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9003074085041039229124) (lf 96768163708966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145)) (node (node (lf 106113677861009) (lf 981879282807144492) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259970569) (lf 16443113520) (lf 57729259970569) (lf 57729259970569)) (lf 16175177933) (lf 98959536390151)))) (node (node (node (node (lf 1204357) (lf 136348502523932) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1008905279020417076) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 1103509465208782916) (lf 14832738507) (lf 14832738507)) (lf 1144046262788341934)) (node (node (lf 81000834017446539126980612) (lf 1117018061242564708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 9371900852629469298742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564253847) (lf 93467883945996) (lf 14564253847) (lf 14564253847)) (lf 16376496348)) (node (node (lf 117110136283283) (lf 8412724187497681911832) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1144030862041055304) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 8560009908611962896406) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326247)) (node (node (lf 15944730714125) (lf 954875276826345500) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1103509461450686476) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 127555160834096) (lf 135805726941383) (lf 135805726941383)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 98965375221812) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 1035926877187407924) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 1302673) (lf 6641602569237720039448) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 119852807815226) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 8559964871516177481748) (lf 53332287332425) (lf 53332287332425)) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 1026915279751708700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1117024657037197384) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 7010483408616565243930) (lf 15101321433) (lf 15101321433)) (lf 3195205)) (node (node (lf 10805829783) (lf 1035951066443415580) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1103490770692259866) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 127556905664586) (lf 62129454227529) (lf 62129454227529)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 125353654517818) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 9150539922645040398388) (lf 11208532105) (lf 11208532105)) (node (lf 1745107) (lf 118756383326216) (lf 1745107) (lf 1745107)) (lf 2007221)) (node (node (lf 10805715085) (lf 819738698957897752) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 918839882200711232) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 8191093040436098662420) (lf 16711950553) (lf 16711950553)) (lf 3260685)) (node (node (lf 48930482233365) (lf 100060390408220) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956087) (lf 9150611997831264501844) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 108862389141536) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 53330676293661) (lf 9150395803058917769260) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106405347334) (lf 1103503965503078436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040878283) (lf 8191327255104513048646) (lf 16040878283) (lf 16040878283)) (lf 83572212072472))) (node (node (node (lf 10268778629) (lf 136348502523976) (lf 10268778629) (lf 10268778629)) (node (lf 10994466657705893576714) (lf 1026920777309962294) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117112149942421) (lf 81373255860236) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 14161191059) (lf 918817891968155672) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9371972915721065496640) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 8191237155624174780436) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 972861642219094152) (lf 954868679756480540) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356162593) (lf 1103478674856214536) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041038983332) (lf 108862791794726) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440987)) (node (node (lf 1008894837821472912) (lf 1080958476085690412) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 50033081294923) (lf 1103500667773452336) (lf 50033081294923) (lf 50033081294923)) (lf 15906480301) (lf 3892543495)))) (node (node (node (node (lf 1597575) (lf 94567328596012) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1144013269854797876) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1103503967784779846) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662138928)) (node (node (lf 774698310208405636) (lf 810731499300290584) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 9371972910223507357750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14161600663) (lf 108861046964236) (lf 14161600663) (lf 14161600663)) (lf 1720444884563640382)) (node (node (lf 117110136283269) (lf 9371954879332323426328) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1080983764853276744) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603743) (lf 104463671476246) (lf 17114603743) (lf 17114603743)) (lf 3326251)) (node (node (lf 1946329101) (lf 1080976068271767580) (lf 1946329101) (lf 1946329101)) (node (lf 15235375299) (lf 1103478675661520916) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 108864805060676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 1026919680415924276) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7822338320538517733428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16175079629) (lf 84671522357256) (lf 16175079629) (lf 16175079629)) (lf 2007251)) (node (node (lf 1302663) (lf 9150359763266782461976) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 131948912115770) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 7969687075554907602964) (lf 48933972287513) (lf 48933972287513)) (lf 3514795)) (node (node (lf 12282175639) (lf 98960878764060) (lf 12282175639) (lf 12282175639)) (node (lf 483373) (lf 8855392030659290234956) (lf 483373) (lf 483373)) (node (lf 123709890961569) (lf 104463939911706) (lf 123709890961569) (lf 123709890961569)) (lf 3342661)) (node (node (lf 12819095707) (lf 1080989262411497500) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1103473178908606496) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789404901) (lf 130857453863016) (lf 132506789404901) (lf 132506789404901)) (lf 3187075))) (node (node (node (lf 188423) (lf 105562176553024) (lf 188423) (lf 188423)) (node (lf 15637733513) (lf 8486511179185817124916) (lf 15637733513) (lf 15637733513)) (node (lf 1794259) (lf 7305793433487435923464) (lf 1794259) (lf 1794259)) (lf 8121147447)) (node (node (lf 11879456905) (lf 83567716024344) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1026926274868215872) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026649) (lf 6494019607249497178132) (lf 136903762026649) (lf 136903762026649)) (lf 3211535)) (node (node (lf 84122774184073) (lf 105557411708956) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117047) (lf 9150612001129799385178) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731139018789) (lf 127554087092256) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 87046200935750735069642768) (lf 1026915279751823404) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964805) (lf 1103490771497566246) (lf 48933166964805) (lf 48933166964805)) (lf 130857723052202) (lf 954846693215076376))) (node (node (node (lf 106507) (lf 1035944471588290644) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 82472767504396) (lf 121510330671253) (lf 121510330671253)) (lf 206716307161192)) (node (node (lf 14161240211) (lf 1080947480969412632) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 8191246162823429537812) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163)) (node (node (lf 50029859676187) (lf 1080969471201902620) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953567408) (lf 1103492968507588616) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 127554489745446) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 1008911880453030032) (lf 9150539918246993887276) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 120410282221763) (lf 16443228222) (lf 120410282221763) (lf 120410282221763)) (lf 69826572574767) (lf 9060286492))))) (node (node (node (node (node (lf 286731) (lf 116557561364508) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8855256909476329340980) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 16443490398) (lf 1679437) (lf 1679437)) (lf 16175194287)) (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 1008906378532159542) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834291348) (lf 7305604284502109274124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905708437736)) (node (node (lf 46732801155093) (lf 8043735262827291246616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 1117004865827602504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 8560289130689348747284) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 86871821664394) (lf 119852807815196) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 1103473177566429196) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 8560262118987189125158) (lf 128108608643271) (lf 128108608643271)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 9150449850652492824628) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931085) (lf 1103512764146368586) (lf 13758931085) (lf 13758931085)) (lf 16175177961)) (node (node (lf 385041) (lf 981868287690506264) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 954868679756480570) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621060294) (lf 7305793435686459179020) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140204243140798)) (node (node (lf 954862087049461892) (lf 810742494416699420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 1144037459110920264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1144037465621479582) (lf 127553416003606) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309873)) (node (node (lf 6375612447) (lf 1026937269984591900) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 1103489670912180246) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 130855037943876) (lf 62129454243941) (lf 62129454243941)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 1144014370239397942) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 9150503893848021368884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15034056848) (lf 91268592222216) (lf 15034056848) (lf 15034056848)) (lf 1859795)) (node (node (lf 1140957193) (lf 8043591147639215128600) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1008922871206674490) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 7305631310497920057364) (lf 66526426767385) (lf 66526426767385)) (lf 3227913)) (node (node (lf 18143619768341) (lf 1026919677798285340) (lf 18143619768341) (lf 18143619768341)) (node (lf 434221) (lf 8412724220483030745172) (lf 434221) (lf 434221)) (node (lf 6913040483) (lf 7305793443383040573466) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 1318945) (lf 810742494819418156) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1103492970118201376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 8560181070686570725444) (lf 136905372803301) (lf 136905372803301)) (lf 3441023))) (node (node (node (lf 1368199) (lf 1144019867797536832) (lf 1368199) (lf 1368199)) (node (lf 96768164659336) (lf 9150611980239078457396) (lf 96768164659336) (lf 96768164659336)) (node (lf 1744981) (lf 8191246156226359771144) (lf 1744981) (lf 1744981)) (lf 16712130791)) (node (node (lf 1204243) (lf 864774696171208728) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 1558297154224275530) (lf 111060607123476) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 88520954912905) (lf 123151745237020) (lf 88520954912905) (lf 88520954912905)) (node (lf 864796144030826654) (lf 9150621013826612281444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 108862657576996) (lf 125909316706469) (lf 125909316706469)) (lf 3473749)) (node (node (lf 106113677910169) (lf 9150449846254446313516) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 16443064362) (lf 57729259986953) (lf 57729259986953)) (lf 1941709) (lf 1116976279532273688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036682247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 918833285130829876) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 1103490773510832196) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17114718439)) (node (node (lf 42334217805837) (lf 1035953267681312868) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8486457137089800208438) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054535) (lf 90169349013516) (lf 14967054535) (lf 14967054535)) (lf 2007277)) (node (node (lf 83418980840614172431630340) (lf 8855392002071987912728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 1035944469373550664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 6125039690877872898070) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 981871590588432522) (lf 131948912115740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 1103490769752735756) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 107763951239216) (lf 128108608413863) (lf 128108608413863)) (lf 3457381))) (node (node (node (lf 872488965) (lf 98959939239947) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 981883680853655604) (lf 15369347237) (lf 15369347237)) (node (lf 8707854107422429315212) (lf 1103512766159634536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 1080947480969052184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1116998268757737530) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568620961942) (lf 7305586274501646270484) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227907)) (node (node (lf 10256524826167014998022) (lf 918828887084204060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228341787) (lf 1144039658134208584) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401457315872) (lf 8560181045397803286550) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522871)) (node (node (lf 6375596055) (lf 1144030862041055260) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 1103473178505953306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 127556637229126) (lf 62129454243913) (lf 62129454243913)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 8412670159695316156468) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (lf 2040053)) (node (node (lf 3288473609) (lf 8855247886883911794712) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 1144039658134208570) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101272277) (lf 6272631656766815633428) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 48930482233367) (lf 1144013269854748700) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 9371954912317672259668) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 96767761055776) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 53328528793625) (lf 7822230229749414133804) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027628456416746422278) (lf 1103489671851704356) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117024664621465828) (lf 8781623064364780814404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 9328607239))) (node (node (node (lf 79791760533807327459983364) (lf 125353654517832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127555161342088) (lf 9371981916323250487348) (lf 127555161342088) (lf 127555161342088)) (node (lf 12544182333624451366932) (lf 8560262102494514708488) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2089207)) (node (node (lf 10134659219) (lf 8855301930079440338968) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 7305793440084505690132) (lf 122610379350171) (lf 122610379350171)) (lf 3293461)) (node (node (lf 720660063086346376) (lf 139646432919580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9371810785588483047582) (lf 1103458883646619656) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9003074085041039229092) (lf 8781442903887011250214) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342681)) (node (node (lf 123708011454617) (lf 1008900880974020652) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745161) (lf 1103489672657010736) (lf 57730333745161) (lf 57730333745161)) (lf 16175177901) (lf 98959536390155)))) (node (node (node (node (lf 1335429) (lf 136348770959388) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026919677798334516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906480331) (lf 1103512763743715396) (lf 15906480331) (lf 15906480331)) (lf 1974385)) (node (node (lf 95117487743109) (lf 1117019160485757030) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 9150593966940080570422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577667223) (lf 96766418878476) (lf 16577667223) (lf 16577667223)) (lf 2089087)) (node (node (lf 99516071190661) (lf 8486511163792654336024) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 1008926169741606984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357932668928030) (lf 8781370837496880168982) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195179)) (node (node (lf 18143888187405) (lf 981896874993221660) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1103512759985618956) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 8781623053369664536624) (lf 131407143297191) (lf 131407143297191)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 954862086377865268) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1080962874132201524) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 8559955857719852957704) (lf 6375989319) (lf 6375989319)) (lf 1666396739890462770)) (node (node (lf 1433745) (lf 774702703623634968) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 123151745351738) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 84672327663636) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 100615582834835) (lf 819754091852234780) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439015923739) (lf 1144050653250650184) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179297) (lf 7305631313796454940698) (lf 123710025179297) (lf 123710025179297)) (lf 3227973)) (node (node (lf 12819112095) (lf 1080987063388209180) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1103492969715548186) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 122060286967896) (lf 66527500738633) (lf 66527500738633)) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 131950724382778) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733541) (lf 9371900851529957670964) (lf 15637733541) (lf 15637733541)) (node (lf 14698586323) (lf 122054918258696) (lf 14698586323) (lf 14698586323)) (lf 2023543)) (node (node (lf 11879456909) (lf 7084369463003828371480) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 954868679756546112) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 91269397528596) (lf 15101272217) (lf 15101272217)) (lf 3293453)) (node (node (lf 48929945329673) (lf 1008906378532012060) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 9371972926716181774420) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 111061412429856) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 53328528744465) (lf 9371756731943835041836) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 1103509463061299236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040681643) (lf 8560262136579375169606) (lf 16040681643) (lf 16040681643)) (lf 810731505138958360))) (node (node (node (lf 10268844169) (lf 136348770959432) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 1080963973643714614) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237829) (lf 7010429357724455305228) (lf 121510599237829) (lf 121510599237829)) (lf 2023607)) (node (node (lf 10403111059) (lf 954846689523990552) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 9371981922920320254016) (lf 12282405043) (lf 12282405043)) (node (lf 999920078253867210) (lf 8560172037099036901396) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227927)) (node (node (lf 972865490711134344) (lf 1008911876090232860) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362477601) (lf 16442785800) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 111061815083046) (lf 1892455) (lf 1892455)) (lf 3211615)) (node (node (lf 1008911880453079192) (lf 1116987273641525292) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99739700883462732043010058) (lf 1103503966308384816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1957999) (lf 3892543499)))) (node (node (node (node (lf 1204363) (lf 94567060275244) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 864790089333997620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793849485) (lf 1103509465343000646) (lf 121509793849485) (lf 121509793849485)) (lf 202317723664432)) (node (node (lf 918813498284261508) (lf 83566776254488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 9371981917422762115126) (lf 1433647) (lf 1433647)) (node (lf 16577716423) (lf 111060070252556) (lf 16577716423) (lf 16577716423)) (lf 1720444884563509310)) (node (node (lf 810731505810817156) (lf 8855464059666025971736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617327796375) (lf 1117012562409111624) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 107762206408726) (lf 15101321375) (lf 15101321375)) (lf 3178801)) (node (node (lf 1302559) (lf 1117004865827602460) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 16442884116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 111063828348996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 1116991672695062580) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8043699249423435006004) (lf 1368103) (lf 1368103)) (node (lf 15101173905) (lf 87970057289736) (lf 15101173905) (lf 15101173905)) (lf 2007219)) (node (node (lf 1433735) (lf 810731499703140376) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 136347495497786) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 8191048004439824875540) (lf 66526426865689) (lf 66526426865689)) (lf 3547567)) (node (node (lf 12282159251) (lf 918833285130780700) (lf 12282159251) (lf 12282159251)) (node (lf 483357) (lf 9150539935839179931724) (lf 483357) (lf 483357)) (node (lf 15101304993) (lf 107762474844186) (lf 15101304993) (lf 15101304993)) (lf 3162439)) (node (node (lf 14966579355) (lf 1117018059967332380) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1103475377931894816) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 7305793463174249873470) (lf 15638257893) (lf 15638257893)) (lf 3219847))) (node (node (node (lf 319495) (lf 105562444988480) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 9150593965840568942644) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 7969876220142187741192) (lf 1728707) (lf 1728707)) (lf 8523800679)) (node (node (lf 1187977) (lf 954846689523875864) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 1035933474257174592) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930329) (lf 96766955749396) (lf 136904298930329) (lf 136904298930329)) (lf 3244303)) (node (node (lf 119307280507029) (lf 4832313372) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200686117039) (lf 9150612004428334268512) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603338648727339076) (lf 130852622024736) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490125)) (node (node (lf 87046201075363972919820312) (lf 1116987273641410604) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 57729259987013) (lf 1103500667102363686) (lf 57729259987013) (lf 57729259987013)) (lf 129757540335786) (lf 981868290979348504))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9150449851752004452406) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 7305586270103599759372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 206716307161176)) (node (node (lf 7748434236364146507923) (lf 1116976278525247512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 981896874993221704) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 8560181044298291658772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315)) (node (node (lf 50031738724379) (lf 1116998268757737500) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567392) (lf 1103500665089097736) (lf 12953567392) (lf 12953567392)) (node (lf 65428391780423) (lf 130853024677926) (lf 65428391780423) (lf 65428391780423)) (lf 3375457)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 16443277380) (lf 13758980291) (lf 13758980291)) (lf 13503521126143398363182) (lf 9328721948))))))
set_option maxRecDepth 524288 in
private def p26924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3cd47798ef61e523b6c7990ef11cd63cc876c8e0f1e6438346ad8f7e1ab2384c7bf0e691ad63df87088c6f1e9c31b400f8d6a003a359c6b3001d1abe357800e8d5b1ab40074ea1819a016c7504e5380be394a0c0c1a10301084633482109c5b02247164e118c9e384277fc0df0899380e0718e0281430214050456f8ca215ba187c655061d379e0338de684a3019c128427b811209ea106c089041912063298480828701940a1409f810a027a04ec0850139028e04280a28adb19442b645758ca215d22b8c6510ae115ce3288572890f194c24344838ca6120a23fc65308fd12163298484861b195418643118caa0c42343c64f0d0d1a2e327868a8313021c0c44187810e061a0c6c08703191a1633386849dfb01247064ddb80ce376a77dc2c701853be62f886949cb303540328e589def05640ee4ea19d4201b2733c1b500ca056c733418180fe03ac0c881809deb155c0154ef3884e112236fc0cf0dbd3bc62158e009ddf01940da816102853bb62fa82969dd70a9406883750595393602180631c993ba62a0844c9dcf038c2264ee58a4e3b8e22e84fc9dc317a414c4edf8c0a1aa23aac7310ea93b7603e80cb050a00e40484edb81d2051c0964ed9804e00541e34ed7836a030a76ac02907913b4e09d84ac9da301246f8424580be0912370c33d12b901e60318078815f1b840574e919d220252767c95106aa2572766c2d501853b2e16b80c28ddb1e643764ec986ea076a29bc53709593b1e39f86c29ca70aa47294ec58e821d3e3df874e9d87022415a80c29d8303840fa4ebf850224b275ec067056e030a75dc2bb1d6d3ae61ba8970843f087c1a082ca9d6f03940614eb5805e0252759c529088d1b9637280ae9d63016c0a6812e8db71b6c0574e559caa09123d4c7c10f5218da756c05b1d593abe36387229d5b00cc0364eab80b6398a754c05b006a0fb40374ea786ea0b3a752c05b029a04ca751c7270dfd1cde3d687368e931cc43a44e919d2202ba36ec6dd015d3a8637b81da9d3f016c063809100de1c6e36386d28daf1c6c3bd86d69d3b12c40b184a69c93114425f8e489d37196433e47738f821dca3d9c7b50f651b8e37180ae8ec71f043b1425384a60c9a74cc1bd06e137ae2d48dea9d1b03543d147c38f8a1f0c72046e98dd21efc3624e7b81a63a32387c7ad0e1d1bde38286c78f5a1b1a36fc05f1d311ac602e86b083f7038c2a081fa8d6302bc36f86b10dee04d238bc7171cf60b3274cc03100d91b463df86d09d2f377c3c44e5d8c6e39743c44e838102017c1018e8304ea1c343df87169d2b013404280d901393a4e0d08193015e024c748c6db0f7a1b3a747c0cb050a0b32746c08500860272745c1c100ca030a744c6df015d3a1e05783d10dbe1d0e3d687429d0b149c25347138e261dec3a34e838406091270fc0451c3d3a0607180c29cff02441658e7d8da239ee3df87209cf3022c06147278f5a1bda35bc6b70e4d1e8e04287a28de71ef43794e6b80ba39aa73bc05d006603340a68e6380da393e0578e4f0d851c2e731870a9ceb0b0c19546fd8f7e1bf239fc7bd0e7d39ce05786df0d621d0c1e74e7186f20db2737c70103b939b606881db015e393c380418b810e062a735c0ed1cd302bc36f86b10dee04ba733c0ef02851be637c87990e2139963798e638f7a1b0a730c7031cbf1efc3744e5d8f8a1e9a72dc0d11ca13966021816100f1395e35b87129cab1c4c05786b70dc5063e043818e9ca7080c121418f81ee063a728c2cb015e1c7c727c7bd0db51e8e025809c8d771aec3d146b98f661ae43d0861a9c9b034c03c4de384660c2a397c087031d0dae32c8de286d30dac06083688d7f182435246898d7e1cba108c65309a21a22107c20f04221932725c23f062d392623686bd8ed219fc35e87b88d8338d436087c29c8f38ac33f4e45827a0caa721c65b0b6219ea720c6590d3d1ca63e087289c7f195471f46c18d821ebc33f4e3f85ee0c3271ec66b1c6538ee32785cd0d0d1a1632786849c73196433f4e37841200aa71ac6610d3d1cae3e2872a9c67193c34447658f6a1d92718c6650d491dc63e287708d0b170434247ab8d721cb418c477589d218dc3ba87b50f5538be17582d9018538b615f827a9c5714b4714c7b30f6a1e0a713c015004e0f0a711c5071c4538962848e2383ee07d40db837c9c430e54202430b8caa0c2a70bce1709590f6e034867307b5387e03180db02ce01e270ec7451c371e6437c4e1987b616362c3858d0c99385e0dc866f0a4d0826104820b0c99385603483da9c27190432384aa9c23199c3454e0f81b606d40b081f49c1b036c031816d00f1382e0b484e09c13056c0fec0ef024107de0fe80b503ed381e2fa86948d1b193c3464e058c9e19943444e038a721132257c2bb0c2910160458404895312bc32184a89c0314fc34a4dff8a661a526fec44d1bf702d42934df9895612a43398df69bdf022c1c78dee9bef01a41c683da9beb06e429c85269be7018c1ed4df180c6037c03c4def882610126f6c65d098a19fa106c20d04f537ae33e85610f621e2e3e0878a9bd3192c321824f0655379e2cb8dda9bcb19642cf85a30b4a17dc6f1c67d1bc31a743d78ddf8f8a1f0a0c4c0fd0311377632e867e955b2ab419c834512d52ab64be833f1559116e22c845b0055376e10682bd04a1) (q (ReplayFast.packedGroup 6 0xd9c0588085010e399c0fc8f6d10b60d5469e8c99032a338203dc08520a605f41a7807b10a105f664c81931aa101ee829817d0f9e022c042807b06a60d5442d8f6d10a607546448d57032a13946608d5b02ba057c2508c3f1ab2355406384c1071610c47395053810e34cc69e81d5069e0d544298f6d10b541466748d43032a3282050c04f0141413e10982150c994136218838b07ae3b141fd444b81ca112a825c435071641262c083d6a08f020c21986daa08b045c188504381ae0a2c0505041837a061a81fc65f0d390386070903d836e030a81dc0e1207306e40615037856a0a2481ac20704f540ce2db85b3166140c62d685b10b522caa3e1c7c30f5d409e0329026a05f376c135502d9bba40ae3d8876308d940a6266876f0d99409e03484a8a04b123c1cc86a30b22385280fc669203d408e27283f6a0430144092501f89aa1474255501d9e061b4a80dc71b01213c8601f8f20a033022415f80c2a02f38842f385daa02b033c036501387d6404623484c88dd30fac234806f0dd20432807c0fb0e5d39a602e8e68a01b0154015500b8aa619d432650098542080413f8274a00f10e42bc83d0a00b39f416650038a5a1e043c187630f6611cc23683df0c6219ea800c4cf07853ffe06b80a08d830d5c3604ffd9bbe1a6a4f0ca1d068e27827fdcffb06720cfc19e822b12553fee7fd895d068608ac4944ffb868a0d2c11589d8954f258c1a28aa69ff3151c2b04ff78a5e1f263c287c89feb0b6c1c14ff384560c2a7f8c11b06193fbe28386949fdb141c23f4feb88ba13e2094c0f1030d048e094801502453fa61a6837e9fcf178c34a43cb872a38521e0c3c100320f2a7f2c0d901413f8e1c783c29fc319242b94fdf8cd238ca7eec5110a5d3f6e281845709013f663b1878b0abe18cc2354fd788ae12127eac13d1fa719dc2584fd18cee0ca27e7c2e70c593f3622a84829f9711542404fc98cee04f41944fc78caa1a527e2c54b0bb13f0e282840109ed3f0633b813d09a612aa7dfc54f00553ef632a8fbb8bd21a527dcc2e707053ede15f836c9df3194477c4fb58f021e0c3b187b308da18c433f4fb383b214c27d8c54f0a9a00aa7d7c1c70a613eb630680c29f5719bc3534fa9882e1a527d3c08300fa10327d2c2db06f93e8e22180c289d711442754e99857e3a627d0c05f0e8e1d0c72b8e89000e09127cfc083086a1b6a7cec08501aa030a7cdc50509f93e66027809e9eb3038c7ac4f978da21d027cacec700e13e4e37986ce9f23065c0484f8f8aa217627c6c043013d3e2e0dd8f8981ee061a7c3c0911e8207727c2c0fb030d3e0e0d6831502593e0622e85010a3213da7bfc143092205e27bec0f10366061a79ec5e51e791c5e13f82010e2d3dee29d86949ef300bc0c980929eef18942264ef58ab23bd27bac50b0ca61a527b9c2b905d93dc61cc83970c99394e18a80e91ca61be40964f1788aa11fa148c2911e2d3dbe17b830a9edb19bc28e86a69ed701bc7b4c71b01253d9e0e181429ecb179c2ef4e6f8de639ba7b1c54b0ad93d862f18f5f8c0a177276bc0651dad18a631486949ebb031c017806c9eb70ab47444f598a7207e27abc1c506cd3d5621486949ea717b434a4f518572071475b4f4f838a3bea7a6c0dd00f13d2e090812901e60c2a7a4c6150aa2177a7a3c387079d3d160e080651df53d0e0ee80931e831b443814f3f9d220f1a191c323063a193279ec54b0bbd3cee37586d29e733cbc22646d781a2065c01b86d69e6f142c24046d785021b5a79ac6c31e671bcc7874f31825e386c359432d9e5e03541964f2f8c4e1a52796c0d91e5710a404f4ef19de21b0a794c02907893c9e32786949e4b1b6c7374f23858e1852790c46902193a8e0978ea303053c6678c836685270a4c34a4f1f8a161a5278ec20904793c6e02380789e330b1c3514f178856028278ac66f0d453c4e2f482969e2303bc0a14f0f835203b40974f0d9dda027a38bc2a10e2e09d2785c5e70d293c2601280f9061a08f2783c569078d3c1607681a10da61b543938707025a076c189837306cd3c0e363806c9e030e341e24ef18de61e5a76dc0d9084e028275ac5691d630e341e346d781221b5c13a4ea78e4e04ba74fc0e303e93996732806c9d2714240fc4e9187260e443264e8383561b6a73fc66f0a3a1a8a73bc0cb00720a1470c471181c6111a09ac7111c3604d2196c44d1de21122192c3250c8a0cb272ac71307a1386603e8e7e8f8b01f474847c180be39523dfc0c91d251ef60348e188f6b011403c47ad834639da3d3c2a51d4d1e9603e8e9e8f37068c76d479980d23ada3cbc1a31d611e5603e8eb48f270aa4741407180b601c2036c05b00d901ce02d807280df016c037424380be090a04ac07d012909d60408274830701fc0c143d380c20f4a1e8c06107a1024603e809087f3020c1fc43cf80c20f3a1ebc06107ad0f5603083d4848f017c123413580ba04d2097c05d025d04c602e813082670174099412d80ba04b21fbc08307ed024e03e809287f7020c1fd478f8f6a1e4a396c7b50e591e363da878c8eb31f043ac46af8f5a1aba375c7ad0dd51b6e3de86da8f0f1ef43cb474d8f7a1d323c2c7870f091da63c387688ebf1e1c3af475d8f4a1d723a5c7a50e951df63d2878e8c6f1f1431b47318e621df23b7c7310edd1cf6398873c8ef7) (ReplayFast.packedGroup 6 0x2cc22390951eaa2092783c01d00223c1a412c0b3089a0f9c1f0806700c6007400890cd078e42142e4826d1afa09bc117862505ce36f42c08824a19b02cc226806700ca01646b98da51a3e354c840862b019a068c6d38d8f00da10e415885810d8e3a24004cfa100120f5a7aac02f006643345ff8f551935433600e8011078e109c6518569191d4076059806900ca34846aa8447019a40746a080ed0f2e386c364806d005e00d464e84271b39407685f80b3088e113403480671802018c2828f3b9e5e18a41374d37a03a024a646c1971e75321e6438d37032a3232643c1970322321a865c5c90789432628290bea10b16f43399084a18f196434d50c58802176283fc1ff20fd430e00e80110bda17ac1e245a18cda1682431cec507ed20964318343104943061c583f69cd706a473550bf817a006c39750bd8cde429285dc5030d293cee0498f3b021942e615882a318b6188c62550b78cca1a1a85ac5eb0ad942ce1d687090d8942c62a3855ea15f0b8c1c150ad8a0a3f1a84fc06500c6427a855c33b109542a60838472a14f19a48524c7180d2018c638858118c9428e05e806900ca428c29350a580d2019422a84aca1471174256509da13a0194031814f98aa053c61c509fa136427c619806500c642860a38c38a13f019484d909d80c630fa84dd09b029a054c656509b998205246884135826a091a84cd0950d29425e0a68d5aa12b02cc22685ed088d424e059844d088e18ac7128f2ea10719a4841509182920534665477f9ffa1dfa847c6690d0d423633586869e3f17b478f45a180d2019c30485a0a117108c34a47e3a10a1f8a844c06900ca018c6908c51029a3552843c5f304723f867f0830aa1071a1c0599082a10b01a403385490b3d420e2e6844ca10302cc64c4fa185463e8283fc2a30f8141f61c383dd079d41ee0ff90798562091283bc5510bc141d61c78404a0e703ac0ca8182a0e319c4352506f854e032c74444f389e61cba3a9c3f90bfe1dec3a9506d89ea3882751c053078929de0d480ed0322051c75149598cba14744ac8aad20be29da4accf6d0cba0cfc4ac835d155941ae32a8e069107147473f8f6d099e201c6a188831cce0c7422a8653094e11fc6fb85910c9941a6834906b1156041c4d3506b8206042448550699196251c0828a4ea0cf1ec43c5855e8eeb0bd40bf8774a0cb1824831c66d0d45418632d867a8c6b115433b864c860f18d4183505f8ce20d74353505d88ba13dc1e584b0a0b70e942db855ea0b306dc80c50578cb219ea82ac3a71fb1414e3cf861ea0a31004217475f8b56151c2af840b0ebe1e427f1c56f0ada01547f1502d8cee129a7f4c37d059218727afcda718b60f846d84e73988e35cc1f08d749c831e343d04d899b1221126cac085011217cc11c829a9b13021404482db04560a5269ec22b06212116422881d06961fe269acd8b19460a046ca46bf8cda1afa40bc8410212205a670c6691c75330e058844c9973199c3434c998c421132645c4d51fbd211619e8844990b07bc0b9488388aa147433784aa90cf07bc1c148378116022479e80850046004c2f388368ff7178c3fd48658ed211aa428c5eb0d2921266608cb7032631d227dc50109f5211e2f185dc908b0cfc3f54837878e10ba416c22f05292066042808905c61fca403c507099e3f2a27dc08b010e146c27d47dd88a211b2179c08b010e140c17947d7900e20643eb81090fb920660828103106d201e3ea87f1020e201a179c45709f901ee05c807b05e6007c0a181f9067e205a404c17f1a791fce2f782988f771eec423835110891eee1a7835710cd1a2604480850fe50bce179807b19321eec349808501120cf43f987ea86330c64344867c8ff7022c0448f5e8fe70b6c14c47cf84560a6a3ddc33f00f50d4e1a987ce85e7007c05c81430ff6124424b815f096601ec09582f310121fcc3dd834d06ae1a9c40c480980f6007c05c81430ff6057c404816310a10bce17782f505e60c344164809910620223ddc65d0f7520e60f78d4286a70d4c66181951915202603d833f10111fee03d87fb0172007c03d8143025620e40f785431a86143c642833f0cba0bd440c83571c821eae3d587c68f9f1f3c69a4839907201ec0958fcb067e1fcc4068807096e21941a6884890cb197417a87ba90a305fc04280871a66320c0cb8cb68f770c6433f86898d121eea41cc0b9003e220c03d81430176399c67083711a8620e465c810110a2219419f880c90cb12dc19f880690a3321419f880708a240b241cc809067620e408d886510a1350e28e854299c3399c1bf8c989973046c19f833b0fe132663fd807a990b0cfc3f947fb867e0ce43fd4c778a2213a2441c08b010e3b8a43cc02f00de1c6c3ca486590f212dc44148498112021c6a18d89066a3662421c33910c901ee3fc8843003e02e40a1812b00f607e442c865d109212cc0af81630cfe1ebc3958c771fd20c6263bc2ef05e20c34418484980f621241a58ff51039214604280871a8632840c98d58909302e400f814300f607e442c8085010e07bc733885320a2130442647cf9972065c64243538322064c63b407b803e02e40a1807b10b207e633484d91c6505f6288885080f72124421801f0172050c05d83670116021404381f920a601ec0be845d09fe0d54290885a83f3212442180b90176))) (q (q (ReplayFast.packedGroup 6 0x209641285331b951f0610187c090f720fc6084815901601a46d5858301da202c3f288150a7201a4032806307d636bc6ce817721ae223421e83b910f5318634a8c498166109486184489077109434a4815816601a46ea8c1d07d60fbc6e28dd9107620525c0c7c31d35209600e801108fa1fa628483c28fcb03b42c1880b104a01a4033806500c614e46288c4718aa05dc84e83e30a3a322c3f487e70cb23a6c25d87af0fb6377c86d869b0b021f92446c0b30892004400e90ca911731a41ee8c62911300447f285ef0d291a2e332868a910f183c352487ba1b6429c2e7483f803a00443298651078d2096034806318da319c1ee8c61104a20ee00e8011084611f41e1482580c601a46338c6d07ba31841f18c73170202cc40acf2f0d2a1094224480b8b06018c405853518ad202e2c1880b07c201a429a8dac9017160c29a853b099e368c00e8011078e3be41e1458381da20540329083111620ec2c184b31016221c2d8865b0cf61ec43b1883f07c2209427087e11b26433a412c4b309a6209241fc8151016221c841888b0b62018c62c88151016221c41d806700c6311c2c0908118b52096239887a9017160c076881510162094841883e90c731641ef8c4e907f222c031888918b120960598069003a004440590cd08f6113484283c6901702cc86e458390762054412880b07ce0f9441f88630166019c2c18d87214a111c84a84132102221632085d89017209440a90831116018c44290db110e16c44058c6e910b209441d881500ce018c2d2880b1892160c431d0db110d160e841888b0b06160433d90bd0f5e3ff4446482590762054841888b0166019c031887b09762094624886318be0f7c1d38c6f110a31c42264863902a420c445887b0976018c4128c6d1076007400883c70786101c0338063189202cc226841318d6218c638d0810b7a31c4443486380ce018c6248c6f10c615f44434825902a420c445887b097620ec1f083e710f62094340483f87ce0f8405980671b9a360c41f8cb1089920ee40a9083111603b4059806900c620ec659887b097632bc6328dc307da0e9c6eb8cbb110932be841806900c632ba659c0ed1b9e32ca65dc5c9089922262d885b70b72221c4429085111132ce41d80b3088e31e62858f1690772054841888b01da01a4031801d002220ec43d83c7097631e4657ce0b18a2422480e4c798166420c226888b00d217246eb90a30b62221a41dc81501da420c4458c35084602cc22680690ca611ec1dc88850b6e202c7978dd690172054841888b01da131c3f0811b10160d2441d4c358166111a412c7b10ec611ca076c06300d203b461a8cfd104a14d467d83eb19de018c0348c3500ca32bc29a8cfb02a214e40b88cc7003a00444038519078642fc2138cbb1c8631e2412c81501da20942d2806300d230d405990831116113422385c90b8622144438cb309660fac25d8cef10f6108c7e54cb3a106222c32d867b0f6e1d2c1f883a1074e21ec44bc50b08aa1212412c06300d230d467e80b319fe0fbc67d85352106222c22685b10b6e2092076c0b3112e0f841f383e519e203b46828cf71a0e14d486c40ed912e0f840768cf119b132c62c085c3110d03b644b83e107ca03b263dc5bf078d03b6033806500b20074008880718f6340c66d8cb319ea135c2a090011e0e332c848841319aa033475687cb1f02340401981ff0d8a42fc1c58cbf01da1ab263dc8070a32018c032801d002214d429c8cf3196233240b883c3029a109c85f8c7b197a390e0c987d2912f018c6194825910e4214442481580c614a44128c330a522094034806318a2420c40a88969b9f11e484c4897a1062094059806700c6311c44b844d18b242046e78c5a912f02cc0318825089a31540338c472106007400883df0afa313c23d83c7210a225c801887c8fc71f9c33f8e430d02195c3f285a50b6e1f8a870c5490add437e32386410959435e00d80110241373e2c085c321ad1efe03f87be907f42046e74815898212d4261887f0fce046c41f8349102943762e1844ca1b719cc85250998ca64262851c0b300d2375422685a10ce6428a86cc447212a422a86bccf9112d218e1c58431017a15dc2d0852709c6218c1eb50d58a163f2a67cce2b0d0133c600e80110ca619441e38ba099b302cc223844d2102434467c8cd921a633c266cc06719b2160415884390166111c203844d0c2e0e2c3a950d3882a3cba698c1a31a6120960598069104a33945cf844d088e0f841f38ce319da43462118f2e904b209486881691b254346059806921a230146d583e1088e42548458da0a1a301a484180bd016613041f284b507d636b443f8d9d088e104c21190bd1efa3b926d7d0d107de0f946d750d19b560f9c6dc4d93a10601a4270847b0ca6424c8664825a10601944128145098642241f08d9309c2433e23d8d1f1f4305346a94d939a4605346ac4825a10602cc034806700ca018c41281770fce13046d58d231af235641f083e70346113422380cd1b4236e4310862b082636ec6c98db3087216041c58fa107ad209684180b300d22094270865308f611e479c90cda19a0fb41f08daea19b36741f38da49eab101c034806700ca01641f080351aea34846aa8d91056203340d1806d0d861b143658f9f0da21adc6d482cf083207540498c9c904b134c80e83e707c2) (ReplayFast.packedGroup 6 0x2fa36fc429065904b6031801b0012019461c80e9187e068c09740bf8002018c00d8c530862020c20380090022313c1c3882518aa218c0328c3900ce311c5bb80b300b204b41208c3f0a82113485c862b017e312c61e80cb03521b72008c0630036019c5bb80b30022108c36f8f3b089909063a783f8825b00dc03e80e90346317406486d30d9e1c9c35786db048204b236fc011080e0024031801b16ee1b7c618803700ca30e4074801d187e068c62e8ea70da500762a08ba88023002408080b3003a0044223880707851b7e62480b3084e111c372869480370004059806907ce006c06380cd0dbe43346d78ca31aba109c2a084468dbf006c06680cf018e00041f086df1b1e325c60c8d4e8dbf006c06680c700020f841f280b30c56112422686df084e31a46d046df99121504650401b801200c4036800107ce02cc03486c30e9a006c8668daf0dbe15042238407082636d4218878787160fe200dc01b0dbe20fc05987870a82111c868844c8f0f018c004810100ca31b236fc6c30de61b14004803100020f94080806700ca018c02c816f0f961e1c6ac8d231af231ac3cd81a301d236cc218838b0dbd1f8e0d187e181d204ba36fc6df0d591e1e0318009020201940b7883f0d8a1b44000803107ca02cc6248f7b088e1f84203842718a21e1c28790831c561f8a628cd1118ba31f23c3c0090d861bcc07487871ab622260d7812e8f0f00240748ef08dbf090436d401b8d861bcc00083e107ca00240328da11a3e03a400d85410f2e354a00dc00107c2019c6b986c30f0e02cc0348063089a420430b862b1ebe363c21c8581054e17fa000c009016601a4033806518a200046008d751a420524638801b219a1504223844d2102185c3158db11b220a9c06786df0d961adc167837311123cba00dcc7118a2002403280691a4205240008031017a02cc00d8541088e101c2138c9d018e01b436286d1012606540c38d4098e33144004806500d230040008063020236bc636c1751752424a635c01d002230862098def1fb60f0a60cc83f01660044795832c97bb0a140484ba98a72409a444c0bd01663a4a408c3ed181d000603480011aa9200e233810c8fa7072c16540018002068c0328069034e34b40d08d0b18a200240a980630202200c29a888902e21f4a401c06500d22ea40a980cd006202cc223844d080e02fc69783ed1a5201b421386c518fe1b4462e40bfa1923cba000cc510012054c0668031017a02cc034801b18d6111c84a844d080e2f740008c190d2a142c28284230e5e321c40180bf07da0e9c4088c210da631742e48caa9843054c06680311e0502fe05f80bd00d201946538d291a8e31740748f050da636fc3938f82983301a40328651107e2ea46078b8f01d2065c64683a710210006059844d212a111c0a9806900ca0164213841908521a545d48c0f18320fb40418c1f0c5618845f88c21086a00025eec0b3089a111c62880690012019c5ee8c6d1926109c2148d811e5e0fb46c24c6d80ca01a40338d1b01d202cc22384070062317436987270f2d31ae628800902a603340188c6b1e061c12635c52918a200240a980cd03ba2226034800918a222240cb8c9c9113064403480bd0166006c008809f0a12109c635872f18da303c4444c6d8166004404f84190a1201a41f58c6d0c7a306c29a84f698db02cc008809f0a122222635c069176a2222628c06900c6314262ec1970192024a40ac037032a04323f4c6eb0dfd1b9600e80110a0e1fa236cc1971e85114e01b80c9191903b644b84e08013114c059844d00123174076806900ce0194031805900222ddc6288c471872313c21b8863035e0e1c840862b1ebe312c2c083d70e921b646188f2d1e5d1b6603e82a301961b92229c453001220540318541187d114e22985290012317440a80ed00d2018c0d38b7718a2313c21b8863070e14ec3e886d9111230c236cc6d90166018c02c801b00fa032401d86e521720abc2248c4d080e024c0c9904118791f46031806918a210dc05f87490e620f5c28b85770b021a5c3e88c5a91131a54059842b111211223e8c6210c29114e004806700c6311a004c06900ce00246ba8009102a01a463584530a76300434a445388a6002462e881500d243346728c011aaa05a484944538166113430b844708a600d40048c5d01da01a402c81c7019a069c8669089210218ac0368db11eaa1b0c21d82b10fa21b6a635cc5d016601a486686270bce11223f3c4cf02411f6e142809488df150484a445380d231746ce800998ba205403283e10012114c6358d1e88a700241f08c5d028a01a40328bff219a347c8498fa080130f9c1f080ed086e317440a80b300d2019c031805918da06bc8668d7308a61134840862b1ebe363c2c080cf00120002229c43709ae06bc259852909aa133c3f387db0d021ec43b1846f08a6114409785150e621bea636c0651a3d31ae0a68c698a82354a633c6e50e621452630c1ff048516162fc858498bb20fc62e8c6098c7139465b4c5d902a0074008847708460f0a446c64b0c8a12c243dc82518a20fac6ce482587ca0f74627481581da143c8134001819e0a8c36d8e690d860004036480b87c60fa462e47e58fca370c1f78dc68fcb0fac1f68dd68b070f841f383e51b9903b6076858310161f9440a83e107ca209443d8c611b41)) (q (ReplayFast.packedGroup 6 0x1af436f50c9802e00a41e14c7788a231da861d0c31cc1289e25b84bb097e23e24f3c9e7144d430e25c84bd16492d3e5a784c1162942fe5a784c512252a5e54b84b5151542f67338df895cb42f45724d058cb629ba52fcd051472297c25a8a549a0b42fc68284c1145942fe51884bb149942f62608ad6951b2a3425d8a869cc3246c47f84b512212a7e32c865d0cb62a7a086c10d1cc20772428c65110a1400e2f590029973171465c4e118b8a384284fc2d704cd289e84f8a26a173140c22b847f1fb60e3c751454f8a9e08942b750ab8bd615242de856ca0ff19cc326503f81a241fa819c5cd05ce09a2432c8650f2127264e48341069240fa49ac349126927264e490328ef71dec3a350a7896a0e9c23549e78682279a852c3471265428e1d48fd893cf0d1c4f3509f8686275284ec10511a5426631c863b0b3525064e7834b1281406e80d8790a1270d2c4a34deb8a8e196c6f5509194ce16ac5364fbf8aea15bc1de8fbea1170b9c1be50898976421625b8988a10319d41955079820e228a837c34713c9419e1a189d29d9719dc09e84aa85d30ba476550518cd638ea824c6650d4540fe1a3892aa067249c1a1893a90db196c436503183de150a4e4c3451391409e1a38930926b0d1c49a49c986962722812c04d013d407606c809ea0371da4239501584e231b414e50038b9215b27fec5490b7a15ba7fcc08d053921b62d4867c905f08bc14b47f7800221b23f7c7ef06920cec3fb47ef8fde0cfc41746678cce168a7f2c1d503a224527e2c6730b453e8619f893c9e1316cc2db8a369e0f3c247834f878b6616dc4c74d919b2225e2714c52f1c5219ea50fcf87143d3e467be85429f0f0d0419d8aa290bb000442e4f83804e00640924af386822bca7bfc45f00553dee0838e489eb30b7c14e4f55867e250a79dc66d0b453cb64a483451445372e6e587c69e57191c32084a69e2f06ec0c74f0986920d044bf4f07929a0d145134f058f621a02781c65f0bf21a6a77dc34913253be60fc81f49167042408388b29def11843264ef188c204fc7e94e939fb21ec2729c109020e2282721c511170138ae02a83c69c331af42394dd9896e11ca6ebc0510539375616d829c9b9f141434a4dcd8b7e15ba6e5c7b31d3537162fc903e9b8706cc0614dbf8b9215ba6dac9910b66263a6d9c4b5096e26426d7c4b5096e2cb26c9c7b10cf5282e4ae8a0a9b23074c4754d87868a251a50cca19067e252a6c2c6650d4d360e07881269b030cec44f4d4f85ba0a7250aca150692351e19d8966942b285419f89449a5f346c696c33b1a530d244b14d1b92820cfc508495d86820d2419d895c9a1700048554a098cb219745044a0b9416341e1a28339127120ce00088329a0b12d425b8a38941724ec19f8a0a943f287c19c8a0c9a0724f419f8a0c8ea710d43a94d0189264092360c6610d8133fe0648f8699fb070c7bf4cfb81de3c2267bc0cb1c3120962d488248f9703443e5446f819211ba2c2c65f0b0933d603e906e8ebf0e943af4cf3819a3bda678c1ad1ca51b5e15086d6902b037c3da40d3810a034a3f2c0eb10291f6e01c87da8b07160c3f24cef8a0a414231ac6530c69336e2d4903281c30ae4070483989ae20e266cc0371f211e9e06887a699ab10d41fd47a5805e1e92618c1bf1861332e0df812c98bb00dc62e48378a1220da441c66f110533262d38ff8998f06e47ac429181b20a4265fc0d51e551e560638794997b17947e244f3837e13ca15ec04b1e59083615e820c9977013411e4cb78b863852659c2c1018532c61ae9070995f19bc3524cab8a9617942b7470b8e1601b2653c64b06550f4e1c383d2994303640514c9784fe3baa649c1c50d42149a646c5211fd5230619d83391181321e0288126954f2a9c19c833f12e931fe08488c309762342639c8a5114612ec4584b678a0e12022d7c5b50b5e16e45b34c3994662c34084898a9667169c2da85b316652ca6596903116511be60178c3889e703f427940d380c6034c77d41338df204ca638c1651c9931b60698f8c98d70114077815d024131a64978935075224c2628c1bf0251312e2aa802a9893162470a4c39818e406c0364c3189ea149a60cc5e70aae0ffc2ec4bdd806240525d4c1c106dd218e1028250907f012403c48258cb6151c833867c8fa3160483c47cb832e2f723cdc50b09091b9628486948dbf114423546d98f0214c2237c0370db104b627a872e817f18f431c84b08013068c004405988523cba00dcc150d29004615386da8013034473440018012018c008801b000205240a58c548003006c000806500c630e41f28d22803700240808011213e018c000806500b230e45d283e10036347a02cc0090022052402c806316ee00240808011213e051400088630a82424a02cc063002200240a48101213e2ddc00dc0b308de150484584468023018c032801b1872019c623800100120404008882510c6313c62a8387017e1bec70d8749025a05bc61f87cb0346016429485350fa2315a02cc06300ca30e40d1800110c6019c62380b300d201642269081217218ac7af8c4b08720344057412d8002018c6278387104a31544318067188e01a42a090811ebe10e482440bf80c6006c0008011104a3154059812d0a82111c00080630022006c431882518aa04b42a080b3089a2ddc36f8c3121a6) (ReplayFast.packedGroup 6 0xdc23c7c4af0f621e2c34e89891372170c4da854720b626641a38825128a0e9c4d2850b1f8d1a7617389b90cb212bc3d78ddf0d3916b64dc8659095e1ebc6ef85a50b5a26cc2d989b705ce1a7631685f723021a722d6c9b90b5a26dc3c78fe88b5b16942d689b50a9215bc3c7c22f046616168c28932895f3be44998e97194626dc257858513723a6c8c685b3136a43844d9458599721a1c4da86450c820c2c2b78945136608742d38d68895f328c4db86970b4a3a6c4dc8cb90b9626d44d989890a8e17e43ce82c904ca18743cf87a10f161e3c2af858507420f342578f5e8f3b328c4db85a51d3626e465c89b50bf2172c4d98ef91d2e1e7430e918712660874142827f128a0c2c188837d07060be47468e2d19291e763ce8ddf1b8a46061a6837c9947328c2d285cd1d3626e2651ce971fd226cc1738ef9194626242d585b7136a32e44dc4ca392663a6c4dc918104e239ec6514fe98b92152c2b74e979df224cc8c189b51d2e26dc7f489b910da462a7f4c2e7043224cc8c3918a9d2f460c4da82191df224cc2fc91891366169c6648e970f160d343cf8fe8a31f0cec4a2518d8b5a3a6a8c1cef91266460c8c5c9b3231308cc8c2c3471289460e65c91849df30b6c8c189b31df208648c39185a30a26e28c3c80d0fee32e44da837d07060d340db8e97136e173431682c71d013a5e6e28e9719913be616d829d230e26e41be838301aa06dc77c5181997246028c3d1831366461674d85b71311460e16d822f052e460c4dc8e9b0b4a15bc2a489b50b6226228c1ccb90b964606846917f9bb609a28bec2e3070145ee02a902c860b1e2c3b18563060a11c23d5c6610f5638d28bcc38900821aca738c1b71ce1127e24f8499209d45de2c78df6a2eb00c40758191019a060c89b806ea2e706bc3f05171886e41f28b7c43107160f3a8b6c0eb0342060a7b5c3eb08123daa8b5c27b042a17628b4c52b034e33ca8b3c0f719951ba601886e8a2cb0e1c1ee84690755458e06f8535088d458606c8419013e0064202515f8a96176a8aec6050c59456e1178266a12f18142ed4d259a4a425c62b4d0b887207fc3e848339a1620ca621c149028e310a8acc6490c820caa8abc50309ed40ae815867aa2ab17bc171862ca2a7027c14e511785920df23e5c0370f951f8e0a387e2a143178c88b40d3838a034a3edc0cb0fb533be2f38cee99b3032466c4ea78a02428272ac14b1d4d31fe0828c7e8fa3160472a87d09cd701fc7355151808e38da8a7c2df045609c28a6c0531c4e04828a5c22b0539184e33686130d494526072838289bf137c719514780a60f0a8a2c2fb0619450e0f8913c9b7f17ac6df4b6789b62d9a8a0d13d227f1a94353903b86fe0df415d903aa27b0d841af80c29107141c44147c38f86415a888c5111c6931be119911098cb0214045842e98bf160c62f8c6518dd44ee09f8e15095944e609f832aa227430c8894137826e0caa10bc249042d44de37e86c491ab0d4446a513581be09ba899ca5f15270d045724a8395062a4a898c1b30e5d2bee029812495432a8457d512f816e111a896c45f073d44ae8918526a19f19dc8674a59949a1b7c52c51298c0e176a850c5191fd5328e6b48ca30506362a84dd09b187e428461951178c06176a77bc6731ded40b604591168ea70e2c2c08752952f2a5c8165127856a0aec2ed5125856a09ea891c0b5088d44860dd80f70285447e0de872ea22f0e3c0154e859d0a2adc25d8ac69d0b12dc88b49d7867a0cec4eb4ad385c60a72546c35b21ad0e6e1cd840495072a342608a8295432b4c1a78aa09b7712cc2544db7818238547424c6587be3192543cdb70d3236ea541ca83150e12dc5454a7f8cea430c3264a7994f229fa88ec2b70b39446e07481a31cd144661c6910aa22f13045595115816e02d41b651138cee3bda888c56f0c920c2a887c5df0c0e09ea886c9ef096e27aa885c2f905f600aa861c2fd21853b6e0278eda93ef27dc4ff84b513f9430e17f802a9617430c47b84c51615430e25f84b711f119fe32c867e9cc318c42354a7f955e0d5c53f44c3a18639842618b4ca21319dc23082ff0c99372e2878dca969f4424593cb27169d3f5609e832495cf40b433b864b064d2a5e7ea84e095272a5c5494ae595ca2b8c57384b515e12b9657284bb096e2b6a884cb3716b612d45b14b27897612dc59348e5869e239253cc35506a229e23e3c1411fa51cb639687c6a20f03cc07a864c9a0b19f474d8d04a18f08bc14d4dcb9b96431a882c4b31c79440e46284c7145922de88184bb097e22da881c9eb098e22e2880c6730b3943fe2568f67094d43f605b80b506dd43c68788a70a1f709bc78d826896db16ac5b650f9a1d20c2a87bc3a9074e2c1a87ac3a9074e2bfa879c43f018538be7178382a1e316d451c50ef8ce61934625c553189543b61d98484a1d717dc35150e9844608c401550e78a1e0fcc27350e58cee3912805c45f2015438e30490651ea218b286ec74d0d9d436e1d483a716093fde25987690dbd1e363c687828d3f3fdc34f477f8efe14ba86cc5a50d0d41be00b80250249419e837834120cd41be8378a20a1af149c2554de18096049233fcde10cfd130e2618b12a1a717dc2879048a19f117c32650cd9cbe1d02865c6450d0d15c62a485709ffb17ac7fe475d88161d743b346bd8cba)))) (q (q (ReplayFast.packedGroup 6 0x3ee48458e0f057e0b0c163835f030e36dc77184470832104c5da8b97178e2f6c5d787d1170d2e5e3298b97182e1f445dd4bb596f62ed46078b8f018e03ac0ca86e8978f2f9c1018bfe961f18f4329864f0c7212cc253850f02760194061813d150604ac1b987ab1f5a1a9415f8b0e8ea72f145e58bbd0ea62f1a18cc50f0caa193c3298a5f027a2a0c178813b025612cc4358b5900ca2c8431c81c71f722b943d58fad0d4a0d345f1865d06312f8e32a864f0ca6297c5f189b902122d325f1c64f0ca607546d989ac8f57193c3298ae50caa297c17887ab169d2d6631c863d004632dc256813d00f521ae329864f164212cc0808be31f722f2457289bf16b221ac7694b598d1e0b5c5fc862d06ea2d625f1c1450d1e26fc7d182d71b5e18b40b082c1058a0b1c5d68beb17c633c46064fa3a35a3b4e03280c29b5f1a3c16b862d058a09ba5acc2c718192c862218b20843b1954327865314be19444fb821d16a72d546d78b5e902f12ec40b4b218caa193c3298a5f152607b47dc460b964236bc58641718c1605c432a864f0ca6297c19d8e84961f019431d86390d1e18f42ed90a10c0e385476980c2937f18ec34780890116177a435c13b235a05ca40bc4c1168d182e4df860b07d229c2305c81702e226fc25980650b4a1a4432886530d1e29c42348b0d10d616a45878b530a86147c3058fa296a7110c34781e916a5205e0b88653102e2c2c0b888170ca619545ac8469236323dc516810313092d664df8a718ca2194c21e89c387822ffa40bc6510ca612ec8d84171937e12cc03285a50ca2193c329868f102e270c1f183ef07d205c42618443087a0f046078b7900f2006470a8a71235a2d4e8d18b59018505c65a98170a36b01247584171902e12cc080817100ea30048d9cbff235f19443298eb082e30194347817116f22dec6fb80c30c17182c5acc2d70c592d4e328865300ee2de422083c094e3205c03286910d1e150c28f8fa305ae181c3164a67894205ca4e1c64f0ca619544e18b12937f193c32a8b5316b226fc4e1ca39021226424dfcb5316b2194432786551386299c08489be93872d6432786550b6a29c408489c296b31944327865316b12d4e3288653236646bc2db85b916a546ce32886530caa12ec61c86551e1216cc084898ea363131c2db890aa35f19443298b0d0b662c425accb5516b216d458951ad8c7218f40dc81b509552d265a484c5121946ae32786530caa29544888103135946a625b84bf122d469e4d681071299469632986550fad220625b84bf123105c631c863d027612ac0dc81708f570d543d548178c9e194c32a88171101019631c863d00ca01a425651a38c163a028b2c03f22c946862f485510bb5467e0788ccaa33b0d747d248e191c20cfc454519b9f36466662884f6a32f3f646c951958c1e166a794c0171e513ab60678eaca327183c658456f845e17cc2b743b98a160ee423f5113a22600aa81dc35d20be40ec65851918c1e41228c7c66f0a4a1a9a8c6c66d0c1e16728c4c45d073535be15682a9054235ba73bc375054a39da85dc4550cee04f42564fc18ca642ea086c0e903460432641c4551f8121064038507099e014c23f46b5a3122104641421f8e1a1c3c35a8723043d13e607880f509f1462e3018f8ea313065c6414c81832e064464050b3806a0e2420490b3018e01c28c3c5c91955461689e86a6a307142c2435181874a157a8afc0e30a853ade09e8eb6990732240c88c828fa306548af420387ba0e1c10184390fa1457e1ee8469130921060ca8d3290572254415821d10813ade2a181c300ca0e0c16a807b1d6d348e064819718ba3d040f241e183c21c963838724829f053c0ac814d1a45445e01183c4a19700bc048504fa09e09ea852c4e30e5d416e2b489fe9fd3413c71643d1871610c41e84f5f805e01ba77cc0b508913b560df81869d2f1bf438149b58ace27fa4bdc9b5115a07644bd4e8d9326262428889869cb3070c2934125808a0492720c01500f117fe3bd85fe9b9b10ec2964dc58bca457a34dce4d04cd17ee2f782968a2717ec289869a9a8f04f40bb4ca382360c424e6c3491399325602a8ed5047927fe02a823c9333169484749778466432c1854967a21600ac088830c92af154c1ec859e9267192c32284aa917724cc45d84b7117125164fe89ff097222f2499c4c5097e27ea3d0c51503061bf43bb479d8c3639042af469d895e1a742f489328d3b0cf44b34687859209ba2d6c5510b39079e0f3835b06f512be4bb84af0f6e1ebc35d8ddf0b5a32e44da8687136633844db85a70bf237143ce861c8d0f172c34386450c82378c34e856e8b5b16b44b3469d928a08bc85245ad8d3a26cc4bb85ad13721e841b589571fd226644db49578466463a3d0c69d13660d5c4ab878f0f4126662fc89b5101b152c6e6478f84663dba34ec69d0f1d1e761a691168f1f259c19e89328d3b25dc34e89b70b5a26e432c84af0f5e1cac6ef880d0fee0b6c3c78dd5052e09e44b3879d06d6371419d85f7136a25142a88f8f1fe63dbc18882ef0c8a0bec4ab804b062e00ac11f83950b451e764bb834d06ae255c1bd86b90bf226d412782671cb20c923c7c22b0f411a7634b84af0f621e2c34e89891372170c4da854720b626643c789330f3a1e866a389448f3b0b9c1158fb91dda0df47b781b7057e) (q (ReplayFast.packedGroup 6 0x56403746b182c607ea123c01900f104d68b885170eda1d12005c25906f5001e1638c490046030a002c1ad00ba0c540028e890d621c3c0058246800b001400381349543018c06e80c2944f069415286da92133a4480647c182ca3b423c9c0810f8109fe13f879283c30dd40d281e08a6f14dc25844c389862c2c51384c709822422454c8a5115212dc4584a9d861638fc028812094fb12fc2628b46909317bc16f8bbe8d6b1ad44244a75953a2bd41a78ace91cb239453e8357155123961aa835114e9236643088e511e5218643088d894f3356461f81511a21251653c8aa0917722ec4a24b0d90be244a574d0c31fa12b2e09d8174939f0504498c677095522e645c89cf1262041c49349cf820604144e748b99172226c08488b49183230446d8341117d2a565e989a980be2e624a4c387200d235e02a83c890f3031c43c48d58096049a459c053024d22b673d829a912b15042704891809e46ba2d6c6030b590c061cd840506021932439c53f0e2121be45689a9020e2522277c1bf09de062a430c8d511ad217e459909d129d215e06c8429088d215623483dd11ed210e2ae8b0c907b2a54565834f15d120d61a2833912bd20b656f8339157513b67f183c08837106c27690749053005c410c029078d1f3e3e788290bd6169463787cf1052208441689c89047115483f4821975e20a23e7c8430f9e16dc4118821068e20f442187cf0b6e217c6c48834907b208c19c83431039208e6d788288f9f1f3c41e882306822182411c7cf107a20a440c834710451f3e42a88290f9e0cf4411482990de21cc44a8857105121ce44a88430b7221cc19e884c90e7210c2dc882090df21bc42185b70b722242437c84310e616cc437482d85be20b2236c451020a11b23e7c085011217bc3e74ec7810a02243e748318ffe0cfc42647eb868e1faa40dcec710360cf44184ec786760d1c40e4e7b8026008473d4857867a215a75bc2f3003e004c0904e81810a02247704e7b85be08f272bc4230c513346141828119a10d9e05d80b906cd36de045808920ed166e32286490b3536be16f87f3810a02243f94d519e92177268ecd51029a34724ccc1d1198122661ae837c90872f1442148958be6021404490c6905b0214044882c90ef0b6c42248439332225443b85b511322ebc4214859817602e41b64843908621626a1c455099e12b2678c19303b931fe21883d697f714d42264beb8cda15448ca4be388ba13fa5e5c5f11f7d0c060148027060115b62f8856c978f009c2318f9b1daa13da5e2c08901163cf206bc29b01ae027a5dfc22b052d2ef62908f148f2b0a2c73d471b8e361e5206dc0db1e352eee328864f176b093c2e74bb18b46173a5d7c81910892e5e0748130970f1e2c2b1476b8e7e1daa389cec722dd063e20c80d9089105c628784a680bf017c329864f02e2063c389810918e52d6672e855e8e27063c32a864f18fe227216bcf6d1a860d7c1b08e80831f193c32a84bf020e04144a6417180be194c32a91ab02e20d248814171a356194c45284c71309019634e89ba80bf017c03284b3020205c477f869103de3adc0b94171896604040bc81ef03da113202fc2d700ea017c8d786530ca20f1c1c7838500ca193c0b885cf04c609741328577179a2f645f68c01180607fc1518431048a1c4c1eb417182e2302202fc1711812193c03282d700ee19442e7826304ba09945e6803d0aee12cc5ff8bd917da3bfc224805f03fe0a8c3e88407048a1c3472b86d10fb62e2c20c8c031f02020c1c4800f01d203ac5d2818f17610ac615882a317f52c860ff8b0f85460912549c6d118b91c2e0d3846e85af2ddc0328a93028a05c458786510c9e194c6048bff0b9e0f043858c0107ca01cc361841305ad1c2e2bb91af0b12163c027805518162f645c58bcd20f6031c3854b0f96ee194c32a846907d628b41a08ad6952719443298031006e00fc5bc8b6f10d7109c1e0484f884e3e623d5c6d101251d4e128826685af1cfc8b78c02840706b43f04065840601940f78fb880cb080c0b88b2109660b5c03287ab0fa21d4c06147d18d2207a428f85428f5712cc3288653010e0224009802316b20f1c60a8bb917d630342348335109d1d4e3a9863b0d1e44a23a9c2770caa272216bc20309660b5c25786390c7e18f47658e450a3a0b0c1b642d78966080c257875300ca0b5a3a9c0bb06cd12be34881e9038a150a16bc20316420b5a18ccbff07ba300216bc3691f5a39fa101c171164212cc08086390c9e194c32a863d14be019443585c316b2080c25584ad1c2a0f2c0138173235a030c16b8fad0d4a0d7c54942d7896646b434881871dc9080e43586210ca6193c32a91330406194c327863909421a8c5a7865514be0dcc69686550c9e194c52f868f021236cc2574203964212cc4358b5902760194061813d0256170c31c863d094e143c18c87d10ea6111c10190190d4a0b5a3a9c13b027a04ac25980651f5a0b1c16bd08b0ca6193c3d58a82840700a431e86530c9e18e425984a70a1e2d6409d8065018604f4541812b0c76080c1cf862105ae0b0c352908b0f550b5e20382d7053e185c34786550ea6109c0b0829920b6427a101c0c30c720e3c1fe85271f5a1a94161835f198e2f145e58bbf177a080c5e147d18ca6193c09d84b300ca030c09c81450d2218e431e8b0f15ca) (ReplayFast.packedGroup 6 0xc540998242996702246594df980fe3a0a5a1c0cf00b60a9c21c8e6296772c0c59d83a7168536e605a844c869f37e41a7896e93df12ec25b89ee879301241e44cd188ba12aa5b1c5af0b9e36e2467d05b115e04244674b5b99a231d225ccb5b09722d8a05ecf85239602f428283fd221547b601880cd02a601b2860c08105423a22762d0c11d8a45ba8f5c37d23d3450c1c151818752406c85042798b56151c8c0421784f2156410b51e78ce2146c35351e5831a3c5c07ec0fd004e3854258418b837e062a73ec7db1cfa3a3a8f1c4551f7e134c85d8fad071a11fa8d3c4b70fb916862e185a09f1f183c7c751178026445a586d1510539273e28f89ce90bf217c58689af0206295a878c1231082047a7c8c0270032049a07fc13f01fd3b3e70a90de920f241c3824eb59c420e6c25649538176430c4a94e7580aa3ad26fcc34f1d9d2606110822d00551c9606882cb0e4a078a483c7271e1d0d3e1a789071301345671388b292a719dc73a8ae8928702ec1b6490786ae254a463c943120e04244634a119422478c45f4a11820604145084a5588aa3fb2488c4551bf23fb2468c8d1234e04140818a5491a32444458810911a1256e2678f91100d0d4678490f0869f0d441a7895a999b33346218d14a3c7478c4b18107113d478e084810311bd323622e8521191a19bc7c584aa85570abc1558d6a9233246447781d5115d4786636826694eb376c12882c51b8923964728a749f233a9c28c8f909433286419d834912d5477e2d985b923bb2ae427ec33f1315061e0c384fca39703ec0c64f1f8ca63c7a7d6c113023200aa678c1a119e13d262a891ca9d4b038c7a44bc783423eb2121c2af0485208e0d18ea48d7f194c41143fd87fa2f1a2d0c5a10d7d430621890c09eef03947bb518d8bea42b242bc16b0f6914ce299885699b7039466d46b1836a1ac2876c50b21d926d62a8918c8417082c4da47d189ae1f427afc0c71ebd17ee17185faa177134c85d4e71857239c24abc67312ad476e0a59172a2db06448b650978bc6425a569c5ef15a53d8e2f28f62a317178c8c5484188aa21024bbc5cb12ed454606c884ea21f018c8a84e5581d23952871c5e3221d16862d090e299f7005467d51d9871a0e5c24251d78bb232cc2ef4f9981aa3e628ead0730fd21f928abc45522ae1cba71bc0511c6d33c60648cf0a1970a0486541bd837a40628e9ce211d4e111a802c0cb200a02424a4c3df1291329e3218ca6a32f0ea425b91969d273a4c34051d18cca38ea8e7d0551e09457e1278324a17b42f47f641e181a20782417c5f305b620ba68ed15f0891208602a88210479313668e8c4c843f07fc14280cb0072087a8e6c1a7034a1f0a8c2c0c30a4646128e5c60f1f1e17842f4820c8b9317242b7519b8802466c232812100a6012c67751c98bbe17641608614a38f17e43c951c58a1611fa8d6c47b2359470e2a08710a17b42f42a149cb8676272a8e0c4ad01de43fa8dfce05092236128decd4d1a32053462351bb9ad60cd46b851b984ce46de1618250a31f0cfc49650db86161914719425386ba094a4efc33b13bd3b560f69148967b179476a47a985ea1ea23d3c45d1f8507860f087a69623436c58883a5167945d60d181dca23305547904fad82a645d24bac103020e25d2495d13d231e3eb2370c6e112560ce449446e186861b82034c0692231061e0c3818d037e13da599c435166546b60298f83078d46ae00b8025024146a61618f56a333009401490c917960f1a486ca3314560ea451645c58b8a4232437c86f121a041408488cc921b24340818a50a32b181465851298cda1a9a78ccf190d4d02a63a086c5079e02a40374515886614ac28a46e981d61ba2811c4332045445602d82a31cc53dfe07a8f7e8017002c192501d83de42ba7e0c5e91e4d3b8e2f78fc09c8b46647714b6d81e21cba5b4c04b20392d96025809e96530d245304a7f8caa442c32640478ce6093c7228fd5027a192c31f8649095612b488a81c507b2030c53f82b900ea011c133477f8a221dfa2d7cb290b5e2da42db85b116c92da62d78b6d16d143162f390c496db156c2d78b6c8e5300a413d82c1183115860b58814860f1e2c39483070ac1440e2f7822d1eb1431e30286a4a1430ea42af479b87761e6a6cdcf6f00a238fa023c051008e05d26c5c2f721c935166cd8d8b066a351284fc22b1edd42762fa829c84a70bdc7b7825306f941fe1ae8f6c95b30ce456c5077804e006408f505ba0b60414083894aa0b726ac0818a529287250c4d181031495250e082810712852d268d48b48a073022c81c503d837e1cba806c6430c960ca27e8c2e306f91e762f785f508911e4e2d385470f390aa6154879294f30394226414f829e29e27dfc4d31f9515ce2f98572861f10047b24237846e04741874fa38c9219041934f9b8be608bc4064f49858e40f2770c1450246426a46cc0d11dc1218643088d906aa0d5c46d4ee9832e39da66dc2bb0c4a0bb2599c38907f12ca65948cdb16662cd220ec41d0141381e2248d591c0d3b9620984489dc30a9c7444071818a01c276ac54b0ae53b4e2c48df71892173c1cc85e50ae539ee07186211dd136be1c68c489ab31124284844c98df17a414e4b9987ce401a585c1a7208d2b3e70d86c900e5090e18a82428b33164c2cc864c910b2214351476d819a))) (q (q (ReplayFast.packedGroup 6 0x1a4c2ef80890666190c22784fd075205c45988601096611ac3b3877d21b242c20b8c17106662b641998339066a169c56f44e7841a0ccc345820d0036113c27383a90a7a3f042f08e05163612cc43289348a7b139c1068b1d1f821782273c01b041a0ccc31e84e686672ae41998ab2841b006c3238643041a183c1cd8f490b46126405944e7867a3eec4f8440fa1463c121cece7f1d090cde5f589b51c423d22106c3310b9e16bc00d833702fe006c2d785cf066e0f0427e839b04190cde1e08ab915662ad41d4887f0736223a00dc01b1c0a135422243358bc20ccc19c845107520cd470282db070614f4286433595be287c2a38ff3213e0bbc53d866316b10cce1d48ab5157a2aec49a87910ed21b7c2598e0482e30004332913f22820b941c191430a19006e00d86910d2605c433685510c1e36dc7c7864d1c42166c79d824f04b60cdc286417182e20cc6558832f867e260a0b8c17106032acc0bfc33f130905c62e785af07820cbc71091dd0752352c180817f08a20ea40b88a2c865f173c2d783c1041a47720bfcabd02fe263a106c20d06032ad419f8986841b0ea46a58451111e21fc0b8c17f041a26342a390b102e21e22106c33912e105c6198832f0c6e370432d866306ba2a2a00dc01b02e2193c3328405073a19341778cb9041a2ac47e08c8c841b278c1068ab51f8227b2106c3f3041a0c041d48e0509661d7436f43019f82437a106c45115722af455d83a90b4e151c49a8b590f22198c3b48a73220a1b7a0b8c17115620cf44f485e906761a5432a8a2a82e3006c710808b066619b42a8860f1e762fac2d29113049e096c106833702e22c5c58c8b09163e27ac542417182e2278a106c0010aa238843078f3b17d6096c127866d011602cc2ed84050d1e009c3528301235244f418883830a8a3b5470590fe82e315443078f3b17d6096c127866d2226169404583f30ba6083419b89f3066a0ea40b88ff9081d05c6228875b0eae1d943b886df09ce12cc0b849f395722afc5398ab713d719748cb4337800219b483186a523d246a2199c01b1c420f042d785cf066e2ad458c8b09163e2c6c87a865b1a96465c1998b171b1a175c73f4337866e278e559868b867a27cc2f489ea866f278c2e785af078211443458abd166a2cc45958b110cb6151c6a58d8d066e2d62345c9e30b9e16bc1e0868b0752352c6c68333145b0ea455d887f126a1e443378ff7094d1a2e59685e90d15278e2e989e3156627ce19d8fc71459278e2e785af07822ee4345477b87522afc4128aba8d172ae419ac6950caa0cec519401b80360cd47e08dd11f8230d41e88b2d0ef617861d485e1157a0cf44fa46019662151c3458e3d0b4a2a2485082f50cc639722f0ce0509661b7c3b3877d126a174655d833d13e515fe19e833913c51516000914105ca47aa19ac01b0ba237442e883d107820cd461a43d18aa2183c2f043358b5e173c596877b0d2e11441d48d8d111e352c6e483f510fe0cd419b8dc10d4217846e985450aae0ab45ac8e151b8e15fc30083d090ff2afc55d865b232e147455b45d18bd2177c31d8694803721fc00d864f1c62174434a401b90fe2b7400d8dd19562323619e89e8803721fc56e801a986b2ad44f6c33d13d9006e00d88878cda221a00dc3c10b5e173c596801b0ef72acc19e89ea80370ea400d85d1195d18063bd8600965b437c55c4add8bd23e3c2e785af165a2b745584b2d8bd23e3c2e785af07822cb42f48c3515ba2aca56bc33915ad30d62f48bb98752006a596c5cf0b5e2ae456ec69517720cbc606489386722b7243fc2bf10fe1a3c2f4866f209d223e6e88dc909ca352a43fcf2707821a5431d85d90d42183c2d785cf184a2ee46168c1509ca2c6487a8b0890fb2c4c87b8b2c90eb045c270487190961932434c1d511f1212e0008ef49067134c7ed481f800243e23fec5051e151fde2ab84048f67178c8ae47838cde3fac890905c8db314042598c8c8ccf148425540b38c1e418a033c3b32389018e2a885e90bc2083433340018002322c8418000803b0e1c1d540018002007442587fd05b6207a00ec83300c6212c00e838280c7018c84a8f751869018e3fb91370b4a018c425806704ce08cc0598783112621fc2268875096a3ee482a81c70db11e0e89b806300ce099c11987f70b4a212c059844d1f72170c0e387b30f0614c23d9c4c1096e21a23c1c7830f661e043b190610cf621c4447887d0c62429a8e5c2390539463e2f385091f8d44de033806304dd207e1a5881ea1d714b430d850f21d507962f68fc683bf12fc0829180814b079405281de9faf140c7eb509389c6060a42ec0a500dd212e42e80010672212a7f8c5ef1f8d24d62a385a70abd07b649a909313a5046e269811b1fe2192c240850b16ce07b4222511384ae2ec2870c33d231d437e19e89f0a19f17642ef82c1209d07b67dc81ed088d370e4af834b13b524ae495913d195d290e0438dc2921b243452783a314853e161e383c30be24382743c677095a437c3258d389d07141c2434e6388b6121269cd0cf22250ebe3a08709075d34c603084391d0d1dfe234803f075d118e23284630055197e32f877e9a2f0cfc19d894c9a1f173c1384d0da2da44dc8f64d099a1206840d48d0e9a1334c46844315862a345c0d08d0c862b06a40d18d38848714d42224133835a) (ReplayFast.packedGroup 6 0x99a495c44f0b9e018a41aced5106924264c888a3098a262247ec2d111eb0b7406148c389a238f2164c2c913b5224e2e7826d1e9a09a2235c46b157d223e1348aa104d9221e5da8270910b220c00d487f821241e2345c2e50d1500060008e6290db000465948658002290a41cc0011d0d20d6000914088c700042314825800234e23fdc00123c51ea60008e368f3f00044c0479180023eb23c4c00112a51e0e00091d68efb000475241bd800206f23bdc00123091dd6000913e85d300041744771800240e23b4c00123311d9e0008f7e8ecb00046254761800243ba023c001008d1d760008a7e8eb7000449540078002001a3abc0011cf11cc600089088db300048bd46bd80023aea34bc00115d11a4e0008fb08d17000476646638002468a321c001227918de00089668c67000481646318002442a30ec00121e5178600090c28aff0004717453d800243a228dc001179513f6000905889f7000476144e980024062070c00101c1116e0008f9c87eb00047a743d180023d42061c001018500ae000802a8663000422d432f93220d2451c41098212041446142d7875223d2106cae3068a26420bfc3a91305006e00d817f05ae14142f68fc709d6083216bc33102fe006c30e80010ff6448c3888e2e82ff006c0bf850505ae083432190e082ff0cbc0bf820c865f006c290820d065e0b5c0fc83f509d20ea470290b70966169427d863111fa263c08284730ece1df41e844fb91f2262408291810a8e464459144e986620b5c00d84fb0a790f4685884e886630cc410642d785ae083400d85e109d50b5e106817f088a0f441fa820d003613f425982d7160a2cd44ac8b35067a0cec2d389f501fa28da27ec5010a36347216bc01b07a20fd4106833f1322000428084fb05ae260c207c5b3081d0f461068ad707ea083427e833915aa2b8c57283d10c022b6a27ec01b041a14042bf8fbd143d0fd627e820c85af12cc16b420d841a47441fa46098c664282106c3f515662ae400d8abd041a182455885050c6e2834321834713b5190e2fa8f268c6f2acc30485e11561182633290d90c122adc31884b31c6518c61d48fd90f021e7c29690d30c351826426853d8a0214f21fac01b07ea18242f690ad08e1182600d8ab907ea083455f8ab31562182430ec51b0a02419482f88390f05182655b8e850c0216a455d8609177918061d491970c5e18c4432855e87eb006c1fa84710bc319543fe43f587ea2afc2358ab300362ac42f0852120bd178655f8ab913e629cc32e86d90b4f428c6c943f5943e2a8c00d85a7231a0fd22d3cab300362ac42d38343213e276a2e9c4bf081d169e55c83a9157e11ac4f9851b104a02cc55d409b9d0a2afa00dc4510036026c2e985a709d5174e00d809b12be0d2450685a79fe219542f6830105be01648a54301882a0cd204dc3010136166e55e833f131d14f600084d505ad145e19e89ca8137026c228d0e11b850b261a38a0c8137113c228801b0592026c275c33b1f41026e00d8451089e381427585f5045634f46ea809b1e950b264af82c909e70d2450642c9859207e446e44eb85b634f40b48382859300044268665227e0d7c1b090b70b4a3814259864f0bea1b9455b895f156a11b40e987670ec61aec3c0852f0a1e41242fb861d05920e0c7ce822b213913a68c88b3088a30c0422884e9093f127c55f44e988d6139e27e833f1f0d11ae55c85b315791146227801b23ba11ac228849f867e2642228c01b089e4774235833f130e0cfc19d801b127a1144129c67104a5114632a8451067e179c37289551312197425b867b0f621dcc3d48547131a3e3c87380b288d72af455f8ab508a211ac238ca0d0692257a235c84d02e229cc32e86550bce1b944af8e85156e40ac33d810103321ec4714878b0622143c10c80b319922aea227c33104190fd61a189da87a32b842d98ae286630ce419f897080370cc48e8801a87370afc8b5839b1fd10e767b087f7212d0cc600d833115fe2ac457e83d115aa0e745838b030cb62c042a38451232a2a041fa850f0eea260a1fac6051e290f4619c8ab08663006c19886051cfe0cce3888fb886630cc456b801b06660e762e1833686670ccc00d8605073a2b8c56f865b0b52465c73f8ada873b0ce419843358002178c30287b30ff622142ec8f510c82431a199c8930663006c55c8ab3156a2afc1d4820d156618148ca839d0d7a29ca106c835154505ee0808d3c82e3000481d40fd8b4a018e11582db062209c470f838280370834197820d02fe006c03181711e2e0cc41d480fd163a2c6c49a87910ed23814259846b089e407c22240fd86620ea400d806302e2199478b817b08a2381425986df0ec21dc4274850f1b0a03f488f433189fa083600d806302e20ccc55841718cca193c8c8855109e606fc807864c80c7006c031860f0aa219b435186a5038a13cc88f900f004e1934202868f0bb1018e198806302fe006c03185cf0b5e3c5c0bd83c10d2e05c41d48d2b041a0cd419f898c841b0ea458e8b31041a42c219ac3a902f61a5c49a877d0f6e08344368b1e841b1e443b487890ee2114427586df09d211c41fa81af23b61bec39885170a5211120b8c4fd00c72ae43bd8ab28037006c31e820d073605c48c8860f1f1e221c1e880630bd2127c716417186620834199817f0036191c106839b09ce)) (q (ReplayFast.packedGroup 6 0x131c48949f1874e0e94561499387b2168a33ac2f70cea093c1958655027e402c29e4941890214f418848e185f212043cd8630906b130426388e08c6f18c431b481f9326250231bc637004a207a336c66f10690a3e1478ffe8a8b19b42a249ed846241124f5c1d31f6a14c24f4cc6d205d279616d886693b7276c79649e383861a9e0e086a693c3149478a49dd94b612dc52749db86760d0455549d989ca34324ebc34114a1221600b822122a511962f788850bf506162328523030a13fa235cb490b5211aa4e5cb57096e2d82235ca7d08d5218e173827104de218c161837c938f275c4f04999897e26924c9c349204d226e1a3889a931f212411582df22fd2636442829693070e8c59d498181aa0a62370c6e11fb50f164039077078925c62fa8f7492d7378c1db82f909010eee26983ba92d33db421f8642925314040c3492792520cf419f833b124d24a64b489c7069224a24b4c34b068e24e24b3c371016e093487d495fa0ce0bbc306c6790b6e0412031c67900c515b612a832a87230ed42b642ef87220bba1b1c3630c1a41c246ec33b11b922064408b4b098a243a1c8c6770ca21f3c2d2854b0bca32ac7b189170ade153c11a86d90722433a11ac235044a00aa4a9c33112a525660f7886706fe0f442a149558be6472a4a9c79116cd24b62218e8a922f19442a59108922b19dc89d490992f607440ea8916910b409414c484da2aa1df47e845178a9a3b3a275c51709d520b622080c289e70d244b4446b922a12dc48542ef88d60bbc1a08339142e427c1a189dc85df0bbc554833b1442427c27947c3868229ba235c46b0b6e16a4177882c86a3140434a42ef8f860d441ad835905dd1f76014827a8f87422c1a842ef8f9e0bbc06146e188ae140c72246c18ca6115c32645ad8dc20d141a5833f13b1139e025829c863f192c18f84b08903047436043bb8a160eec240847f07661e421ddc50b08b20cc43c883bb090d040e0818998878b21041e2446b86a2169412786750b590b8632c82e0878b0f1452a445f838a030a1a8c6790b5e19dc27385b70cf21f3c2d2824f12ae117c235833b06a11dce078818c8e570cec4b546c1822a00aa239c473128e0cec4b4413785fe04da33fc34114c5145e1a08d8689d713ac55444f3867a2792273c4e7137a16e44c544eb86762882273d1df067e2b32239c33f0692285a22fc2f71c7e117c077832a88db0d6c061445f8a7a3dba22dc45f0ec10d5e0f8914885eb03c4090410d828e04320bdc5510d7d0416031849e81fb018c106409b9f9e17b4388406382f6113c22d84e70136041403180fd067e2adc26288dd023613ca07ec17b05ea026a031c17b089e116c273809b020a257c0318909023613aa031c35701fa143c5c085a5067a24b403184ea820b006c082833f0036041471c87b90f0a1ebc6ef82f5156e0d2c4ed8ee3156a44447ee834d038e45f217ac5070ca63f9a129c4cf14a904164af86c10a1e03f41298e8c81fb141c22a8807099e42f204dc17b089e03f4082833f1566026c25f88dd069640744ed4105930a257c17a84bf18e6407487040fd89ce116c227817b0a2e0cfc0bd844f08b6139c28b8e390f721e143d887730ec62ae45598349141a0d2c4ed85ef020a2adc07e89f3156242b455a8c771fba06443ee4105a03a2374082846d08e62ad41d4918d1561145e32e801b130a262c4af83570d8219fc2fb90e10bde455428b85a513123a343008983215a13aa28bd1550b4a10f42d3898289cf006c28b42f5a10a2612170c5111c8d08fe20185d882f7127c3ba801b0a2e113c22d865d02f6046c17090e1067e0bd41ab898b1f0e3a6c3d7872b0bd20c5c11f822b05b61a6c6ea42e182f6113c08d895f11ba0d2c4ed84e7098a0b8455b44e78036145c235817b089e046c46e8e9b0f721e144af834b13b60b8455b847183a614c2170c5071f7905ee0bd84eb08e205ee24f82e10036145c22d844f02f61f0c19f833d130a262c27384b3096e12fc4c48c730a02146481844e78cc2169c4c1850509cd1f0e2278ab915662af44af87c3081e0d2c558918d13b5139e32a8fc70ffa17a44f4417b893e05ec170c4e708d505ee227865502f61f0c870833f130a36cc25f898905c231ca3e1c65515663a144af84bf069623744ed82e183de0e0c1708e0682f7006c28b845b0cba05ec1ab90e1067e1f0c4c2898b1d1a169c4c1867b8a1241aa0bdc45b0cba19ec3d887631566257c55a834b0fba05ec4ed451795820cfc4c9445b909a29ca00dc45b23a2006a1cecf710f790e6e30285e30736431a00dc01b093d094e77190e08037113c1ce801b233a094c28b401b803613ac1ce42ef81c615fa00dc39d21c2116c2278baf073a213419f865d089e006c442811b1312228c6f687af0cde1cac177484d867e25521cec44f109a05c4539895f09e6221455b895f0cba2134227801b023623746f687af06961cac4ed866f05dd0b2628b82c887370e6c1ce445b8036116c495c4d11c091dd6275847088b71dd42cd429588b60a523bac953067e0d245068953067e2afc8ee85b312a60cfc1a5844f13b621340b88a730cba19f43d7872b125619b4177c22b06160bbc3ba495392a613ac4af4953a3ba36d44c887ff089e05c44aa865d0cfa1ebc395895f21c20bd4495866d0eeb0b6c1158d3d0eea0e0c70f834d1c96) (ReplayFast.packedGroup 6 0x1ec05c81f70a4e171c6268d250f76214c0be885a8b8f1f6419f87d486a701ec0428087213621841a987d48b5b037c06d458390d2239a06ec3fd045634f42f480dd0b26160c7a5804b053a0b742264593845624f42e1914e8b070ff47f9864b05f234f408e84810c8a19242f485830b25037606d8e4d01ba31ba2c9d1c1072a0f648e4458387fa34f42f484791f8d151667084e08a7b178c87185d88a6f009c2818403030d030606080b505d912e648488ec87fb001c2d6437184f62aea199c40312510c46562833f133d088e25f891c823712e4492409b98b235740a68d26800f026c003835701b6046c43384d704be096413282d506220c2c6358d891266147c44740db9e3601e402283108137088c7dc80071c3e036c18882630135088e77f8006840b171c84741f1968e0e8c5a041e5874a0e9c59c400783ca19dc17b8007044607c4195838310ce093c10289fb004e11842a08914840b19541298d431d2238520f8c8671ede19dc17b8655027e07f422a82530c6a08243988567231e445a0f2c007044608141c181f10caa079443381eb0cda151431390fa84470b9c0f242059b120c2c322864b06220e0c5558e670b2614da0f2c00706ae463c2244007800e338453e411591be074c4b14007800e19dc17b8d9b1c7e3dbc199865503ca1e3c08a8fb91e3e382c7048f3f040a0cac011883104ae38542c1411583ca001c199811505ee19546cd8f6f0446179c34a83fd06e220921fec0b11ab10dc62ab86470c6e212c2708914822b001c17b8d9b1c7e18d408a8cc3109507960038f6f05ee19d4127801f1b1605ec4fd40078a7a17c41c1833303ca0ff41b884411c4a19b41be81b710c627b431b800718310dc6199853d0bda0dc2336c7f310890dc66c483708be30b9c29eca790a7a2aac1198ab68a7b330c1fe83d90be20c4418682fb0a7917c61fe8a790b2719542cc80510612088c22d85870b2609ba2ccc2710b1e099a1fec333158236241fe85f10bda42b47dc82e7211606dc555822304621664186864b0c8a0bec48788390cda149a2ccce0b0b32399c3b38e168be30ccc5608d8907fa17c41858de3158517c6325864505f60be448789ed0c6e17c41198a8a8be32aac2f882d50b9e1afa1fec33307fa17b41b8cfb905ce422c2e185a1036e09bc161837087fb2b0419983fd044608c43b0830d0c9218c411587298e522b261ff8f648ec319cc32a83090ece1d8408884e123810ff633983110616192c17d890f022e18dc4a083fd0cda37f22a9c3d90aa52b0e1118a8b8b9e29e45454ac18666142c0f28a7c86670ccc2224941958212c235fc30b04da0be412845538aa61afc17d82f912812b060af84a6956f088c2e78a8a90731664186864b0c8a3a722ccce671c1612a2102c6770656081441c87671ee2166470a49fd9cce45140a1488b88f64532405cccd02a6053465a458398be160c405888a935b31cc25e84c71359255e2a8845a917b3a645f1445b9dee116c01548b7a0ea47223b2c8b713fa12f445e475d8ce6255c3b2875c81b7036c55b496782e63932491cc431875091683d82450546365a490c58b04cd213642690ae8a8b3ee40f5908b044646dc2a289668b6b248c2da8920890318c42404a7b81160ffc31b41519af2054468c487b90f629ea55fc5e91ba915f655f857b0afa36c255fcd750af235fa55ecb3d0c663cf255dc6150bb52ae62ed85dd0116212a55bce1f06212ad602983c68c4f189c559ce011d3d026e12f886707060df46c4877d0135213640c884c956310542234aab86160be45444aa5818e033464442839ac632441418d6a859f033c1678eaf00d92a8e013801902412a867a583108be317c41da8fe0953b00c40178c74951709bc8db837c951346e41be488b8b06222a542c1ff043e2c3a540c4251ee91556324839e8aa719242a98555090312041864a7b94f6368253fc33f159129f653c8ee7070507f6185830d00a207f253dcc5507c236aa11cd0870472236e46d8310926b406c49a46938d2629ce2f086349477006c51d4a6f8586199e16286a48c1311743378666860b18241824a558c3614c4296861f1b9a0a9c0d38e6c94870224042829a915b17bc0448085115a0a6251bc0b101760bb2519cb69053906660cc853091930d141a0889c918b231425b88c892eb07444be490f89c243fa474ce5312ea23a2467c8cf20b6243a4dbc525018524f616f85ef136d21fe6ed82668213042443f893c945b0adc128469b8d360a724dbc297053a376c34d497d92fa07644db48ab91563f946c88aea93ef031c4fb48e18c96238228bc5490a2d0c7e322831e8c0312dc3004911899e24424adc50112b528ae06390ca8ed300843b4451b8722146a1fec50507f9153600d8b2e872315341c84a2788b243b250fc16908f2048a10fc2a3043d285e282919a941b033c88a49fb85ee2a724fbc03b1ed51e860d587a08ed3005c3b44515834e1452374c1570dd10abe0688a26826b10dc09a4005855e00124f7c08322f125e64f789f6915725e445581d9136527be88689ef098227ea4faccfb0655236e0298f4a8ae316fc2b848a191420d1419c889e9143228419f88da92e727d4552833f12e527d61a2833912c1093612682d104cd27ce2fa80991a9d264e3398649132618c2481c3a7074a240a4b3d08b05ce170c4b349138976))))) (q (q (q (ReplayFast.packedGroup 6 0xdc61df83b70d250cce22d802b0c960f64258424988aa134c33b813d21ad08fe403884108aa133c83b8915023d08ce2d0854b04662cf41db8bc5077e29ca119c5e5167a152c40690c9230e2f142d08233047e449c17282490ce21dea124c2db0bca152c89383708467179440691870a962cf4119919d116d08ce59e854b0bca08cc45b423f8cf20ccc2d085e5167a152c8c3880d1bee389c864845d152e14848e4823f0c663754024824904cd0cce2f283330ca23fba199c5e5167a0ccc16d829d1f320e0a199c5e50a962cf45e285a1230e2034199835d23ce08ca199d0c9049222dc1b8833305aa012413341998f721e143d88763096e06646ec45c986920cec4a845b1859212ec40f45a185a6154c2f98dd518da0b6c7cd887f105d16160348a188a4b149425f881e87370e6c49f455380d2249a292c5250692226a292c8b506962272240c2c90982118e2c283fd86960d244e8439b869627321afc34913410ce638d8f5c866f0a941ba8724847f013c04f839f047d0cce71390c90786118c19942d380d2282a119c5e5167a152c8648e2705a61844119827b1579088e25b82228617244c58a84bf12010bde25d86de83bf077c25f862f0b4d0b4e83a8cbc8533134c7e6418983123c5c255424b84963682088c111022e00aa147c04d051d09461af8612846f22a42628998846317bc05b82d3057e26342148298822b2b1c08a8530844f08dc1858227090107f61988b66823b17bc2d0406980d232e408e4069823a07e411880691ede08c40348251023a19a419b81fc84a3084408e4231823a19a44bb90b71c0a24ac26c863704a2427c17b83390462095c4fa812086733dbc128c0071ff6047470284d9125618dc8d5866904a2322c71d8aa1008a29e4133433784ae4232180c255064907f603482f703fa0caa125c14f10f90926124824b06e1094612891b70ccd0be619a839b0b92190484b429b802e094208ec11d000e0ce211cd11f0e5e06fc35442338032005c308827b080a177a115c5db0fee177208ec3fd213e08ac03485e91d8e047430791a104ee08cc4f980c30c1e2782119c3fd0456427c2f48069023a183c7638239136a0cdc80a82dd04663af211cc3fd1a7a08ac1858007213e17a4034811d1f1e15443078ec70cf208e412d8f3b1c42154c73f85f110ea264a11cc3fd0456427c2f4811d1d8e01a42d08f8f031e0a72119c52320c504761fe85e90456195408e89f30dca11341fe909f0bd201a411586551fe20b7c1808059053904761fe829b05be0a6c1fe822b06160be469e8233213e17a476380690cf2047447e8525027624cc0b58238823b19e41fe909f045608cc69e829b05a20c2c17c8251023a2a840228238823b0ff41158d3d046619e408e889285370ff484f85e904560a7414d85b084670ff42f48ec7046619141da83bd0c623fca322c3fd0456427c2f482331bee3b1c03486370616192c32282f914ea191c33688fd0a4a2502336c22b23c22552323c3fd046608ac31b80530bd23b1c4b58aa08c6f34f41fe462796b6333a305c023078e3192304c84b0e5200aa11fcab90112212c11f802a8b8f037c13342f385e6171a2f8c5210cde18243538f188b931ecc8928029080916e62dc8062868b42e437040fd81fa0d140ec89b88b8f212c360434591e203f44bf4339868a0ce419f897e868b25b41a28aae8b6b201c1e045b18bd22efa2d6c5e71ee9164e2848f0a81b7036c45845559016248c61b43538796385401483528a7b110c78d417f930a05fc4c542d791ee0b5c47d41d5829e07542d889828473173c11c40dd987e03746a944bd8c961552119c2331679100e2c485ce873f02dc30a43538aae14f21a7c2bb05d90936305881716a507562d885b716a101a603489ed07fa3fcc32481d50b923e6c2f98d95210e18dc1c791c883ab0ff411581d521b601a426c81d587fa075433d824c85f72484138424d87fa3fcc17c822b049a0b7c2f78849202a0a7413b85c318da1d4a126c3fd045634f42f48a3305ba112206bc0d7052d07561fe8069049a07542fa822b05be0a744f6865514f6462c02c898e83ab0ff4115824d13e611320a7c14f03aa2d52126c3fd045617a412682df1092405414e85c3053731b443f424d80d227b41fe85e91d8e18dc1158ca31fe619242f48fc70a1a100c2ef85d91d8e0bec325822b07820e7c7698de70eba472211cc271145a09b20eac3a3074e2d120a7c3a5074e2cfa07ec1d303a22bc206dc91b03aa23c2034c5ad00d101ee2e385b480d301a400380b9016207cc1b483531d6e01ec04380db029e21843ec87d510121f7a06dc0db00d2004c00f800706d202e405881f30fce0d4a034c00701b601a431383fd1fe608ac69e85930c96191417d8aa301fa24cc28f90ff1c2a093447a859881fb08e486d80fd1e96012c46d8369224217c47888f67016a1e746ac8449053610bc2eb834f1142366426389ad097a29fa1a7c861069e23944a284c7150e20f41d38d491952064c6b0462780d2036c1fe854101b6322c69e82390b26001c06d867b0966189c1b488a1189a3be4788462791ca25145568aa7081e25ca2f8c1b513f9171e2dc85b7123d01a606d850707fa3fcc69e864b0c8a04742e3847f00d247022e3c4cf01b505f6478833911c503761f08d5481b7001c0fb80dd0162216406d83531d6e) (q (ReplayFast.packedGroup 6 0x3a6c08ec7b10f16158c1d2806280ef01a4505823300ee0452059c5a505b101de03b80690492075c12880b31daa249c16d8fa507060d8414a40b380ee0b9411980b3106a006a059c0770492075c0348927023a077c03b824903ae01a4493811d04fa0b941b98069142a28640e785c90cba391c28780b2839f01a40e78ddd052f280c19f8936849301a48ce881b02e1075e0eb85531daa102a0ebc06905ca075c50a84c5046f18dc30841d78aa6092403b82e5046e01a450a866f052d073e3dc87850f6e1aec3d8875900d2184435c85b11b9a3e9c30f8531054e074c0e781d70fda394214bca190d021edc3dc86bb0f0a43aa11bc55305ca08dc569427986761682124c5a50bd20a5a11bc0d9088d047640c811c822b01a4239407780ee01a4119847280ef01dc08a823709823bec124423780ee0b940ccc069165226ea03bc11504f213040cc82db096601dc17282330592018c0f382368593045413c84c50c6e092213cc24905ca0dcc1a4869c8493045403482490982340a124c06905ca285211bc3450491066608a806905ca120208ac1150b4a0bbc2d985a90b6e16142f18667052e174208ac1150c960454034817f929e0cfc50e411585ca0dcc08a833b069201940bf896106920d1c19d90570f721e143d78ddf0f6e1aec3d887590cb20dcc2c28fa70a2614c430f861b0fea47341538e5a82ff0b941b98115069201941a38077033224bc77182e1132d045603485b1022a415c3dc87850f5e377c3db86bb0f621d6432c806905ca0dcc0bf827d0b0a2afc50a86b9011a14c4296861f0a2617f4206841101a21444165838907f61d3c390417fa0ae1ee43c287b70e961ec43ac878b02fd045603b806905ca06641cd8115148105fe034817e833306642fd864115a5066682b87b90f0a1edc3a587b10eb21e2c03482e506e605fe17c827905910456771863080ef01a4119817f00ee16940f682db0bd2405203bc17f00ee04540a2806905ca0dcc119819913ba19144e5419982fe08cc279817f05ca01a41198a5b14d2251c5279057121a06620bfc07703be05fc1728373046e05fc1728077022a05141b9833b0692019418289c5081e2682182d05712c21ee43c287b70d761ec418289ab100a200452a417f80ee05fc0efc5b30b0905fe034867905ca05fc52f865900d2169a0bfca6114ae18045244077822a0b94119807702fe077c27942378692019484484c11309077e172811500ee05fc1b9833b06920194696860112c101de2d28077088d05fe17280690cf2297c11983a314b629a44a3905706961ee44e987851f5e42ba08ac11503be0bbc0bf41df80d2048c17282330cf208dc034811505de077c32c8674846f277483484e119d10456119835f075204542c285b309e504561d4823309e619e4172835f07520d2411b86810f721e1419d81150ba5103e20789ae822b0b944b08679046e103c08a43a985ca0d7c0348233141211c41d48a5b13ba232c4a3906913d6293a1d4c5b31102233c529869314890e8e03482e50c5d0d7e03482e504660ea41af85a50bc63f3c3018a9f08d60a5c1a48347103e31a445c8e1886bf0ea40bfc2e506e60d240328679046e01a411986810f621d8c1af9069134e266c6ec83a302fd0d7e33c82e5069208dc34087b106e60194267835f060a26ba267c23306921a043dc87850f6e1d2c3d887590f16133c4ca82791309133e34087b11d2641540bf43a980d20b941198a0908e216942f18fcf0c0611ac14b881f03da0e6c1d485a910de3862238c069141201a417282330cfa1ee43c284cf14b627744658471128d133e0348674878b241448583a311f50b5e48182d685cb0b947b783c513ca249a09bc137024d0f1629b82e5046619e42dc83c505ca3dbc11981ec878b14941728f6f0466133c1e245258a6e0b941778f6f046619e429285b985b616e444382668b7331b455f453785ca3dbc29b89268a4b207c29291cf059114de2fd8fa5215e0d5c27e41df94ae29244a781df11a50b9603486a70a6e08cc17284f30b722992353c2e504661832349c3a91c310a5627e82948ceb0fc42d3cd1b0b4e16c22e9c349135622bc2e9899c88170b6c2f48abf110a31b454442e58aa6102c172855313ca01a41f88d2d097e18da1f8c611097e346a172c553081601a4119847300d21a043d8876305ca0d2419d8d2d07e22582172cd1b0ec60fc42d8429785b637544f4829680ef01dc17282708ce3037c22442d585ca0b5443b80c28cdb01e441f80451fad14de29b86678b86154c30191548a6f154c4f2893c88af115c29b44598aae2b22033c45900cd148e0348f1c88cb0b8c23243fd86e6242205ec08701790cd62a08c0485f30ff403242eb87c2304216cc3350f66181417182d905d61d5c1b086a51dbe18e429182f88c970d2419d896e8c8f0cec56346459d361ee43c287b70d760d244d9880f102626f44d384b714a919068578fd101aa13f2182c78b060918de1a48d8089e70cec279440b8ca6102a318c2e1147d18be2d88d1b0c022852308c89d067e22fa2d8c93f067e283a205c5e91fdd0fc61d48e610b4d09e613c84c10a5a0e94288840b209a0fc2182c3a9060907c674d87b10b62207c82a82c883cb07940f845f18cf244ca2f2cbc5167a245c1b845a186922582290c54b0bca41d42ef43bf918e229a119c23305a5) (ReplayFast.packedGroup 6 0x68c68c80f720810b2e06280e501be036464880e31a9a06246b981cb0d8a1b4405a80b701622f6421c84351aea35dc1ca906d09ea101c30e8c5d1bf60f2c1ed8cd7093226d42c38209a20e1ea20e5c6cb0d6e1b1436886c71ada0a9c623805b1ac61f2c3ed8edd050a335c2048193059635dc69d81cb01e233d4665843b1af506260728d6d054e037c623805b01b23244017807d01c635340628bd9031235d421c82091af20f943b686c30d8a1b2c39f82af0db61b4435b8d71034e06840d18d7b1a7634641fd8d631dba0a143e943fb81ee037c07180b1093633f433b831d07f61cc224dc0f70162128c24d83cf070a1ea20e8c07d188e016c36d871f0dba1b440178d6d1ac60744755420981c6353410484c5834e068c6bd849789223462104c1891aea10e40728d6d054e037c623805b01b23244017807d01c6353406280b501622f6467a86dd0db61b1c368871f1d5647b40a291bd0a4a074466b848d092e04fc6b1847b04121cc41848afa831303946b682a701be311c06c8c91005e01f40718d4d018a062424784951af646f421d81a71d5506261c683db1bee03946b682a70bee037c62380d9192200bc03e80e31a9a35e40ac81890942346429684351aee104c6f784c509c614642a88d3b088a167453b85bd1d46335a296c1a3018a3aaa0c4c0df188e038c6a68d7902b203946b682a700b60364648807d018a02d46bd852b0876069c7928c670326138c0c48d3a8a4b353462391bd02a63c4466b451b8cca41247ab86a48a0b2e8c34a4391872208d428d44b9821246c2208c4111231074e0e984b8885b152c11785f30ca215cc282842c8a27052419c442d8d2a10b414e450585b60b4a000c50b000113ce568833b00d229b226dc94501322392267c5690781131627a8404897f1b541a38cd8896f0e24204902321ba024a240c47b15f50f5651188cd03b22972187c30f0c4d02060408f5a86ff0f341bf826504b2097c2be8d691afa342c6de437f98b615e42c08c5904b6311a1adcf4707aa369c2c08d7286af03ac11fc4e50f41002e11f800b06b60d641ab80c2847f08fc00580690026007c08f837f1d0221121bfc085010e0d7403482db1ce21ad43f587f0847f27942a9400b86fe07ac005823f0d160df2238c5cf0b5e33b2005c13d03de135c0058176847f01a40108fa5178a004c11e801f191608fc3eb811f106e334c03b882a862f198418b872d1c6911ae4398694847737fc8954229847608a401541d7953a01ba08dc1d70235116654e806c889f193410480fb0db1105606a902487fb018404184311d11074606882851dba074416541d3828a25ec1fe81d315d910464be81d312ea2bba207cc5318ae139461e440d850e401213dc20704f640dc303840b8bc618b2200c20700d208f21ffc29d0c5229e21fdc49b094608221f8c0cb21810ef620a8fa8876f06dc0dc8d8486630cc424143b58b5e3572081cae3132223fc0818a38876710ec21c8dac843f0a8c10f8c608753388c1c143a380ee0b821cdc7990b450dae012801504790d966ba84371af50d86177836a86bf233c42f85f910dd0c8e191837e869726044c642f98cee0be21a2c50709b6254c19883b708fd03fe17f80fe867f14b43e48f02867b0ed41de85e086473b041be430f98ea2d6c1428cdc860b123419142f985fe44e217bc141037240347e942e5a0ee289a10bc2fd042d08fe034823f100e2104172811e85d70e9c51e42e585fe03bc16442e19a2e286c1a4896c85b30b644ea833d14350b661a389de8443155c76742178442085a164c24f21010a5e33c8a5e852b014411e40ff88c203fa13cc3651059011e127867709ae04f47ea8de90956273c28e8943008d0946009860a8493142c22c83b307fe0a34217422380920f1a0f8d0fd09f9077e1ff802a83af088c85f4185873e113208ec8c5097e131452640b385d6306a04cc069141602642db855b00c5026603481d7124e07c404c865d03bd026608e80b30ab619f43d8876301320d2419d8251003502663d8878b0a0a100404c87fd074218f431d8563030e43141878219030a27cc436411d823a192a0f8c24903e2156c50a8d1b096e3a4c1d3801a813317d420087fd19de1a2431c863b0132177c13b877a849307c408e855b1412295c530867d096e1ec482a806283e302cc41b811d12d205fa0ebc5ad0165047603481d703e202cc2f38f751d361ec43b1827906920cec124811d1d0a0b8213cce9b0f621d8c33c8a5f04f20b8452c8a31074e293213cca2f20aa292a08ec9a5023a2622124c9b1130e268c260905483af075c05941f18166179c7ba81d70ab6018c0f889e5049109464b2811d12c5092674d87b104920cec68d83f120a9092632c82490692284468d86111c92284a124c659127225944b18f7b113d077e2e4829683af1ff431e863b218a3f0c2fb8dca8167156c03480b2823b0e9c17b40b3823a02cc13c411d8b6202ce05983411a0e02ce0598349141604742db85a91e12199c51a411d81660d2408e41cf9e5227fa08ec1cf01660cfc03b8219023a19f43d8878b0ac60e9451d411d8cba280a059c1d703be04742d985a90b6e113c12480b30e5509264e086671389047603b821903be172432e811c83bf075c49d894f03be16cc059894a83bf24dc32e80770432047608e867c83af18340e7c0770432))) (q (q (ReplayFast.packedGroup 6 0xc5c1aa8fb915c9128e00e804500d203cc093449b80e200740888d79089a01a46b983dd07d235d46be8f91196d124e6bc84c31ae635ec70989330a563bfc8729003049a026459283a7169911fe29590290ed90446029801d0312124c6ba801d0022009400f802701ea03bc0788e271a3234ec0d48f0f0e4e386c382849b1af212b433484c30222297c23f8c471c3e35342138c91032603241a081da88ff1b2400883e51ebe11fa24dc0ef1a3203c469d80111e1e1bd4368801d1c4e101c76c849b09c2382c0b58d4d188e03342138f791921126e0388bd909b219a43da91070aca159c136449380a600745ec8eb1091603cc6fb85491ded122e03488b288ff109c648414b829634621f8c76b0995007600e8071088d0ebe6b18011188e09b43158d6d055f0a1419c428781da311a0abc15d1da105466a68d190022044c0bb826304ca358c6b687db0da61b3c39382af1e1e0a1c6b8414b9e1e34ea00ec01d150231e2076c3e50e263d7a00ec50b080e119c23d83f11ae61584623807117b2353400e83ed1e7235f200ec0cd006a004403786c30d8a1bcc384801d075635d400684950f2e3462008c145002235340768c47029635e40a8815719ae399c1d78e3d09861c441f8cf1f1dcd0ebe0088d4d029603b462381511af2055c66b8071028a06d407781f3000e43c20a5c0111a9a01c40a2854103ea2f640fb80ed188e06d468c814919ae001c50f8db91ea6448a076c0111a9a05140388ed10296158478d854103ea07dc8918db9206603b20a5c1451da200446a6814b0a7e0fc4243804500d20eba1f8c14b1af2051440a8cd700d212e42638c8b11a1052e0a2814b102a335a1d7c123023e03d423f414b9af200446a6814b1c1e34621cfcbd90d290d6e070826e821303bc2404011828a01c41ad8c47002234640a3839e80230ebc6be8109010e0d6c623814500e2098c40a8e4d04ca358c66b8c911ada055403e80c9032e39dc76e8d791ae21b3c24a84911e8a35d46bd83651afe01840d38010875f051408491210376021c1ad8c4700e2169417783af092a20fc2488d751ae60d941ef8f470e8e3c6c87d87791ac61af42ae857d0b750ebe0a2835b188e01c46bc8155073f1ed466b410986b6311c0a28071073e335c0aa8d791c8212446bd8cd700e220fc6b9803f1a7606445ec8f1b1c9a01a46b18c91019212dc6bb81091afa09946b68e771dba35c436781c1028612541828d7506ca17540308df9054e35fa084cd63092235cc2ae803f092a35d41b2838707be3d1c08483ae873f0d6c623814500e21ed21adc1c700d605648de8d79092a0d6a1cec06902450d6e03581c702b235e425183651aea054c66b91bd01de03340a28069090235cc73980351f2a3d1a10ac40700ed08266b68d4d1ae20dec75c4129832e04a20e5cd7701060aba0c4c069024d04a60948cd6825b128468c40c596da34ea05ac49309160e72058c74322dd02560cb8e6f0fc501c606c80df1922311c0388f5d031235fc06f8c4701c6353406c8c9101ca35b406280b117b21b0c36286c70e9a1b4405a812d033635e40e58cd7042a35ec04a82091ae60fb46be858918920f2c1c28d7708120b2e21983f8841311ec6fb838d1b5e014c2ca85911f0a122c1044095988e016c017807d1aea39cc1b283e708f6014c15783f11afa35c46b580951ac61f6c76e84070326389c143d0411a7502562678569080e100413e8094842b311c0cd8d79005e14d410a8d751ce60f9c0298d7d0c42111420387db012a358c13e82810ad210046b542158336123c6bc419b87d60fbc1f28d731afa36bc6ba412d834e068c2628d7b1a3235e41f2812c816b038c6a680b50342068c69d8f8b1a3104b62508d748253064c69d80f1025902d60728d6d01b2324406f8c47031235fc0388129042a02d46bc86c90e0e038c6a68287080e18842228529033633ca143c0e52269085643c82810bae35aa094cd770e2635d46bb81891afe037c62380d9192203941378daf0c4216246b9839f2166156c00d40b581c6353426280c501ca35b406c8c9100e2072c66b86c90e0e02d410a81db032604a469d421581ca35b407183771a99072e36286d1050e3362038c0df188e016c06c8c91005e01f40718d4d01ca35b405a80b117b205140ac91bd02a614946bc8cd701de12542488d7506ca35ec0d381cb00e21b0c363873f055e0fc47a383cf1ae235ac6b98385060a0854029802a8397037c62380e31a9a05646bc91bd028a054c66b849501de39cc23d806915f5062606f8c4701b2324401780e3018a06240e58d7906b635ec24d8e73059601bc251c49123790b2e24d8d7508720d6c6bd80e51ada0a9c06f8c4700b60364648807d01c6353406286c305961b6c0d08d3a8937072c6bc835b07f7123c6bd435b839635e40c480e51ada0a9c2fb80df188e016c06c8c91005e01f40718d4d018a10ec0d38cf50e861b1c1ad8e731d56037c071849523790d6e6238f5f237a12541ad8d74839706246b980e51ada0a9c06f8c4700b60364648802f00fa038c6a680c507d61db436181cb1af610ec0d386da8397031407280df01b232440718d4d031235cc623802f07d61db40e586c50da235b405b82cb1a76064c51580911ad609f481a42cb8d8603946b682a701be311c02d80d9192201f40718d4d018a0b2c15786db1ae2) (ReplayFast.packedGroup 6 0x3462078c01b19ae00dc03e843700c214a400880eb035606540788d790a8235340648cf119fe3c94381827d053e1bf40c1818109c609cc20287dd1ad503c600d8cd701d610dc00887a109c637bc6b980efa2e2433479040bd80e202241fa8d7b0036335c008877d1a9a06f406881a71a76064427281dd1d2e45b2033d1731a31018e2729072804f006c66b801100e23ba41ba83371922078c13e841d03961c0200ed02500ed006e00e801b00c6094c0138d1901de00746b982f11af231ac62383eb02a1018e05e8d75004e3464077801d1ae60bc46bc801b0a5200445ec86c90e6a019c1ed8253093a31ac62383eb099a03c46be87cf00c503c600e82f1004e346400d80bd1aea094c24e84a101de2f643de830900ee1424034812302b6150a033c0bd1aea0074178801b072e3fb410940638f5209b2013c01d1ae6004403380f11a7604440138c47006a3cd4031402780360bc400e806701ea3fb41ce811101e6009c00a801f004a02f46ba8bd91be6322c872845b0a920412088c0f501e6009c05e8d75003a35cc1788d7917b20fa418b4067803a35cc1788d790036019c1f5811080cf04ac00e801b025234ec0ab80670223044462340679a9a00746b982f11af2006c294801100e201ac06281770d921c1c6788c91010a012c3d18b650242047c03388e1044d055e0948d3b05e235e400d852900223c3c37d8e1b0ede1b24264846702a2311c0b3839c82a3006c00880711ebe32443d18b650cf62352094cf7d18a235ec1788d79025600746b9801b0a5200446a68111188e05dc01a80c508fe1b2439a84c908ce04840c68a1700a201da088c04504a60622062c0350ed902f600d80bd003a094a05ec1111922031405e8d18818b0bc409580c500e2044464887a30bea0f3400d8bd91bfe12a2088c2f1079a006c29480110222346425485190a3e14e45b68d4d025234ea088c0c50036007404685090222179c21740c585e235e4008807116ca32440628d7702a23464635828682a303146bb843100e22d94648801d1ae610241788d7907ba00447a38ec50e8a138c70d8f0f0ee634ea062c07116ca32441e6801b0a5200440888d19018a0d9429c8d4d0252467c69d4129920e33c2088c2f11af200746b983dd003600446358c471ebe1b0c39f91711af614e40e191671a9a04a40e840c585e235e400e8d7307ba006c29480111e8e1d1470d87351e1e133469d807701e2044200ec01b003a142423e80691a2900761788d79002205746ba9151192208d46bb828702a205746ba82351aee10c48a88c9105e2006c294801102ae387c68c8d4d019200740c98f810952147c062415182ba35d411a8d7708624544648807d00c2014c1788d79003614a40088bd907ca0f8c6238d7d02ae3b4470f826304ca34640348d4d1ac635b40d18039050a33fc0c98d3b1b0605442038f2f0ce108d60ae8d7505e235e40388235188e0f9403882f1046a311c1c7841322a232440088f5f0d921cd41978467228d0cbe1788d79003614a400884c8846b0e3c2098def01163b448a390b91dca044c11a9186842701a47c8415d8426311c029807100f20574197848b00362f641e78911084a37fa109d15119220cbc1c6805305e200445ec806b1bee19cc2458475079e101c1dc833904fa148c13682830b1a0224109802a879f014c0388f0110a21122197c32f075b4544648432f871a03bc68c80f11a7606a407a80f301ce0bc46bc801b0a5200445ec812f0e4e386c38286c919e2353470f8c471ebe0fbc18bc7bd1af90bd60c984b685e3006c29a82f109ae1254488839c85e3006c1788d7309ae4544648847b00a6006c29a8d7b0a82353429d801111160bd409084131a7613e46bb819309ca229a178c01b0a82353429a807110ae311c06683651aea00441f0803500de1b0c39f8f46803b068c8ba801d0e0108366bf82a71ad9074669d84b30076006c294801107d605ac4fb8f5f080e35dc364870719e2353429c8e670cee46247538e21094d05ae7af80c71ed105a630b862b0c4235b46bf82a71d1d04460348c86817b03bc03488d480e70a7c0614063988e0044039401d8e7e1bcc1e7800d025d006e00e801b00c635340b480710a8a1132031c0710036215c62380bd022235cc00e816b07da39cc0318d7d0b82385426c8aa282d7006c008816b000e074426c80bc83a3160c451416b803602f400e84d90245045e03884070812448c89787571aed02f600d81111ae6007400884e11c1605ac0af8d4d188e34640668035017a01bc17886c30de6208c189811701320cba08bc0070132083205ec063003600747058d4d09c2057c68c81a302d6311c06681111ae600440388bd907da39cc6be848f0c4218ac22380b51af635fc6b680f308760a9c7358d3b03a2045c05e41d1988e033464388d503a23242184c309190d0bc601a80cd002201c403786c30d8a1bcc3848797001a0eb4203844682970d947a3406380e2113200dc1111ae600740088d791fbe130c00d8c47006a0fac178806900e6297c36186f30692052c0318990829700446a3813d1efa052a178c01d1fbe006c6bc806914be0d041a38ae512f20b6c8ad401b9af200747ef84c3022201c40ae844d0036145c801401b893601c400e81111fbe35e4261815d1c3e3534249844d0a1e01a452f801b169e128c8728a8305e2)) (q (ReplayFast.packedGroup 6 0x3cc443686f50df635ac384876f04021dfc6f584ca833b1d0472f819d1e4107f68ed8e1d22e107a60b08d790036335c008807117b20f2c03c8f1b093a01242b88e11090635cc261846911ee242c48184171c0107461f981eb0036335c01b8d79002201c45ec80c9034e065c2958f4303ba101c09587051ae61d0c8b881d11ae906a600d8cd71af22f6403881d1082635cc2348417080e0e541ed83cb002211740d48d7b19a207a422685291c021c2c6a641eb988e031c0e541e99af6006c66b8d791ae611a486a843d0d0a42ac261824d1d9602645898b4d07d614ac62381611a9906a6271801b19ae004425084f51a3234ec0d491d483a338840e8844883c701c45ec841903c338840c781d1888e178c1a841cb9aee01c40e5844717b20ef20e5cd790036335c62380310022072c2038419082632446b983eb033a05aa0e5c5291af2006c66b8c470062004403686c90e6a072c8098d728397006c6f78fdb0396042c2f184ed0a960f020e5c0711dc90576389806e8217311c0858d63002201c430b862b087a18846b68d7f019e0a9c75686cb0d6e3a3c1668c9104fa0282085c569003616d400d8cd717b2101c21384251922042c0cb8e011a99042e063801b19ae00c40088d368197006c66b80371afa042c62380c704da003406583ef080e35e40498f4102b9042e6be87cf0a5209f4046801b19ae004403880491da2042c1418269056a0744176837303de353469184070395074621e81cb995606261e08f2903f9042e768810b00d2012413e825f041635b41408d6b080215ac31684010ad601c477285d8821735f43e785290036335c00880710216097c6b682811ad6175c1608d77018602f40f48d711a9a0dd469181e1080e185c338410b8a5209f4046801b19ae0044038828304d213ec3128cdb1df207a41b984071a463532065c055001a0f9c1f78d751af20e3480040a580e2111c6b182851ada02945ec8e56814b2f640858444801b006c66b8037001a311c12f8d6d014a35fc1538619081902960068c4704be35b40658ed10f9e006c66b803700e20294367809101260a042038d6b088e175c16085291aee030c05e81e9041102960068c4704be1f3c0528189045e35b403881cb018621940dd81831a99072e1608ebf1ad50626038818903960f04212839e839701c40c48ed100363efa0c4c423088e141c1e040a5801a311c12f8d6d0196006c66b803700222f6469d80a504fa08bc04886d30dd61f9423383c108463eea052c73f001a311c5ec80a50217108c41d40a580d2082c76880550f9e16940388671039e111c2f58225068a0f0c276838d1aee45bc6ba400d8f9e169400d8cd7006e0044038806b018e05ac7af87a5080e1b0c36286c904fa1cfc72f87070d0e35b40068d3b01d61f9408584670606325405286bd0c4a0d3c225819f06e607ac0ed8d4c814b40dc6e2400d9ada09f402a87cf0036335c0088189014a35fc6e28f011aea2e641c2800d1006235a052c01100e2189415d834f089621941b98529014a35320c4cd6d04fa015400d8cd700221004103856b0ace062400d8cd701ce03a43198d190bb206ec35e41bd84c235f20d9c6d30e4e019e00d8cd700221254033415d8a8205746a6418d831a104c07081aba38635320c6c18d071e0f6c1e5801b00e22f6420991890aa2113c77284471ffa16d20c9c07d0036335c008807101d206bc73487e1053e1bd443286d118ba35320c6c41300e2474a0c4c3470215060e68c81818036335c0748197006e00443f186f51c36397c25f810a81e3006c66b80710832054464886d30daa1b4403e80c9032e1bac393870702ba11340c08d3b01e212540a541818192006c66b819702ba00443f284671e1e34640b2854481e3006c66b80f10922052e3f18d1881e335d4030801b19ae00440388d7b06ca069c36e87e1053e34640dd875681c335d403880f10296311c8b184471af603840b3cc6d1921052e0788d750036335c03580cd02421b0c364873f0e0e059c0cb8c9122c2454427a8d731ce6052a0b3c071088e057600885290a6a07740d38d7a8243006c8f68cd681e335d400d8cd7002234ec0758191034203c46238031019a057438287030d8e1bf40378183024239ca0aecd7501e2311c066801b19ae34ec0d08191002201c475981dc81e334ec0389163088e35ec0788f8d192104a600d8cd7032203ac0088d7902523c846238157825635ca0a8c01b19ae101c20c8c5d192104d603887570036335c37f8181026a35b427d82b9237504d600d8cd701d6068437f818309c601c43ab81351afe00440798d71057e05446ba8395202e154470a4151834201fc030843911b104d600882bb058e35b40798d7082570e3c0248c208253006c66b8111019a45a43748d7b1ae612846f78d7509c60f945e341118342006c66b80eb1a32044462380cd1caa1ba437f8d73030604862718dee8223071c00d84b302e6346466b80eb00223b446b98f2101eb3ccc37340f381a23b22070c52900e203cc6a685410366219414f80e1035e3e2468c40e19af201f4045801b00e203d406380cb188e35b435e84fb01c235fc6b88699026a35cc1c78def08263f6c6e283c881eb10dc0308e8918ce1d0c27191711bde35ca079c07d086e018400d8cd7002201c40d380c9032e3c940ee829f0e0a1d5c39381bb0fc2) (ReplayFast.packedGroup 6 0x9947688d7d1ae615741c491190efe1cf437840d39af601846ba805d025903166bd8059038e006c06480d1192235b404286bd0386259a052cd7b000635fc0068d71034a00946bb80830036335c03886dd0dc61b6c36886b70e0202046488085008602940c8809d1a7609f40df80c305763bac6b640a5834a00946bb80830db61c040088f2501e614a47bb8d6c8103069400d8cd70022065c66c80f303b609f46b6837319b5000e0068d71034a01646bc8d7b038e00946bb80830036335c00885f70566000c6b98081192200dc0648197014a02846238ed102e612846ba8061071634c47cf837f0e0203cc6b640a180b60282052c01b19ae020464880c9001a35c415981a500b235e46bd80251aee020c0528c4700b60f947448d751caa04b2052c0811922006c66b81970192000c6b9800d1ae20acc0d280591af235ec0e380251aee020c0088071009201e40b984a11aea01841f186dd1e4a35f4368852904c6029466c40a19c9e1db2040c0031ae635ec0388bd91db6109c3ce8dff088d000e0068d710566069402c8d79004a35dc041801b19ae0044234807d188e020400180611aea02540488c90812b10242294081804a35dc04180591af200346b881a5056601f4623801b19ae02041ee8d7501223244064840915261b72048c0591af6071c00d8a671c9902060128d77010601646bc800d1ae20694159807d188e006c66b8469074235ec04080c901a232446b6804304ca0a446be825f0a66358c2ba8487108502060128d7701060694159807d188e0e2400d8cd708d200fc7448737075601fe203840902cd01f602d83eb019a393c062400d80b235e46bd80251aee006c66b8071038a13a46b5800d1ae600fc234838900fa311c02d83eb019a031436186c50d8e1d3438483ab0812324404283f51afe020466a81a10346138c69d8f171a3101f600d8cd700b235e40068d7308d235ec0128d77002201c403e8d7f01a60fd464880870812114c0758d3a80fb006c66b800d1ae600fc6bd81c500e213a46b58059038e00946bb82ad00fa0f4404380851a761ad464887cd08121efa03ec0251aee35ac6b9801b19ae35b403e82631ac6080480486d70e3a32443aa8b33080e31b203ecd6d004a17dc6bc8d731afa0fa430c88470b3500366bd81c500e213a46b580591af2071c0128d77003600346238ed102e612846ba838b00fa35f43e783e307ea0f446bf8d6f0afa35b480386190bfd01f60e2807109d235ac13182651ac635b406882010036335c03887170dae185c7798c90801b35ec0e2807109d235ac02c8d79004a35dc041801b19ae0044066800d07ca066c6ba8d7f09420ab488d8d18801b033400d8cd7006235ec0e2807109d235ac02c8d790eda1b1436891511922065c0488a2b050635b400681bc80b301f46bd80251aee123c6ba843100c2020c00d8cd700e22f6429a8447089a101c04a8d7307be01fc6be862b0c4235b46bf80d1054e1b743688c5d00b2324204acd7b0a6a01c4223844d00fa123c6ba8423084e324404a883f02ca060a04acbd9188e0f9c7978d7c80fb01f46bd407f8346125a03ec48f1aea00946bb801b19ae12448b7810d1a310096012807d012a0fea03ec0a1192201f46a6801b19ae065c03f8d73007e009400880e1080e03c46238e7302d5025603e8d4d034e0284648801b19ae0324012801100e212540338d190dea0254368852902a2111a050c0a101f5043670e87e281f701f46a6802500e22f640f080e080fb009403e8c910832470a03ec07f004a006c03e816d0a823b9c8e180ad912e151203ec08d00fa01fc6b980250036335c0088071188e031c07d81951a7602b41ca848f092a21946bd8d19053e019c07481af1c3639a4364843b1d5235fc6248d7c815b311c03f8d73004a006c66b80111aea39cc0eb86c30e7e1bcc7a380ad06ca1f8424b40fb988e031c00d8cd700fe35cc01f80250022150407d8e73022e05aa07dc01b19ae01fc6b9803f004a470c24784071af606cc04940f591121bec3a48f4680ff0634012c025192201fc02180710832027a03fc07f1af600946488d7907e6311c0e580cf1ada10640f1828f1aea0f9400d8cd70022454403b8d7308d20fc48b8407f80fe009464880a18842107c1cf407f804a324403880a30036335c0508d73007e03d469d80eb00fe00946488d7900e209f407d8019008601342028c471ac6138c02d83eb178e35343b8829f04ee35ac10082750e321abc1c381e31ae903ee0128c9100e2027a050c025192201c45ec80a108363eea07ac02519222f6420c80f509e23eec65040f5804a458464840259af2006c66b8011006e00946a680c9032e07446bd80f51a7613d46f78d7308d2459c68c80e9021a114c2948407186219bc75a40f5804a35340e88d7b0036335c0cb8d7901d6068408881c301ea1bac88c81291ae61c0c6f786fd212503d63828134804b0fcc0f58d790036335c0088bd902ae04ac6b98469035207a468c80251a7603d43f24025a2620f2c0458025002a03ec4ab412b803604aa0abc01b02ae35d46bc82091a32006c66b80e900220f740fe819d1af6081c83e8e031afa10e43108d7e841335e400d8cd7002201c40b08079009235cc7e68854840f35d41c3801b19ae11a4030803700fa004403880e903fa35ec0dc819d20fa0f4c056857d0fc2)))) (q (q (q (ReplayFast.packedGroup 6 0x35d40018d4d004a35dc00d8cd70022007429485410a7214fc6bc8d7b007a01840b08c4701da0f94648916f22a21d146b98735202101860018d4d036a00946bb801b19ae00440a191211f963e0407c8d3b061a13941df403d8006353400e853900e200240da803d03e6417c00d8e3f0a8238f429f8cd71e563f2c57386770fae217c468834d06b224b41b08de506bd00f609e8008803b000c6a68009036a00946bb8d750716006c66b801100e2383c0fa8c4702c600c46bc80ed07ca32448b780a922a21d143848d730e6a45942348407003a132a004cd75004a35dc1c58431001201fc0128d771aea34640048073071610c41eb806f0036335c074806100063534041801100e2222478782031af634ec6b8808707ea15f46be82631ac600f41fc87510d5e080427e8d6a80e700946bb838b086209043a0406f9a3235d40128d770036335c0088c47006201cc037916e80e701cc00d8cd7188e002468c80e9004a35dc6ba838b086200441f38d7d00fa35ec444807f84821bd203ec0031a9a01c45ec800d21a2380a039c01b19ae311c68c80251aee35d4218801100e635ca004c01b19ae34640128d771aea10c40088407001235cc2048c9118da311c039ce73007e3d1c037c7450e92386c366885d0fc100262038d75000635340389151192200246238efd0952003629c8446801300946bb8011001203b46bc40098356000e039800d1ae6000c0128d770036335c0048c910812317436986d10e4e02440338d74801301cc037800d0006069c0128d770036335c0048d7500fa0ff404a872700fe39ca004c07300de00946bb800d1ae60e2400d8cd7007e000c21981a70106004424a80671a321bd470d805d01d21d3c05786b3001203346b68081188d02560378003034e00946bb807d01620ff2048c06f004a35dc0018433034e020c030807d0db901fe638814a80fb01cc0068d73004a35dc00184330036335c00880c9019a03446488c471ada31c41328d191afa03a41ef80f480e701bc0128d77001a35cc0018433034e020c00d8cd71af201f462380731a7601fc2718f17012101fe6bc80251aee000c0068d73010610cc0d3806f00fa311c1c485150eee1d3c03f83f680e703ac0c884e522321fa48b6406f814e006c66b800d1ae600fc0128d77002201bc68c8073188e025424a8d751ce6057204acc471ae6000c0e3801b19ae00446bc81790a5611a41f588f91d0623da039c06f1a32006c66b807301d63e2c69d407380de34640398d6d04be358c05580a7001a35cc00181a7004a35dc00d8cd7002201c404a8d6b05560ab41008d711afe27bc7a28f770e0e021c04285291902077204ac06f1a3201cc6b6829f001a35cc00180251aee006c66b8011011202546bf82b31ae207043cc8d75014203bc6bc8c71192209942048d7d18ba3e5c4a440a18036335c0cb8795192102560128d77000610cc00d8cd70d7a3ddc0dd85291a76064411f407380e20a9415082a71ae235ac6bf80891e8901be05580251aee00346b983890036335c01f80030866069c041801101d21f8c79886f50e9e01bc6238181192202046b682a100e635ac0138269051a09ea040c043004a35dc12f8d63040235ac821840707f101ce0128d7700e20a9415082a71ae235ac6bf80bd0a521132037ce1b0d920482013c62b0c420832006c095001a311c0138d3b0376021c066801b19ae00c40128d77000610cc0d38083002201c40398eaa80b30fbc1f38d79092a35d2013cc470036335c0128d7713b2000a006c00d004a35dc00184330036335c76881651af214ac01383571a75009e02480030a1e00945ec8087037603dc0138d75071a37dc1ed802b22ae12748878c7b0ed1009e0018ed102ca35e42958059001a00946bb8433034e020c008807100c20f8c6be826304ca358c6b680d1004e3c946b882a71e8a35fa02cc0591af2020469d8087012a06ec03787c1188d01be0128d770006006c66b801100e2016c01880cd00de1b0c0398b0a812b060c1d6408180b235e400180251aee006c66b84e5178e45b462386ff1da21c9c0b2814a80b3003400181a7002214ac02c81dd01920eb202cc7030da2454400d8cd70006069c006852b00b2311c6488cd918ba101c768804900361ffc4c480cb0312098c2e5823313210166018876d0dee33ca006c01b19ae065c1d64003838e00946bb801b19ae35ec02c8d79000610c421a8d751afe02040068c4700621db436186f30942052a006c1c71af601640128d77000610c46ba801b001a35cc25080918036335c6bc8469038e00946bb80111a3205cc0748e4d012a3242040cd79003601c40cd8c47001a35cc1f48d7d1892128400c817300f100365338ed08007000c6bf80591af202040cd8c47018a00346b881a51af6071c0128d770106006c03880911ae63b440b981c3094221b46ba8d6b055601841f186e31afa1adc13182651ac6325c6b64091800635fc02c8d790102066c6238d7b07ba35d40488c910942060a040c0031afe00346b881a500b235e46bd80251aee020c00d8cd700e202946238031019a1db405086c50d920a9415586d10e0e35b44368081037e324469d828b03221ba476d8d72814b000c6bf800d1ae201646bc8d7b038e00946bb801b19ae01c406280d3014a0a941558d6d10da097c0df81c31ac634ec0b980eb0322) (ReplayFast.packedGroup 6 0x17642fb807709e6127c8e482df053a393404f80d51fea01ec0be80a501020e94188408196d62d7c32f8b5c80ff17a452187c7063e23f434d407d80ee127c06b82ff05fa290c0158649091e44b42eb823b148627848ce88fd03ee01ec14e8e4d01b90066038864900d201f45e2801880fb01c417e82ff100e01a4015807d08ae01fc14c808103ee06e40b8852681033fd4505407f80e20bf417f802b100e192422b807d0bd219dc22a83710c660e342ec90bb1926025c23b8fa51c7a12b40fb81410a4e18143078b6308e216bc2e7809502aa357203ec07100fa0c740408807190601a41918a0a80fb0204641807105fa0bfc015807f0c9201a42f4867708aa194c49884b100fa13441c6839523b21e0c2ec85df051200a48e480ad015e16941778f6309e6127c43990910b560e0457940af90e6188406f8555012902b67db88730afd020603882fd05fe00ac03f8807224501c604080ad100e18d40bd80690cee025c281807101fe08b42ab854b0ab200ac74088ad14f1025e3298fba81030204056817b0bd219dc22a86531486025c43880ff01623f5c0384097810213440578097015a201c31a854b02f601a42f484550f3602f40fb807700f60314726829d04ca0b7c1da40c58aae01dc03d8e1501ba040a05ec653016311dc7dd4081815a201c31a85570a96156403485e90cee11543298fcd1e6e020409f80b1148600ac0279103088902c63988e81115a112a040c0810c6902be31a813d09a6020204bc0ad100e19dc22a8097027a20cc7e484d3233a2a3204bc17b0c6a152c05688c3012e02bc16d8abf1e26393413886410b9d02be09f86770ada0be412b884d0b5e11c46938c590292025204bc6350aae025c16d8e810f3d025e05685e90cee11543298a4310e20b6c55f8097009e0ea424240ad80d2282c33b80690c6a15642ab80af05b611543298e810f2202b2057c635027e020432984791f7502b62f48e8120ee1ea4273811e80f703f406d403d80f600f2043c651067a159c41240858f9e021404480871a8a34d440e40ab973e1a52054c0b708990276786809c807700ec17a40a7876e07ea052cd13188205246624025810a23540128b6481430bbc33e409580d208da01ec8dd0079024608c811308ae17841794083836e0bda040c551044101fe2fa8248801b038c006407d8ce60cca039c1ff048901c60c591e480df13547024067845e10b411940638a823b9a030c069142901764fc875f1401016660f83e11829010e468809920d100fe474893a807b01a43084029a0be282a010c0210ca2164a010c54b2006152c6df854b0ad200a428c895b08ba0082014c5690a9614842b7827a804f057c084402587760b92010c50109ee17ac85a84131fc5007600f80c280370d8c13c9070803300840448013011608f42f485de802300a400c823c801f01a43238a4c801305142598fdf0985000e0078c470012000c6a680251aee020c00d8cd7002201c400e8d73007a35ec219803f07da0fac6be8d79092a150468c844d01d206bc013862b1cd2033c6b6403f807a35ec00d8cd7001e311c0188009002200fc5678066807f00746b9800f0012000c6a680251aee006c66b801100e235e47e6846911ee05d4252803f080e10246488447080e137c589841500ed00fe008801b003a3f3466b8d731af211a447b800f02ea04e456580251aee00f46bd84330712311c01883ab0e661d341fb902309c61cbc69d403d803a35cc0078c470012006c66b80110942123c24c81751af2120c23483eb11ed007601e800f00e20074223810b089100765ec80710012213c648803d0006353400d8407084a00fc68c8495003a39d40218e010899010e00783ae807f01c4004884f192200946bb803d1b5e35fc21a803f00fa35ea01fc00f188e031c00d8cd7006200440d781930fc234ec37a81950f5500f60078c470012000c6a680251aee006c66b80711afa00f468c884f1922031c01f83ef1af2123c8e18d7b080e10cc0d7806703261bd469d86fd00c500fe00d8cd701d235f43e7800f188e00447af86c30de604bc10181af1ae235ec1e8826e807b00246fb8d7d0f9e0e3400d8cd7001e311c01880031a9a00946bb8083002201c40da84a1092a016476b8d7b0d1a0a7c219803d1ae206c401f86bd1ada033c755403f9ae235ec00483db1afe440435586990a923e8c59b80990a9900f66be87cf001e000c1ad8d4c801f000c6a6801b001e15040b68efd238602b477f400f8012000c6a6801b17b2003c6fb80491da20e343398161003a0f0c75884250a2e16fc6be859d0a9e1f3c22d89330372198c701401da1aa201c388400f9af2000c6a680250036335c0088d7308d2003c68c81611c1e39347418f811922229478b81951a75003e6bc8d73000635345ec801d04c6358c0078c91008632fc196400f8036335c074805d004a35dc1c4803f000635340418061001e1ab435b86f5007901860128d770712102400d8cd708d200fc03783b101d2000c6a680110436043c37380610ddd01be00d8cd70006353439d873300c31adc379803da3b635ec0b48e02803b006c66b8d791ae611a40128d77071200fc0018d4d002201c46be868d07d20074648840907561ccc39c86f30dda476c3f28d7b1a76003470185ed09de10ba00ecc6d00d2460c58982ef1ec6026461c40098012)) (q (ReplayFast.packedGroup 6 0x2dc2008c65500e100160028b7717fe01540088257181246bc0584011800a2ffc5bb805b00862fb406786510ca6195400182a304de39d426780d5010a38ac60084070826032c1f28011180600bc602827d086239ec19c87c5178207240e68cf6800b2ddc0028c0907da0212002cb77006a02f406d86510c9e095c00180d5010a173c1f58c050aee2ddc0218bed019e302c31c863f091e12543518c0705922e9421d81af000a027c1548bfd017207c45f340db80860e0c0718b77010a11341f5833481ab194431d86390c9e444a05ec0bd16ee3004069c3e1010902f602186510c9e0344137859701790346328864f0805032e5ff84271715016603580ad00b103161f783eb1829030601a8033179d02b6056881116f502b61ef83e716f1023e5ca8b8f07ce2dba021c6390c7e010c0608327018a0304056863b0c72023c5bb80bb04ca167a047c043011e0de4062813d018202b431d863901a21254065859e81a32f0460281590129032e047804306b203140a080c1015a18ec24a8fc50c46034a062c0c1008618e431f832a8183010c12780ac8173032c5d240b1980202861f380848087023c16a80a1011e02e402180b11b71010e34886510c9e194c34786550246010a050c2e7011f195404782df1391023e06a80ad0ca2193c0508a370182034412d80e5018a3dcc309808e81a3028405680c1146e18ec31c80e50d7a447417640a181aa1a44328864f0ca61a3c32a80a106ce23f40db81c101b603746048bc1174a00f40a380d081bb028406a836711fa1f4453c40db814203541b388fd038206dc13280db0caa2e945bb8bc1029a230206dc7d11b71028616882dd015a036c89489b70f9e02841308c0881b7035406bc6510c9e023a06ac0d5028202b431f82c881ab18e431f80d505720adc19340d581aa02b4348863f0ca61a3c32a85c3049e43941748013003e1f3c8d281270a090356056824f01a71a4432886530d1e039406282510891031631d86390d7a0e6a056c6510c9e02b42e780c481a3048c05540cb96ee05345e040c5815a194432780bd8b5e3022058c69109ae2562056c0b104ca0b7c328865505ce02b44af8c088087010c05540ad815a0b9c32784f305be000c604857b19b6302a05dc65318d6125404440b18c5602b416f80850ca2194c32a826d18122ddc00883ed07ce38547158d9c815f014c75840ad84b2096c0428b7718120fb41f38bff1bee3002050c68f148628da047c4db17f902160348774801f12ec007406780520b4a023ccbb052a31d2014c029008b019c2a94029805201a4022809903d901160b8907f19620d740228f770109011602391930089011e33c85cf05ce2264022c099022900ae35284410c8500a6034919d0055006e310801a803b0074014888305de3a6c0348019138d00a600e8019005201a4231402985de1a04260801d0032114200ec2ef0d0200a400e80690be100a6022851d00d200a2007c4c1001d011600e80a10cb60bbc74d804715ee0d040224047803a0bbc3408e9b015e011c185404585de01a4682401d8142196c00e8045027a023c058806906ba457c0b880ad068e209a058c01d015d023e00e82ef0d023a6c33c919d169d011600e82ef0d023a6c33c811b00d204741a3919d117500761778e9b20fe1a0418582ef0d0212cc050865703de04f46428d47008a02c4047825504b23dbc06f81e7003a049a058cd8b026d02be17786811d362c9a056c2ef052e1a02052c63b0ca22ec202ec05d1685028e02e903e813f0174506409780ba3aaa048c05d0f5902260448c04811f0b0c15b837a81170e94175408980be2e7a01bc153032e00dc0d386f906863a8203ece1501be091a03cca47129a023c4ea405d80d21fba010c81900f9005e0a280890116173421e8443002e3f4485784fd08c9005e0448021001604143338353028a022c2f182e70c4210f4221809104c63b4403c87b500ee00542798017238600347778e831b76092a00bc079002e01dc3da80a3020a0dec71685dd04560fcc3368043061e0172048c2e70bc6199c0448021028a022c1a98621087a024413381cf10f6470c7dc40918016376c2ed863b0ab246dc235837a8117002c33382e70816218c29e84430c0e01e414d8268811305140458ce1028a0222045c5e305ce1a441c1837d036e2aca044cfe70103194c27084c3180901fe1ac846c80fb022404580bb1aa101ee2f782e3069642ba038cf07013213aa015c09908e5009684d8094803301ec03882ff00d2006417e8025011600ac1ca90bb023d009600c8653004a11f47dd402580f601c417e82ff0bd219242ef80890bb201a400c807d0cee094c03f84d3190602443fd8c93004a04f4180887302ed009603f85e900e219242ef808900f60bf417f802b0cee00640488c83225a0f6412985d900d201f404091c91bf600947ac407f80f601c417f8069023e006203ec5e900fa177c044802b077641da03ec08b03bd01ee00c85e90ca60144025884100f6142c1ff407b918601a400c80510745006600c822d00321154034879b00ee0844170401980e20bf417f85e9003201ec32486330bb2201c2f48f77161901ee03882fd05fe17a400c8a430056289c2f2880708aa194c7eb83310532134403e85e909660bf417f8a430056192403f839507b212542ec807b01031814222407b8bd2) (ReplayFast.packedGroup 6 0x345ff83e9180a1584247816d02ca037c0558c0717822e9422387e3080e1bd43a786d118ba2e2c20c8c0307120b2a006c0050ca2194c8da4009800a037c004804317da19443278449001a098c06885cf179a300412e857700062a145908b8b01961c540c783870e9231fc601400d8ca619443478691000a037c004844904a2101c04285290c7618e43278c090b5e00345ff80cb00923b448d781451802167c1f182c5180a030c2b08063033e02ac2378bc0801b193c0048651181216bc00280df010a010c1ef83e9180230142cb84d721f50026328864f0ca6188421e808518120f045ff860303a90016004801b010a2ddc1f58a710009002600d84b30ca6193c004808516ee0f9402084c3005600340bb402b803602145bb83ef0c7212cc329863d00120f9402084ad00e2017c1f5804300562e845ce84271bee39d48bb857701622a52015c01b010a2ddc00483e500820fac31c84b30ca6193c31e84ad0caa297c1a38979005646ca020c4a1180100ae021868f0096375a00dcb770012006c2478c0480370214004850f0ca2193c329801b078202b4029802b029e14d467c81e48057194432989c28037021400d80d5010a014c02c865300120014021864f17de303c29a80cf0c42138460b8491028a0a9c21c8ba71cd62ecc5d3804317de00143108c17054e05140048617005601045e782cf01220dcc6638bc28057010c5f780050c42305c1538145019e002430b86530caa00ac5c6804d1d2a09f41668d830e462e843638bdc8057101c34886510d1e19540468339085e09f461884f506d608e200dc4070012010c328864f0ca6195400d8c1b17e214d421384e1171e051419c827d050a20845e8401b800a10f432786530ca21a3c34882511db202141f3801b09c205140048491000a010c2208413084e0154015862d17f2023c5d68c2507ea00bc2188c0d054a06b404b402b884e015420980050882002432786530ca21a3c34882511db202141f3801b09c2051424886390caa188402d802b195e2ef44db82c3207a0a7c0398cc7116610c454e8459012e1b0c18a8d090e7e412a02dc0090c9e194c27084910ca23b6432a805b1bea22cc0b7407380862fcc6138bab176e0a9c21c8e6a80b7104c32986511db21a4431e81868037002400286910c7218f4614843d0826006c25681871cb1006e00286211856002431c864f00ce00ac00d86a52352170c5ef858109e5014e18c80b2801300245e08c07013e2ddc00286510ca60214029805b087a0f045ff83e1092a300202dc085034e010c5f680cf00b61a44328864f0ca61a3c040815f092a04ec4df80ab18020f845ff83c10826101c065882d1806317414f90470d9d014e042800916ee1a44328864f0ca630142a183eb07ca02045ff8c01015e05e2004c00516ee027c029804317da194432986b1180a02141f583e507de2ffc6008071078239d4203843d01962f3400482ae80a7010c1c186510c9e194c0428053010210f42a083c100e63012029c04307061a44347805302c602ac02f8c04813f18e431e84ab010a2ddc04f83ed006a001460380430c9e194c5d28bed181206bc3108c0b054e10ec05b8145112a02e205bc04317da033c04b409f817e2ddc02186910ca2194c3478ba517da2ffc448838d078238ac5c58ab5080e2f3405582850a2501ce1f58bfe80a7010c0ad8382800b00142d280dc801f194432785af049e0042002c0c7000a010c328864f010a02dc07085cf0aee014c5ba8b7f16e2003c5bc83dd16f616242c78b8516e62c84542870d16de1d3c06c818f089203145be400f96e22dfc0218b75010a1a44328864f0ca61a3c1e08427080e094414e8b6f001e0a143ed843f0eca1b4c257870f01862c841618b7280a7001405b8085018201cc5e983eb179e46bc02989a880e719443278005016e038402185cf0aee03042c7858900e6027c8d7889100a6017c0588b9c813f021405b86510c9e001407085cf0aee03042c4858f00e60fac31d868f017a027c0c785d880e7010c5fa8c2b17be01cc542870d17221d3c06c818f112211246118c11018b101c59940c1810a03040628c0481c32e0c5eb8c2900e2031205bc005008619443278d0f01c6038405b850f018e2ddc0318005008603941c18267179a2f045f6859918162eec1618033019a069c15383b3175202e404b40e580862fe45eb8bc9213230bc24a82a7087602445d640e381c2031c002804305f63c8a070c0b70a1e001402186510c72193c351827105f6173a05bc0c716ee001432786530caa038c05b80e100ce0394121853509c2113476a89f313cd039604280430ca218e43278653185a2f543518bf70b9e03442c58577183a2f841f08a85182621ac5c940b7818e001402186510c9e02dc15f82c3089a09ac29a85cf17aa2fdc5f08be90aee09fa071c005008609c45dd826681c3018c0218383180e07141b740c7818e0376002804304e1036e327865309c214d405f40d587c23002063c0050086099c5dd804306fa193c3288010818b021402186510c9e194c34783eb07ca303c5f883c1084e101c14e8b8f050a0ce40a2876481832dc45e883e517a502f60218b7507d62fba058cb9b150a31d204fcbdb150a2e32007c0850ca6003c10e40718d221a3c04280c5235e014c02f850480ab010c06780c7171101060608b790082))) (q (q (ReplayFast.packedGroup 6 0x1842008c0110a8e066405f84b300d201c452b800d0abe1e347d9404580ea01dc0338085008a001c06085a5068202fc259806900c229ac5318611012229440068fd90f0200ec298404580ea01dc022408580ea01dc03487c300e201a403a807700ce275c034867f018216940348145017e12cc006834100c203542988fd90f0101d603b806700d202dc06780c500e2002c05f80bd096601a40568075013e025c04c8107010901d60348071017e02f403a80a30676023a03ac00b00d2003403a80d7014901d60058069017e12cc083808500e902b600580ad015e02c400680d78f2602a42fb80d681c702fc0348071017a01d2070cda51b3a0284627403b807600347ec837720a501e603c814281bf02041c8405b889a29e42e3403f80b600fa00ccce1003101be037801881bb016c0e940db840a0062053c05b014e006206bc05b0a36006206ac05b07a903468468018819f38ec00c40cb80b622aa064d1bf0031031e2e28018818b016c4ed40c380b607ea060d0b7003102fe7ef8018817b136400c40bb89aa006205cc66b003102de3348018816b016c1b640b380b607da058c05b11d502be02d88ee815b016c47940ab80b6288a052c05b1449028e02d8a20813f016c514409d80b623b204cc05b15f1025e02d8af48123137400c408f80b62aa2046c00d238d010e24091ad00321a0c2b280428117355461f80d31aa501d602d88cf00e9016e00c808b1fbe1504773801900e23f7c2a2816d00b5022e0348ff5124d02266b38d6501a63112042c00d126902062e5801880ff423c00c407ba14a118407b84b080f307e400c40779972006202dc01920a2006465c85cd10c50026004805a80eb01a40fb841102463302010c01900ee0f02004c40f01a601d2002c009081e016c06980051b5236b464e80211a81001661f80d3000a355203bc205088901d66d68d4109ca36a2039c05f19c50066034801880e301a4108801880cf01a4645801880cb369c0698db0803b00741e2405f9866034c6724053805201c2022c0690f8500ee25a8084801313fc004402988ba0022010c0c9007500762ad82d6802f143c288800e800341440004007a3a200060348001003a001c21e82e30bde001c221898d1fa213f48574007800e00a40108fa51fea06dc76a8017103217bc00d8231156220b403d850d0eb622f2014ced51f4a20642f7845f0462006a010ced51f4a206403f40178bde3fd400d897110e5001e0038017012900060008f06803b000416c401980020b82008c5ab010900060228069000211ca007c7a70011000604c80010032154a000c0010131002e0348d2e8003021400e87b105de0004034807704322e1c045833b13e100060078553045a026410b8219010a0264177801d0f62002c5c383a707420c1c080833b069234b43fc8000801f002c4ae855300be02640088019001d00462a982db1dda09dc2fa809913e600a401081e70185003e0058303001e0cec008400f8016003c1a4806706820192007c00b067634a404c801d0f621d8c2a985f5001d00460088094801701a450580690aa6026417780291f4a0d34005805300c20024721817e80e313dc004405f8bea142400d405b9b46367c2728d3e800b001405a4059800a0ef202ac0050609014e00287fc809b0014398404b800a3cfa024c0052211010e002910680830014107403d800a0a4a00dc0050d2900465088963020e24e2007d1a7001200146e7400d874e0212004c06900120cec7aa400992ca0d245094005810a003c0048005008619443298c0b17da0a9c0068c0107c60f746048bff0036098c1e08617179a101c73e80ca801b001406f8011010a003c0068bff07d230241318bcd000a003c1f48c0904ba000c0ff81450966002431d86390d1e18f405d8ba5095604cc5fe81c509d2176a008c00f0966001440a8088801f002400280430d1e003c008862d04c630140b2825d1816000c24a80410b023002008c00f000a194432780110b9e09741318577008205946024011801e002400286910ca2193c329868f0caa30140b284e11cfe125484c85af185e15841af8504801f30140078009000a010c34780110c5a00e606f8bfa8023004400780050c7e006c30b826322c6036c0b6825d00ea3ee4872803d0092106401c8bcc8093194c32883c7000a1a3c348825104c600243478691085e010c00280df013a01241b480d6809332bc15f89b6807b002460c401b8012006a008c48f001f00f400880050096010c1c1800900861a3c31686510c7618e43278c090b5e003c2ce403d8012010c34780110c5a001434886510c9e30146048ba50ac2018c01e80ab028e2f02008c0050092004403e80be80230014008804b82da3012008c04307060014328864f0c7e18e412e832b002100e63478043053a012c01c8b8a8097010c5f640398012010c01c82a705622f9201cc2850072193c32a8e7d200a101c10a834900f101262bb800504c60024021825d008201d46028bcd18162e946038bed0006383421d81af01462f02020c005008639345e68bed00062a145c5401b800a18e4327825d01490026004800500363024015c0df1931006e004864f0102021400286910ca2194c347801b18020f8c1ef8c0517fe158477e8165078202ac5e08ba5080e032c3f18f9318b9006e004864f0102021400286910d1e) (ReplayFast.packedGroup 5 0x2e4067802f006a00cc018802d017e02f40388069088a00742138a9d191e330c83780872359007603580bf017a01c403480e100e6022403a808120de0af401e8046803701ac05f80bd00e201a400d80a1003a00dc0a98021024601ca010c079017e01c400480690042104c21180430922050409f802700a6339c67590a518c5010e03580bf017a01a484d8043013500de03c806b017e02f40388009017201a40458d5d0042104c21180431aae426c24881411ab6014c272807b1a65007605f801b00f20284069806b017a01c400480b900d2033c22280a90c2a00dc03686c30d8a1bcc368801d00be01140458d5f004e0d7c6604045801202fc00d80d3014201e405c80cf088a00dc03686c50da21b0c379801d00be12440548615008a01946d181a700ba29e46c74045801202fc00d80d3014201e405c80bd019e111401b806d0d8a1b4436186f3003a017c248840700d218440228349012501162228413084e1d340548615080e327c022878680bf101c05f80bd00d234446938d1f0086109c6568c5d18f900de0358aa5019a109c045401d80d602fc05e807100120c4c0348b97104604c40458cc101ce2bea00dc009062602fc00d84911a4201e46aa80cd10460534732401b8036002477880db088a330c06f401b80123bc46d6806b017e02f4038806900f2355403e8d9d003a01d46f0801b00e5007605f806b017a01c403480370246017a00dcd9d006e054c03a801b003901f603c8d55017e02f40388069235a0f042138ce5006e327203cc0bf017a002404180c280eb326c0698c9c808b0ecc22680d9194900e613180d0803710a4215801a802b002412e80d0802302cc034886f0071002600c80bf002e004405e91210922125405d8071002a01140a18ed9088a003c02c8008808b02fc05d8db8802b004405f8165017636e46f8801500f100a6773808a8023004400bc08100fd004605f80bd00e2002c00b80b7019e004403b8029013a02c404680ae805301a4464801780ce0184022801700ce004405b80cf00e201dc05f84b300d20764014852f0f021d8c03e833f151e2a6403a8a0480fb02fc25980691522281c54d8075801a42a2022c01700ce01c40088077017e12cc3308355008a0764014869e808b019c030401780ce0184038800b00ce004405b80cf00ee005c0838029017e12cc03480e30166048c19f803981ba3302014c069016e143c28880b300523b8403e84b0802f02fc2598069015611140528017067d004603880670022030400380bf00d200ac77380bd0246426c05f80bd012900ae003803900563c52008c0750682011403a8067017e01a45348011017a)) (q (ReplayFast.packedGroup 4 0x330c001800506420092002c0010182002405c80bf1f56124424482570652010402b82ff18de1822001c0010012000c064832480070004037800905f2001c00780111986113406c8a790052071c006810101821694034800320821ad44678061001600fc1a1803b1172032c2f982290539000e000806f000e111402c80bf000201bc00482f90006001c0078011089a036401481c7018244b425e904122b212440024011801e003408080bf000212540538024801f02fc000806f00560302006c0bf000201bc060802b017e0004037800700120e740398d01091e00340248ceb1f560e546739041088a318c007400d8002030405f8e150b12123c78a400180ce0002001c009017e1234653400180ee002400180390032000405f80bd00e201a4008800d1865004605f80bd0012000c03880691f064084028801f009204fc23086970f12006c7e981c50169000e00480d1017e02f403880690246000a006c35f030a316a001c001000630cc04080bf017a01c400640038012034405f80bd00e201a4004801505f204940018e4d04ca020400e800d801a004200ec0090626337c63a821f19a5003600c80e3017e02f4038806920d20d7c3c9800d0015006e1cc8e1480030024000801b017e38540388069017a3e0c24a806b00c6009200dc01b0012) (ReplayFast.packedGroup 3 0x101820204001800d000e0004004800b04ce0c8406440038002002405c8007000601c476c8829000a02fc026831d09223eaa006c007000601c40008009017e088c064839300a9002e00080090172001c4f18069000a23f44934007800201bc003800d00b6002c00080030012031c6fb80b9001a0cac44686a100e20f0460c8e2a801b000c038800901720004005831b0096013c060825704b631bc2a9400b8002002406080b91f560c945378257000601c41e08005000226dc4f98552800b000c0098023002e01c41e34003817e02f4038800100de001c004800d0202003c0088029038e111453c844d01b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26924 : (runProg 6 (evenMask 217) (s26924,get4 s26924 0) p26924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h103 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4081 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1905 117),(R (R Z6542 u28 28) u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4584,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5443 u100 100),Z1079,Z1079⟩,⟨Z2185,Z6919,Z2185,Z2185⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z440,(R Z4848 u100 100),Z440,Z440⟩,⟨(R Z1282 u93 93),(R Z5657 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2377 126),Z7160,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨Z620,(R Z4990 u78 78),Z620,Z620⟩,⟨(R (R Z1656 u94 94) u128 128),Z6018,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2632,Z7605,Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4208 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5346,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1960,Z6650,Z1960,Z1960⟩,(R u104 Z2910 104)⟩,⟨⟨Z296,(R Z4738 u78 78),Z296,Z296⟩,⟨(R u7 Z1132 7),Z5508,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2233 107),(R (R Z6997 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3257⟩,⟨⟨(R Z488 u78 78),Z4892,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R Z5687 u100 100),Z1384,Z1384⟩,⟨(R u107 Z2439 107),(R (R Z7250 u28 28) u92 92),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3546⟩,⟨⟨(R u7 Z707 7),(R Z5011 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨Z2664,(R (R Z7744 u28 28) u92 92),Z2664,Z2664⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4308,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,Z5366,Z928,Z928⟩,⟨(R u104 Z2072 104),Z6785,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z330 71),Z4786,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5531 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R (R Z7072 u28 28) u92 92),Z2259,Z2259⟩,Z3341⟩,⟨⟨(R u107 Z538 107),(R Z4942 u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5732,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2498 104),(R (R Z7355 u28 28) u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R Z5050 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),(R (R Z6310 u28 28) u92 92),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2697,Z7774,Z2697,Z2697⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4448,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1009 84),Z5402,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6860,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z368 71),(R Z4819 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5595 u100 100),Z1222,Z1222⟩,⟨(R Z2294 u100 100),(R (R Z7128 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3386⟩,⟨⟨Z577,(R (R Z4968 u78 78) u93 93),Z577,Z577⟩,⟨Z1589,Z5842,Z1589,Z1589⟩,⟨(R (R Z2582 u54 54) u58 58),Z7464,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3707⟩,⟨⟨Z782,(R Z5234 u93 93),Z782,Z782⟩,⟨Z1822,Z6438,Z1822,Z1822⟩,(R (R u117 Z2771 117) u125 125),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5326,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R Z6562 u28 28) u92 92),Z1931,Z1931⟩,Z2856⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4662,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5451 u100 100),Z1103,Z1103⟩,⟨(R u107 Z2216 107),(R (R Z6936 u28 28) u92 92),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨Z1322,(R Z5664 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z7175,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩,⟨⟨(R Z647 u78 78),(R (R Z4995 u78 78) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z6058,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R (R Z7648 u28 28) u92 92),Z2645,Z2645⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5351,Z897,Z897⟩,⟨(R u104 Z1965 104),Z6694,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u7 Z306 7),(R Z4744 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5515 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2237 107),Z7012,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z492 u78 78),(R (R Z4923 u78 78) u93 93),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1390 u92 92),(R Z5693 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z7265,Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u7 Z716 7),(R Z5016 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨Z2668,(R (R Z7748 u28 28) u92 92),Z2668,Z2668⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4372 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z5372,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6814,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z336 7),Z4792,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5549 u93 93),Z1182,Z1182⟩,⟨(R Z2264 u43 43),Z7078,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3355⟩,⟨⟨Z548,(R Z4947 u78 78),Z548,Z548⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5769,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),Z7373,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z759,Z5195,Z759,Z759⟩,⟨Z1763,Z6342,Z1763,Z1763⟩,⟨(R u84 Z2705 84),Z7806,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5407,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2151,Z6867,Z2151,Z2151⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u1 Z389 1),Z4828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5616,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7133 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z585,(R (R Z4973 u78 78) u93 93),Z585,Z585⟩,⟨(R Z1601 u93 93),Z5860,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2602,(R (R Z7529 u28 28) u92 92),Z2602,Z2602⟩,Z3713⟩,⟨⟨Z791,(R Z5247 u100 100),Z791,Z791⟩,⟨Z1832,Z6482,Z1832,Z1832⟩,(R u126 (R u117 Z2807 117) 126),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5330 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6614,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u117 Z2866 117)⟩,⟨⟨Z268,Z4684,Z268,Z268⟩,⟨Z1118,Z5470,Z1118,Z1118⟩,⟨(R u107 Z2222 107),(R (R Z6961 u28 28) u92 92),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z469,Z4866,Z469,Z469⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5669 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2404,(R (R Z7192 u28 28) u92 92),Z2404,Z2404⟩,Z3503⟩,⟨⟨Z653,(R (R Z5000 u78 78) u100 100),Z653,Z653⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R (R Z7690 u28 28) u92 92),Z2651,Z2651⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4260 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z5356 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1990 7),(R (R Z6721 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),(R Z4749 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2241 107),Z7049,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨(R Z517 u43 43),(R Z4927 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u30 Z1453 30),(R Z5699 u100 100),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7294,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5029 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1737,(R (R Z6254 u28 28) u92 92),Z1737,Z1737⟩,⟨Z2674,(R (R Z7753 u28 28) u92 92),Z2674,Z2674⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5377,Z969,Z969⟩,⟨(R u57 Z2089 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z342 7),Z4797,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5579 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2271 107),Z7084,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3373⟩,⟨⟨Z555,(R (R Z4952 u78 78) u93 93),Z555,Z555⟩,⟨Z1557,Z5774,Z1557,Z1557⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7444 u28 28) u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩,⟨⟨Z770,Z5201,Z770,Z770⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R u117 Z2749 117),Z7815,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4494 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5415,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6880,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z418 65),Z4836,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5636,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,Z7146,Z2330,Z2330⟩,Z3420⟩,⟨⟨Z594,(R (R Z4979 u78 78) u100 100),Z594,Z594⟩,⟨(R Z1605 u93 93),Z5974,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2610,(R (R Z7588 u28 28) u92 92),Z2610,Z2610⟩,Z3733⟩,⟨⟨Z804,(R Z5252 u100 100),Z804,Z804⟩,⟨(R Z1839 u40 40),Z6506,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z2815 126),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5337 u93 93),Z864,Z864⟩,⟨(R u104 Z1954 104),Z6630,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2885⟩,⟨⟨Z289,Z4724,Z289,Z289⟩,⟨(R Z1126 u94 94),Z5494,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z6992 u28 28) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3231⟩,⟨⟨Z481,Z4886,Z481,Z481⟩,⟨(R Z1364 u28 28),(R Z5681 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),(R (R Z7217 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3521⟩,⟨⟨(R u30 Z664 30),(R Z5005 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1701 65),Z6114,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R (R Z7737 u28 28) u92 92),Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4284,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z5361 u100 100),Z908,Z908⟩,⟨(R u7 Z1996 7),(R (R Z6754 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z324 71),Z4774,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5526 u93 93) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,Z7059,Z2255,Z2255⟩,Z3333⟩,⟨⟨(R u107 Z523 107),(R (R Z4938 u78 78) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5710,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u104 Z2489 104),Z7306,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3637⟩,⟨⟨(R u71 Z740 71),(R Z5040 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z6286,Z1755,Z1755⟩,⟨Z2683,(R (R Z7764 u28 28) u92 92),Z2683,Z2683⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R Z4416 u93 93),Z88,Z88⟩,⟨(R u84 Z1002 84),Z5390,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2117 121),(R (R Z6846 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4812,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1217,(R Z5590 u100 100),Z1217,Z1217⟩,⟨(R u107 Z2278 107),Z7099,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3380⟩,⟨⟨Z564,(R Z4963 u78 78),Z564,Z564⟩,⟨Z1584,Z5786,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7449 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨Z777,(R Z5222 u93 93),Z777,Z777⟩,⟨(R u107 Z1805 107),(R (R Z6410 u28 28) u92 92),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7830,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4560,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u117 Z1056 117),(R Z5429 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2175,Z6894,Z2175,Z2175⟩,Z3071⟩,⟨⟨(R u65 Z427 65),(R Z4842 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5651,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u125 125),Z7151,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3427⟩,⟨⟨(R Z598 u92 92),(R Z4985 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨Z2619,(R (R Z7593 u28 28) u92 92),Z2619,Z2619⟩,Z3754⟩,⟨⟨(R Z808 u78 78),Z5266,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1894 u53 53),Z6526,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2830,(R (R Z4068 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4082 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5313 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1914 117),(R (R Z6546 u28 28) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5444 u100 100),Z1082,Z1082⟩,⟨Z2186,(R (R Z6922 u28 28) u92 92),Z2186,Z2186⟩,Z3105⟩,⟨⟨Z452,Z4849,Z452,Z452⟩,⟨Z1288,(R Z5658 u100 100),Z1288,Z1288⟩,⟨(R u126 Z2380 126),Z7167,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩,⟨⟨Z621,(R (R Z4991 u78 78) u100 100),Z621,Z621⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6022,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2633,Z7608,Z2633,Z2633⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5347,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1961 104),Z6658,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2911⟩,⟨⟨(R Z297 u78 78),(R (R Z4739 u78 78) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2234 107),(R (R Z6999 u28 28) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z489 u78 78),Z4901,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1386,(R Z5688 u100 100),Z1386,Z1386⟩,⟨Z2443,(R (R Z7253 u28 28) u92 92),Z2443,Z2443⟩,Z3547⟩,⟨⟨(R u7 Z710 7),(R Z5013 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z6162,Z1723,Z1723⟩,⟨Z2665,(R (R Z7745 u28 28) u92 92),Z2665,Z2665⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z5367,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2076 104),Z6791,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4787 u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1172 71),(R Z5532 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,Z7073,Z2260,Z2260⟩,Z3351⟩,⟨⟨Z540,(R Z4944 u78 78),Z540,Z540⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5738,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2503 u128 128),(R (R Z7358 u28 28) u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R Z5054 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),Z6318,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2699 84),Z7799,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4450,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1012 84),Z5403,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2126 121),Z6861,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4824 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1223,(R Z5596 u100 100),Z1223,Z1223⟩,⟨Z2295,(R (R Z7129 u28 28) u92 92),Z2295,Z2295⟩,Z3388⟩,⟨⟨Z579,(R (R Z4969 u78 78) u93 93),Z579,Z579⟩,⟨Z1597,Z5852,Z1597,Z1597⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7491 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3708⟩,⟨⟨Z783,(R Z5235 u100 100),Z783,Z783⟩,⟨Z1826,Z6442,Z1826,Z1826⟩,(R u126 (R u117 Z2800 117) 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4094 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5327 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z6566 u28 28) u92 92),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z2858⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4666,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5452 u100 100),Z1105,Z1105⟩,⟨(R u107 Z2217 107),Z6937,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R Z3121 u92 92)⟩,⟨⟨Z461,Z4862,Z461,Z461⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5665 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z7181,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4996 u78 78) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z6062 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R (R Z7650 u28 28) u92 92),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5352 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1966 104),Z6698,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2923 104)⟩,⟨⟨(R u7 Z312 7),(R Z4745 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5516 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2238 107),Z7020,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3263 u125 125)⟩,⟨⟨Z493,(R Z4924 u78 78),Z493,Z493⟩,⟨(R Z1391 u92 92),(R Z5695 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2461,Z7270,Z2461,Z2461⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R Z5018 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z6210,Z1734,Z1734⟩,⟨Z2669,(R (R Z7750 u28 28) u92 92),Z2669,Z2669⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4374 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z5374,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z6829 u28 28) u92 92),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z337 7),Z4793,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5550 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2266 u43 43),Z7079,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3357⟩,⟨⟨Z550,(R Z4949 u78 78),Z550,Z550⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5771,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7375,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3656⟩,⟨⟨Z761,(R Z5196 u100 100),Z761,Z761⟩,⟨(R Z1764 u100 100),Z6346,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u84 Z2707 84),Z7812,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3895⟩⟩,⟨⟨⟨Z141,(R Z4476 u100 100),Z141,Z141⟩,⟨(R u84 Z1019 84),Z5409,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6870,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z392 1),Z4832,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5632,Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7134 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z587,(R (R Z4976 u78 78) u93 93),Z587,Z587⟩,⟨(R Z1602 u93 93),Z5862,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2605,(R (R Z7568 u28 28) u92 92),Z2605,Z2605⟩,Z3725⟩,⟨⟨Z794,(R Z5248 u100 100),Z794,Z794⟩,⟨Z1833,Z6486,Z1833,Z1833⟩,(R u126 Z2809 126),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4099 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5332 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),Z6618,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2869⟩,⟨⟨Z269,Z4686,Z269,Z269⟩,⟨Z1121,Z5471,Z1121,Z1121⟩,⟨(R u107 Z2223 107),Z6964,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z470,Z4867,Z470,Z470⟩,⟨Z1341,(R Z5670 u100 100),Z1341,Z1341⟩,⟨Z2409,Z7194,Z2409,Z2409⟩,Z3505⟩,⟨⟨Z654,(R (R Z5001 u78 78) u100 100),Z654,Z654⟩,⟨(R u65 Z1695 65),Z6090,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R (R Z7693 u28 28) u92 92),Z2655,Z2655⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z5357 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1992 7),(R (R Z6738 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z319 71),(R Z4750 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z7050,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R Z518 u43 43),(R Z4930 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u30 Z1455 30),(R Z5700 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u104 Z2482 104),(R (R Z7297 u28 28) u92 92),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3632⟩,⟨⟨(R u71 Z733 71),(R Z5036 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6262,Z1743,Z1743⟩,⟨Z2677,(R (R Z7755 u28 28) u92 92),Z2677,Z2677⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4396 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5379,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2093 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z361 71),Z4798,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z5586 u93 93),Z1212,Z1212⟩,⟨(R u107 Z2272 107),(R (R Z7085 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩,⟨⟨Z557,(R Z4953 u78 78),Z557,Z557⟩,⟨Z1558,Z5776,Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R (R Z7445 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩,⟨⟨Z771,Z5202,Z771,Z771⟩,⟨(R Z1789 u43 43),Z6386,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2755 117),Z7817,(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4504 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1025,(R (R Z5419 u93 93) u100 100),Z1025,Z1025⟩,⟨(R (R Z2162 u46 46) u58 58),Z6881,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z421 65),Z4837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z7148,Z2334,Z2334⟩,Z3422⟩,⟨⟨(R Z595 u92 92),(R Z4980 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨Z2611,(R (R Z7589 u28 28) u92 92),Z2611,Z2611⟩,Z3735⟩,⟨⟨(R Z805 u78 78),(R Z5253 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,(R u126 Z2816 126),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4192,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5338 u93 93),Z873,Z873⟩,⟨Z1955,Z6638,Z1955,Z1955⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨Z292,(R Z4734 u78 78),Z292,Z292⟩,⟨(R Z1127 u94 94),Z5496,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z6993 u28 28) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z482,Z4887,Z482,Z482⟩,⟨Z1378,(R Z5682 u100 100),Z1378,Z1378⟩,⟨Z2430,Z7220,Z2430,Z2430⟩,Z3524⟩,⟨⟨(R u30 Z666 30),(R Z5006 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1703 65),Z6118,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R (R Z7739 u28 28) u92 92),Z2660,Z2660⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5362 u100 100),Z909,Z909⟩,⟨(R u7 Z1997 7),Z6762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z325 71),Z4777,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5527 u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z7061,Z2256,Z2256⟩,Z3335⟩,⟨⟨(R u107 Z526 107),(R Z4939 u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5712,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u104 Z2491 104),(R (R Z7322 u28 28) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3639⟩,⟨⟨(R u71 Z742 71),(R Z5041 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z6290,Z1756,Z1756⟩,⟨(R Z2690 u20 20),(R (R Z7765 u28 28) u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),Z5397,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2119 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),(R Z4813 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5591 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2281,Z7104,Z2281,Z2281⟩,Z3382⟩,⟨⟨Z573,(R Z4965 u78 78),Z573,Z573⟩,⟨Z1585,Z5788,Z1585,Z1585⟩,⟨Z2560,(R (R Z7450 u28 28) u92 92),Z2560,Z2560⟩,Z3674⟩,⟨⟨Z779,(R (R Z5223 u93 93) u100 100),Z779,Z779⟩,⟨(R (R Z1814 u100 100) u103 103),Z6418,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R u117 Z2767 117) u125 125),Z4010⟩⟩,⟨⟨⟨Z194,Z4562,Z194,Z194⟩,⟨(R Z1070 u93 93),(R Z5431 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2177,Z6897,Z2177,Z2177⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4843 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5652,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2345 u125 125),Z7154,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨Z599,(R Z4986 u78 78),Z599,Z599⟩,⟨(R (R Z1653 u92 92) u94 94),Z6002,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2620,(R (R Z7594 u28 28) u92 92),Z2620,Z2620⟩,Z3756⟩,⟨⟨Z809,Z5270,Z809,Z809⟩,⟨(R Z1897 u53 53),Z6530,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2833,(R Z4072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4083 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5322,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u103 103),(R (R Z6554 u28 28) u92 92),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5446 u100 100),Z1088,Z1088⟩,⟨Z2187,Z6923,Z2187,Z2187⟩,(R Z3118 u128 128)⟩,⟨⟨Z453,Z4853,Z453,Z453⟩,⟨(R u30 Z1305 30),(R Z5660 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2382 126),Z7168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨Z638,(R (R Z4992 u78 78) u100 100),Z638,Z638⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨Z2634,Z7616,Z2634,Z2634⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5349,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1962 104),Z6666,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u7 Z304 7),(R Z4741 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5510 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2235 107),(R (R Z7000 u28 28) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z490,Z4903,Z490,Z490⟩,⟨(R Z1388 u92 92),(R Z5691 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2446 107),(R (R Z7254 u28 28) u92 92),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3548⟩,⟨⟨(R u7 Z713 7),(R Z5014 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z6194 u28 28) u92 92),Z1724,Z1724⟩,⟨Z2666,(R (R Z7746 u28 28) u92 92),Z2666,Z2666⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z5370,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z6796 u28 28) u92 92),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨Z334,Z4789,Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5540 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z7074,Z2261,Z2261⟩,Z3352⟩,⟨⟨Z546,(R Z4945 u78 78),Z546,Z546⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5741,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2507,(R (R Z7360 u28 28) u92 92),Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u71 Z751 71),(R Z5055 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z6322,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2701 84),Z7800,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4464,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1015 84),Z5405,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2128 121),Z6865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4825 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1225 84),Z5610,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,(R (R Z7130 u28 28) u92 92),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z581,(R (R Z4971 u78 78) u93 93),Z581,Z581⟩,⟨Z1598,Z5854,Z1598,Z1598⟩,⟨Z2589,(R (R Z7523 u28 28) u92 92),Z2589,Z2589⟩,Z3710⟩,⟨⟨Z784,Z5241,Z784,Z784⟩,⟨Z1827,Z6446,Z1827,Z1827⟩,(R u126 (R u117 Z2803 117) 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5328 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6594,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z2860⟩,⟨⟨Z247,Z4670,Z247,Z247⟩,⟨Z1108,Z5466,Z1108,Z1108⟩,⟨(R u107 Z2219 107),Z6939,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z462,Z4863,Z462,Z462⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5666 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2396 u78 78),Z7187,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3500⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4997 u78 78) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z7665,Z2647,Z2647⟩,Z3778⟩⟩,⟨⟨⟨Z35,Z4256,Z35,Z35⟩,⟨(R u84 Z902 84),(R Z5353 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1968,Z6702,Z1968,Z1968⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z315 7),(R Z4746 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5518 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2239 107),(R (R Z7043 u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3319⟩,⟨⟨Z514,(R (R Z4925 u78 78) u100 100),Z514,Z514⟩,⟨(R Z1392 u92 92),(R Z5696 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7275,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R u7 Z722 7),(R Z5019 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨Z2671,(R (R Z7751 u28 28) u92 92),Z2671,Z2671⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4376 u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5375,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z6839 u28 28) u92 92),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4794,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R Z5574 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2267 u43 43),Z7080,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3359⟩,⟨⟨Z551,(R Z4950 u78 78),Z551,Z551⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨Z764,Z5197,Z764,Z764⟩,⟨Z1765,(R (R Z6362 u28 28) u92 92),Z1765,Z1765⟩,⟨(R u84 Z2710 84),Z7813,(R u84 Z2710 84),(R u84 Z2710 84)⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4486 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5410,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6878,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z398 1),Z4833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5633,Z1232,Z1232⟩,⟨Z2323,(R (R Z7135 u28 28) u92 92),Z2323,Z2323⟩,Z3417⟩,⟨⟨Z590,(R (R Z4977 u78 78) u93 93),Z590,Z590⟩,⟨(R Z1603 u93 93),Z5866,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2607,(R (R Z7578 u28 28) u92 92),Z2607,Z2607⟩,Z3729⟩,⟨⟨Z801,(R Z5250 u100 100),Z801,Z801⟩,⟨Z1834,(R (R Z6494 u28 28) u92 92),Z1834,Z1834⟩,(R u126 Z2812 126),(R Z4057 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5333 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1952 104),Z6622,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R Z2876 u103 103)⟩,⟨⟨Z270,Z4688,Z270,Z270⟩,⟨(R Z1123 u94 94),Z5472,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2224 107),(R (R Z6972 u28 28) u92 92),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z476,Z4883,Z476,Z476⟩,⟨Z1358,(R Z5671 u100 100),Z1358,Z1358⟩,⟨(R Z2423 u43 43),Z7200,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3506⟩,⟨⟨Z657,(R Z5002 u78 78),Z657,Z657⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R (R Z7695 u28 28) u92 92),Z2656,Z2656⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4268 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z5358 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),Z4768,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5524 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z7051,Z2253,Z2253⟩,Z3325⟩,⟨⟨(R Z519 u43 43),(R Z4931 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,(R Z5705 u100 100),Z1461,Z1461⟩,⟨(R u104 Z2485 104),Z7298,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3633⟩,⟨⟨(R u71 Z736 71),(R Z5037 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z6266,Z1744,Z1744⟩,⟨Z2678,(R (R Z7757 u28 28) u92 92),Z2678,Z2678⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4400 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5380,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6844 u28 28) u92 92),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z362 71),(R Z4799 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R Z5587 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2274 107),Z7092,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3376⟩,⟨⟨Z559,(R (R Z4954 u78 78) u100 100),Z559,Z559⟩,⟨Z1560,Z5777,Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R (R Z7446 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨Z774,Z5206,Z774,Z774⟩,⟨(R Z1790 u43 43),Z6390,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2757 117),Z7827,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4506 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1046 u53 53),(R Z5425 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2171,(R (R Z6891 u28 28) u92 92),Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z422 65),(R Z4838 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5642,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z7149,Z2336,Z2336⟩,Z3424⟩,⟨⟨(R Z596 u92 92),(R Z4981 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1614,Z5986,Z1614,Z1614⟩,⟨Z2612,(R (R Z7590 u28 28) u92 92),Z2612,Z2612⟩,Z3737⟩,⟨⟨(R Z806 u78 78),(R Z5255 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,(R u126 Z2818 126),(R (R Z4065 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4200 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5339 u93 93),Z882,Z882⟩,⟨Z1957,Z6642,Z1957,Z1957⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z4735 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1128 u94 94),Z5498,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z6994 u28 28) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z486,Z4888,Z486,Z486⟩,⟨Z1379,(R Z5684 u100 100),Z1379,Z1379⟩,⟨(R u107 Z2433 107),(R (R Z7248 u28 28) u92 92),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3525⟩,⟨⟨(R u30 Z669 30),(R Z5009 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1704 65),Z6126,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R (R Z7741 u28 28) u92 92),Z2661,Z2661⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,Z5363,Z915,Z915⟩,⟨(R u104 Z2070 104),(R (R Z6769 u28 28) u92 92),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z327 71),Z4782,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5529 u93 93) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,Z7064,Z2257,Z2257⟩,Z3337⟩,⟨⟨(R u107 Z529 107),(R (R Z4940 u78 78) u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5714,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2493,(R (R Z7353 u28 28) u92 92),Z2493,Z2493⟩,Z3641⟩,⟨⟨(R u71 Z745 71),(R Z5044 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z6298,Z1757,Z1757⟩,⟨Z2693,(R (R Z7768 u28 28) u92 92),Z2693,Z2693⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1006 84),Z5398,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6856,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4814 u93 93) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5592 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2284,Z7107,Z2284,Z2284⟩,Z3384⟩,⟨⟨Z574,(R (R Z4966 u78 78) u93 93),Z574,Z574⟩,⟨Z1586,Z5826,Z1586,Z1586⟩,⟨Z2576,(R (R Z7451 u28 28) u92 92),Z2576,Z2576⟩,Z3675⟩,⟨⟨Z780,(R Z5229 u93 93),Z780,Z780⟩,⟨Z1820,Z6422,Z1820,Z1820⟩,(R (R u117 Z2769 117) u125 125),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4570,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨Z2180,(R (R Z6907 u28 28) u92 92),Z2180,Z2180⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4846 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),Z7155,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩,⟨⟨Z603,(R Z4988 u78 78),Z603,Z603⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6006,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2623,(R (R Z7595 u28 28) u92 92),Z2623,Z2623⟩,Z3757⟩,⟨⟨(R Z810 u78 78),Z5275,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1902,(R (R Z6534 u28 28) u92 92),Z1902,Z1902⟩,Z2834,(R (R Z4074 u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5324,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z6558 u28 28) u92 92),Z1924,Z1924⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5447 u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2188,Z6925,Z2188,Z2188⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z456,Z4860,Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5661 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z7170,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4994 u78 78) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z7628,Z2642,Z2642⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5350,Z895,Z895⟩,⟨(R u104 Z1963 104),Z6670,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2916 104)⟩,⟨⟨(R u7 Z305 7),(R Z4743 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5511 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2236 107),Z7009,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z491 u78 78),(R Z4921 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1389 u92 92),(R Z5692 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2451 u103 103),(R (R Z7255 u28 28) u92 92),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3550⟩,⟨⟨(R u7 Z714 7),(R Z5015 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨Z2667,(R (R Z7747 u28 28) u92 92),Z2667,Z2667⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z5371,Z943,Z943⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z6808 u28 28) u92 92),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),Z4791,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5544 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,Z7075,Z2262,Z2262⟩,Z3353⟩,⟨⟨Z547,(R Z4946 u78 78),Z547,Z547⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5768,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2509 57),Z7370,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z758,(R Z5194 u93 93),Z758,Z758⟩,⟨(R Z1762 u100 100),Z6326,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2703,Z7801,Z2703,Z2703⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4468,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5406,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2136,Z6866,Z2136,Z2136⟩,(R u121 Z3046 121)⟩,⟨⟨Z387,(R Z4826 u100 100),Z387,Z387⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7131 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨Z583,(R (R Z4972 u78 78) u93 93),Z583,Z583⟩,⟨(R Z1600 u93 93),Z5855,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2596,(R (R Z7524 u28 28) u92 92),Z2596,Z2596⟩,Z3712⟩,⟨⟨Z790,Z5245,Z790,Z790⟩,⟨Z1828,(R (R Z6454 u28 28) u92 92),Z1828,Z1828⟩,(R u126 (R u117 Z2806 117) 126),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4097 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5329 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6602,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u117 Z2862 117)⟩,⟨⟨Z267,Z4674,Z267,Z267⟩,⟨Z1114,Z5468,Z1114,Z1114⟩,⟨(R u107 Z2220 107),(R (R Z6949 u28 28) u92 92),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3204 126)⟩,⟨⟨Z464,Z4865,Z464,Z464⟩,⟨(R Z1339 u94 94),(R Z5667 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,Z7189,Z2401,Z2401⟩,Z3501⟩,⟨⟨(R Z651 u93 93),(R (R Z4999 u78 78) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),Z6074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R (R Z7689 u28 28) u92 92),Z2649,Z2649⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4259 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5355 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1975,Z6710,Z1975,Z1975⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),(R Z4748 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5519 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2240 107),Z7046,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R Z515 u43 43),(R Z4926 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u30 Z1450 30),(R Z5697 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7276,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R u7 Z723 7),(R Z5020 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨Z2672,(R (R Z7752 u28 28) u92 92),Z2672,Z2672⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z5376,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R (R Z6840 u28 28) u92 92),Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z340 7),Z4796,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),(R Z5576 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2269 107),Z7083,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3372⟩,⟨⟨Z553,(R Z4951 u78 78),Z553,Z553⟩,⟨Z1554,Z5773,Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R (R Z7434 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨Z765,Z5198,Z765,Z765⟩,⟨(R Z1787 u43 43),Z6370,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2713 u100 100),Z7814,(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4492 u100 100),Z163,Z163⟩,⟨(R (R u84 Z1021 84) u92 92),Z5411,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2160 u58 58),Z6879,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u65 Z415 65),Z4835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5635,Z1235,Z1235⟩,⟨Z2325,Z7145,Z2325,Z2325⟩,Z3418⟩,⟨⟨(R Z593 u92 92),(R (R Z4978 u78 78) u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1604,Z5954,Z1604,Z1604⟩,⟨Z2608,Z7587,Z2608,Z2608⟩,Z3732⟩,⟨⟨Z803,(R Z5251 u100 100),Z803,Z803⟩,⟨Z1838,Z6502,Z1838,Z1838⟩,(R u126 Z2813 126),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5334 u93 93),Z859,Z859⟩,⟨(R u104 Z1953 104),Z6626,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2878⟩,⟨⟨Z285,Z4702,Z285,Z285⟩,⟨(R Z1124 u94 94),Z5492,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2225 107),(R (R Z6982 u28 28) u92 92),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3211⟩,⟨⟨Z480,Z4884,Z480,Z480⟩,⟨(R Z1363 u28 28),(R Z5680 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2426 u43 43),Z7201,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3519⟩,⟨⟨Z663,(R Z5004 u78 78),Z663,Z663⟩,⟨(R u65 Z1700 65),Z6098,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7729,Z2658,Z2658⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4276,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R Z5360 u100 100),Z907,Z907⟩,⟨(R u7 Z1995 7),Z6746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z321 71),(R Z4772 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5525 u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R (R Z7058 u28 28) u92 92),Z2254,Z2254⟩,Z3326⟩,⟨⟨Z522,(R Z4937 u78 78),Z522,Z522⟩,⟨Z1464,(R Z5707 u100 100),Z1464,Z1464⟩,⟨Z2487,Z7300,Z2487,Z2487⟩,Z3635⟩,⟨⟨(R u71 Z739 71),(R Z5039 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6270,Z1746,Z1746⟩,⟨Z2680,(R (R Z7763 u28 28) u92 92),Z2680,Z2680⟩,Z3862⟩⟩,⟨⟨⟨Z87,(R Z4412 u93 93),Z87,Z87⟩,⟨(R u84 Z1000 84),Z5381,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2115 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3018⟩,⟨⟨(R u71 Z363 71),Z4800,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5588 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2275 107),(R (R Z7097 u28 28) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3378⟩,⟨⟨Z561,(R Z4959 u78 78),Z561,Z561⟩,⟨Z1566,Z5778,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7447 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨Z776,Z5207,Z776,Z776⟩,⟨(R Z1791 u43 43),Z6394,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2761 117),Z7828,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3988⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4508 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u117 Z1053 117),(R Z5428 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2173,Z6892,Z2173,Z2173⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z424 65),(R Z4839 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5646,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2342 u125 125),Z7150,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3425⟩,⟨⟨(R Z597 u92 92),(R Z4984 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u30 Z1620 30),(R (R Z5990 u28 28) u92 92),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2613,(R (R Z7591 u28 28) u92 92),Z2613,Z2613⟩,Z3752⟩,⟨⟨(R Z807 u78 78),(R Z5256 u100 100),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1893,Z6522,Z1893,Z1893⟩,Z2825,(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4206 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z5340 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1959,Z6646,Z1959,Z1959⟩,(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z4737 u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,Z5502,Z1129,Z1129⟩,⟨(R u107 Z2232 107),(R (R Z6995 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z487 u78 78),Z4891,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1381,(R Z5685 u100 100),Z1381,Z1381⟩,⟨(R u107 Z2434 107),(R (R Z7249 u28 28) u92 92),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3545⟩,⟨⟨Z705,(R Z5010 u78 78),Z705,Z705⟩,⟨Z1706,(R (R Z6130 u28 28) u92 92),Z1706,Z1706⟩,⟨Z2663,(R (R Z7742 u28 28) u92 92),Z2663,Z2663⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5365,Z917,Z917⟩,⟨(R u104 Z2071 104),(R (R Z6783 u28 28) u92 92),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z328 71),(R Z4785 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5530 u93 93) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z7065,Z2258,Z2258⟩,Z3339⟩,⟨⟨(R u107 Z535 107),(R Z4941 u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5715,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2495 104),(R (R Z7354 u28 28) u92 92),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),(R Z5045 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z6302,Z1758,Z1758⟩,⟨(R u84 Z2696 84),Z7769,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4424 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z5401,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6859,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4816 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),(R Z5593 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2287,(R (R Z7118 u28 28) u92 92),Z2287,Z2287⟩,Z3385⟩,⟨⟨Z576,(R (R (R Z4967 u78 78) u93 93) u100 100),Z576,Z576⟩,⟨Z1588,Z5841,Z1588,Z1588⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7452 u28 28) u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z781,(R Z5233 u93 93),Z781,Z781⟩,⟨Z1821,Z6434,Z1821,Z1821⟩,(R (R u117 Z2770 117) u125 125),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5441,Z1077,Z1077⟩,⟨Z2183,Z6910,Z2183,Z2183⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z436,(R Z4847 u100 100),Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5655 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z7156,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩,⟨⟨Z609,(R Z4989 u78 78),Z609,Z609⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6014,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2630,(R (R Z7596 u28 28) u92 92),Z2630,Z2630⟩,Z3758⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R (R Z6538 u28 28) u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2848 u53 53),(R (R Z4076 u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26924 ok26924)
