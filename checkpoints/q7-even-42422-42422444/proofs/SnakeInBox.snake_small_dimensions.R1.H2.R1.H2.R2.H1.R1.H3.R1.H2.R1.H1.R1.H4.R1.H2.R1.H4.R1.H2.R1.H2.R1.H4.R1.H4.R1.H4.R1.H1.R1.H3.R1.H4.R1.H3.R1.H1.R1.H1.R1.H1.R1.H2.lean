import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 9150620988537844842550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 7231889373497756303386) (lf 120410416455883) (lf 120410416455883)) (lf 1974477)) (node (node (lf 112710479126669) (lf 1008922871206674443) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 9150593979034708475980) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 7453277332776530870314) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905775456441)) (node (node (lf 12416458903) (lf 1116987273641295912) (lf 12416458903) (lf 12416458903)) (node (lf 93696104730989123407855638) (lf 6493929528659879837704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1558297154224209946) (lf 3522845)) (node (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7305604284502109274124) (lf 13356277955) (lf 13356277955)) (lf 1603338648727339044) (lf 3162443))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 9150639005135377612858) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495239061920104460) (lf 7231871364596804927524) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1974385)) (node (node (lf 1433745) (lf 1117018059967332363) (lf 1433745) (lf 1433745)) (node (lf 855780697969082534) (lf 8412724221582542372950) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 119311441748167) (lf 891813888671662136) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 50031738740763) (lf 14227767336) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 6789149491433807593480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12913153249393756454942) (lf 3162411)) (node (node (lf 1008894837821505680) (lf 119858847760436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940565911115702276) (lf 7969741114352389636108) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 135805324288167) (lf 3391829))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 131955623329876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8560081973902582349860) (lf 7449731143) (lf 7449731143)) (lf 811059)) (node (node (lf 1204243) (lf 9150404801462079504412) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150639026026098540640) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061472918) (lf 3326217)) (node (node (lf 1286173) (lf 1026938369496236072) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 8560117987306438590472) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3391797)) (node (node (lf 1351717) (lf 8412724202890844700724) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8191264172823892541452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66527500754985) (lf 3539291))) (node (node (node (lf 145136138895364) (lf 15033171975) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8560081975002093977638) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 47832447049751) (lf 7896161312436369653788) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112869908) (lf 7453115184498247565320) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1777879) (lf 3277077)) (node (node (lf 2214846487) (lf 98967589650476) (lf 2214846487) (lf 2214846487)) (node (lf 1432179320012849182) (lf 828739301008375820) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 6913040483) (lf 3244351)) (node (node (lf 1026919682161262724) (lf 123157516910646) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143173) (lf 122052099571732) (lf 15638143173) (lf 15638143173)) (lf 16712081641) (lf 3457383)))) (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 7969903251635556663322) (lf 129207314768067) (lf 129207314768067)) (lf 1679533)) (node (node (lf 918828891648401540) (lf 1053959967663112203) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 8412679184486756958292) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 7969903260431649685546) (lf 118761551708356) (lf 118761551708356)) (lf 136905708208312)) (node (node (lf 14564139159) (lf 1080962874132037672) (lf 14564139159) (lf 14564139159)) (node (lf 101717107957911) (lf 6272586614173472079880) (lf 101717107957911) (lf 101717107957911)) (lf 122610245001371) (lf 3277089)) (node (node (lf 1318945) (lf 8412724198492798189612) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 6125057699778824273932) (lf 13624729795) (lf 13624729795)) (lf 128108474179749) (lf 3375437))) (node (node (node (lf 1597603) (lf 1105960) (lf 1597603) (lf 1597603)) (node (lf 31339370061833) (lf 123158993305676) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980237) (lf 8560036937906308562980) (lf 13758980237) (lf 13758980237)) (lf 7584211025)) (node (node (lf 1695879) (lf 10469310492) (lf 1695879) (lf 1695879)) (node (lf 1369121227842879528) (lf 8855464093750886432854) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 119311441649815) (lf 999906875724660804) (lf 119311441649815) (lf 119311441649815)) (lf 3252619)) (node (node (lf 102815008792731) (lf 15301640232) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 7969741112153366380552) (lf 1515577) (lf 1515577)) (lf 15101321435) (lf 3309867)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8191120057635816423436) (lf 125908377182403) (lf 125908377182403)) (lf 1108013067185963206) (lf 3539285))) (node (node (node (lf 13221798021) (lf 12080021515) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7453313358275015016484) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 10403111059) (lf 8633913981795782049820) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 9150666049822886068324) (lf 12282405043) (lf 12282405043)) (lf 66526963769431) (lf 3260685)) (node (node (lf 18143888187405) (lf 1117012562409111592) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 891787500392595464) (lf 105015911276715) (lf 105015911276715)) (lf 53332689952801) (lf 3522869)) (node (node (lf 55528357437477) (lf 9150611980239078457396) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036163) (lf 999876089399083020) (lf 14430036163) (lf 14430036163)) (lf 66528037642281) (lf 3293535))) (node (node (node (lf 1187977) (lf 15301640203) (lf 1187977) (lf 1187977)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 7453313359374526644262) (lf 14295916691) (lf 14295916691)) (lf 16712130743)) (node (node (lf 10256777044239291965446) (lf 9150548916650155622428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101716973740197) (lf 675614712372822024) (lf 101716973740197) (lf 101716973740197)) (lf 15101272277) (lf 3227927)) (node (node (lf 4228112411) (lf 9150395803058917769260) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 909804095509004300) (lf 105015911309487) (lf 105015911309487)) (lf 15504023779) (lf 3547567)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845958852) (lf 7231862349700968775702) (lf 127557845958852) (lf 127557845958852)) (lf 1630363545429098570) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 128655343566906) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173263995074) (lf 6789149504627947126816) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856897071)) (node (node (lf 385035) (lf 1053962166686400523) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8412724220483030745172) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 7453313364872084783152) (lf 48934106587207) (lf 48934106587207)) (lf 2015454)) (node (node (lf 14564139145) (lf 1008906378532012072) (lf 14564139145) (lf 14564139145)) (node (lf 135802102669479) (lf 6272631650169745866760) (lf 135802102669479) (lf 135802102669479)) (lf 122060489179290) (lf 3162407)) (node (node (lf 158336117121052) (lf 9150666019036560490540) (lf 158336117121052) (lf 158336117121052)) (node (lf 15235375299) (lf 7305649320498383061004) (lf 15235375299) (lf 15235375299)) (lf 61029942616103) (lf 3539277))) (node (node (node (lf 1409359877) (lf 126452897726504) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826477860678582308) (lf 131955086458956) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465227) (lf 8191120070829955956772) (lf 5436465227) (lf 5436465227)) (lf 62129454063665)) (node (node (lf 927837191354318982) (lf 94568469331996) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318457409680) (lf 9150666042126304673878) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804653068487) (lf 1044953867785797712) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 120409073885339) (lf 16643981352) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 765686710825992200) (lf 66524279119913) (lf 66524279119913)) (lf 15101321375) (lf 3506477)) (node (node (lf 12013838499) (lf 9150503893848021368884) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 7969786150348663422988) (lf 14295801989) (lf 14295801989)) (lf 1108013067185733798) (lf 3227993))) (node (node (node (lf 319495) (lf 1026922976333217803) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1513262256791076940) (lf 7453340379872779288612) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1728691)) (node (node (lf 14161240211) (lf 117658213859356) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 630578715964833800) (lf 12550856883) (lf 12550856883)) (lf 1549304248956297302) (lf 3211535)) (node (node (lf 88521223397517) (lf 1035953265466703912) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 972852293685411848) (lf 104466155454618) (lf 104466155454618)) (lf 6510288929) (lf 3178809)) (node (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909063) (lf 909817289648668692) (lf 15503909063) (lf 15503909063)) (lf 13282196226605860028456) (lf 3375461))) (node (node (node (lf 614411) (lf 16107044871) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 131956831289446) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 8560118003799113007142) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 14429642899) (lf 8855491083462813499420) (lf 14429642899) (lf 14429642899)) (node (lf 12349513892) (lf 792708304429285384) (lf 12349513892) (lf 12349513892)) (lf 16711950553) (lf 3162395)) (node (node (lf 6375858207) (lf 117659287601196) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 1044912086343385100) (lf 12819325087) (lf 12819325087)) (lf 15772475619) (lf 3260741)) (node (node (lf 88858040197222780681601030) (lf 8265105215404137693238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127557845942408) (lf 8191102048734865047574) (lf 127557845942408) (lf 127557845942408)) (lf 15772246187) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 9150539925943575281722) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 7969876233336327274528) (lf 44535388921869) (lf 44535388921869)) (lf 110620845065368920025317422)) (node (node (lf 647215) (lf 1080987063388209163) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 9150639019429028773972) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 7453367408067613327408) (lf 48934106488855) (lf 48934106488855)) (lf 16510599358)) (node (node (lf 118759605059720) (lf 963872580610506792) (lf 118759605059720) (lf 118759605059720)) (node (lf 105015642742935) (lf 7453223270889304653832) (lf 105015642742935) (lf 105015642742935)) (lf 53332690034775) (lf 3309863)) (node (node (lf 10805813393) (lf 9150422829054728552500) (lf 10805813393) (lf 10805813393)) (node (lf 46734412128261) (lf 6272640659568023879692) (lf 46734412128261) (lf 46734412128261)) (lf 108203214755541699262988326) (lf 3260753))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 7453277329477995986980) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 10805715081) (lf 8633886960198017777692) (lf 10805715081) (lf 10805715081)) (node (lf 131953275027600) (lf 8634103170363527299168) (lf 131953275027600) (lf 131953275027600)) (lf 9076798002144061571270) (lf 3211529)) (node (node (lf 837756402579759250) (lf 1008922871206674472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622839) (lf 792708306576998408) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3244337)) (node (node (lf 15235080355) (lf 8265105214304626065460) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 7453367388276404027404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66527500755045) (lf 3391835))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 6789194543922755797030) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 6272523563778688778248) (lf 12550824083) (lf 12550824083)) (lf 14564384981) (lf 3326223)) (node (node (lf 10537353356) (lf 1117019159478976552) (lf 10537353356) (lf 10537353356)) (node (lf 1564735) (lf 738667307118788620) (lf 1564735) (lf 1564735)) (lf 15101313184) (lf 3473723)) (node (node (lf 125906229436549) (lf 112162400469046) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277897) (lf 101160438923284) (lf 13356277897) (lf 13356277897)) (lf 16175145191) (lf 3506533))) (node (node (node (lf 9887797112474035109892) (lf 16643981323) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879686285) (lf 136355548954736) (lf 11879686285) (lf 11879686285)) (node (lf 46734814781461) (lf 882796791798988838) (lf 46734814781461) (lf 46734814781461)) (lf 8121032793)) (node (node (lf 100615985488019) (lf 963864884028997672) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 74774172827656) (lf 31339772698647) (lf 31339772698647)) (lf 1794139) (lf 3375389)) (node (node (lf 14966595743) (lf 126455380754476) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 7453160222693544607756) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3227975)) (node (node (lf 88859811120685952352403462) (lf 8486511180285328752694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 6789149501329412243482) (lf 58829979623499) (lf 58829979623499)) (lf 1925349) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 9150639002936354357302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 7453250302382673575962) (lf 120410282221763) (lf 120410282221763)) (lf 1974445)) (node (node (lf 112710479093893) (lf 1053958868151468043) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 8634112166567665778764) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 8560081977201117233194) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136904835801273)) (node (node (lf 14563942551) (lf 12080021544) (lf 14563942551) (lf 14563942551)) (node (lf 93696104703966975552176150) (lf 7305586267904576503816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1558295504352788506) (lf 3178785)) (node (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7453178237092054122508) (lf 13624713411) (lf 13624713411)) (lf 13134550210374361710628) (lf 3195211))) (node (node (node (lf 1335431) (lf 1080949679992307723) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 9150666026733141884986) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495237412451287052) (lf 7305658340891777351716) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7584211049)) (node (node (lf 1695889) (lf 1080992560946429963) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8486511197877514797142) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8560262128882793775160) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 14362001448) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 7305658325498614562824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12913153249393488019486) (lf 3195179)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 8560036924712169029644) (lf 13758931139) (lf 13758931139)) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1080958476085461003) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 136353669906516) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 7010591500505180471332) (lf 7449862223) (lf 7449862223)) (lf 679987)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 8855473108646722584676) (lf 3557187619) (lf 3557187619)) (lf 1777753) (lf 3178765)) (node (node (lf 18143888236565) (lf 1080981565829988392) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 7453367386077380771848) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6510338137) (lf 3424565)) (node (node (lf 24741763391523) (lf 9150593965840568942644) (lf 24741763391523) (lf 24741763391523)) (node (lf 12027736550504854511622) (lf 8560199054298754662412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 66528037642341) (lf 3162463))) (node (node (node (lf 1188972292462395396) (lf 15033491552) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1351106279510458404) (lf 128657893703776) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 7010591501604692099110) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 10256632915856606773254) (lf 8265096193911231774748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11363446580124630417428) (lf 630578719991365640) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16711885015) (lf 3326229)) (node (node (lf 4228128799) (lf 8264952087519248678956) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012783646) (lf 855760899175251980) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 7181475939) (lf 3277119)) (node (node (lf 8412526040113556504708) (lf 125356540198966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564237449) (lf 6125057705276382412822) (lf 14564237449) (lf 14564237449)) (lf 1117024664621465828) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 119859250413626) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982156300482) (lf 972862187813601306) (lf 981897982156300482) (lf 981897982156300482)) (lf 1080992568731861164)) (node (node (lf 918828892453732493) (lf 1080981565829988363) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243499) (lf 8855401042256591503444) (lf 4228243499) (lf 4228243499)) (node (lf 14295908548) (lf 8191264189316566958122) (lf 14295908548) (lf 14295908548)) (lf 1121531562716496056)) (node (node (lf 12416458889) (lf 1116991671687872552) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091751) (lf 7453178234893030866952) (lf 105015777091751) (lf 105015777091751)) (lf 120410684874907) (lf 3326241)) (node (node (lf 158331889238044) (lf 8486511174787770613804) (lf 158331889238044) (lf 158331889238044)) (node (lf 14161600707) (lf 6272631652368769122316) (lf 14161600707) (lf 14161600707)) (lf 1044961022799544484) (lf 3440973))) (node (node (node (lf 873787397950718084) (lf 112155286634507) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728186064937) (lf 125358016593996) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758931085) (lf 6789167521225479897124) (lf 13758931085) (lf 13758931085)) (lf 7584210993)) (node (node (lf 1433759) (lf 918820090991149084) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126824) (lf 9150611998930776129622) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976631495) (lf 8191327254005001420868) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 120407194837147) (lf 15435874344) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 8560036922513145774088) (lf 31339772813353) (lf 31339772813353)) (lf 15101321431) (lf 3375405)) (node (node (lf 87650737709102135901454371) (lf 131953475846196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14295867589) (lf 8560054939110678544396) (lf 14295867589) (lf 14295867589)) (lf 1108013067185963174) (lf 3359063))) (node (node (node (lf 882795696314450053) (lf 12214919222) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 129205167055019) (lf 126458199326806) (lf 129205167055019) (lf 129205167055019)) (node (lf 122059683872966) (lf 828752496758816804) (lf 122059683872966) (lf 122059683872966)) (lf 2023603)) (node (node (lf 12013723795) (lf 8855274910680699322396) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 9150639029324633423974) (lf 12550840499) (lf 12550840499)) (lf 66526963769429) (lf 3293453)) (node (node (lf 1279039888305635340) (lf 1026943867054456872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276699) (lf 909801896888844296) (lf 105015911276699) (lf 105015911276699)) (lf 6510338081) (lf 3359031)) (node (node (lf 55528894308389) (lf 8634112153373526245428) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 8560262104693537964044) (lf 15503777987) (lf 15503777987)) (lf 13282196226605860044900) (lf 3318163))) (node (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 828753596270444582) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 84023517546408279781031942) (lf 9150593952646429409308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217918116) (lf 693629111150739464) (lf 101167217918116) (lf 101167217918116)) (lf 16711885013) (lf 3277079)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 76971182817292) (lf 105015911309471) (lf 105015911309471)) (lf 15772459235) (lf 3178821)) (node (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (node (lf 118760544960648) (lf 6494001593950499291158) (lf 118760544960648) (lf 118760544960648)) (lf 1630363545429098538) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 7453232291282698944544) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 61030076833839)) (node (node (lf 647179) (lf 1080983764853276683) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 8855446078252865290324) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 828759093828583472) (lf 52232775721031) (lf 52232775721031)) (lf 2015422)) (node (node (lf 101165808402568) (lf 1080963973643681832) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802102669463) (lf 6493992579054663139336) (lf 135802102669463) (lf 135802102669463)) (lf 120410617757850) (lf 3211559)) (node (node (lf 10805829789) (lf 100067638165556) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 7453223273088327909388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 2483101701) (lf 131948911853575) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 136353133035596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5436465223) (lf 8560054952304818077732) (lf 5436465223) (lf 5436465223)) (lf 7583965233)) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (node (lf 131953275027628) (lf 9150593986731289870426) (lf 131953275027628) (lf 131953275027628)) (lf 122609976533143) (lf 3547567)) (node (node (lf 102815008776339) (lf 1008918473160097832) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405154423445291048) (lf 6789194527430081380360) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 14967070935) (lf 3522861)) (node (node (lf 15235063971) (lf 7896161325630509187124) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 8560081960708442816524) (lf 15369543813) (lf 15369543813)) (lf 1108012517094375590) (lf 3277145))) (node (node (node (lf 581639) (lf 1080966172666970123) (lf 581639) (lf 581639)) (node (lf 1053944579064430763) (lf 123159932829786) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1513271052884099148) (lf 8191264186018032074788) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 135255098540210)) (node (node (lf 945853788618670227) (lf 123155772080156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282388643) (lf 5534653800828964536328) (lf 12282388643) (lf 12282388643)) (lf 1549304248956297300) (lf 3244303)) (node (node (lf 87971467575436) (lf 1080989262411497512) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155389082) (lf 675616911396077580) (lf 104466155389082) (lf 104466155389082)) (lf 6510223393) (lf 3309881)) (node (node (lf 125906229436579) (lf 8264979114614571089974) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 828753594659684372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 1155085) (lf 16107233392) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (node (lf 14698569875) (lf 828753598283710502) (lf 14698569875) (lf 14698569875)) (lf 16577781943)) (node (node (lf 12282224791) (lf 9150666010240467468316) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 891787497707831304) (lf 1499191) (lf 1499191)) (lf 1843417) (lf 3195163)) (node (node (lf 10805829787) (lf 119858310889516) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 76973196083212) (lf 12819292335) (lf 12819292335)) (lf 15504007363) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 8486466144289054965814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8560262110191096102934) (lf 1663051) (lf 1663051)) (lf 129207851638955) (lf 3539307)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 9150548933142830039098) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 8191237162221244547104) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666798638)) (node (node (lf 9961593105864873558022) (lf 1117015860944044043) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11745452199) (lf 9150666041026793046100) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 972874282441506864) (lf 52232641372183) (lf 52232641372183)) (lf 991345)) (node (node (lf 118759605141640) (lf 1008908577555300392) (lf 118759605141640) (lf 118759605141640)) (node (lf 135802505322663) (lf 7969732104954111623176) (lf 135802505322663) (lf 135802505322663)) (lf 53332690001951) (lf 3326247)) (node (node (lf 15100813469) (lf 112162266251316) (lf 15100813469) (lf 15100813469)) (node (lf 55531042021381) (lf 6789149493632830849036) (lf 55531042021381) (lf 55531042021381)) (lf 128108608643271) (lf 3293521))) (node (node (node (lf 4630683653) (lf 918828887084204043) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488291) (lf 125358553464916) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989323) (lf 792723699739787300) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 11879456905) (lf 8855247889082935050268) (lf 11879456905) (lf 11879456905)) (node (lf 131953275011216) (lf 9150612004428334268512) (lf 131953275011216) (lf 131953275011216)) (lf 8191327264458147414166) (lf 3227913)) (node (node (lf 981871590655615122) (lf 1080980466318344232) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 7969786148149640167432) (lf 16711622837) (lf 16711622837)) (lf 14967038111) (lf 3309873)) (node (node (lf 12013887651) (lf 8634040095779488186420) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 882782500161093644) (lf 1630279) (lf 1630279)) (lf 57731273498665) (lf 3440987))) (node (node (node (lf 1630343) (lf 14227767307) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 131956025983066) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7305703377987562766374) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 136349911810076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6863008549520194945170) (lf 6493884492663606050824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101272279) (lf 3178773)) (node (node (lf 10738704524) (lf 1080992560946429992) (lf 10738704524) (lf 10738704524)) (node (lf 34638576148527) (lf 747674506507747340) (lf 34638576148527) (lf 34638576148527)) (lf 123709958062240) (lf 3506491)) (node (node (lf 810742502000967812) (lf 116560447045686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143175) (lf 111056043720724) (lf 15638143175) (lf 15638143175)) (lf 16712016103) (lf 3539301))) (node (node (node (lf 9887797121270128132100) (lf 1026932871938015243) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11611185293) (lf 9150539935839179931724) (lf 11611185293) (lf 11611185293)) (node (lf 48933972254741) (lf 891803991053746214) (lf 48933972254741) (lf 48933972254741)) (lf 8120901689)) (node (node (lf 118209782145171) (lf 1008900880973791272) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 6051207670890045292552) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3391773)) (node (node (lf 10671579287) (lf 128654404042796) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7969669056758351577100) (lf 4765294659) (lf 4765294659)) (lf 57731139264581) (lf 3260743)) (node (node (lf 127005875298467) (lf 9150593966940080570422) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 7453232287984164061210) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1925325) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 9150666024534118629430) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439491) (lf 792718202181648410) (lf 120410416439491) (lf 120410416439491)) (lf 1876173)) (node (node (lf 774704907479523460) (lf 1080980466318344203) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 9150639015030982262860) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 8560172049193664806954) (lf 118761551708356) (lf 118761551708356)) (lf 136905708339416)) (node (node (lf 12416376969) (lf 1008905279020367912) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730989123407757334) (lf 675614716265152520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122610245066955) (lf 3211553)) (node (node (lf 14966841503) (lf 8855401020266358947884) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 7969687071156861091852) (lf 14161584323) (lf 14161584323)) (lf 1603336999258325028) (lf 3244363))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 116561923440716) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980293) (lf 7453232293481722200100) (lf 13758980293) (lf 13758980293)) (lf 62129856913489)) (node (node (lf 1302663) (lf 1117021358502264843) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 8855446079352376918102) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 1044936276002537528) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 14630469672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 7453232278088559411208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12913148743045081579550) (lf 3244331)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 7231889365801174908940) (lf 14295802051) (lf 14295802051)) (lf 127008828350631) (lf 3473749))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 7231952429390097743908) (lf 13893198023) (lf 13893198023)) (lf 1666396739890462770)) (node (node (lf 1812111379) (lf 7527109337371195686940) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 9150621013826612281444) (lf 3959873587) (lf 3959873587)) (lf 53332287348821) (lf 3195149)) (node (node (lf 18143888236557) (lf 1117010363385823272) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 882780299124572168) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690018337) (lf 3473717)) (node (node (lf 55528894275619) (lf 8634103146174271488052) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 909804097925365772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454227497) (lf 3244383))) (node (node (node (lf 1188972292462395396) (lf 15033171979) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1351106279510458380) (lf 131956428636256) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698586323) (lf 7231952430489609371686) (lf 14698586323) (lf 14698586323)) (lf 16712130791)) (node (node (lf 10256777031044682629126) (lf 9150539909450900865052) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 7969624018563054534664) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101272277) (lf 3162391)) (node (node (lf 6375612447) (lf 8633886968994110799916) (lf 6375612447) (lf 6375612447)) (node (lf 1432179319744348190) (lf 882782497342128140) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 7181492323) (lf 3309887)) (node (node (lf 1026919682631049348) (lf 126456051843126) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15637979273) (lf 6493992586751244533782) (lf 15637979273) (lf 15637979273)) (lf 1925227) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3539315) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 123157785346106) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576194228418) (lf 6272631663363885400096) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129856929895)) (node (node (lf 918828892453707908) (lf 1008926169741606923) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 9150548947436481200212) (lf 7449468971) (lf 7449468971)) (node (lf 14497259716) (lf 8560199070791429079082) (lf 14497259716) (lf 14497259716)) (lf 136904768684216)) (node (node (lf 14563942537) (lf 12214255656) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091735) (lf 693629114774667272) (lf 105015777091735) (lf 105015777091735)) (lf 122060489244874) (lf 3359011)) (node (node (lf 1297089471455674396) (lf 9150593961442522431532) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15235342531) (lf 6493992581253686394892) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3457357))) (node (node (node (lf 1089541) (lf 123151745089547) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 126457528238156) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713499443340) (lf 7453250307880231714852) (lf 112713499443340) (lf 112713499443340)) (lf 62129856716849)) (node (node (lf 1695903) (lf 1080949679992406044) (lf 1695903) (lf 1695903)) (node (lf 1369155862660497452) (lf 9150621006130030886998) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122609976631447) (lf 1044942873072304196) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 102814874558611) (lf 15704342568) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 6494019600652427411464) (lf 66524279136309) (lf 66524279136309)) (lf 123710025162911) (lf 3440941)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 7453277316283856453644) (lf 13758931077) (lf 13758931077)) (lf 1044962122311188646) (lf 3178841))) (node (node (node (lf 73735) (lf 1080963973643681803) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 128657222615126) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434573) (lf 8560118002699601379364) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 9150666050922397696102) (lf 12148170915) (lf 12148170915)) (lf 1549291054346977364) (lf 3326221)) (node (node (lf 1279038238836817932) (lf 1035951066443415592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 7969903241739952013320) (lf 105015911211163) (lf 105015911211163)) (lf 6510288977) (lf 3408183)) (node (node (lf 55528894341157) (lf 9150639001836842729524) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101703) (lf 87966299193364) (lf 14430101703) (lf 14430101703)) (lf 13282160193960349040680) (lf 3342687))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7969822193439333613606) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 10671546515) (lf 8486529180390187106332) (lf 10671546515) (lf 10671546515)) (node (lf 12349513906) (lf 747672307484491784) (lf 12349513906) (lf 12349513906)) (lf 1777877) (lf 3293463)) (node (node (lf 4228112407) (lf 112161729380396) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 972854491231715340) (lf 12819325111) (lf 12819325111)) (lf 15369789635) (lf 3195205)) (node (node (lf 56628540153895) (lf 9150503894947532996662) (lf 56628540153895) (lf 56628540153895)) (node (lf 127556637982856) (lf 6789149499130388987926) (lf 127556637982856) (lf 127556637982856)) (lf 1630363545428901930) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 136351925076026) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 7453250305681208459296) (lf 1679437) (lf 1679437)) (lf 13503521126143666995278)) (node (node (lf 385055) (lf 1026943867054456843) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8855464092651374805076) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8560118009296671146032) (lf 52232775720983) (lf 52232775720983)) (lf 16510599358)) (node (node (lf 118757994446984) (lf 1116992771199516712) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015642841255) (lf 6789140484234552836104) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3227943)) (node (node (lf 123705863954589) (lf 9150404814656219037748) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 8560027917512914272268) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 4630585349) (lf 131948911853579) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678565896) (lf 117661971955796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6376005711) (lf 6789194542823244169252) (lf 6376005711) (lf 6376005711)) (lf 16175145137)) (node (node (lf 10805715085) (lf 7527082315773431414812) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 9150666044325327929434) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 135804653068439) (lf 3383707)) (node (node (lf 120409073901723) (lf 1117004865827602472) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405189058262908968) (lf 7305703361494888349704) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 14967070927) (lf 3178801)) (node (node (lf 11476983971) (lf 8265096207105371308084) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 7453313345080875483148) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 3342681))) (node (node (node (lf 1122439) (lf 13690830859) (lf 1122439) (lf 1122439)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1513271053890756686) (lf 6789167522324991524902) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023543)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 5682227753418909384712) (lf 12282388627) (lf 12282388627)) (lf 123709622509781) (lf 3260687)) (node (node (lf 10738704538) (lf 1117018059967332392) (lf 10738704538) (lf 10738704538)) (node (lf 102816283967642) (lf 693631310173995020) (lf 102816283967642) (lf 102816283967642)) (lf 123710025179297) (lf 3359035)) (node (node (lf 99517413499013) (lf 8855274924974350483510) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253893) (lf 909818389160312852) (lf 14564253893) (lf 14564253893)) (lf 15638257893) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 16107044875) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 131957099724906) (lf 11611234445) (lf 11611234445)) (node (lf 8043744303020015894674) (lf 7453340380972290916390) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871)) (node (node (lf 14429708439) (lf 11543085096) (lf 14429708439) (lf 14429708439)) (node (lf 34638441930791) (lf 909801896485748744) (lf 34638441930791) (lf 34638441930791)) (lf 16711950553) (lf 3244315)) (node (node (lf 10805829783) (lf 123156845821996) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 6124994649384040972300) (lf 12819292319) (lf 12819292319)) (lf 15504007331) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 9150548930943806783542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 6272631660065350516762) (lf 58829174317131) (lf 58829174317131)) (lf 129207784521898) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 9150566947541339553850) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 6494001601647080685604) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143398363182)) (node (node (lf 1187975) (lf 1053967664244621323) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 8855419057754612645974) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 8560262124484747264048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991329)) (node (node (lf 1269787) (lf 1116994970222805032) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8560027915313891016712) (lf 135802505322647) (lf 135802505322647)) (lf 12913153249393756520526) (lf 3408169)) (node (node (lf 123705863938193) (lf 116560312827956) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 7453232280287582666764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 128108608643239) (lf 3342673))) (node (node (node (lf 4630814725) (lf 1008900880973791243) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 126458065109076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 7969786163542802956324) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 11879587985) (lf 9150395794262824747036) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8634112177562782056544) (lf 1466419) (lf 1466419)) (lf 9076798002144061571222) (lf 3260681)) (node (node (lf 981886983952629915) (lf 1117009263874179112) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136351858475188) (lf 8560081958509419560968) (lf 136351858475188) (lf 136351858475188)) (lf 8265145767599913156766) (lf 3326257)) (node (node (lf 15235113123) (lf 9150548929844295155764) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 7969885229540465754124) (lf 56630687883331) (lf 56630687883331)) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 136354072559706) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 7453277330577507614758) (lf 5704933443) (lf 5704933443)) (lf 7986798679)) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7231754255613330292744) (lf 1482805) (lf 1482805)) (lf 15101272279) (lf 3195157)) (node (node (lf 1302559) (lf 1117021358502264872) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 765688905285664780) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101264032) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 117659958689846) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253833) (lf 972888576092618772) (lf 14564253833) (lf 14564253833)) (lf 16175145189) (lf 3359079))) (node (node (node (lf 86321394720901) (lf 1053954470104891403) (lf 86321394720901) (lf 86321394720901)) (node (lf 792728653582860428) (lf 8855401037858544992332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 972868784883367974) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 66527500640313)) (node (node (lf 7896026205551422750854) (lf 1026915279751708712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 6124994647185017716744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1558297154224275530) (lf 3473693)) (node (node (lf 12819095707) (lf 131952938975276) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 6125012663782550487052) (lf 5033730115) (lf 5033730115)) (lf 57731139018789) (lf 3293511)) (node (node (lf 127005875364007) (lf 8855464076158700388406) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 747682205907861530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1925293) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 112162668904506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 909811792493494298) (lf 129207314800843) (lf 129207314800843)) (lf 1876141)) (node (node (lf 918820095555379332) (lf 1008923970718318603) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 9150666036628746534988) (lf 7449485359) (lf 7449485359)) (node (lf 14497259730) (lf 909820588586516522) (lf 14497259730) (lf 14497259730)) (lf 136905708339384)) (node (node (lf 14563860617) (lf 1026919677798285352) (lf 14563860617) (lf 14563860617)) (node (lf 101717107957927) (lf 675614718278418440) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066907) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 9150548925446248644652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 693631315811188748) (lf 15235326147) (lf 15235326147)) (lf 1603338648727093284) (lf 3342667))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 117661435084876) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 7969741127546529169444) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 1433735) (lf 1117024657037197323) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 9150593984532266614870) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 8560199085085080240196) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 15033172008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 747672310303211528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195735) (lf 3260715)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 7453250294686092181516) (lf 15369543875) (lf 15369543875)) (lf 135805189808295) (lf 3490133))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 123159664394326) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 7305739405685070168100) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 1812127763) (lf 8486340029205837201436) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 9150639028225121796196) (lf 3691405347) (lf 3691405347)) (lf 66526426882133) (lf 3244301)) (node (node (lf 15944730714125) (lf 1053962166686400552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 891787498379329544) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510338129) (lf 3506485)) (node (node (lf 29140078370853) (lf 8855464075059188760628) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165251) (lf 972854491232206860) (lf 13893165251) (lf 13893165251)) (lf 66527500738601) (lf 3277151))) (node (node (node (lf 145138219294726) (lf 15301927012) (lf 145138219294726) (lf 145138219294726)) (node (lf 1351104630041640972) (lf 136354475212896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 7305739406784581795878) (lf 14295916739) (lf 14295916739)) (lf 16712130775)) (node (node (lf 10256777044238822162438) (lf 8265105201110486532124) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387139475112755220) (lf 630578722004631560) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 136904298930389) (lf 3211543)) (node (node (lf 2080595991) (lf 8855247897879028072492) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 891789696731086860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6913024035) (lf 3350935)) (node (node (lf 30239321546787) (lf 128655075131446) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143113) (lf 6789140491931134230550) (lf 15638143113) (lf 15638143113)) (lf 61030076604459) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 125356808634426) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 7453223284083444187168) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129856929839)) (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 9150566961834990714964) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8560262121186212380714) (lf 1761367) (lf 1761367)) (lf 16577716415)) (node (node (lf 14564139169) (lf 963870381587218472) (lf 14564139169) (lf 14564139169)) (node (lf 101717107859607) (lf 6125057697579801018376) (lf 101717107859607) (lf 101717107859607)) (lf 122060489244826) (lf 3178789)) (node (node (lf 158336117121054) (lf 9150611975841031946284) (lf 158336117121054) (lf 158336117121054)) (node (lf 14161633475) (lf 6789140486433576091660) (lf 14161633475) (lf 14161633475)) (lf 61029942616135) (lf 3490125))) (node (node (node (lf 872488965) (lf 125351036780555) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 128656551526476) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 765702101975515172) (lf 1695823) (lf 1695823)) (lf 7584161873)) (node (node (lf 1695919) (lf 1116978477548240924) (lf 1695919) (lf 1695919)) (node (lf 1369155862660497448) (lf 9150639020528540401750) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 118211661586583) (lf 8560262138778398425162) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 120407060603027) (lf 16107044904) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 7453250292487068925960) (lf 66524279136297) (lf 66524279136297)) (lf 15101321423) (lf 3457325)) (node (node (lf 11476967587) (lf 8633995059783214399540) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 792710505600253964) (lf 15369674949) (lf 15369674949)) (lf 9076843046387410583718) (lf 3211609))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 131955757547606) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 828752498772082724) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 12013756563) (lf 116558702215196) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150666053121420951658) (lf 12148170899) (lf 12148170899)) (lf 1549304248486510676) (lf 3162383)) (node (node (lf 1279039888305586188) (lf 1117015860944044072) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466155454634) (lf 972852292208951304) (lf 104466155454634) (lf 104466155454634)) (lf 53332287299617) (lf 3522871)) (node (node (lf 88255274378863047984037892) (lf 9150666023434607001652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 999887084514967572) (lf 15503843527) (lf 15503843527)) (lf 13282196226605860044840) (lf 3514795))) (node (node (node (lf 352267) (lf 15704342539) (lf 352267) (lf 352267)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (node (lf 14430134419) (lf 8191183122324250886182) (lf 14430134419) (lf 14430134419)) (lf 2023607)) (node (node (lf 12282159251) (lf 8855464061865049227292) (lf 12282159251) (lf 12282159251)) (node (lf 12148162724) (lf 765686706262409224) (lf 12148162724) (lf 12148162724)) (lf 16711885013) (lf 3326231)) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 999876089398591500) (lf 12819325103) (lf 12819325103)) (lf 15369789603) (lf 3227973)) (node (node (lf 56628540203047) (lf 9150539923744552026166) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557845958792) (lf 747680006884605974) (lf 127557845958792) (lf 127557845958792)) (lf 1630361895557480490) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 9150503897146556252218) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 882793493264105504) (lf 44535388921925) (lf 44535388921925)) (lf 13503521126143666995246)) (node (node (lf 647199) (lf 1053965465221333003) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 9150611997831264501844) (lf 11879702695) (lf 11879702695)) (node (lf 65426915254343) (lf 828759095841849392) (lf 65426915254343) (lf 65426915254343)) (lf 1818814)) (node (node (lf 118759605141654) (lf 12482723880) (lf 118759605141654) (lf 118759605141654)) (node (lf 100617327796375) (lf 7305649318299359805448) (lf 100617327796375) (lf 100617327796375)) (lf 1826911) (lf 3260711)) (node (node (lf 15100813471) (lf 102266661453876) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 738667312084975628) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798886) (lf 3244369))) (node (node (node (lf 1409392645) (lf 837764092583575563) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7305703376888051138596) (lf 7449747535) (lf 7449747535)) (lf 16175136944)) (node (node (lf 11879456909) (lf 8486313007608072929308) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 8486529217773582450784) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 135804116066455) (lf 3178761)) (node (node (lf 120409073868947) (lf 963886874261880872) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 7453277314084833198088) (lf 12416639157) (lf 12416639157)) (lf 14967070879) (lf 3211569)) (node (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 7453340366678639755276) (lf 125908377182341) (lf 125908377182341)) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (node (lf 1053944579064422562) (lf 126458467762266) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 765703201487142950) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 46732801187861) (lf 128653330300956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 6124949611188743929864) (lf 12550824099) (lf 12550824099)) (lf 14564384981) (lf 3293455)) (node (node (lf 87971467575436) (lf 1080990361923141672) (lf 87971467575436) (lf 87971467575436)) (node (lf 855786745484361882) (lf 720652908340871180) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101313240) (lf 3391803)) (node (node (lf 125906229502117) (lf 9150422830154240180278) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995717) (lf 96762392346644) (lf 15637995717) (lf 15637995717)) (lf 136905372803303) (lf 3457381))) (node (node (node (lf 9887652997285959254020) (lf 16644104312) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 136355146301546) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7453367402570055188518) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 14429905047) (lf 954857684640038952) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 972852292208459784) (lf 34638441930775) (lf 34638441930775)) (lf 2040025) (lf 3277083)) (node (node (lf 12819112095) (lf 125355869110316) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 6272568601973985820684) (lf 860289795624386718) (lf 860289795624386718)) (lf 8634112179769926238370) (lf 3211591)) (node (node (lf 88859811120685952419553286) (lf 9150566945342316298294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 7453223280784909303834) (lf 58829040083011) (lf 58829040083011)) (lf 1974507) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 9150611983537613340730) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104516) (lf 6789149506826970382372) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13503516619794991923246)) (node (node (lf 1302673) (lf 1080989262411497483) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 9150566962934502342742) (lf 12819226791) (lf 12819226791)) (node (lf 122610110882003) (lf 8560181064089500958776) (lf 122610110882003) (lf 122610110882003)) (lf 925793)) (node (node (lf 50031738724379) (lf 13690830888) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 6494001586253917896712) (lf 135801968320663) (lf 135801968320663)) (lf 105784551419033653416149022) (lf 3457321)) (node (node (lf 15100813457) (lf 117659824472116) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512599404548) (lf 747674509326467084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 135805324288199) (lf 3375445))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 128657088397396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8191147092427720228900) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 792721505079361672) (lf 100066027552796) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691421747) (lf 8855473106447699329120) (lf 3691421747) (lf 3691421747)) (lf 9076770979996205891734) (lf 3293449)) (node (node (lf 981886983952621714) (lf 1008923970718318632) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 792708308590264328) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3375413)) (node (node (lf 8338730055520019054755) (lf 9150566944242804670516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 7969903243938975268876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129454243881) (lf 3490139))) (node (node (node (lf 1188972292462395396) (lf 14630469643) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 7969786164642314584102) (lf 5704933395) (lf 5704933395)) (lf 7986798647)) (node (node (lf 47830836371475) (lf 8633995046589074866204) (lf 47830836371475) (lf 47830836371475)) (node (lf 1387139475112869924) (lf 7305541231908302716936) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16711885015) (lf 3227925)) (node (node (lf 2214846491) (lf 1117024657037197352) (lf 2214846491) (lf 2214846491)) (node (lf 1432179320012849198) (lf 792710503452540940) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1859683) (lf 3162431)) (node (node (lf 1026915284114751620) (lf 119858981978166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995657) (lf 118753162035220) (lf 15637995657) (lf 15637995657)) (lf 16712016101) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 1080976068271767563) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8486511192379956658252) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 8560262118987189125158) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 13872496543862660726840)) (node (node (lf 10805764233) (lf 1080958476085461032) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730989123407855654) (lf 6272568599774962565128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1558297154224275482) (lf 3490077)) (node (node (lf 14966579355) (lf 136350985551916) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 6272586616372495335436) (lf 5033746499) (lf 5033746499)) (lf 1603338648727339076) (lf 3342663)) (node (node (lf 819750800901554310) (lf 9150611981338590085174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 6494019610548032061466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1974501) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p28208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20043c647d790021f5a355c8210d5506ae41081aa8fd320843f447dd90421f723b3c7670ffd1f9e3b387e68f9b1d9c3e647b58ece1ed23cec7670f391dce3b387728f971f2c3fe47e58f961f923a9c7cb0ea51f1e3fd87c68f671fec3d947098ff61c22352c81d0d491db640e876c8c8b2034322480390161912386c8090c891aae401864483571c340d540178d56005a353c6a7002d1a9635280168d431a8400b405f809a017a6e0c34102d20a2c1ae4daf80a236ba6a1c0c7009e350a6bbc15f1b8135a602c8d769a3b199468e41ff80b207fa103c059040d080e02c820284030164100420580b2081207ec05701f9175e33285d6996f016465b405f9ad2017a6e0c06d018a050c091475f90361d7c1b24d7d8e8a1cbe400872e89bf137c33386849a570a1415446f780da1bda3b2c76106cd0f4e02d83d28def049c1208d7d0ded1d863e587648e2b0a3c0b483411a560d9c38a880f0ec11e1e3b387868de3206c3784dbf804e0ee26dec175016136ee01483b89a8b0f4425f46d58a7e063a04dc6d501351c46279855c8dd31c4403d46e18ff61b82369c04d01360134369880f0dd235126dcc62d08a536de3ba86b68d5f013403886af1b4136d627985569b6720143ef4db186fe3662033c04d00cd35466a8809a9b5f0a246954783903a1e0a367c2950161018e026809b0d9e206c35b8063000a34b26d6c04d1b59354e04d8d5301c91de604d86cf0da6206c40786b70ef236b60308007077d36ae02c8297016136960b4806d1b4936a605e855c9b4f0bec0714da5818e0bec3aa4da3805e01ea6d0c431009a0dfc1e04d9f809a0f026cec79308a51b6636c809a9b3701340724d998bce0ffa6cbc5491989365635d87968d5301343544d938d5e0f0a6c8c6cf013534b669681f2900b207c40286449b1f0134106803300bd363635d87389a9335240334d8b809a00d40304d398a92115238cc6210571038e02680e30f961c640f88011000a34e2071c04d0d7e1bb40714d519aa207da3b1c7fb0ec534fe00b809b1a7e1a92394c7cb0e511dbe407876e8eff1d9c3bf47118e22026a6c4c1af03b51b46368809a998b026c22a8cc50d9d361e018804d0286018436e80d89ad335a40c54d47835a351a6c2c04d00ee01846c1c6bb0d8d08f61a0823c9b03118428c84fe9a4701646914d7f80de08f23abc81f0ead35f63fd87269af71e743b386cc8d971ca43e586ca9af302dc13b82b09aef0a5c0ff4d758e8a1c7e400871e9a4f026c69380609a470a5c69147b9903e1ee236bc6d701351e8640f87a09ae70b041704d7185820d126b7c2c105bd1b7636e881d0d71021605980848e43206c3904d6d835216540fc4d6b901e1c526b4c7070d77203c35d4755809e026c6a980ea8e6f20843aa47238e461cdc15546c5903a1b126b3cd29055535962c08d318c8a34c43e84d63903a1c8a6a8cd510e29356e0288d5a9a9f026c03c87118d9e206c3614085807e0212358c03f02b11abe3bf809b0d621b62351c7110e321a8c35786b70efa353a6b0c6d301351aa604d86cf0da61a8c35486b70ef2353e6a780629abf203c3bc4d5d8e321f2c3be4d5b835207ca356c04f0d59038e02f800301c51cde40e87369ab3013c0714d579aa6026a356c6ad0135355640786e89aa71ba46a8c80f0da51ab635686d48e771abc39d4d4f800e0f02372c81b0dc9353602780331a97017c6a4c09b1a4f349c35b4d47853e016418581fe8dd71fec37b46ad8d5a1bac0714d4583fe0bcc0714d359a6a1c426a1c16701c5350640d87108de72074379477590361dd269fc81d0da134f6381818c9a771bac3fd87169a73038c02f8d378dca34d640d86b68e0b1c14699c81d0db934c641088029a5f1abc38c47eb903e1faa696c71901361abc36b41e5853a094a0eec1dd003a0792695c1a903e134a604d87351a4f206c3674d2580b20a7c691c1ad03fd348600f802903b51d3e1d584848d671acc3a74d0d9a1a1d5268fc1b70372194a68ec4eb1a37176c3424d1990261d0640f87409a2f0b241764d15836600aa689c04503bd1d2e410874a9a230b2c19d82ec9a1f118c26c84869a1b208439f4d0b88b611fa684c2bf03da0bfa403c8070c891e8e40a87a28f6f1edc41086f89a0f198c34946b58d6a1edc27e475b8f7e1f3c3ad4d058f3e340e41087b68baf175c3424d01817a0ac267fc5e10d0933f60588cfb833e15723d5c6450f762054403449d893a1e7c41087aa99f30d441a982d704a11d0e40a874299ef118427f4cf5804a009c2bb4cf3853a093a678c29b04a133be22c847c99db06c40d7835499d70d441aa8ce9835e339e14e825099cb12cc25580d289830e242604ce3888a0e242094ce185561c4440d873499bf206c3af4cd7999e335c25f4cdd8ef6336e3fd86ea8b3f166c2cf865299b30b2c1754cd78cda333a66ac0a9005506ce0d881b30ca5334e223841299a3016c34286650cce0f4a667c1790a791a2e332868a8f87206c3e14ccd8cc61a22665c0ab0341332605e82b8998f11443ba8cc590361e4a260c445081512ee26086490975330e0ec81d30055127e256849f022d330640987d3903e1f4a65fc3f90a0532f606881549977034409d4aa58c9a19242d44a9399762a4c2638aa4997713242658a8a9973119c234802a996f06d414d8206996b1464659c46109f9) (q (ReplayFast.packedGroup 6 0x315463485e718e53c7619781ed18e13c6e2b18f198b023a1e74387da9e2f13dc3464f1589de1a2269acd3500c93116335869298430d643494be9988a2fa417c8c209e27198c788c4f70d113c3e27a86889e1b0e5c785c8031e131e9c23e4f0787f232d2782c5811e071f5c3a24f01857e0b8226ac4d51cf53bfe21e8efd8c3a1f2c36b4efb83923be62b185809def0fe42f44ef58b8a1602779c3f909f93bc62b182391ddf0fe42f74eed88fe3bae17087a98e921ea2774c7d70afd3b9e0e48e8e9dcb0a6c0da82009a6f34dc6ac4ee3852e0ac2770c2971db13b7e0238088837706ec0de86529dbb194c0de83549db701bc14086d69db306b41004ed78b2a0f0a76ac0c71aa53b4e038843b0f9d3b461168b3d18e132ae14781711ac1306e2a08522983330642a0854f18353066655854918313b3e05b826d01113b360be834d02713a8e05e8ea29d9702f4764c17901613b1e14a826b035e093a59ecec7167a085c6304ec7845608441148b2a9d8b11ac2b64ec38ac61612760c419082e2d9275fce45077d3af62fa85fb08150c1605a8b6a85fb0bf431e83049d77179c3914eb9805e106403c46cb84ba1b2a5ccc28105062e62365c0770d9635fa091c167018e048a75bc7810c353ad66ca84529b3f00bc6cf4eb38a7e11426eec03b1bb93ac62f3861a9d5f0a740584ead99c617ec26046dd88f61b740304eab819e0d2c299813e9d53030c0638b549d4f0a6405846dd8dba036a752c6a50d713a8e0bb80b09d4300c40304d53809e354a74fc04900553a7633986529d3711042c783c09d3318b41574e9782f6032407e4d5782c2355c0744e9582fa0d34749c29d06ed3a461a68cf2938f09e415dc0b701110ace15d80a10565241e4e38907121617144e449078b92170c48349c7939e24242e389c69d1f15842c04e8d88b2131423f4d658ac23592745c46b0a1d15be2b784229d130afc743c74905bd3a1623284869d071e843e9857f0c7e11f2740c465091539fe0eb82ee9cfb0ebc2464e7b88c6121a73cc7e90e5515be3f487888adb04c4287419d8ade15b40154195833a06540584e7789d2155a73ac6490d2139ce06b814c9ce31ccc1334e6f8a521a42736c78d0f7939ae16083469cd313ac67f4e67835e0942731c07100d6398a732c07100de397a731c44f0841398634783509cbf158c2f74e5d88b6140a72dc0510efa357c6978d61001a07ca72cc071087a1f3a72bc0b50161395600d81da9b6736cc2cb4e53808e021a728c6c50eed393e1e08e4d9b6e0192725c44902e612ac71f8507033a14f2724c035045a01923b2c2850eca1b5a723c035078239166db80609c8700fc0434e4182f6032409c4e3f8a0e32ea71ec6250b1e186271dc4f30ab538e60b1805e9c6f05b417d8d589c6b16241dc83e1090d38ce07e84a5023538c60ee81df059a0bb2717c67d0b9d38b609c813d01a21432391c25b034e1c8a715c5770ca538a61c6838b0ca534d669a81f29c4f1f1c2914e258fea1eec27e4e2388b613f237acdc50de9200601788009c4306946c78d3503e1387e16482ea9c3b11241e94e1b886a1f3a70cc057030202c270bc29905613856336852b0d29384e017841d1b0701846c180789c231b04707c79d08a9383600180609c17060414c8e09861a0dda6dec0571b79381e01780609c0b0a346b04e0389f2049a700c03300c137fe0c283769bfb1adc032474f89ae118c3a74dfb8a9e11426fcc37b077d37de3b3871a9beb00541e04df38506164431386189be31b7c3634def85820d0a6f6c41d00f137ae01780649bd311646e94de78a9e06326f2c2e903c1378e0728d3b03f1005e66d801699c30a0c2c8862719c207ca6f0c49b01d5377e3e78d3c9bbb11ec06d4ddb8f96186a6ecc2f306ed375e1c083d29bab123c2c683d29ba71aac39f4dd18b26373e1bd83c09b9b02bc1bb4dcb8cda1a42391c2810e4608fa6cec7cf1b3934e617c8d389b93062c6e3c7071b8b1aec0304dc3867e0dda6d8c02f00ee35443634da58d76019a6d1c58903b9367e0a388009b37336c6ccc6bd00c10e1e1c383850ca536460b587ce9b0f019469b8d429b0b18b421b84529adb19b46aec52b0d21354635d80649a9b34bc35f80669a7336bc38b8cdb1a8534b66ae83c0866b19f419a46d380b21b4a374c06b0dd120860288d2c903f01446a846af88721aba351c0530d4520760b08d4c8e2b014438a423d80de08f240dc4351a71205614282ae901f01c46cc480d80e236c2405c28f1b4920260298d6c900f03146c3480180d636123ffc1611b351ff62198d9e8ff701ac6d14065809a0192030c04d00c1048e036812283e301440f8407b80d601ea11fc06f047d04960368124824f01b409343c180a60f0203bc06b00ed0ff603883fc877f014c1df43c580a60f121e1c053078507d602881f483f301440fc41f380a207ca0fbc05103ed03ae02780ea81cb013c07240e7809e039a074c04f01d10fee03883fa80f301ac03c424180de09021ffc07107fd1fd640a88068fab20543ea46fb903e1bea353c80f0d4d1f8e40787e28f63203c3d846df901e1b7a3e7c81b1b211a8640d86a08f03206c3fa476990361e023aec7690eb91d263b487488e671da439947018ed21c023dfc7cf0f7d1e9e3e787a68f1f1f3c3c746ff8f9e1bfa3f7c8010fdd1f8640087e08f1b) (ReplayFast.packedGroup 6 0x1bc0a8885f10d220bc4128e7910df20bc0e6882490d321a458c8213187121a6104820d166d217e6128c7517aa31746098b25043e38e242dc84904ca21042ff882b0a2e1fcc20a8001012201b4035806f088e10342078029003e0e441c4850903c6216c5bf8bf50112271c0598bff1612087c03286bf0e760aba42dc06d00d633c412a825101420a740448351170e2e045be864b10ab16542d9886c908320ac28b87f3082a01b403888430c1621143de85011082224a422c06b00de1cbc13381c71069210641c88a70c5713dc31548398d3a14a444c47f380da01c403586070c06227c73287f10f1e1efc2118501072a0e5c449888508ca121427284eb11321a7445345ed9146180c4204265909217b41328517105601b4038886f0bfa17e441c872b0e62340c3c785011cc6217c294863e8bdb2124415807100d621542fc88450a7e216c21185570fe617b242dc8550bf217f43c88733107301ac0378839107621a2422c26510891fce1cb87f290ab0994437485180e2222465a8890908b1a7c31f483780d601bc42888371077073413347f389e21a6c450463f905601c4035806f112e17f42fc883d112a0734133872b0e62340c3c78423072a0e5c440848b00da01c422b84650a0622322f6c8651cee216a2e9c4e50ab9157e0988fb484cb20ac132806d00e201ac03787f31cca17b479385ef10da157c31f8f310ba61a7c3148895084214a43c4888f1a06140a2e9c66b0d26181c7ea85d30d0e1a142d585a9053e0c2c1ea858b105b06b40ff47f390561fc43c7869b1cc609943f9887900e201ac3f8878f0846398c3df87ed0faa01b441d882d0aae145c294850110bd20b644a85631dea20b241dc4f1112a0e5c27588808fe7181c41e88450c6713c4315c5df1f110996038806b00de18ac2f687f30fe21ccc3c7863304c918ae035806f107618ac132483b80e201ac398878f0c521082415c82b0c0a2152415c82b00d601bc43d86090c0217ec41f889f113a20ec13282a7105d20ee036807100de1cac68187e91e4e17bc34f886d0c7e225479885030a52223a415c06b00de20ac7e8883b0c0217ec451884310fb39940e68e710fe520ee7e8806b00de21fc41d85f7039a21f473cc2671cf239927e8c6030c1221fa415cfd11fae17f4304887d1cca158c3f687d51dea20aa7e8c06f00d60734133872b0fd239947e84fd7907617ec4208e650ac61fb43ea8ef510493f5634d88449fa70b441904ef583963bd27e8c86f0bf62152319c63308413f3e1ac8f4a9f9b138425d4ee78b763b9a7e5c29704091c763e9871c9f93009400d81e08ef31de4000800f1d7d3f1e18382029c9f06b410141f59c9e07d271cc0311c713f1616583509a57096c69546a39c9e1a8a79dc1a91e753f0e1cb8ec29f8302f42ad4fbf81760ae27dec35504d633aa7a4c0d11e913eee2a784549c8702cc7214fb984d616247dbc1af03bd3ed6232850e9f67194c1c38fb18aea00aa7c8c37d082e0fea678c1b519e138260be834d053a3822611cc2304263e427d7c2b10c060ae27d6c057063e0c5c68f8653072200aa7d5c5b10b520c7c33880fc9f533ea451c84c714cd3ea626284c914853e9e323864d1a3e0a5c1004cc5850a18c46624d3f80da031c0b38d3e9eb316547ac4fa582a2021a7d1c45b08f93e8627c853c9f3f142409d4f9d9afe1ca476d4f9b85e63a527ccc7670c393e5e3fb861c973b01ac0388b9c8a47126c2918f9582de3e4e24d80e49f23083461b4f8f829201e257cc28305122cb2576caed0b2a2be2713ce270ef5148e37787cd0a453e3640c867e9f1706a441045879e06161a6adc2891ab538861068e209f13198c3424ae39696106c5714f638cde3d8a7c3c6ab10213e1633585b28e3f1dec6af8cdb1ac2002c07242338e8a1c7c1194f83851e369a7c0c74105cd16c62d886470b593d9e3358f669dab059c76a4f7f8d3a21da7bec1cd0b0d37c66f880da9c9f00540028e4e8edb00d4030839f0eda1ae27b9c4f71ee5394672880789ef71e747bcc4510d3e114a7bbcd8f0d6e07bc3e74f7390523dcc02b8055067604627b9cf73065233327b9cf731eeb19a419c86889ee7016c02a83ef0bbe176c2da88471096219c4358c5b057e3dba5f1c49917c5391e1bd8e4698b7211c0e588669847308c10f8c5a9ee333fc15c4dd39ba60b7a59dc209041a2cea7b7ce871d1d36366c682aa9edb0afc0e585611d1e197c6984f6b8eda0e727b4c6630d213d9e02d80590b613d9613582b09ec7016402b836d05a20c9a7b0c213041a30d2164c05900ae0b2419245af8ad216ba6d6c6bd0ef636b27afc28310411a8e35181f29ebb193432881be9eb706947acc29103e53d5e2288d519aa21e5a7aac431082e0fec1ce876f0f093d4e2d18ed89ea3109c7a7c38308153d36062814702493d2e33786929e93141c09f4f479a3e07fa7a2c4fb024d3d0e0b8829306cd1b2e14086ca9e83013c0b786d69e7f0e443294f3d8a12130279dc28903f13ce606684af01f93cde3f787bc9e6b1fa439f48198cb21a7434d8a651ada293a2bdc73f0e921aac40c857b0cfd3cce02c80b08f6f13fc3db814a9e6319ac3484f2f8ac615fa31dc63b0c7a3bb2796c3371a2d3cae0bb8eae9e531e3c3ec4f278c1a15942f44f25874e0ecc0154dbf803636fa791c4e91d093c86023808c9e3f))) (q (q (ReplayFast.packedGroup 6 0x5fc71f405f909201b4038806b00de20ac132805f0bee17f42fc8843113e0734133872b0e621cdc3c7885b0846214c1ca8397110a06f403e8ba717060d3424586490d2501f60de805f0bee09942fc889f109220ac035807100de17f442181cd04ce1cc43c78423072e2214395873710b6214c68185e5082a01b40498c03185a01f40228517011a14040988892812706f402f85f704ca17e444f8849105601ac038806f0bfa210c0e682670e621e3c2118397110a1cac39b885b10a6108468185e500da09340498bf7069a121428b85011126341c41c88a6890b01c473b863f0a8e314a0dec05f0bee09942fc889f109220ac035807100de17f442181cd04ce1cc43c78423072e2214210872b1a06179403685f1037a2dfc24285170a121404449448580d601bc73b8ba90a8e18fa0dec05f0be217dc13285f9113e2124415806b00e201bc2fe8843039a099c398878f08460e5c442872b0e6e216c4298d030bca01b403e85170a02224c2848bf519da024e02281e280fb01c4035882b00de210c13387310f1e1084395873710b6214c37f8d03082a01b473b863f00fa21a444985470a0101f6036806b00de208c046814b008a1524618405f84ca2124036807100d601bc02f84eb00fa06f45e08ba7170612140498cf110862e74422875910b6214c1a68bb70d2a19bc336884d1d2e0bec5bc409380d601bc0388ba710560004049809104b2181c139826f113e2e4c5d68e6503960aac3f887390e7a1e3c35d879d084610842be8bc300ca1154570854107ce2efa242c07d037a01ac03886030bfe212424281dd172512162ff860310a106f603e884904ca017c415841500da01c43f985ad1086211437e87590f7a216c429854b104606f443488930822140c72e8383071e1184442848509ae222a2a5c06d00d6052c0c485591132152c2a98bc88bdb103c206846504ab0e0c24541bd80da01ac6788255015e11141288253005206f420881310a1e2df45c38b810c92215212ac40f081a00a41c7856d04a916b62d6807d00d601bc424826500be1fcc2ff81dd10a22e2a2d6c84904ca017c3f9882b082a16b400e801f04a202bc20645ad9092099402f87f319e217fc03e882b082a01ac2d680af052a103431b8029071217640f1885110da2e445cb8595171116b667885ff105610540358251005206bc0de840d088a21445c88b971712165443685d90b5909e634886970c920d3428742758b2a1a8a03ec84904ca017c2f6887504f202d42ac80b3016e0284275827510561054038806b00de17fc417807d104a322c6438c150a9220f443e8894904b02842758cf104a2094c0d78824905f0004038806f011a00740228251191630b45978c87182a20fc6a8881a84f313ac13a882b082a01b40388edf011620bc42188450eb21ef442d885304f2224c2818e5d08ae122c442482f905617fc20a8089008a00fc04581410002023c036807100de20bc6458c03185a2cbc0a8883f182a019435e87090a960632417c4150112011401f801d011633c4128829d052a21440a0806d00e22fdc61c8b1917a230946288151042638e460742798262144213ac82b0002024c048807100d601bc12c86070c0609ec13c8275113e322c6168c811cca072c3f882ab0f1e1ce439e842308421aec3ce857d00ca11546468b2f0a820f9c64445ed9092099402f84eb10561054036806f1082028c05a840f081a1564014801f07060e3c2f6882f011a21a4245886f109220ac20a808d0bfe078c41b45ed9056180c2f6484190561054036806f0fe63b7c0458089003a007c022884108221034057825110d220dc437c84310a621141608759068d21a6098885f8a1e19441aa4837905601b403785ff106e21445fa8c31185e05442ac8c0d0a9222541cb888090a321bc41fc1cb038e20fa41bc06d00e201ac037842318021e243c881310e6e1ccc42d88368fe713ac415807100d6181c301889f1cca1fc43c78423072e221473b85ed913201c403586030c0e227c73287f10f1e10842a387f289d720ac038806b00de228c2f685ff113a0734133872b0e62340c3c78423072a0e5c4418e770c7e13ac242846308ca2142275c4eb0d3a229242dc06d00de39aa420c01f1d021042417c0a101460944014840c80bf0994424882b00da01c4035806f0a2e017c45185ed0bfe22740e682670e561cc4681878f0a02108c4488395072e3a04441405f9092099428b882b0fe621042ff885b105e0774038806f00d62e9c2ff882b0a2e1fcc20a8c2d00be18d44e38c8d007e2cbc113886e80bf01bc0388c2d00d62e9c2ff882b0a2e1fcc20a8c8100be02cc597821f10dd017e035806f00e22e9c0368c030002023c04580890282054401f8c15165e087c02f482f90b6212413288410bfe20ac28b87f300e201ac678885f01420944129801d035e209431a80b717862e745c9820f10dd20962ff807100d620945ce8869172520962ff882b082a01b403880b3011a20bc1a6882490bf212441582650a2e1fcc678885b108217fc42f887b03ba21e243dc06d00d601c45c1817f19e22e7431a829517862f141288591004606f443686cf089216b243cc06b00e22e4c5ce85ff10d32eb4104886e90bf33c42ff882b082a01b4038808b0112007401f804504a20a7414a8825105f2fec5fb886910dd20960a0807100d6) (ReplayFast.packedGroup 6 0xb2c0988ceb05dd34162ef84de99cf19ac2d44ce188da271a660c447081d32f6699877690bf0afc0e3885e99570ecc2c548fb86da23ea654c975054e249a646c4470819322e3d58cbe864f03dc19349f1835e27c2644c5690b152de61e88b78990f192c3494c818a2e1a4263ac51709f931760aa8159016a0222629c45b197d31461b68f4a986315a474e4c2f8a663b12616c993065e240a612cc1b17172e2c4f54c1b86620cb44864c19866224825d3cba714cd305e601834e982b32f423a4c13888e3da2607c5ff11413036051853c98070b5c16c802a9803196c32c89dc93e30a54128456f8cb2196c4f8432785a20db4337856f064d2fee057853c97ef036c382818c97d313b42464be1823a32fa5d3c32d13c123ee33482d1069e33c447d4b9189de1232040c08101612a7e168836d06a1272e168836d069d27161c1841084ab3da412a48fb86723f4a437c1cd11f521a62ba86528adf33c41a7427986aa339c1a842558ade09e43008411071e09523dfccc10cfd15be2ff860104f2157c2b788db04f2119443785630c0615bc43483f3146625fc0e680750f7e2732437ca6f0adf09e473b860310de222434e8f31112225d4530856f13c121be13c88699cee227a3dfc39509150c06276848684f309e44348a3e84f33da4434886f148617fc434889113b60afc7988a3d0aca0cb413c8a3b0b72196c51b83f30d221a5c3368359146a118440186450d561efc359881109fa0c0424a867e93770b441ab486f933a21a62ff8f690c0221bc4488f3104f21a443368868935f0afc6e94869881e02b4208802701fa02bc01482070706007c19e81e1135229ac49689e7145e072c434486f8c0221ba4d3cf2f12cb3c243ec486f84f221bc2078411015e02b43488029004e192c30182510ab20d540cd813a9173116454f486f8bfe21ba458c3290b6a3c5a441c1cd039623d2437c60111223cc413c83f3081e104405786911ed200a432586550cda227c301825106aa0474458886f11061a742638a4690df220c34e8a5310de28a2458c88311131a7452f486f872e11f2434c39717d1217e19582de8f230e5c741478b814602bc15842798c0617fc13c88911ed23cc44ce8a430e0325bc51d8a3d13b615be0e685b9057e0cb47b742798c0217fc30183f31e6209e42b787011396235a380c78b117115be30082791ed222442ff856f0e021e4446d8ba711a91e46301827911611c06459827984f221a22b7c6011ed222447988b2f0bfe180c1f9856f0e021e4453789c513751e4606b89650ac627144d7470192fe2e44437846b0cda22222b7cf310c0217fc3018be1134e227c4d889c90ade01d41cb82370846217c3c8811d0e02052c5fac1890ab12f864d3896897ab08dc72f44839dd6120a5e8c7e50ef92f3e22c86aa8c87035c3218ec28baf13d42eb4bcd8cc62f0a4bcc6490d2921be06b897f12f225ac4b8886f0cb6159415f8de897930afc32f86aa97830afc16f4081810206640ab4ba986721a1a5d3c8cd178222fa4e6c4231e5216124e5ca6b145e25ec4e2c39700ea2ea24ddcf69146526be51689d912da16e443781cd1e09259606b89e312ee28ac53482bf0cb621bc03a85650e7e1d1c35586ff174d1e2e4d78965138a272c1cb80750ac2108c3c587d50f4615fc2da85b9139a3e2426f84c319de26ea4d3c99b134a25844d38075072e16e42118f291e5d2f16022808c978713dc67f4bc1839a0afc1968e871f852ede15f832d05bd2eb61c78f3e91f7072c47d4ba981ae108c3c587910f461c042408ba79ce6115c08e850e973b19cc2d44aa1898e132c5504b9780ea108a2b7c969139215bc4d84ab98a922ae22b7c075072e15bc72f4b938d3a234a5c8c0d70d3a278453082bf0cb621bc2b2873f0d5611646e58a468c871f643ed87490f4e0b94321848097170cac4984b8994ee1a745314b87866224b25c1c331123d2e0623981370a1d2dfe0e58e8e95572aec2628aaa96fb0e5c6774b798ce216a2597c389088a1032473c4c711cd2c961aa8b19869e05f409d49c78cda194a4dec32d0662244a1dac3b50915229e3ad8346914b213451c48a19142228e34e869b14c9228653c869f14cd220e52e8a7314ce29444f5845b1105227e4d6869d1345227600f81e0913311b401548978c860b7a44ac1930161224e1ca85b51e5d22461b6866f0d31223e240888d8f4e1f62445c46f0055222626e84b8910b05ec064813a910732d415f85650f550b8640987410f420b84321847e910304ec1a8447d88b63974682847c90ff39ac6868d6e90fb1fd43f685ee90f7268c34f89aa90f3298c34f8a7490df0cb4780485b91e6035c54d485582e602c2429c04f1aad214608b83e30225213634e8a42909306d414d8256908b198c34a4841898621042a0854f183211ec5e74841908232a42a28c169087132c26289bc908311ec5f08545179920fe2db8f6e907b01747684839809238d241bc1831c6520be1be8f549057170478e482580a232aa411c435183520360c28eaa9013110471e47f3842a33823f8c0bd03411d6610b8f608e6305ac7a2472b88823b5a37ec2991d4508f6145823c8c7f10f440745f1887220322d6c28d1011152e0db8fc689d701247dc44d788623e42242c17f1f3d108601b8f8e84cb16dc747424d85960d3a0dec17f1e91024e2ce8fa680fb)) (q (ReplayFast.packedGroup 6 0xcc44934d1b88e6143a616c215045a2c825c5cc1b171626b260dcc1b1859344e14a82b49a233a5c08a45878b0e0b7a12accc104a9343634d8a7499f304c42894cd584c236c265ac1cd03962402624c5570aba14bc0ca4c2b9856313c2f38c48985f204c33f454d857e0e4a26dc4db0a99304e34d897c97c3171c4974bcf88b611645224ab38d362902546c55f01012a2627a8684950314a42b649af89e60fc243cc66509e2346a426c4f10ab9099669882648e3b066c2ac4711833615722afc19b0e21150e2978690875b116c2308a8c82530dbc34940818252355c1d6808111122aea280cf37197d138e0d78d12875b1a741d6440389922a221d6c403025302040948b88864f21e416f41298a0204a41d683270ac6138c04089ae825304a4165884c8a03138c2a143ad875a0c9a271c4e301022e22271c69d064e343c193856302520b4415e8081114229444f5860114660eb42718a5c875b04a4328855f0262144c29a848b02b2109c2f6412981022e2419383ad0a0204a404085630e3a26be4ba81cd1a1e294c6288a4708c226ba38ec1290a8515ce2b98fb08af7196c2bd450181022e24193850101021c7444f86790986158c09482ef1d0a121c0e084570b021f446818ceb023a02044508a530c0232fc514471d8ac61404040889f02520bbc0e082ed065231444f089270cb6171c3df85808a0304a404089c30252020419382ef19d604c4559811d03822b046878aa708c214043e88d03197e22843008a808a031c7476141298d3a0c9c6878c51010204a42808b89109a02042b188a10c0229444f58a33057e138a426c081113d1406193808114ba0eb6098835108ca157c34783ac82531a740408b8901020bbc6758131025204740e082ed0ac6228452e860114660fe4498884d0b021f446818d810a02294428b8dca909b16d42dd8a731e6231146a385b107a2112429e471d872a2fa22cbc5d90e3915be5e787d08a9b0f441f44327864e355c44483270807355c0408a6e864f100c4ba84030b2e21342a6856f185e02045c4889f0ac6294c0e6845b064e26be4f08ba70cb626ba2cbc84d0a9a15bc6178403059602045c488a10ac618045298a290b2e116c1cb86790afe1f441778d0317c233aa426c4031471153620185438102299a201c69d010225fc040856f185e2134201869f14ba26b453b8a79039a116c2a685430c0228cc1fc83a31f8515363008a33072e3f0c4468fa288071a74201447d8a721a42201c2cb185e02045c488a114ba180422d8a3308fa0fe41cb85430a9a100c27e496585023e7247dc62d050e359a2bdc2bf065a1aac785857b10220b7c2be867e916316e42e3894c8adf020445888fb171228e444f856318a22e9c533856f12ea291c4f081cd08b226ba47dc8b1010221345c4869d113e158c528897f08b2073462889eb057e1984322874917160b7a426c081109922c604082cb1a1a22c445086011472298c5238fa90b2d10063e984011df122c668682cb01022284426869d0c0229745288a7714663ea423e48038f52120235ac661057e200a271c3f907690b5e4468fc28103020416b8d5714bd0b5e6ab80810d3e2f34536408185ae30bc68884e3010223ec5318d0f0ac625d451489a31472278452981cd072e0afc7e186890fb2130c3d38fa285af138c6ab86b505ad224e2778f8890f33c0c76142d78102298c688808111f625d44d18a47147227840e682d689c7180404088fb13c2344443d82bf10f2158c4ba81cd0d12138c3008d1110f602044ba81cd11f6278443c8a4705ae398c51c46898cc63e2434485b506523c6216bc2bf0ac6116433086450e1a1d243eb82df11623be2040c0811aae0b5c35ac60b0cc639a2201ce6d083d0ed6330846108050b5e040869f0c0221cc43c88fb0ac627a46888d0f10f6293c15f866105ae296c230870d0fae224a16bc13108ca38fc28983b505ad0e8e35a87d082af0e5c22c89651f850206609869f0c0225f452088790cc623ec4f48d1110f6073415f8081149e138c34483291f120b7c2da83a281031a7c30088fb13d221ec0ab8a5b08b621e42b185190a6e1eec27f811d0101304e6ab8bcd0c151c761e885b08b2f294c23e8a288a6f0afc33087f4885b04740aa442585b209e2201c7ab196910060e082ee8793158c2f543ad9dba09e21a9c7330fb50b5e2018c0282af04c42008e3f0ca20b5c289856d06a610a429b836f02ae3dcc0cc80b087473c0c77c4393839a3c6a11ac71d04690b5e1a48d06810313dc7c485db0cc61a247318425010102a62b2865f0c1a020e0f6859681033994040865105ae0b6405484bf00b60f241eb8ce3085a020c01540a981520e4c055836f0a7a21121c9ccf906e237a2054c2d905ae304c05483a3075a3352054c0a90c9e1944216808318060f1c1c94de98a7a3da2040c27906aa0d446f48023053a0dc41e680809ccb04040aa4e6387562fa2212cc2f080238fc32885130806109421483d307d6042c0ab4e3f880209e41aa835100460a741b88080880314d42008510879b14e41e684ba9c7b111c29e4e399e6e17a25c8c02908e9224e2778b9111263e225eac1cd178111f61fc83971f4611f43d2811d0fde2f541aa4de984f20d540128de89c6b340c3e84e339c520f4a6f4c02908ea06ea4d3c397134d374e15f845b1dd9355e3158c0e9a1b) (ReplayFast.packedGroup 6 0x34bc36085ad05e635840808e4700c22d5c5b2802d02be05940b18b5516de2d8c0648e97096a12b40d9880d070e00aa82ac10116ad06460c88b71043241520c8c3df16ce01bc1488595088203fc5ab83e516ca0dec02883e716d62db41e0854f0ef6357c38487971ac206446fd816502be05048248b6f1f4e2d5282ac10516c11fe630e88230f8e1fe2829c62516d5384621b82290c5a3844033407f80fe056a828c88914dd129e52f84cb1475128625384a10ca512ae25584b11a3d3c062b08f00a09f290c46d80d7135941364b78975099625fa825c4b70ca541268238bdb08362daa823c41d082e2da26a8cd511fbd250624d8940a08b058424c80e89f7710cc7dd5043886e40e2820c049077140fe20b8fdf0bce40f63ca878307f93f7e20b8fdea0770a4410d8062a07311546ca806081db03b406950379af6114a758c443103930a61468eb0826b04d47e24b419aa61c7c58ac013077d083e1078c4d18e208345a0420f9852086c1078b149853307c1138b2096572cac614822f161d2cae1118225165538fe1aa817d069d065e0cb855a912b22546168e3ea06b033c09c50339206220c4944ef78aca3bda0a7c07501ae053a23fc459098e11fa71cc4e51cf935f61fc8e3909f9199633286848c9f192c32785a896672ccc131cd7d04c540c65ac857d16c940be0a2818c9feb357c1e0423384660b8a3f6c029004e0b6a29bc46107f214dc3f685e890d319ac43445138a263fd42864dcb8a66372a816c69b149d40ae34e89e0a0530e5c797435384d20d4c2c249c1938226da813c0c302de03924e0c397136126260bb869492c714246674905920a27040e4896290df21bc4c481c71295190632082dea04b084c13a50238ac234c6698857ea0432acc521501f8eea1daa728cfb5083239427cec16d1d0535d601d8f9c8107197c04142319aea08c280ec1cb06560afc78d501b853e349466c8376a0330a7c7a35017871e1414209501599020e8a24ec3970939404e336853b0d29346e0bf8d1aa02319ac2d5442b8856403e3038edea01b13941dc4b03809a013c0298b02a01708b43188ff2982f00a4011801d182d2fde061816117ed3b7601f8edc84df09bc15943a388b6158c1cb857f07f20e8a24eccef08b21272804c4611de532560d68319053e07fa13ac44104e931860b186d8959b31848048acd192a08246385009a01208841078c58a01330d410a8c1e98c33184115822504323072630cacd041608746304acd988230a41088c4c958b2d945ad8b67088206941bd8d2c92a32544562895512be16dc4ac4ac392aa242c0e6890092a7071c0e489c892a32b0c56689530b7a2542566c5b90b86255a561c5c10b8e17245614ac5959a2b242df8ac4959b16ec2e28acc9ff700cc7fd5007845a019a802c02f00ed400e06380e4a00306ec1274fff888e14247a74ffd888e3d3a7fdc21f00c93fe61bf843907813fde06680fc868b0b141a24ff582fe04e2694c2871a523a627f9c281055d3fc63b986cc83b701040f0860703b53fbe0da829b03fd3fb605d8feb852e0ae27f4c44507120f4a7f3ce5b07823f96007801510413f8e1c18c8c9fc3110c30f4f018b72166200bc3031fba013c00b450f8a52143a6ddc0d71e0136366c6806483c701246dd81e29fbf10c422943918c9a143c289839119193f7617f830302da03927edc44708151026204850c8eb71d6c27f4c9f8b2a164464f4fd9809a352a7ebcd1f04053f560ed8eab19e51bd601880c502861bd4092454b8a960f4c71980290622080a7e9c16f092a3a0a7e8c43f1bf13f1e21984991bf13ee605c855c9f6b10e41bf83be9f6303140af81249f5305940c64fa78192121236ec0310db93e7e0b380e49bc305bc6f04f9d86f63e4623d839c9f1f3c04746c7a91d1939860e5883e8adb192c32481311cc215b27bfc66310ed3dde2768e849ecf0b0435542bd857a1aaa7b0cea500c93ca633b8f289eab13dc7c44f4986523c4a7a2c5d91ecd3cfe79681e09b5b10cc6d64e99850e3a62794cf7f10c53c3e33483391e1d3c760288f769dff01c477f476582c61d9238fc04f0e3d34b62ca8d2d1eb13afe0b08e828fff36b466d87ff0026000c75f4ed580da3b5268ac0411a293c661e884e107dd3c2606b8d729deb14c42ac4eed89d2121a775c5290ab13b46324864b01a504b6601802b025a11bc7684edd816602225d3cba713453b5e327864706453b4607880d29cd307647344b839706266a745c9a106622492131c23904c5149e2938e8a9d8b066c0ad43a98752119c2454d1b830a0d42097c12f1a3537b601c8dec9d570b2c1764ea382fa04fa72ac0251ca93a761c1802a9d0f039400587ce9d07030c0724e798bce08fa739c38f0815226602b8181019a226407e4e7189d21232547c151023522e61d688b9151d39b62ca8e469cd30b3417647598ce60b54329419383262c543ac8c1e9ccb267c1988922983330644ce4231838e08c2599c1c71add0b3616682cf00550b5616982d48327064c59942d585aa00aa6abcd571345064e10f8209164104ae095819302a938fe5a08c95042631c26f4c15b02b2064c09f4b3d8336156a599cc590eb22cca3bcc0530ef1225659e822f0456086458f419983322252616cc2d18b2086c5994ba98cd22ea24e9c2c1057e274a6c0c877105217044354d5794ce)))) (q (q (ReplayFast.packedGroup 6 0x46c5b5907507aa2d9c1bf8da11b6e1dfc5b886c100ce3804030821716b200b45ad858920b941d65b580bd16ae028c04f8b651d82362c35b86c10ed21e7426b845109f214fc2a4853d16dd36de11783c11b6e019a145c06f05163582839ccf316cd41c680d8b6a9d3f088c1068b61061e2d6a1c3c3871d3d41be02c8ffb00ca2d6401681ad006a00ac1c38b649d2f18b45b9460f86fe10c41f28ec10c1e058c0b0815f16c62d4c5aa810716da37ec5b987971abe3ed41e0848f0b2a3a5c309c31916b5183e1f28ec116ca0dfc029843100e2184c1e087771abe1e0c3cb8d6107fa3f7c3078b728c270f94760861320db0f9c5b6461386fe014c21880711bf61e543c987830f9e0ff43098b72a0d72d6c834c59516e5419e0838b6ca0cb2d7c10f82870c5a3b94155825b16b9151e2a38454a0c703f45a950478f9e406e21b8b729dc706d40d6827d0e1f02ec14b8fae839f06b45ac8db9036a0f7c5b881b907b2162c81888fd1b562d9401e83dd16ba068c7718259039e1c3c390901b02ee05cc5b1823d16a9406e5b58b6d16ae153c4a585310ab53b8e0d681b516b236e41ef8b7103720f642c590311dc623f65ae8b5916be09f412d88fc9b7306e40da8b5d038202ec5af827d04b60f7c1ec8b710b1640c447ec22111f92a4e1438b72879b2dcc54980ff16a6406c5af810b16c23e5c5ad810d088202e402a83e516ca37e43bd8d5f19b61e5c6dc82f305ee3fbc5b18b5d02ee0a7c69280b116b209f410e825b079a23e26dcc05501d205740b6816f16c62dbc14f80b116d6111c8238db8a0372a4c22083e516ca37e43bd877d1abe336c697879702162d8480d8b5b0522165417c81f90022039a80dcb6107ca2d9483182f305ee3f2c5b185db02ee406c5c55063817203a40ae816f1b562dbc2238fed16d22dac3108fde95272a4c24c873ca0b71cf42e5c5cb20b541860858b60a0b70eec26185b507d1172e021843316e6163c2e5905b0785172e1568b5f02162d84312858f0b96004c3bd877d19b61f947178219044a03fc5ad8b5916a6348c24c905f85e6039a2e5cb73055a163c74d862516be1df408587e516c238bc33e8219044a172c5ad8b590af2348c82ec1ad1e7d416e24c8a92a0b318c422a473d821a2db2391ce4516b606b43c087930ece1cf43fb8d5f0f96110402984550a8e16347728ed916ba0a7c76d8b6302da2d4c3918203061e2d82391c2291fe5151e22087fd1b420f0c2a38b690a361c8c5b74bd18b1e40c474d8bd10b99415e4168b58a07738cc5b350259a862d5280cc37f06fa2d9c1ec8b649f1701bc7c5500185e637f65ae8e9516a9207e0fb881f1a8200046fe4f9796d639162ca84410c5a37dc5688e4504222d84088810b16da2d5c7dd87971abe0f041e1837f0a8e124c5b48cc516dd391631682910b2a11047cb8e098b2a11046af8d6b078200547ac4df7852240926b3c16504a533ce2198b6a952703fc5a9431d863a2d746ad871b0ece18642f285e716d21fce2848ce2863b11240c28055053a3abc1a680b9037a2d5c0b08b530966390474b831d00fe400230bc591042a356c38d87670c2e179c5498b68800b189c2c88215050601440d1800d002a00140d48b5d053a094412b8259069a0aac5aa87391abe1aec74d806516ce2b443f98b6f088605ac1a447f380b611240c28eaf16d602e421b88fb02be2d5a30bc6270b220a0c30b42538c4e164410a8283069201bc036800d16ba2d543f981f3069a0a7412c871b04a61d9c2f2861886930a0c02888210dae359c0d181a90f9609645ae86191d2233cc2f2834904f137ce2c88d3520752a4e10a81998c4e164404b815d05062dac1568b6700b611141c48a931be62d8c0cc8eaf16ba356c38d879d0ece36e430c84150bca10326f9c17102d22dbc2848b5495270e2422286270982104c20a85e508a637cc345c7cb0f3506665b582ad16ce111402d82a30b6a18dc313828303322d540af816702d62d5c5a98b6f09663fa40808103033e1a2c5b68e851526257a0ccc591012e14245b7816f02ca2d4c5ab80c903323b345ae8d5b1f321c6a0ccc0a1033134d6000800d1a69369e038843100c536760338ad099e3369c5a94cc5831205840af8b5310732d540ad8fa68e4710cc41c87f70f02357c3c983c11b720de400a837b082a1c8c5b24839850e18b4219861c8e47111c1568b71050e18b42198ffd191a142428285e516aa20e40b4815f02ce2d645b18b5716a61c8c5ad8595041218646fb81f28e47015c0ae862d053e0c64058880d01722d8456882290e4620267f78b5c8a8f003c143862d0866014c36c8d9d0f3a1d9c22a861b082a0dfc5b483790bca32342a38b6e855b0a1c316843300a6382474c822d045608541108ad116c22d6c5ac810b1a8e2d5c5b18163055a3a6c1bc800f06fe1b646628d9d16d21d9c2a4841510122dbc2f28c8c855b382474c822116b208b4568822b16c2042c5ab821516b6351c5b181630c5a0a1c15682590866014c3be8d5f0f963584404806f0bca33c45ae4e098b1e0a1c31684330e6a1e0430e4d2d8f26041c5b68fbb0c423efa406d05502be05940b18b5516de2d8c74b84ad096a203480c8b5a901b3a5c2598e0916ba2d9c0828ad1091e2dcc406872b000e3912406c4410b2a06a4037829100ae014469683c1041a1df46af877f16b2) (q (ReplayFast.packedGroup 6 0x2d4c0c38b56903b124c24fce271fa10cd624d83c285ef0bcc04f80ab03fe3fbc10281ad16ba2d64037828d05ee127c19a8ad085ef0bcc7f78b5d051a01bc05581ff035a2d64102815d015a2d8c17b8b61103a073c0888b6716da110447ec499168120765688187103a2dc422085a316cd214e0c38b7115a22d8c0ae80ab009a214c179882d1fde08145ac8b5d0b462d9c5b9844105161aec7004853830e2dc45688b63015a02ac3f38b5904462d845b9829310d22d9c2d182011dca152c5ae848f095601bc5b7844310a521a60ae8293088221a424d8b6f02fe2d5475488fb80da1ab2434c71f10a601bc3fcc00f16ba0f142c68ee48fcf061c5b88ad1015606b44168f531db22d9c2c68b730882391c5b280490b123cfa0c3cb73030e2d540bf86968fc73fbc0378b5c8d5309ac15a41878fc60574568806d030e2d9c2c784410d52031c11381ad16b1061e0c480dd023a061c03687e3015a2b443f38029037206b40da84ab16b20f4c11385a7103a347c21e836516d11f9e3f18ad120fe031e063806d02ba02ac36947e381562b441468293050e2d745b18b5f036a06040be8b5316aa0dac5ac8033044e361c3e4c2f303fd0dae691836b1d8d185e02d80b11d5e0a7c14c8b5d16b62d7c03781a9212a185c7af4789852210bc30e4753804a060414f81b9036e06b418c8e1916b21cf42178033044e123c3a98b671e72412a3a9c58f1c9a0f0a352c1fb0b46169c5b9833516e2347c56886a516a6060479c46a5835a2d640198227036a2d74146806f053e008c24f80b1085e11245b7816f1fb1127e0bb818516ae3ac45b74335836a06b414f8575066a2d9c2d183d916e2162c8188ee3056223f219ac32316ae06d45ae8b73051a01bc0fd81ad053e15d4012858d0776110419a83c30d4a2d4c08281811f561cf42d08d1f093e2dbc0b28d928d4b0c8c5ab81610e3d0cd6012848f0e7a2d4c19a849b030a2dba06fc1b516ba01bc0d68b5916a61d4c14f849b16de06140d1858d16e60cd43528b6901be2daa352c0a3036a06dc2ba802910d20d962828ebd202d0cd65ac8b5309322db424d8b6f0346008c058844716d62da406f8ad102222d841f3833506ca2dc206fc37f00a600cc6d086af0eee037c3524753836a1d468438b5c8e7b060407e46f9861636dc5b046a7893235645b68161021e2d5a30dc44716dd18560b6828a8ba302f46de45cd886600cc03286c10f3a1afc3f286b70f021dd45b986250b1e3a6c22985cd1b420dec21187890fd2185430e828d1cbd172e218837d07f90f361ef8b70807b0c8c5ab83bb07ce0f945b68b65158a00f47dd86210c5a3fb45af403d807a0dec21980530f2e1e746af8fc71bf20f045a9848f092616345b78ee503062d7403781a7051a1a9c36c80c1211a03f21b2c3230c4a21445b2837b17a105365b5814d066b0894199c3e716e10536029832316ae058421982f7066a0f343768d550ec21d4c383828b0666062c0a6806d06c90d861bf83c0829b053437c87371cd60d821e6c32316ae05840298d5900160d961ae809a866b0c8c5ab81610e12154c0c7432386462d9c1e68b7120b62daa191c10b066a03fc2e885cb079a2dc402a8b61044a08ac5ac8b5f00823b8469185a706460f2c16a433581fe17442e58b63079a2dc45a9861b16de04342248b6d06ca042c5b082f706690d962e88055017205e4058827f0b962d8c830875119be05b417b83648c372d4c3f3858d0ba2172c5b1851702da04345b684950e7a186c3e487e28c3717447728b5d16e6110c1e68b710f96186c2228b6b16d21894614461b8f961d842e88ee516ba01bc5b984430b962d8c149816d009e0f345b880b9039e36ac1018b5f05e6189c7a1861b047223ec5b547e796e6110c2e885cb16c60a4c5a9816d079a2dc40868b6d092a2dac31287f88fc7208c5b5473d8ba2172c05580ad039e08042d386988cfb18c47ef45d196b62dcc1e68b710b220a4408680ff02162db45a98b61043219f417c81f70e361f9c2c890530b9d172e2e58b71079b0f7c1e68b668b9704345b6810b16c217445b385cb16d5174602a80b902ee0a7c0588b6b16e618942248b6f085e425c5af822b0e7a19f42a084550f2e1f8c2e88e2f0b1a3b641ec9030a12f02e414f8faea12b16445b950938b1a0a6c5ae829716be2dcc027827f1db60a2c3e58d5f0c3a189c5b885a307862d9a77ec29b16ba01bc14b8b5f16e6013c13f84370c5a3bf2848c16d009e0bec6f18d610eaa35ac00881f89bc7002c0068de29c8b0a7c7228b5aa11f423c037827f1b27123c2c683d116ce014c6c9508f96e611041e88b66a11b05840b1908b96a60c645b1508987aa2db2841c0bb15a202f45ab8b6b0142420c5ad9089210a0802844c0bd16ae02ec568816100de013470086b70f9e421e1468b72a10b10c4219843516d22d9c5b784ab1fd1420e0378289041a406c40e4dc38502096c6e18d7ea10316341e14d97886a365a83fc43716d53a4e1a681851d253a1e3cb87931aaa3a1a83ec3df0c1e2d9a83dc055017602c283ccb5720e20bcc026805d02360c3c1868b5b16c60a3c0b187cf1c4201bc0008b5916ba40e41358dc98c420aca1aec29316e504e6036809100022d541ae8dc9067e050409c5077813a019c7008061042e2d640168b5b035a3a7282ec05d017a0ca4089907101ee) (ReplayFast.packedGroup 6 0x187a08bc28d1cf103d68348feb16b503ce38f83be818f10dc0634091802209fc1438090818f0584027854f0c4a3a1c22a4091a0f62d7a008cb6b20362dac0ae811716ae00445b1818102fa06145a98ea916de15240488b6d092a0394377879d0f6a206c34d84d081230bdc56880f507ba2d9a008cb6b01e60bdc5688091022e2d5c0638b5b00a20574147809b0e1200445a9818316de15240c74011818e2d6c028809102ba0a3c6b08d6b05f607e400886ac812303d45b380c716b601b40488b5502f605f40bf8b5316c62dbc848849507ba2db217bc0c716b60bdc036800100162d540bd817d16a62d8c6cd8e3685ef045c5ab8b6b018e2d6c0ae82f716e2086c19a8b6f0a92019c35e8709031d0bde17b8b728a5b3584199c6bb1b150bde07a8b67018e2d6c028815d0522358435d81879b1605ce1eb8b64822f031c5ad815d02ea05cc0bb833316a503ce07a8b67018e2d6c0798ad107be42545b840f3822e031c5ad828f03de07ac5b182f701e5045e2c680f516ce031c5ad811716da1a945b283d716e2086c2968001030d1a960638b5b00a2057401a8d8b030e1adc0f686e50f9e01b40058b551ab205ec5a9411781ea2d9c0638b5b02ba0f6c1ea8b7116ca086c01a8fd900e201b45b48b551fd205f480940f596e62dac08b8ad1018e2d6c02880f516a610cc0bd8b5500da05740c08b63051e358435d8d5f0b2a154603080070781045e5b5843301ea2d4c0bd8b5500da05740638b5b00a206045b1828f01361f1c6b08d5f03062dbc08b8b6d0926208a07acb6b0866031c5ad815d01ea126c5b7818502fe0cce5b18b551d520a3c17d88fa822f0f9c1f18b711ba22d9207ac33316d6045c5ab80f516c606145b785490866057471383c28667031c83540f596d6045c5ab84330ffe2b4407a8b6d018e2d6c14790910b260cca08bcb6b0866031c5ad817302f205dc5aa8b6f16c6126c40540f596d610cc0638b5b093203d45ab817302ee2d544058b6281eb2dac0ae854f01ea3554383818e81eb031c5ad904501ea045a296c0c716b6086c19a8b6f00ce1adc35d86e5104a2d8c0c0817d16a62d5424a8ea91f3d0dae1b58b72830f031c5ad805102ba352c0368b5502f605f40c3436b84360a446f94335818e2d6c0ae8183030a2d4c7c18b62830f33c45b1411785f62d8a07cc25708260cfc70140f582ba06040be818516a63aa47c98b6e81e706040be902516a5031e06380f915a203cc07a40f981f2031c026818316de06045b1818702ba019435d81171fde2d74145844316e5045e07980c681f3031c05580a5006600d45ac8b65035a08040ff8673062e03e41c340c7818e0cd45b880f505e60c8c5ab8b7316a6061c0ae870f16be0a1c313836b022e03a4157873b0dd90dae5b9828705e6061c0ae830b16c620543af8734866b03d4179833516a505362d18200818f2d4c568814d018d0bde66d86bd00cd089621a8fd8818f2d5c0bb8b6302f22dbc0b98b55044a2dcc2218293018d08965ab817716c605cc5aa8187036e06d45ae83570682245a0a6cb7315a2061c0ae907f05ee0534000800300661ab45ac8287051a1f9c5af836b16b905360c382f702ba0534032800b1a6d0536026818702ba0bdc6c38d4b16aa0a4c0be8b62822f062406e811701ea03745b080ab07ba2d9c24d8b6f030a2d8c76b814d16b23b641f38b9c81eb0c8c5ab8187015a02ac10281ff1fde20b40db81cf16ba2d9c07a8b53044a04445b684990d4a06140bf8b6316aa0d5c1a089190a5a154448d46a5830e3fbc05581ff036e02b40e78b6701ea2d4c102882d044a04445b6849906462d5c7e6890f05ee2dca112cb5316b20c8c5b08851022e053427083e716c62dc46448185206225045b740f596ba06040bd818301ea041c5b18b5506ae2dbc5b68341092624620c3c15d01561a945a9818302ea2dbc5ab81870ec208144168b59020a041c5b08b6d044a15145b98b7108860f942d18b65103a2d9a3b0c6a501e62d4a352c6a50ec2061a352cfef16ba01bc05581ff040a013c04f818706462d5c42983df07ba1a945b88b7316da2dac5b1828d086e18942a78e0f18c121a60bf869490a72d9c05581ff030e3fbc5ae806f037208140ae8b7308820a3467383e711fa2db23b0c7610b1a214c2d18b7316ce0f945b282f306462d5c220837b10d20f045b1877b02fa061466d8ea91bc22dba429c1fb16e21c3c5af822b04422d845ac833703b51d8604f80ab1db208041028b5905e60cd45b8822116be3b8c158433586462d5c1f383e507be2db45b28b6716d6411466e8fc6830f05740558ad1030e3b641008ee5040a2d645ae82f31d3e088c5b9806f051a2d4c5b0830b10a62dac5ab908502e63aa43564187830e2dc4568804d02ba027c055858d0b4616845b98b6708820cd45a9818102f62d8c5aa829300da391c36886d716ca358c3e5861d0c421d840ff8fef03462d7411e8259054e0ad45af4761814a07ec74f831701f20e1c5ac4335830e2dc45b985a316ce1104562833516de06140bc8760958b2b4404f80ab03fe06b45ac821f1f5e2d7a3b0c85316ad0cd65b3849b0b1a057417980e90dde1dfc19a418795a202ac5628227045e08b45b78b5916c22d7c416830f06160bcc5a98b63030e2d5c0b98d0116aa09ac6a18b5d0dda0d043b08f4316e52b160c1818502f2))) (q (q (ReplayFast.packedGroup 6 0x3f9a1ffc32304ea2b42002cb73087a0d841a880f116c6169c5ad805101922d5406680cb04de009c1ff83d30b1a19ac32985710b362dc48298eff0c3a057c3fb8b571ad617440f9800516bd0ffe5b9843d0b4e2d6c02880c916aa01b4065826f091e33945b7816b09f6026c3e3852486c300841a880f116c6169c5ad805101922d54036826f047a2dc41b08b6707ae0f7c5b28b6b15a200d41098b5f0dfa2d5c0af8061208e1ada1b0c02100220d440788b630b4e2d6c02880c916aa01b413780c1004e2dcc2ca8f9708822d7c83d86fd15a22d5c5b5821702be2d8404d86d70d5e382c37587cb16d20cfc09384f90c3e1794209435181e22d8c2d38b5b0192032c1b0835107fe2d9c5b98b5d1f2e2d7c0c88ad1042e2d841aa8e0a87ff0d442d38b5b06c22d740d4842f01e22d8c02880c916aa01b413780c1089211145b78b6916e605ac27d85e70db21bdc3c3833f0c7e4064568821704262d847058b5e86a3169c5ad836116ba03245aa80cd07fe2d9c224844516de14545b48b7302d613ec2f38351128d0ffe2d38b5b06c22d745b981a9085e03245aa826f1eb2165438d8f8b0efe05ac1ff8b6f06fe111c5b44361885e03c45b185a716b603245aa826f06c205ac0af8b6f16ae11241918b7316ce2b442ca86a3042e2d842a8c30d10190d8621780a30b4e2d6c02880c916aa01b4137809b0dae1bac3e58b7306c211145b385951f2e2d7c2a885e50e3218622a8c0c1004e009412b8251067e049c27c860908210ffe21783c086c303245aa806d04de10bc2d38b5b00a2026c3758b731ac2357c060802516d20d4412b833f0e620d821a8cb6916e610bc036826f00a21b643c38d610d76357c2f2835109f60d865b7844916ce16541b04351885e0ffc1bf837d16ce2d941ec83d715a22dc410d8066847b004410a821b16be41ec56840f196e60d4407880c916aa01b413781690b4e2d6c02887270db21e1c36b87cb0aa22dbc11e85950b222d9c5b88fe916d20f5c5b584fb09ae2d9211ec26f1fc2179411e45518b4e2d6c02880c916aa01b413781690e4e35846af86d71a5e009c70e8b670b2a15445b082f51bea07e22a8c5a716b6165402880c916aa01b413781691ac21aec6af81050aa22b42393c0cb0192110c220843d16de2d9c5b48ce51fd10d463358824847b03245aa816906b2169c5ad805100da032c13780c1004e00941a88b5d03520d0440e872705ea08f41208b6104b2179c0828b6915a241fc04d8f8b0dd6084c0938b5f09f21e2c209482596e603245aa816906b2169c5ad805100da0334065826f0182009c01286530ae20d445ae81a906821c9c12085e716d241fc04d86eb024e13e466986988e4f01b413780c10e4e358c37586d1024e110421e84f916ce338c5b4435186a2095a40ecf3b0e2e1d8c6e045a781de20722d2c5a50b4e194a137c26f16e5202e012820084df202c146828716ba2d7c2fb826e903b00940ff480b8fce09fc01281ff0fce2dcc1468b5d10920a4c1b68b628fcf2d6c3a9c29116e5162e0b8880d061a2d8a28ecad10a8210d42c58b5f0a3a2dc41eb8b651b1605ec35b86c10f861e7428f845109f21054260451d8a3a38040338b5904363b845ad451d886a14722c5cad10a8210d42c58b6507ae2dc48038d9520b1162e3a98ad082f7016c2a0816f02ca05c45a98b5716c6362c360879d02f6111437e858b16bd1d4e2a084351b16147635b86c10f861e742288415098213e428e458b82022dcc7088b608943013421a852c83732d942618b6707d6014c24983231bf22d5c6af81651ac106de2c584ab16de06dc0dc84a116da15045b981b516ba0a34037843707ae0f7c5b28ad1009a16ac756846b1a3e12dc5a9816f0a5916ae21b8b69209205ec2f3837d2079162e01483d31fd2028c217844916d22dcc5b780710b562d6c0da81b916ba17d42f3858b07b60f5c5b68b651d8215041be903d08a1162e0da8b5d051a06b45ac81b916de2dc42c58ad1044e00cc112816f02e22d4c3a98b628b172dc45b7832307b20f745ab855b0b1640c455c45ab80e211245b7842f0346014414885ab16e218943b08ad106462d5c3c4c1651b2d1d862c88291043607cc38d87670f1116ae1ed83df07ae2db45688b651d8215041be803508a23d5c3ca820d0f062d641fe81af0aeb179c5ae4187834616342ba876105e619cc0fd85ab16b60f7c14881f915a2350435b81868ec3009400883d101f9184e02780510c262d4a3afc16d009e1d7c03086b70d761b946ac800b0e3d1d7e0b6804f0002000c6ac8d550e3f2dcc376c43705263582352c21700cd0d960288b5d00de2d8c35b8d410f9e0cd45b0821705ea36ba19acb6302da2d4c0b1905485ef088c5ac40938a9205945b3843305ee163c04942f78a9205945b3837b08660f046af879710361894049cb7107ce20745b6404b96ca2d9c1bd843300a600442238b7305ee2d5c0258055017641ec6d586cf05322d6c5ae8b630b2a058c7fa828a8097111c5b98b6716ca004456883ed066a16342ca8b5b1dc20a5c6d5809316b2012c7728fcb04022d74012802921060d947d68b52866b10cc72342f796ce10cc5b28011064602f45688dab1cda2d6a0c0c18116ce3a5c7dd418196ca153c0c083df15a22dcc01a862d208506062a78b71203641620bdcb69209210c4228415d8bce) (ReplayFast.packedGroup 6 0x2d7a063c00516a6026c5ad80cd05f62d8c0318b670882059c137806d009e1b643bf86d70f961b4437980c70b2a0304013801106ee0cfc30e861f024e18842f284f91f7e2b4415c80a316d6104c6d08b68819b018c0728b66818f018c5b38441000a2d4c0b3806d04de030417986ac8137031c06680250136034a066c06320e5031e0318b67004a031c14f81ff05e6039a063c58d16c6031c5b8859d019a018c5b380e796e6039622080d3800a2d4c0368167018209bc35640cd80c62d9c5b98441000a2d4c0b3806d009e09bc0608027004a0bcc0ff8fef0da21b5c0578b5d0de61f2c1a0812709f23af4209815d16d1031e08e8063000a16d4768864f0b521934069406381ca2b44063858d019a0bcc0028b5304de00840738b5b05f62d8c031816f02c2059c5b78b5716aa112474a86fd16ba2d7c0d482131a9a07ca031c00516a603340738b5b05f62d8c0728ad120e2031c2c682f3009e09bc013801b0042004407580f116be0ddc3358c0300c6086c1068b7116b2166c3298b7301a22d5403686d70f96187c2f28fbc80c700145a980cd05f62d8c13780c70b1a41c40728ad105e63e2c5ae8e9516aa01b403140f181ca2b4483880c70b1a09bc1098d3500c503ae14c829d16be2d741098f8a81cf03945689071018e0334179800516a6013c01285a31ad23fbc0ff8b7316e22d7c5ae829f0c4e08b45b1816d1db61cec7f940e5818e163406682f3000a2d4c012832316ae058407380e516c5039e0028b5306462d5c0b09071018e008400883cf07be01a45b880b105320a7c5b98b5f04a62d6a072c2fb16b607fc77e8b6a818f2dac07380cd05e600145a9802101d62dbc0638ad101ca025c0b0816d02ce2d5c5b18b550dfa2d7c7498b5d01e20f5c5b28d8b0d821e7474b8453082a3cf48244181806a35442298b69082a3cf2078cad116e2401c35f873b201503960638ad120360392063c02701ce0f4c0758b6f09462db4247800516a609bc19183df16ae2dc40638b7281d7009c07383d308de123c0028b53009e09bc060851702de10d40728ad106460f7c1ee8b5716e22db425e855b1aa63a1c40d85450cce21b42de889a81cb009c07383d3091e00145a9826f018203940788d5281cf00145a9826f018210bc224844516de2da40b780711aa600145a9804f085e11245b7816f04de11145b480710f9e1adc24a8b6d07aa0f745b28d8b15a10336066844916de00145a9842f02de0304137844516d201c435640cd81ce336c35e80eb15a203345af81739b16401c0b940cda0e20332075c0e70dde1e7419183d907ba2d5c5b58b6d03022d7c80d80cc81cf00145a9819916c60d2404b8161019a2d5c5af832315a203ac5ad821301ce07dc5b540e7800a2d4c060848f01cd07de0668b5f04de009c1e9858d03ee2dcc38d862d1f3103ae14f80ea869300145a980c11ab106660028b53018205b46ac40f98436207a066c00516a6013c13780c1004e03e414b8299052a2d6c5b18b5d02da01bc0668d6081f734ec79d40f9800a2d4c13780c100420044058907b017a2b445ab81611ab21ab4078ccdb00023662075c021002202c40028b53004a05bc0b0816716de2d5c5aa8e4b019e169410040cd9aaa35ac0758dd51e75032e3aa809b85e6080a002cb7301f200140648b5500da0334065826f01362d7c14a829716ba2d6c078871301f616346ad819115a2086c5b881990b3e2d9a0cccb5b00a2110436840fb81e2001404d8b5f052e2d6c02880c916aa03e4036826f0e4e1b42078c0c916aa001404d8b5f05322d8c14a8b5d06820a5c5ad81a901f202bc13780c1004e358c3798241024e17942f384f908262da204dc005015e03340658027004a03c45ad809b16ce16941e980fb0405026e0648b55000a03c45ad829f16c60a6c5ae834101f201b4137819915a20134220809b0ec60d8a0ccc0c916aa00140788b5b053e2d8c14d8b5d0682032c1ab806d004a0c8c5ab891703322d9c077810500a611041018b610eca0cbc1158a150bb62dc20ccc3df16e204141158b6081e303c41098f97042a2b441e68b6681e303e400280c916aa01b413780f116de110c0cc8ad11f2e2d9c1a4859107990d267cb8b6700a21b5c39d8f8b16ba0a745b188150c4e0f320ccc0f900a203245aa806d04de35220b9c17316e103c683f805101f200140648b5500da0334065826f004e1b5c39d8d2f01e22d8c40a862d16d503c605780a1053a2d740d48f5901e22d9a07cc005015e02840648b55019a032c13780270042025c0b5815f02d22dbc5ab8b6306461bf414f8b7315a22d7c5ad821301e209d45b340f18022185c2598b710b3e0f4a002c0c916aa033406580270b4e2d6c1a8836116e600145b4851516ce03e45ab85d116be03c40b58b6f09660f4c0cc859f16e103c6010801106a202c407c8b57060a2dcc2e88b5f0c5a10dc1b080f116c6169c5ad80c916aa01b4292834881f32dcc83f80c916aa057c292800516d22dcc1b083510b4e2d6c028806d04de0304013802501361b5c37587cb1f16187c5ae85e501f1149628a8b67000a2da45b985a716b603245aa806d019609bc2c685911fd22dc467283d707be2dbc5b28b6b09422b4228acb7306c2169c5ad80c916aa09bc2ca84410a2900165b983610b4e2d6c0648b5504de10f40028b670b2a14561ff8b5702be)) (q (ReplayFast.packedGroup 6 0x5340db848f093e2d9a0dbc32316ae41c40838b6d07be2d9c5b5814d0c1e2da40cc803d16be0f945b2837b036e2dbc2ad8493110e0efc3ba81b904fe34b20dbcb6b06460f7c5b38b570c1e2da40cc803d16be0f94025419996ae05940af883916dd00f601e817387be2d9a0a6c32316ae153c833403d807a0f945b2403d820e0c8c5ab8b6d0a9e04145b0803d031e2d6c38382111c122dca01eca9306462d5c5b6860f16d20dec219815d16a605345ac821d007a2dca0aec161093203ca0a6c00500aa01040d6802b071e0c8c5ab8011192a3eb45b18e4f105a3fbc07e8163211e2d72093c4331b9d03ee5af8631088a2dcc5b48201035a06d45ac8b5d04423aea070c0d316de10d47708b59006603842228b7316d203a45b882270c4a01946a886c116ca1e7422a8541211103a60db814c81c303340088f3281a7004422480d308922d7c07083d3091e12cc2558b5302e61adc37280e881e30a7c14d8b6316ba2dcc0b6806f0dd903a6101820105e60a7c074816d16c503861bc838107122d945b484311dca2d745b9862d207d034e6d580cd9f963b845ac8033017a2d5c5b5804d014242340668b610446019435d82011dca42145ae828b2106422a066c2f3061e0c2c5a9875f16c5032e0508ed916b21afc39d86b70e42032c5b180d316a60c3c06640d38d6e1c840658b6301423b645ac86bf0e761b94051816d019a0bcc188830701d2123c24c903a819b32dc6958b5c8197028476c8b5900220c2c1038cb70346370c5ae40c78426369204dc441050e026c5ae806f01c22db46a38e4f16c60c3c5a9849902da2d0204dcee501c1018e14b806316ce08042c68b7320fe391a031c29703fe0c645a9830b16c20c54100867305e6163402c8005029a38a42d28b7316e21c3c83f905315a200ac1178b6b005a01846c386bf0d822d543f2879d1c5e114c5b6841507aa2d9482484450a16102a010c1651da500160318b6719e62dcc0698b6f018e026c0318b67000a2d4c13780c1002203c45af802116ae05843ff8ad120f6111c5b480711aa5008606680c701a62dbc01080f116be026c0658b5b04de018c5b3859506463b2c05e8ad1088e1e2c15c872b041a2da4310877d16b21f2c13585750c3103360318b6701962d6c2ca809b000a2d4c13780cd02c20ffc5ab40f180c62d9c06580e19f2e2d6a063c09b01962d6c0318b67000a2d4c1378b730b2a42445b1829916be39145b5409b80c62d9c0028b5309322db424780cb16b6034c5b7809b16aa09bc06080c702c203845ab83230aaa2b440758b7316d216541bf8b6b0ffa1dec13a8cdb042e1a9c5b040c781962d6c0318b6701f62d8c063829916be03967cb8b72818f031c0728b72818f00145a980cb16b603c417c8b6105e603ec5b1806316ce12645b6809b16aa013c13780110db21b443b38d6320d2049c0f380c716be2dcc74a837716ba0cfc6bf861d04b23722063c213018d049e0658b5b01362d541378f8b1d2a2d7207dc00516a6032c5ad82fb01e32dcc0028b5304de030435680e580c62d9c0658b5b0b2a034c5b7809b16aa009c037807110da2d745b484470a12104c2f98f848197034c5b7806316ce00145a9804f04de004407280af05360a7c5ae8b6316e601bc0b686d90f0e03ec0788b570196123c24c853d0aaa2db2065c0cb000a2d4c072829f16c605b484940f181ca034c5b7829b16ba2dcc037826f000a2d4c027829f16c605b436c878701f61f3c38180af018200440938d528197034c5b780e505362d745b9806f04de00145a9804f053e2d8c0b686d90f0e03ec3e78703015e0304012801101e22d5c065812782da123c36a853c81f7026c5aa806316ce13e428485f116d103c6072829b16ba01bc137800516a6013c14f8b6302da1b643c38b73015e034c5b7809b16aa018c5b380f1091e12645b6855501d6333c5b484f90be103c6072800516a60a7c5b1816d05362d74037826f0182009406540e581ca018c5b3800516a60304012880b0b1a0f0c3bd8cdb20be07fa072cb6b01ca2b445b9809b16aa03440318b67004e006c010802503fe08043ac859d16e21c3c1568b5e81cb018c5b3800516a612645b6848f16d6034c5b7809b16aa09bc060802501ca1b4c0b0816d16ae2d8c2aa80eb16d2034c5b7809b16aa034406780250d1e194c100806316ce0dfc012858d0b3a2dc437c81fe81d7111c4b140e581a62dbc04d8b55004e0044038800116d20184223850908161b0429e84150f3a3aca069c02501a62d6c072829f0f92034c5ad80e5053e00145a9816f00c62d9c24d809b16aa0344067826f018200946f086ef0efe1d540378071001e2d745b483c5069a163442482070be60c6c32940e78b1a0802072cb6300c62d9c060800516a603946f086ef0efe35540698b5b02de126c027826f0eaa0a2c3fc40e581a62d6c179800516a605bc0318b6709360094101909303fd034e0728b5f00c62d9c5b9859501ce00145a9816f0936026c5aa826f0022034c0378de316ba42441798b63069a0dda073c06316ce00145a980c1052a0a645ae8b6305f603ec6f040e596e6018c7cb8b6681a700145a9826f02de018c5b3849b0182354a066ce5b1fca0f12063c11115a1026e5b9809b16b6018c5b380d3018e026c5ad800516a60a645b182fb0199031e0318b6701362d6c06380d39f2e) (ReplayFast.packedGroup 6 0xcc10f80650d7e1cec8328b7281230a0404840e18b4603a2049c03d15a22d7c0498b7102ba2dac07a8b5b052e168c07040f596d6406c5af80f502e62d741448b6b007a2b4402681a900de35846b58f3b05e61b643e6819102f6085c5b0815d00b6001400880b105322d8c17d8b5301fa042424784b316da208c5b741a9832200f4568817b042e2d845af815d00b600447538334832305cc5ae81a9051200f4568817b042e2d845af815d01ea0134057842f089211145b78b6916e606442c5816f16a506462f3806f0db21b5c3b387290c32045c3108259056905ce01e8ad102f608345ac817316bd05ee5af815d00b603d4008817b16c2073c3678191085e11242228b5916de2da45b981a500e23d6c1488d2f03b620820e7c17b16c22dac5af815d00b603d401e8ad1009a00445ae806f0512356c6b58d2f039e02c421784490dae2dbc0edc58b1e822d4a0e7cb5d00de00f4568804d05322dcc5b183350dd905ee0bd8b5903222d745af80f51ab6350435b803d0d4a2b420c8cb6b16be057402d809316e200f456880110d9e064427584450c422d945b481b9806a35420bdcb5f01ea05ec35b8d411eb62dca0bdc03d1b1e2b420aecb6716d610cc01e8ad102ba03d40268005002236ac5ad817b03722d7414486a3042e0ae45b0829916e62d8c19a828b1abe35ac1e185ad091e0bcc17d906283730a5415c41b7851635ac79d4191852a1aa20bdc0930c6a2dc20b9c2951ec905760578fae81eb03d45ad8b730b2a2d9c07a8b5b01262dc45b9829107ae2dac5b2815d0022016c367803d15a200d45b580f516b610dc058829906ca01820aec449088a2dbc5b48071029b0f5c5b283db16da00f4568817b094103d62c6809316e205745b3863501e9024e049858d029a2d6c0ae8b670b1e2dca0aec297007a05cc568414da12a024e01e8ad1012601645ad821b1062024c02d80590b6a16c2049c03d15a2001400880930436089c1178b5b16b22d846d58d23035a0c446a3842f060e0e1c5b2814d1c8e2d9a0a6c4490d31024e5b9803d15a200440a68b5b01261b3c5ae8d4d1ab505360a685b5002236ac1e78b670c9e2dac01e8ad1000a05745ac8d23035a19cc1c38b65024e00d4726414d807a2b440a68b5b052e3b845ac815d16ce05ce0708b6a82bb00f456885cd16d505365b9801101261b3c5ae8d5b1a821adc082c03d1b39024e148803d15a210bc3518b67089211145b58b6f16d218946d3876102d605c40d48b5516c62d741a68ec7034a2d6201ec03d16e5012e0158381071204145b2403d807a2dc402a8005009616342c8858f16b62d9c7728b5d16d610dc312809316b201040d6802b06f20e041c48b65207e2da2049c03d16e2012c2c78b670b222d6c2c68093014236e41004093807a2dc4025858d0b1e2d9c5b58625086e16445ad8ee516ba0a341918b5700220f641ee8b6516da153c22a85ab0f36111439d8dab16be0884048c25b0555012e0258b6a80a30a1c6b0404b81222db40288b67007a2dc41568b5f0c4a0c8c5ab83e316ca049c0498d5f16de1e5c025810481230534436805116ce00f45b886250882014c1918b571f761e5c3ce8d5f07820f0c1bf849309322da45b78b530332111c04886d8829b01445b3803d16e20ab45af80bb0c4a11041918b57002216c46d5814d16ca0f8c5b68fbb0f2e357c1e083c306fe124c30d8b68829b01445b3803d0b622dc400882ad16be02ec6d5862506462d5c09380931abe2dbc3cb8447020b3f7c5b4405180a20f3c028803d16e22dac312832316ae11245b78549020a2afc1ee855a820b01445b58105029a0c8c5ab844916de152422285590c0617fc30085f713162adc53f8abd0392158c8248352829b0c8c5ab844916de2dac2a483cf0ab22532082c05116d600f45b88625054618dc08283cf12ad04161518b6b015e00f45b8821516b60f3c07d4051807a2dc402a8005020a01445af8215044208ac5ad8b5916c201040d6802b07160e340ed82e90b4a194c10186750a950146082809106462d5c02a801101761b3c83d8dab16ba0a645ad806f035206445b1805116a6058c17d8b6b03f235ac3764105802204145ad814d16be02ec6d5414d820a2d6c0e7832316ae05345b1816316d610dc01e8b710c4e0a8c5b58637106a20cc694414d807a2dc431382a306462d5c14f81ff16d618dc8468613086e20d46944105807a2dc4048832316ae04145b7816502ba2d8c0b98b5f0c4e053440a4173820a2dbc1918b5702ca110c0488055002202ec3678f8b16b90576221803d16e20c8c5ab80111ace2d7c14c907a820b00f45b8809106462d5c082809702c6057c5b18b5520a60c72082c03d16e202440828b5f0c4e053440a8b6320fe094a0a6c05100aa001439c87351ad639640f98f5b16d2068c5ac8389008200aa082c09100aa004405d86cf20f62d7414c8b63029a0bd417d8b61020a2d4a0a6cd5b0e2e1d8c3898783000a004438a836716aa0cfc09f84f90a122da421e9019101d00f60b9814d16be2a4c01e8b5316d60c8c5ab906d0866058424c815d001e2d020a6cb7307ca2d945b5832316ae0f7c5b380930c1e2dbc0258b68807b2dac0db832316ae00f40b28b6f09662d9c3078cc516d100f60db803d16be0f940dc814d16de12cc02541b986462d5c83e8b68829b0f7c21a83e516ca))))) (q (q (q (ReplayFast.packedGroup 6 0x60207dc049070200ac0d181b303e612c42c68dd6818f024c06340e380422d4c01e8ad100de01b40478b5d16aa3e6c07140f9812600340108b53009600f456880bd16ae058407182f3019601bc0368dfc819700845a9804b017a2d5c0b080c7807a026c5684093801a00845a9804b0146028401e8ad1009a084c11e820d16be2dc45ac80bd16d62d5c0b080930f9e358435b8d5f1b16031c5b2800700061ab40f687fd07ae2d9a049c02116a6012c05e8b5702c201bc03690010125031e01e806115a100360108b53007a2b440268b6302da00345af80cb16b60bec7c1821b1c422dc40638b58819700345af80cb16c600f45688d2316b200cc0108b5302da01347f78b5d1b8a0a2a006c0cb007a2b44006821f042603ec5ac81ad16b5003601e8ad100422d4c5b1816d001a3e0c5ad400d819600f4568800d00662d64075c1ad009602840ff400d80422d4c5b1816d007a2b440268d4b01962d8c0108b53009602840378001001a2d740758b59035e03ec07c86b71a8204244168b5a82130bec0f840fb8096028401e8ad1042607fc5ad40f9807a019456840eb819600845a98b63007a2b4410f80eb16b60bec41340eb8fc6032e0658b6281cb155407540cb81962daa066c1ad070d032e01e8ad100422d4c179875e818f024c3e786ad0d6e3832049c02116a600f4568806f00162d746ac84eb19b62d9435e8d8a8043024c07b80c70126012c01e8ad100422d6c066867101c9008602580c7017a2d5c04980f916ce12cc5b7816516d610d42548b6d0a9e00f45688fc10196013401083d1129a27e443681e90f9d008602580c7017a2d5c5b5809301f22d9c2548b6d0a9e12cc7e08b6f0196123c01e8ad1009a163428e8b69004207ac0f7891081f3032c3ba8093091e1cac5b940e581961dd402580c70126123c050803d15a203342c68f47095e03ec5b340cb8126012c01e8ad1018e032c5ad80cd0ce21adc04e80051c02362c5ac8b651a4606b418b838681971adc0638b6b0126123c01e8ad1020a086c106821716e22d645b08d8b16ca13ac5ae83d705122d9c21987790aa20cd2063c09301ca2d9c2598b6f09522db401e8ad116be032c5ad80c70f2e2dac21a85411d2e1152072cb5f01ca032e049804b014203dc0658b67095e12dc7a340cb812603dc5af804b014200f456880cb0d6e3fec82b40cb812603dc5af848f0096028401e8ad10eea03e4084882d16da2d6410f8ffb0196163407dccf3078503e63ba809301ee123c07c8b6f0096028407d858d040903ee21f8775078503e6049848f0096028401e8005095a12d441b8d1f060a081c21990808127012c050809d007a2b44002801101fa41c40498b6701f22d7c07d8b5b06320c3c18f831716c62d84142822920de1adc35f8cdf0e760aa409c8b59035a0e1c5b28e470b1a3b6209cc259050a0bcc02580a104b62d740da824f067e0d7a07dc09316ce41a407c8b5f050600f4568821301262d9c83886a281f3024c5b38005002203f483882f3007a2b4407c8b6306320c345ad8b61042e019c35b8d4120d207d207cc09316ce001400880fd20e20bcc07d8b5b20d2012c01e8ad1051e38845ac80bd16ae058c0268e4701f22d945b884eb036e2d7207dc04b017a2d5c0b1809316ce00f45688b6b000a004407e907105e6013418780cd16c21634723905d16ca2da483b86b70d762dcc66f81390dd9024e002801101fa41c4179804b007a2b44026809302060f545ab8b6516d602fc6c590750d6e1aec5b48cdf033203ec5b181390e3d03ee0028011012600f456880fd20e2012c1ea8103017e41d45b483db16e2066418c836b16b5024e5b5809316e503d626484cb1469024e07a809316bd03d601e8ad116da001400880fd0096028c04e80bd16ae046c2a78313061241e47198e290d6e061c015802d00c1024e01e8ad100960a8c05f810116c208a407a8066809700f4568809300962d6c1098b7316d603d401e8ad10126012c5ad821300cd03c601a806481d305845ab40e581ca2d6a070cdf716e5026e0268d48809703845b9809316d618b421b829b16ba01bc14f8b6304fe016401e8ad1000a00440b98b59035a03a404d8b6700962dbc069858d07a207f407e8b5302da3bf2025c03d15a201340028171044a1f3c01687930095026e01e8ad1055a2dc4078858d0136019407ac6bf0e763a6204dce4f035a016401e8ad1000a00b401a802b16ca0e9c1f081e10136345a078c2ad16e218b407a815c81d300f4568809301c209fc14d8b5d02e62d640d68b6b00de0164002822d04522dc45b0814d16ce03c407d85a101d1053601e8ad10b4605340698b6e81e32d9401e8ad1012608a45b080e104fe0a6c5ae829f02e62d645b583bb06f60fac0788e4f06221a4a078c03d15a201342c687fd0212357c0788b5282e700cc10f825b00ca1afc39d82a881f7016401e8ad1000a087c1148b5916c206b4727831101d301242c48de5070d03865b5805901260a8c00880e116e202c40b980fb01d22d9a0b9cb7102e60f3c5b34173812603a61568b7281c3024c01e8ad101c22d9c21980e90b1a2dcc143862d01ea057410f8b590e4618720aec03d15a201940168007006a00cc3fe8b6516b21df42c481ad0e76077c12c82aa81eb18b4219803d15a21adc36087750f3a151a074c093054600f45688ed916b2) (q (ReplayFast.packedGroup 6 0x20a20f3c05b00b2079a02ac40710e610b402a88771efe33fa02acf29085a0ca420388731e8a21ac02a83ab05ea21dc2ee882910ce0aa4423833d18b63d8c0ae82c1109d0aa6194840710e63d144358055085a0bd42ee88670ac220a41d588770cae16d402d83eb072a029402c8057066e15fc42587d10fae07b43a587dd102e0aa433f8d6d10ba131c2498491093221643558bf105fa174c162852906b2066c776884f19763f12216c42d09e6218a216c40710e61a74209c8771efe2f0a203cf730d3621da1ffc5711f090f362638cee878b087c59443ab80aa178427882f4871f119465d438d986a1a0c61e40d181a231721b5c4190ff50d9e437890481e70db4349400f9682003c07943658a0a111c739436386461a2c1b0c437050e18b430e435f886210642288d7b00f50d764ee8a51065e248a1a9c69b125d0d462308a368697194c1a4c473069103a6074846d11150d26238802a868b278c537832f12510d0626384cb127d0cd65368be114f10c8e21b862d08a90ade05e82b6863f15740bc8556863b15943068d7c86370ce43348f14817f067c05f431780da364218ac17d069640d2188ccad190a179c653404380860ee20f3cca5193e31c2002c31103ce0c5c2fc85fb021a042c2fe85f7199a0014189c5291e61001608e85271c860a7c14e8299021a3a1407f810b062a178c4a88acd000a0c4c47c8901098e23da18bc311017205dc0d04315808238c2189cca317e632746478c7f042234e20f3c0b902ee01540588055080e079a188c11d0bf617f43588c5c81bb037408c430f8566324a186ce35197d06d6230811f03690c2e1b98c4486131ea46854307934222cc08f8996860b05fc09e42fb8396249a17cc8d30996233a17bc11f08b61d6c1a242f580b60fba174c8a90b92236215cc2c101250ad61608f1a855b057c81742158bf60852074c67101d10aae0af86f48553195c78042538426094a14dc4170b950a5e2198df8852309c4271428f8ae24042145c4931fa10a0e0a18fb084eb19b423e426f80aa345212dc04f1a7d094e151883c849f02d4729423d816a3e9201ec509007908b60b3900284570974802422789ce155a112c29f040907ce2b085b9098e07ca10cc4ed1cf9061e2b081870b6e223406342158c1202020f9c1f319dd083e1f88dd707dd06fe0fd81be840f3c3c07e420189ce3c3c7fb848683ff116c21684fe83f3158404141f7872e07cc5be41f586e63d2a0f9cee90f4907c653b8b87135107be4d589e9065a29e20f5c671097d079e05885350a22143471686490c9a224434c8e950be9076e29a8690839f1fb471440a98b7e02a20dec13104f106de14f8206836b0fe428085e883530b1440241a58866114a01cc039073a3fc403c4199839a1f4c3a081918c8216020c3c4c516f9039e26f833c81c7039c0714181983e310c17d8be682c305840c6417b8582161a0b9c66b0a8505762dc8f6e82b32d1420c8b42829b0a7c6ff4139816a022a084c66b0d2904166f387051bb903ee06286dc81f301140ac40eb88e611c466140e989c23512073c20f04322caa071c20f1656085c1058b1c81c3072c04c82e681bf0d340de40d3804a006c0ef40cd830a3112065c1d90015031e1cb857e815f15a42ea8caa813b15c400f801d0b6607fc7f780af1d79026678185828127072c78d409187a216ba047c1d50015018e0cf8e3a8097111c7644005800a2ecc5ca825b175500f60bf8e3c8067150c67e402d87561232010c6df01b500462638b7c801b10d40b887ce800b0014641825f18810016130825d1865000e00282f300222d6c001908710110016001806300061d440498b6300222d6c006802116a600f4568808f009600140da809116aa361c016803316b2351c1358fd481270d7400140919d9a01fc74840118ea6000a006c0030fce000c006835d16c500360018099007a2b44008830b001a0bdc5b0408f8006012c05e806395262d7a001d0710005003602580a1035a0804339809d007a2b44002830b062a2d841c3822916ca018c5af40038096027401e8ad1000a00340498b5b00060044185831506362d84114822316be2d640d680cd00c62d92008c02116a6012c050803d15a207fc1028d2516b2087c1138b5f16e202f42d18b5716ce037c3ff400b85960bba001c02116a6000c0748003020a1afc39d86b70eea00845a9816716aa00340498b5b0016032c5af804b060a004418a831b011e2d9c0638b5901222d740da834d1d2217f442440919d2e0242063c04b060a028404e8005035a03345b280e7024d023e025830500422d4c0b78b6f02ce2d5401e8ad101a6392c2d240118096000c08286b70e4200845a9816716aa00340498b5b0016032c5af80a100223a545ae808f1a4a2d62047c1a71b85000e006809316b6002c0108b53007a2b440268d4b000600cc3568b5905e603aa005c02116a6012c050803d15a20044037806d011e00040058b5d16aa01941a686b70dca37646ac4093807a2b4400880c716b2069402580a1001a024c07086b71a8207c4179872101f22d7c6e18b5d03e600845a980e31d2a3c740b38b5481c3024c08240c781f22d7c049800d007a2b4407180c7020a1adc3608d410f3a03ec0708b6681f7012c0108b5302c22d5c182816f16de059c5aa80930146027401e8ad1000a392c07d8b651d2e) (ReplayFast.packedGroup 6 0x204c33f869d065201545d346ad97d20e547bb87d30f723cbc73182191456297c5248f0714a915364cf89710a9a292229dc2bf0a750d4633b869b06a2293a354c1cb178118f616f863d0cfd1a9e52083bf14611a9634e8926868723545078619058a0d0c1a38359023a047c52a850f0a5225e2126cd251fde0932351c9750392249a34cc699039225bc1df896c8d3324841df891e8ceb19fc40987410ce91a5644190330392258233ac69d0cee227c444892703962eda338c69b13d1193e504823912dd14ee16289968a2b14ec28a42d988e609247ae40ed85b203b2099c64b026502462ea8090859305f416442b785320ada2d6c431207d16ae0268f608b47059470d442b816a10aa275c4331bf5137626e82f089971a6c53681991825120e34d89aa880316b426584c911c10af640988110ac6116415e8400871735b445041338ca204cc28743698cd613ac2d1435189aa228219ac37106de02c2084c3711a36042218ac35114690b361d885ca81a3034432942bb949211fc51d414f8d3619c46b684f305761c440a742bb880619dc24184030cee0cd420185b506d215a40ec83150cd60c4c166865303360e2c60a427784ee0aea1c5c38b1549162e53685b914e10c5634d8403029e19c42c581d9059a16d430384f30c0a16ac2b486791826236453a8a310cd605cc18980750ca639cc18a8a5a8b17100c2c5461d952a171c49d42cd8b6a0b320ecc1d9015d136e497832f13d10b3632783cb0599053e34d814f080626aa0a7c69b080619c40a78677090738e419a42e987f238920a7c6950d3619e433a85a1080626f433884830b6a290417482bf0c0a18741ca84db0c0e053a33ac5a1080627a2241c69b0cf2100c33a82bf0b4226f433885b50906171c456895b127618742b183950af6136c4a14483857e2a5447780d71b76120c3a383950f4e136c23f8aa88af7131c22c857a8d2b100c1b44501823e14020a7cdbb01ae1d1c37f87a708fe342c4c28a7d153a053c2948bf48d17132c26389b88ceb16844fe85c7122519c633b840311410e3e1c783548ccf0afc4ea465787621232323c3ef07e20f2c1dc44038bfe100a2d3c5330d210dce55083728807100c2d3461f8cae187a2d4c45b1de5169e2d485a6884b04dc212405580aa0bb41d883a50599190616682ec880717fc20185b5188a05cc31fc5270c6b0a6431b4627879e14f2048c6710121156616285588c3f196432d89f28c3b035c241461b858a140a099c52902650c561fc8bbe82670c5434a40ed826603b230cc97714d608e4507413f9cde04fa237c46f08f9185e11c873f0e6e30846f7461383ea19bc1ba84e90065183e34e89748be314bc05845e99c3a1a422e6c69b11b11706022815a8b4316842e083688b93150c29345c18b4219dc2dec30b11410da61b485c90b8229c22d0c5ff0b410da649785bd12550d061a083688b9711cc77645af8d3a355a07ac0f5148e131c51c45ad91ce238a285c0a3015a06821bac66f06ea142a2d5cf211dba0fc22d0c5a10b4e16842d4c5b90b8e24aa2d3ca690b8224a22d2c029003e077a2d1c4730ca5168618584038cee414434e85c7124d0dce2018a9086d324dc2648938864b0dcc058432186420c941b48e188b3b0fe4513459b8b6a02c46d486368b1719dc2c3c5830b860cd2185c1730616149e279831f0a4d160e34d8a6c8aff13cc204457588b6200c6b94573858a08e428145259e62149462243b5858a0ed22acc23910f9154623085008a070fe4230811f114e140a2a5c4e91dda19242a245478c0608422a2c31f025200ca29cc457090d14062808ef087931f443f483c88a4f33ec0584525830a2fec1bb451d8142332a28ac53901611446742848708d237a20acc15915c6105c20e8ae0827f3a8c09f850b8a621a52282c4e90e2113c609d80d30015006600c8854869700641a5434980320d22074c01901d103ae00c80ea8097006402544eb803215ca019c01900650e1e00c8386833b00640ce412d803204b2271c0191d39137600c8e68859b006416642d580320b5225ec019180512de00c8fb2896b006479244b380323caa258c0190d9d12be00c8eca8957006475744a180321bf224fc0191cad065600c819488fb006466140b1803202c2015c019005511ce00c8cb888e31fac3ef444386da3852216c0190cda09d42958e1509ba04a41b880b1033e156a209c6631ab9102600c8c48880f18242fd8a8c84cb158432e8264877f1e44617425784ae0a7434943ab89fa3cdc7784337804a2e4217fc64906ca1a4217ec1cd107d0bd600c8349081200aa175c6471cdd0b8e0d18ea485930d3409e42a9896e19cc1e9415982b22b72134c2bf05c508462fb808083d30b140f4835b05fd083605382ee83cf01d413441818b763db2053c651090d02961068bea80b710cc1df4059857e1a2202bc5db1f110156245865105d9008e1088b12803300647b988768033006434d8872803300647a2886a8033104c02a805b00b220a400c802300ae211c1988c47183e1654627405780aa33641648055014e029402c805710960ddc1978180804700640f385dd1052015405380a518b6336470f82eb06ee321a00cc0190046079c2ee860303bd079e2c684130cee360402a82a91096104c0f388290662211c164c66f059107ce1cb81f28553104c02a80591056))) (q (q (ReplayFast.packedGroup 6 0x129c237457391d6239426288e88a9b18142fc84bf80aa12fa1d4c3a90b4904d61b881348a8b17dc45043c5878a2a1a132c2c504c914ee261850fa0a2140426cc4d90fb222943d38cef14a1140e52f869f14d90e462b6813106aa0e44124834a82fb14a409786510c9605f2280ca33072e229226cc5851d86158456544c988b23c320dbc1b70d2512fe4bf88db13d628cc5288a1514ba15cc53b41b58c1a06d225dc1e50d2505f609f850e827b04f40be8868894f1a6c52084c7149d12261cb9022829b19ac798814d0d2511be2c1846f08ff1a6c509446f8c3e1a6c4f48a5b14e2162c52782c508c215847c38f8c88c715c45bc42518156094471f43cf872e223c06341ef953207bc50c41979a36065a053c4e9014e0bb21e6c3d307d50f161cb8a9a877b0f3c2b88ebc870f38a425f435d883216545414345938e338423742f985f216442c98ca085f3319c2c78c72858f0b1c59d8b1b042630f2163cc5f078a309a12fcc1f1736097c62a426b974a2ee42f38bba845309ac4f842178452088c10b8c1c857700c40178002841b24d41fc894883df08e44c14189831228ea019c3750cde07d40194189898e29220a5c66f1cdd03d651483971471015602a89e700aa19c42ff818900aa053c07a814b0ce219ec4f189db1ada277422c89a70c0227620a5c0f5031201540a7814b0c0219c20a5c9d913c6276c6b68c010296277207ac18903de015473184e91dda192422b84d51e4603d410689d913c622fc4ef854512d614044e841ef9836062402a814f13c6264c0f7896b07260b042a589d083df180c33841d98aca3d9a0c4d02b00ab01540c485ff1a19035627980d48313015453582bb00aa07644bd865b029e19dc5178b891ada29340f784e91e461414243854b14b2235c22b864914221a4403a811f0a2e15740c487b68577180468641ef947e131c1df832f1259076602a86031a19052e26383be80ab01540a58d6d1145052e30080551ada052a0d4c8990975052e0a780550296076415d867703520be4826869d147228a403a88a103de0b1a166c1ed174507be81483970fb21e3c21183f903dd0aee0a581d901020154687865b029e19dc34e8a391452283416288a105760b1e2ff84a685770e5c351845b03df372c52941d98cee180c45041a99a1e01520a5c54700aa196c0a786770d3a2224514814b114a0efc19789268297196c26c846309120e544938f2f065e1efa06ac19b02b603540aa40f589d2066c0ad8155059a035676e8d10811b1a2c4d984c91369020e1f2848c80ab052c02a832f06a5015632d805501ea020c0a581ef1c72053c34d8a41149e1abc40988170fc21a6c52088d90f4211fc06a83cd00761164263865b09e6181c60981a90c0a17540ec808d146201d45e541a9925e21c446c88750af229c42b281ed100a06a42cc82c714260ef435080cb00161dac3028e4f073e023403a8ba083df052c02a865b029e19dc15d869b03de26ac52088d90d5e34646dd43438cd60af609986528577020c71c80f4829717fc041c14b010619dc1a2414b81061a6c26d8083065e19dc0a5835d0cf6053c22c89a70c02247a0a5c38701060cbc4904083870e0aec07a80550cb6053c0418a4911aa28ec263867f10261bec3ab87b90d3629b4301897706860b2c300800b145633ac03a811d0296314c0c48eeb14a9020e1c382bb0cb6053c34d82bd00aa03d415d83870a06196c0a7853b0a9a1f7c409867f098e23444b8892301061804513408383923be43ed87330fb21e3c2b1839700ea108c13383f90bce29140418313149515362b187d31df2031c3008a27098e1a6229dc14f119e25bc29d88130cfe130c49081c91df21f643ed86ff0e66153403a8601144915364b788cf04ce08dc32782cb06aa04740a581890ab914ee4b787d31df2072449045038d36196c0a78603057b290452782bd0d5d0c565e78314870f0aec07a805509d23c8c34d820d070e292446a8a5514da152c3008619141e186c515438789d2196c243848d072a115c0a78f2f0d461f441628d031e46398c274848708ae39dc28b83870a06167427e4503870e40242a58a06870f152c505420d890e11a43288649091a08340e88386857719dc5c5850300aa15344d288d5147614ec06b87470f4e0aea2a6c5030d36196c0a7854d133e26744d584c7077e18044cd454d8ac60afc78d81cb124215ec491453b934a23546dd8a3a8a0719dc5c5805501ea13a432d814f0cea15347318f23090e123422b83950a761a8c46a8a2b14aa152c30c8503141d14ee2a5853a8ceb1a6c274865b090e123422b83950cea1a8c3018a6c8d47158c6984675857e0c3630189aa81eb1ab433b8c0f0cee228433a865b029e19dc34e8889148e0c3407a88a5057a19fa186c5630cb6053c7bb8e6314a628a423083f90c0625d42ac8a0d0596002c67586a3023a0c3477c46758cee19d4196889e8ceb19dc45085ff0cea053c36786b1134613244cf46cf94be132452446b18d3a407449346758cb6053c33a46af8cfe131c81642cd9ce20b340e8820c80ab157c35680550a8f19dc607405580aa1a740a7865b01ea19fc4098a39148e297c1df84590ac628a40d48a0d0c122a3202ac14f00aa130c243848d0432115c1ca865b0cee1a7444488a10a8e158c50682c51a611ab619786a480ab053c32d86770d5a) (ReplayFast.packedGroup 6 0x182c15980ed0afd03562ff860501a903b61b7824b0541035645080a7013a0b2c17781d701a9017626183f505e20fac77c805d0469027604e8609014e002c04e80ed0c0a0272076c2ff035e17ec0e9409d813a180c053813f013a0b2c73f800b03aa09340cb80ed114219ac1658173021204a405884f300d2191a076c00b03a2075423982cb06d203b42e585b10c4e3cc20cbc0a7027e02741658e7f001607543358359032e0bdc450439987923be217bc66b02e613cc08481290162067c034811507d63fdc2cf4197859636fc1a18385096d027609f80a70016029c12682cb032e034c2d282ff035e3edc0e9809d051d074e16582f704f1027633585710ca6027423a83db0cad065e053866b059615a40e986530bf209e41288cba827f065c301813e832f22841cc80a7059604fc73f85e31d560ea427983ab076a009c1e389af00d20cd40cb8880876b13cc1f88e1d021638ea1d5c4f307d10ea61658e7f1b7e0d0c1c08b2509e63aac165824507de042c03481970be238ea1ccc0a7027e0d6600581d1011e172c450413f827e029c00582cb0bfe17dc17f8ceb035e0bde12884f082fb17dc02a413f827e05f4053800b178a393c755832912a20bdc1a2c1b512610bfe16583551c7e13c217bc61f05ee152c45042f792a20b3634d8583094e1a9a0f4c1290b9106d646d8a3314e627ac4bf8075059905f62f1813f8bf2015453c8055126229cc53b89eb036a04f65198a7707f22972095c1b31c55029e09f8dcb0256180c45080a7027e066c0be815b04f60bba095c13f014e04ac09e82ff068a0bdc45081e9188a0ddc14c83590c6d0c465c4850106210d660f483478bb222820f4c05503d10d167bb813e859f24f454b85c5153509de1a282ee84af011413b413f84ae180c17b80a704ae180417f8055059e19ac798813f0a2e1494687905114ba28545198a4312fe29dc22d83f907550b3e17f805504ae180417b813d068e41445398a5d142a27ac5198a4312fe29dc2b082ce868f095c30082ff00aa04f417b8d0f14e6297450a89eb146629bc5338a7714a215841fc83b485ff17dc12b42f78bfe095a167c45b07f2197c2ac413f8336056c0aa813f059e0bbc13d80d284af228409ec55f014f029c33685a7027a095c02a8f310a2e029c6b68c451a1e0d644528399142a27ac17b8a5c827b04f4053825700aa0d1c3a78a430b260efc2ff8a6f11b628544f58563058a297422d8a730cbe07b42dd86450fea36cc3ae87bb05fd0d1e09e80a71ada095c02a83470c06164c1df897f073217fc5378563039228cc2808a5d00ea0fe44e6439980aa236a1a3cd0f014d095e2fb813c837706ec12b4343a0820bba189c3f903690bfe08f83470bce397214ec2a712fd04f64508d6d014f04f430188a1014e0c4c09e86090bfa181c14e834305fe0ea21a1c343053a029c09e86090bfa181c33583bd05ff0bfc1cc43bd9442286450e8a17202a287a1d4c91d1446171450f4399827a181c14e8a6e868704f414e860714de285409e8609014e0d0c2fe82ff85fe27aa1a1c46505d60d0a17fc2c51466236c5288a7714ba19842b1811f08c2322a14ec13d04cb17f402a413d814e04f46228f31030a0ddc14c85d90c6d04f645080a70cd639bc0a680550cd612ec09e8a7900aa25fc02a893105660a9c46d8a1514ee099452e402d89ca00b2132c239023e2ffa0a6cf310a6219ac7378c450ae205341bb85b3053a0f2c1de41b59e4e11c4054413380aa27aa053c1330c06228405382ff026618242c2805504ca22e42c983bf14e615941cc89f513ae230450289ed036a27da1ccca15058a0e642df8a78873307b42b28db30c1a29e2053c1330c06228409986070bc615ec05342ff8bfa04ca178caab152d099e24a830284cb09944fa865d1401099632f86611559070e5578661140504ce13381330c022282099c2670c02070c09982f107ee015413242f18bf6099e1fb81c30c960bc417f80550732076c13382cf0ca217b428943998a9a0bc445042ff8a8a0bc60e18133097e070c09983f70bee099417883f7038617dc09982fe85e30e641fb81c30ca2121c24582f107520124806439987ee070c2fb85e302660ca42bd839887ef181460781c30bf204cc25f43f5955e2b042628a9883d329bc49881e914850efe02a8a76873311bc13241c383860bb20f4c1e912fd061e49e895f126a253c4ac8955030e25121a0c4c513dd0bfe237869b09b5070e2c786010385099e452897f20a2164c0f4c9eb14e6294450a82c50cbe15842b78ee68387167417f858506523ddc0f4826700aa236c02a81c284cf17dc2c741e983d2096e1a0894f128a131449e41e99262187c34e894b126624e445883be8387290c4bf89eb14e6294450a8a3314ce29dc11c82c50cbe07b42b28459098a01d42ac86451e160fdc1fa87330d661d741cc826703d20c0c1a381c304b516762ff858e8b270154498458f85fe1614450458b8a523bac08785568b0b14a46da42ff85fe180417f854d8bee12fa17fc2ff1141099652e8a6f126225fc4f58a7314a2285453c846104c90bfe17f854d0bc615ec53c8a6f126225fc4f58a7314a2285418a8265839209922bdceed09d21924348852f0aba042c10742ff9142153419482ff1cc611ba17fc0550a9a0ca42378eed09d2193417f848d05de01247db85f488df)) (q (ReplayFast.packedGroup 6 0x7c40c2836d03ca07744bf8a150c6e08e43c5907b162107660e48197126107560e986030392227c0e98c510392065c498897f142a075477d82390fa2075e39b8fcf1bdd07562fb8b8883a7072445041d181ae24f20e4c3290cd23c42068c1c901a223fa0e4c1c9039a2422011c1d1042e008c58741d1843a082c1118b1e8387047c4df41bf975a10420dec2d7026906d64e18843136d065e33b80410cee1a7409f8d5682b715e434a412f825e0bd20a9c4490d2d0536014889c821304240a5c5fb00a904262bc86770082042209cc2c10ccd042600580550bfa0772070c7a70021002e33b804100160244444800b0122269409c81090b420384048800b11aa184c0a541398122002c09c414b94760624096413980aa17dc2c140e18122002c0704109866224a2070c69d1ada297a005c0eb00162e0c070400b8cee0104005813901c1002e0058613021104fe33785c9014204da084c0e1001619dc020867b0b4219dc60c815b0cde0dd40fa85430162067c7758109062a269c2fb81f0826f0dd433786911e9614bc1924135872e1202070c0e1033a052c070800b0b4219dc0ce88cd144a07d4020866f06ea266c2a1812d0162131c513852b00c5038633b804101c2314400540e181c2002c09b81350b421a7409f814b141a0b0417d8f1a8297184c005413f8cee184c5c440e1826e04d400585a10cee0384160813f1e36072c454814b1e5e1f6c3a48f091241052e1cb8920827f2e2451f88d702960e5c06b857514b1038650888c31412158c1cb80d701c2245a09bc1351352002c337813f133a04dc4b0869b061904de4cb8677113e135409b899f13420c1c2a8413f93521684814869d0fa2268c681814b032d04de23282eb057904d609a800b0cee04dc34d813f03960b040ae85f711420c2c53841378bee11fa005c677026e002c60d4137826e171c02a80910cee054c16e81cb067a31342fb88a10bc619ac0f4814c82a7015433b80410d3604fe2fb89aa826f015409ac69b0bee24ba06ec2bf01ba0c0a07cc5bb03f103de19586a881d3176423140d586fa16b2068c1cb12cd02be7818f7c8123181c09f81350bf203b409f80910ce615a407c80af01aa12ec09b80d081ab0204094857e812304fc07c85ff01d6056c2ff8091094e17fc07580d502a5024609f80ed01ee0ecc04881fb01d104fe09f854683530764538413f8abe17fc45180ed0bf2052c09f866f01d617fc628869b1a1a206423f869106a228c44d58a7114b60b0428b84610aca0ba20cec69d1451065e4cd830718a626820abc4591ecd04fe07580d5027e17fc0ab815b8d3605664d5833106a5055e25381538d361734520812d135504fe33b85ff071504e633b85ae81a30e9c16a80d1096904de16981be826b0ebc07c412d81ae18ec170867e82571d3413341098a5638ea07cc5d5191103b62fc805481d719dc02040d58bf2053a069ca7b00ea260a065c0d51261029e352893080833cb4020408f813e303203fc1390ab9010605382cb008219b400582ed05de032c1a7836f01a6023c0e8812d08da38a4270838701d6040403f851481a7029c020800b1ada151404040cb8082002c05382cb05da0bbc33681af0212023c138812d08da13841c3810102a60d34349400b8016180c07c400b814e0b2c020866d01a611ac329810906aa04dc29980ed0016032c2d28f310255032e065819c81a7029c08480d3181e0bfa076c0a7021201046e582cb01da0bfa084c0a7008219b409481091cce002a084c5f701f3034c45040ed8ad609da075c1a90971034e053842d00810276457893500ea240202ecc231646082459a4041814e0b2c04e804105de04c42b6835519da03e41a58349150233e42f98215072206f2020c0410c06228404e804101da14a405382cb04e60d3c0e881d5170200ac1a4850d080a018c19a4041813a029c0208601036a2282020c0410cd603ac084805501da07040cb80a7013a0b2c0da81570b4a0d0c0698ceb178a09346228ce920a20d1c7988517191a141c2d8826f07760fc4261831100ba28cc280815904d6086c63c841918ed01760e18a85155e127454c404181d6042402a80ed032e029c04e81b5026a034c07e8bc5049a04fc75581b50b4a0b2c1a18135065201043c583d300ba27c41a7836f20f60fb202ec5a50f160f4c15181c102ae16d402e850e808318dc0e081b50b4a0b2c1a185b500820d3c29d815b022a0f7c03483350a6a112c53783f3114a2e2451985011df213643ec88410f1e26345cb88ea82b7142c085815a808307047338fb70a3a010429d811482af096c0ab41b58b163aaa0abc95d126a255449e81571289065e7bb809c830f0dbc1a7415b85960d0c1e641098bfa17ec2fb8109114104fe4a885e3036a061a084c0eb0bee029c04e80ed178a09342948f3112a2178c1a280a7013a14a42fb8f3102123aac30f80eb12a20ca416641098bee2284791809c81d717fc45085f901da075c053809d059633ac09b847d01d614a4286840502120d3c1b78526821333a434b40ed8016029a06ac29d14f1027604e860301d9027606a80a7013a0844076c8a101ab029c165809d05de035407686030b4a034c0cd850502b6170423a829103be06cc38e868f069d03b604e80ed080e029a076c0a7013a0b2c17780ed04f63b12076c0a705960274177824d01aa) (ReplayFast.packedGroup 6 0x14605c8c1101662e6c635841d09d61e5c3b78d7517a500d601a8b9b00a201a46328c6b083a02e460880bb18b231cc0328d8480d30f8c02840658f2a1b141694051806a2e6c0328c671642014463584331c0e3dec360405181460004050806518ce00d40288c11095e31645908b9b18d6107463280690d760f8410f4069882a000401a8b9b18d61064634841d18ca3f8c05180a100ca319c0288c11095e31643cb8069089e17dc1f088951e2e1a744af405197362c84635843304ee1c1c3cb805118ca027c22882ad082a106405ecbf9016f3ffc634409f8aa631aa028c433083a3de201ac065000202cc05b8b2118b200d4632809f200e014204fcc6b0002019401a8c65016e316435b878107c231c463982f906c101461f08c70806b02dc62c80b3164231ac633803500c21adc36086bb0f3a01443168c7280a331ac3ba8297091e02d460880b718b210cc0298fdf08aa31a429f803d17f201b40af805118e501960008c6b07aa128c63283db18e201945cd80b3016e2c8444a8c591c9218c435f81b90fca31a47f4858d0b9e0a3c0a7406587b631c41ea8c6518d610740328c5901762c84078809598e610dc137406587aa3194635841d07b60f745908095001b10dc639400198d6028c04f80a118de10d400085490a82304463680b9093e02f45908b9b18b20034633806507b602566358c71043e18c475a406580020034633809f0142028c6358c6f0a92304424f8b9b0a8231b420e83d518c9003604f80a1014631ac63785491822127c5cd80b9164200bc05e8c590a8231b40068c6900ca1054227841d18ca31cc1c18f4f050e103404a8d8d07c2094a04acc6b083a319462c825904c2097403a8c1f18aa01240d78fb7025e162444a86371159019604f80a1014631ac2a48c11093e2e6c05e8c59086a019412c826104ba307c62a8e6718e61794143862d1b0a376c3cd4065813e02840518c6b0a92304424f8b9b01722c84017804d017a31642a08c6d086a1fec36386cd1abe1aec3ce821f1bd6114c15286e90a360a5c1f08c64801b31ac2a48c11017a316404f80a10146127c5cd80b9164210d41bf8419001a0dac36386c31abe1da47da851907f50036635841901420964130825d183e315473385e507fa1e143b486bb0f2637ac1538452800331bc0068c67000201945cd407b87ca31c2032cc6b086a31cc0328c5901762c8403d8c69083203c4228407b98e6019462c80bb164202f4608805318d601ec04a881b01e309dc3cb409580ca316405e8c1102ca02ec5908c6b086a028c308821118ca09dc3cb87c508a2148420a84f91e9d01ee5908c1100d631ac2d186b71c0d0196035805318d60a1c31683230f121e5c60886bb01720b2a000cc6f016e31646358065016a30440598b2118d60254000400d801a01ec5cd8095816e025203dcc6f001a01ec59080bb012b31641438c7280f701ec634809518d610d470386b70d821f0c3ce8451082a130427c852080f731ac21a807b0f2e1e5435d876f0f061b140788c59016e02ec1658b9a81e331ac14282870502318c62a80f117360b2463283d7043e0b5e1ec8b208593135c6f684f909f605041648bf8843f094c6f540f181662c84078900718e103c663585b507ae319401a841701e20df414d839f043e0e6203dcc6b08a2106420b8b9b18ca02dc16b8c58801b31bc0068b9b016602dc05a8c5900d22c846088c6b000301343cb87930d76168c000806080d331ac032c32318e500366358c6f086a01ac0068bed009e05bc3e786d90f261f342288415083a10646328c69098213e428f849507aa31b2006c06b18d631bc21a80a3014201a460880b90ba22c8462c804d005e0b8418b800d17f2318c03d80651eae1b0420e879d18ca0b5e82c80c987ae31c203dc0c9164200bc62c8c6b04a6381c35c86c505ae01ea170c02f18d61adc3c9806508a2094c16bc41d07ae3192034c06b18d631bc21a82d700d2168a16bcc6b0d6e1e4c228841d18ca0f641654069809a01a45904107820e2fb2169c42117a50b367db8c548597381c590407b80f601e412e81411d9a3152163c6631ed237fc349426384c635ba15ecf031add0a862558692853b216c4e7429198fa326c1098b4e84ef1aec70342739182035c4f7405d80ba0b1a138c5091fb501be0378e0484df1894229426b958609ac4a98cb512d109ae4aa8953131d08c62df82a703da08c442f426780fa2242126c2a7038e2cca11aca6d12520a9c4bb422f85760182111c1371835087609b8b8a843710042b9419380a601c421c8d6082b7056c81989a5038e25da011c0230325085e2dd85610b31084620e8cc7024d082e218841708a108263728775093610fc58a8f94814b0cdc0d9405d814a082c108820900ba126457e4211962e126457d420b9846087c1098be283f705dc0bc8844839338a42f440a5839212645f280a5160107e624c8b0483b30a6468341c980ba30da0cbc2251a0d04de09b81c9008104de0cb84f30652076409b41f19cca29420f4cc19148507967458a5c82b3056453c41d38b0629ba0cbcf490b5e3d240cb8a6f0bfe074a0efc929066226920cbc1c900820ca40cb866f06ea13cc2a181f5016207660cf8069023507564a885e31881065e0e4889f03aa07642da81c9032e15e40e585c50b7608bc53c8a7303ea17dc7988c450c06)))) (q (q (q (ReplayFast.packedGroup 6 0xf64633843300cb0be41e0404380460f9401c40238042008c017c8011641001601c802117a600dc01780051642360c7038801082a1ae412c8d3301b6036423b82dd0086008c0f1858907dd010e5e98037007201940028b211c0e1ae469980d905ba036c23b880104b2360c20a8021165e008c2fc81e28047096403980010046344c12f400580720f646358039005e31b40328bd3006e319c03584150086036c36d86e30de21ed40028c6f09261504266400587062f4c1388ffd191a2fe427c82831e9a30440b4800518c5010e035841518ce00e40178c6d00ca0e0c23b804300f2124c63785f9191903c607f8c1080f331ac017806500720e0c633843300d60f9403c8c71043e31ac6338433005e31b422a87970f6219e42684079882a31b4000854f0a8213146088c6f009609c413f8bf901fe03c2035cc6b18ce10cc01c802f18da2f4c01b80790d8e1b346af86df0f3a036c22884c507860f9417c8c7080cb00bc6358bd3006e31a420c80790d8e1b7c06d803917a600dc6358c6d18d210646c18b2100f21b343ce843108a213147288064805f31ac5e9803700d62c840178c690832360a017c06b164200e46358bd3006e01cc1ea8c67045e360c35b86c10dca1e740178c11020e05146378f950165051603980b707aa319c11786c10f3a10cc1c18555028a00f40da4107882a0f546338383089e0a3c1f08c6f0d3a31c464683ff1e2e0be4539402f98d600e42a9802e80d70f8c01ccc6b18ca37b436386df1c262c845e98037054a31b401c8479020e03640288ded0d8e1dbc6af86c3083a01ac02982c906f60a5c093839f0d4219740e285b705863592083cbd30186041a01ccded0d8e1b7c01b80390026036a152cded0d8e1b7c23d8ddd002600e2010cc6b17a600dc1528c6d0596319423d8ded00721b1c0098020859718846358bd3006e0b2c6348419086202d2165c2cb054a31b43108c6b17a600dc1708c6f0a8210d481c82d685c30b2c1528c6d18d60b84608854f005e0b5a170c2cb07020b5c169cbd3006e381c6c18415098209c40dac4f9036a2fe2165c2a518da18846358bd3006e01cc6338433016a105420c8c6907060ab460882cb04e20d947fe8bf9090e13e41698b21036a08ba169c3830bfe010a165cc6b18ce10cc636862118de150481c845516421e4c10480ff17d90ab62198bd3006e02d420c8c69082a153c7dd87990e120634156816517f209c463742c988660b2a152c2a505920142167c10d18210b263108c6b17a600dc21982c918ca0b2e20e80b485930f8c152c62118d62f4c01b8b211c2631947038d830d6e1b0420a84190de21e7463480b707aa319c21984550a7e0a3c637803d1ffa2fe427c8283036a3042147c81b041202cc608428597a6123c254902717d9008e5908c1f18b2008c66a40b9850a0f5405c42859cf6000421383831dbe011c30383b88173319c2478bd307c60f845908c6b18e200c421980610d6e1dd405c40b7891e0f541f183e118ce2c846358c711c0e10cc05b86b684ef2f4c0a48549005d09be0358bd30002030c0b78d531d0609fc37380190d8a108460841b597a6051c06286b70d721bc4362812517a6051c000816b02d231bc6318447096612840da42538186148a115c28b197a3772069c4930936041c63640c981a60f640698c6b16422f4c01880c882c32f4c0c1817902fe2fb46088bf902860582108c10d1641034e27980d28417362c6ca820a81a715741088119033631946358c6d17a611ec1ef8c710d1a08ac0a780d30c5e2a6a069c8e50c02180c72180d3173508ae6388c6b0bf217dc167861d043f189463942118aba03fc6328c6b0a7e2c846c586c107e21e741058c69071211147f485d918e610dc191845118b2105415985fd081902de3ba80b6828b3f6c20a8450819314fc006903918e618940644067884e31a421883d907ae2c84638809f0f2e1e4c35d87cf00ce09fc0a28c2c8373371c0c6409f882a109c04f8450805f381c01786bd18de1c247d441b598aa08ac62c412382ce1b9437887cf1a86048c13f835b05e60cfc1bb8c62817b066c608408d811a06d2017c02f1c0e1ae435e86c50e1201e475c82ad082a02f2034c449007a05fc63480690a7905166bc80e2800f31c41dd8b211abe1aec030800705f21ff2097c54f0a8230446378449199d046e6c5841706fa3dac35c40f19daa2fb205ccc67016f0be41e140b5a06e01e2059c10317d900e620e8038812f1f0c290406989f2135a028c3dd18cd00d620c838318d1000601a805100022e6c05a811a8003025c0518001014201a460884af18b201445908c6b1c0e1b043ce8d8518e5027e2188c68812f028c00080a100d230442578c5900a22c846358415083210746348c651fc617946398437050e18b47038eb70d6d01a60288b21005e00d4636800118d6153c03086b90d7a1b1438482ad17f201a463282d3082a106405b406980a22c8401780610d721b14635841d05a5014605980b917363044028814917a501460598b9b18d60144632841d006a31b405c8c110a9e37b436486cd0e121e7422880971bcd0146028806587b2319a028c0b3173602e4608803518da0004635805118ca019420a841918d20e0c7fe827109f22fe40a2815f00d20a0c5e940698a9e1bc469e406598d602e460880b3173600d4636806509d5) (ReplayFast.packedGroup 6 0x2c84638803100c21adc3ba8064803331940068c690026319c1bf843918d6105c00c83e71642362c72386b70d821da43ce83fd034a00863068c72803331940068c6918d6105c6338c71043e06943cb8d5f05f2049a009c00d18d201c45e983d50946319401d837d18d610c420b83dd07b62c84638820b1b161db429f86b70d8215f437887690f3a307c1fe80691fbe19f42f28bf90b8a316411480c502be35dc7ec85ab04763152006cbd3001a304400980231735004e214800d182200846328bd3000231ac00980ad085e111c637801902ca15240c681410286390c0438bf91642006c6c5813b0d6e13e404b401398d60034608802118ca004c5e9803f0072123c25184a518ce2fb42198df919ba3afa01cc03f001a30440098bd30072319c2608f3d09f20f745fc82ab164100e601f800d00722c847218edd02aa17f42848cc0807331ac219802118ca0dec029803f0a2e00346088bd300760fcc6c58e470d6e1dd437882970cba00e429f803d17f201b4062815f0286201c0928d770d4232cc23082c10ace1eaa01ccc6b004231946c586bd0e1210cc029803f001a30445e9800102c202c413f804317f21424138840f003e00e2021c06d02be050c6ef403f801a30446358c6f02ca15240c780198042319400987070d76362c59080510042319438386bb1b162c846af8c6f01a60a5a006c02118ca00046358043164201346c586b7007e319c222800d0162012c00c817718de2fe46318435062e0a4c639400d802631ac021803f18ce11141ed8c7102062fb40108c651642362c35f873b0d76013413f800d18b2225431882ae801b02ac000800d053212c4631861518a900fe00980b30866004c01f8045004231940218b211b161adc37286bb009a00047ca8c6f0aaa00f40258bf904fe01b40b38d60808b2f4c06180b280870434009403f80423194009803f0d6e362c108403f891e008463280130eea1b9414b8c6709460a14637402180262f4c0108b9b016e0f5463380050292051c6088bf9021a2c8411786b702062fb410480e518dd00861c18013084e011c01084ed077100860008427201d004e0108079002600d61ec8c64802700d40a0802100262fe40218c6f02d62f4c0628c6d1bba1b6c3728fd317da31ac08280f0806b01e401a8b9b004200fc0218c6f00262fe46368bd30002021c213848d18d631942a0847b008a1334269848f092a19dc0648bed043603fc0a18c10808b2f4c06287af0f5a34cc3728ddd1fa6050c0224079806a2e6c010803f008631bc6368bd30002319c2498079010e10542138c6b18ca0a5c80f8d7480f3010c6378c6d18ce124c0108bd300262fe40628035173605041158c65017231ac2a083e518e20be42d88b3d15450086021802118dd01160788bec808700d45cd842917a6004c5fc8035173631b4000807918ca010c0458edd028203ec590404397a601e4632844700262fe401a8b9b00020964021801f007e01142058c8d1642307c27c85e505563044025827f048e31540d3823f06661c92021c07918ca111c5e9801317f2031401a8b9b18da000404381411bba1b6c37880b5182217f420784f9024a059c36e8042816b2f4c636801317f203140af810518d501e601a8b9b00023b7c2fe8fe280872fb400ac0ff1641004e01a8b9b0002004c63780150282121400d8429010d00566358c6d006a2e6c0098c6f088e14247a88c6517a611ec01d817f000202c40218bed0186377436d86e30e421dd43b98fc718ce13043f98415073a005403c830502a230442a78bf680f3179413f833f0496090462a4043802631bc01a8b9b1f4e2a3c01a8b9b0852010a035c76f0f2e13aa021c0351736004c6378509088e3b742fe840e802731ac01a8b9b18da1504021806b02a230440b2818d0e161e74009881a80d7010c01a8b9b18d6008463685410a2e2f4c721842718ca123423d855711c5010e01a8b9b18d6008401f8c6d0a8210d45e980010282390c20a842718ca00ec23d84510f2e357c6aa876f0f620a2c7e9839d0742134c6338bed06f204242228e4105520b5419040398bfa022201acbd3006a008c608403597a600d45fc8147000900d601a802118de14240218c6702f2111c6358005028232ec7d38cd700722fb2021c035004231bc590804317f200140a08fa70231010e1c48bd3028e0b4a01ac03507b231942228c6d17a631ac002841d028e2fe407f8bed008631bc79e85fb0fe5010e21a849504dd00d66338c6d17a631ac0028141028e2fe407f8bed0072010c63785410069010e284844700fa335a01ccbd30a7e00d46378509090a009c7ed85fb19a500d6219816f04a500be5e9802382920012010cc6d17a62c840188c6b0a8210d481c80138c5231ca002c039002601240118b21000a316401088951b62096412e8e3118aa0e9c26e8d888043001462c8023164200e400980490b12200412c825d05990016011802f04b22c8401c801300922f4c00280c517f20024060802118d600dc6c18e07082a106435d8c690706138c13881af18de315421a827718220adc6398c6302e201ba011c03918d60f94638821f18d600e40028bd301862fb41ec8c6708660f8c63680ff182200dc15680350169004e01080730002307c009825904be09846898c58802731ac5e9803700ee1b1c6af804318e200e401180050026)) (q (ReplayFast.packedGroup 6 0x268c12c808114c6283401d8046816b09642bc8677028201c40ee800b0c020022059c5a1026e19fc31e86391e0902be0e18998815b32bc5e58419196102ae055802a800b02b42ee8004815b341445040ab836206bc58c8cec813f198c0e44097889238742ed8cd0812b02bc5ea400183da0cac000408b865609a2044c4a10d2500ce03d8055098600ca03dc05518a204dc33b88a10c0603ac0a786770d3a2e24450889f0c1e28342ff82c10726414203cc53113123bd2038c04106763c4a036c9a9029e3be2035c56101ee072c2dd8f0480d31a7c51c4067857e0bf2032c32b0461016e31081d280a711fc50a4051833a28ca027c1371849012e24189ce8027060c009403b839a158c16082391ade21fc19387450e7e00ec39787ef0e6e20ec2f585ef1bde051c20d8293087a05a46a74047847204dc6b981d70e7d01165ec868317bd010e020833c807f010410e403984e6265200cc137003100d60128424806300dc365402f990e0d5a011c3290d0e0872010c26b1899006666680411715005645286691785004e2568ff6801b30dc24c8be48013002434d80090b062284006813f06790036004869d043a003406881dd0566313461a85e30b1a312c1b18c4e801b161c004c2b3043a0774065826b186a0cf42de81d4800f08143358f46800b17fc26f838a8003001c6088013082a0024632800118d6003463484191736093c1c08047000a2c845e9803100c21ae46998141047a2fe406280db08ee10ac1dc4013800a2c845e98031000200246328c6b00c21b043ce800d18d210c41eb8c71043e114a004c00918da2f4c0028b2100620034634847b023631aa004c005164200040068c6907b60f546358c7118ca362c20b86c10f3a0252002c00107b200146368c6b000200346348bd318ca00ec1be841708f60e74417876b0ee213e43b487b3053617941ef8c71029e134c267853f091e04ba002c007059d00060068c690002319c7da877f0d82001c608800917a63a8400a4001800e30440048175000200140d08c67000a001c6088009001a31a421c853f18d600540038c11001a31a45e980310416018463286c10f3a114420a8419049e2e6a002c007182200240818019164205040108c67000a2e6c635804700263192010c48f0032319c0108141000e3044004817500463fdc07e8487004e03043208c6d0922125c5908bd30062123c0068c6906fe014c0388ccd011a018435b86b90eea1a846998ff90ace0b0c06d8805098a131c3a680dd13f5008e0038c1100120064633802116422f4c0188141001a31a41bf805300e203bc0118005173605445fc80c507d60e1403082e30055008e0a08023000a2e6a011c4871a2e001c608800901de319c6368491092e00645908bd300620504247800d18d20dfc21c805300e205445fc80c5199a31ac1f583ef011a16d403086b70d721b043ba86a11a661e747fc81a30ace0b0c06d84b50d56131426387d108a2031c55d4021800e02f200cc007182203fc004cc67000e30445f68019001212640868c6c801300245f6800d18d2319c7da8bd301860034634837f08721ddc3bd878319b60ff47ca822d1f3a17946378bf918c63c7c06f834d0d1e06ea00ccb2100122f4c018800d18d2319c1bf843918d6018435b86c10eea1da43ce8ff907fa00842294013801a31a421c8d8b0d6e1b0472387690f3a0a6c0108fde80132fb46358415001a31a40038c110002106420b8b9b18ca011c1278edf047a05045fc816718ce003463480091aaa064c6398287051a31641368c548013059c5e980c3001a31a4633843900a6001c60880711d063e5424c8c6f18da05e40868b210062018409186b6800f00246358549001a31a421d8bd3000e319c0098c6500760df420b820b08a22c843cb83dd0ede3e446364013800e319c0178b9b001231ac2a48165001a31a40388bd300020f64590804d0026019c01a4007805e2e6c0048c6b0a9205940068c6900020dfc00c8c65000e31b4249805b0ef6357c38487970046379a00cc00d18d20dfc0048c6b0a9210ec20b820b08a22c843cb80191abe016a003c02f17360024635854902ca00041f183e1000e1c1c3cb8023031900d60a08e528033034c0044013806206e2004c00d18d2002421e8c72801331cc004802f1735002600c8c630526058c0068c6900e22f4c0048b21009a00c469340098012319400c8c630526004c63683d918ce014c6358163001a31a403880010a9e31846ef879d0047050404f8e528013004c636800d18d22f4c23d8023009e00245f68035082e31aa01ac00d18d20df45e9803b073a1dac3b887690dc20fec06d84f90282050c4428bf88047004c636801918c60034634807102c60a4c0118b2106fa2f4c23d803b1ac239643b78703073a105420d8b9b1c8605040c54023809a14b200cc01318da00346348bd3000231ac017854f173631cc00c8b210062082c030903918ca1adc360862d008e1c843ce8c59013e0224767825704b2315460f81a7022d00660098c6d18d631bc0068c6917a60064633802318ca105c03580348047004c6368c6b18de31cc00c8c67001a31a41bf802300f500d620b8d748047189474d8d5f0f2e3eea00cc00118e606140068c69089202c4255829918aa316431680d50069004e6378019001a31a40098c6706fe10e45e983e307c2) (ReplayFast.packedGroup 6 0x704002881300be1f4c24185f700d900ce01c803301e601c42c28063002a013c2ff8068809f042400581c10312013a031c033007204a470a852b04ea0dc403180b0806735b400580330b0a01c404685ff03b90236038808d0b4201a633b8069156502360468813094e3e32046c00b03821d0403940338bfa00ca039cd6f08fd00ce30180730b4204dc0388ab309061734019812c80db01b44d240738c060424076858280b7042424185ff134900e6039805b00e2120c2fb803880e701c4331805b135901ae34d815880b7016c337814b00b6005401d85850cde19ac336865500d601cc26380591496116c0c485b913ba289c15f848880e700e42fe806b00b6005401d866f0cd619b4038815b009e01cc4ec89dd03e62792039c32d057e2edc0ae8747145a0384525404f8b0a29544f182bf009e157c46a406b8bf200e2034c5cd0d36129c33880d702b2374c52d405b807217e401c85f70cc619bc4f5801500761614331866d117219ac53980390caa17ec15f8a3314de12242db8a78807319bc02a808d00761614331866d117219ac00a80710caa00e44d6805b00aa29cc03485850b6e04cc15f8d311aca0e5c0e6897f0c1201ac54240398cc619bc02a866b14e6023401d85850cda22e401c807314de27ac0c0893080e701c4300804a8073198c33780550cd629cc0468069007616140388039139226fc4e0804b135226c41fc86030abe09ac06289cc807300ec33780550cc616143358a73011a01a433688b9002a01c432a80390c062b3c5648a0515622ad40ac8a87078a0afc1fc853700e61a8c4028e250b2204aa01cc6630cde01543358a73011a01a401d85850cda22e4038826b043a00e45e4873f178100e6331866f00aa00ec2c2808d0cda22e400a807113ce27fc4f681bd0abe00e2046c08d0bfe0372046c6050cc629dc331803b0b0a19b445c866b14e601c43378655011a26544df89b10626242a046c5650b0a27ac15f88050e1a1f7c3f780a9041a3c9a035c565057e1c343f7813d1e4d00ee337803b0172198c8288663181d01a62b08565158d00ee01d80710cc6227a01dc03b0cc6228201dc5ff0076198c828403b8cc601c4046821d057e198c3358a730ac201a4336865500d6251449e845901a2247401d8f0b0e7e0e5c16f89350c1232d2068c663127a19b44a2894f057e01a403880d1126a101c06c8f8e81a3198c3358a730ac21954264406b8cc619ac0358a72811b198c3358a730ac201a4337866d00e224544f789fb13ea00640e585bb03ee27b4046821501a502364f7803901a101a633188a10cda19bc03480b90bfe0dca034c6630cda01c4046866f0cd629cc034810304b601ac2ff82f080d3198c03485ff157501a651c86630cda2a9c22c866f13f619ac5398071011a06044a7402183ba008201dc65d02ad005600a9021002a29040838047148618ac01d4047802a2aca01dc01520420054520803b147a21e4034403b9476011c4ed8015148201c44ce8921057e398200ac921002a17fc51d401580e226740e58047007628f400a85bb1241005600a89db007628f42b0858100e21f6c744899c802b0054020c6030081011e00c8920808317fc51d896f00e226740208a43007628f44908ee70fb61d2442f8f0f13b5010633b8041147600ec51e85b90cee25bc4ce81e903321c044098004807700ec020803b148617fc51d899d0bee28fc02a814f000a204c3e980471df100ee2eb8071133a00ec08640478396248201dcc4506da282409b85ff1476215c2fb8a3f0c0625bc01d8046821b17fc51d866b01722f0c52141079e1e01a2082c0191a11040e1a089f481ff044434240c18c1e25fa05ac4cb090502ce2fc80c11cce272a056c2190c0e02b402f82dd01660b446188d211caa11d42fc8ceb02620b441338cea816704dc00288130e8207046b785ff08fd017e2ff80710905001634e805f016603fc0028a5f016a180c4ba40ff8d3a02cc2d0813700be291c32c80ff0cfd02ce02f85a1026e17fc6b6807101fe19fc32c8a49133e180c059897081ff17dc019405f8b4219dc09b88a11f1a35b433b805f114102ce0e680b280bf184c253403b80be00ea04dc05f0135005e02f801681f7017c3e740ef8a5e0a82027c0d706120b9200cc0ef065e013c1948071003213dc4d640f18e7a044a077c071009e04dc1948223132a13dc00c404f9e92013a075c66303f614c42ad86831511016602c8a5b00b2037c5e68a5c819b033479840df81be296c072c0e50bfe2952072c67700e2079420189a114160b043018973072617dc52c40df98a201542fb8a5a80b3016434d8a5c80b301c44d0892509ee18ac666805714aa0ce452b81cb0ac201644ef40d981b222ba06ec66314f103660e8890a81ab14d425740d394e627fc48a899513ae072c15e80c681a33a3417340ad8c0a0242039c071114229747d1845b0f3e1e9c6818e230a2e01cc0258acf015a35b43488ab10cde1ad450240ad8aca0342039ca5d1f461e943c6841f084601cc3f7845b11421054314862f14ee269c77b805b14e605cc2ea840f09e602b2068cf3114e503266b78f351de1031e2dd8b7e818b26c445e807512d103062b481fd0baa404205ec1cb125d017e038805e8173015405b85f70bfa304a05bc69d016b19dc450817d00e219dc6ab80b5172617dc430886500e2))) (q (q (ReplayFast.packedGroup 6 0xe2a003cd6d000e2294336838b01a6014406e85f70059037664080d8800f19b4348838b0bee35b428b8e6300a201c400380cb113e034c01683f901ba3a3c3e887db1a061d2410e889709f9037600380cb0b760122003cd6d0716034c07485d907a23cc46228601005a2a946e585970a2e014402c829f01b2229427681eb0632001a06ccfc31c6a16a2069cd6d00e2034c44f40d7808603c2069c1cb009100460088a6e8043004401040c580220312057c011015d0346008829c81970044539409d80220272063c01110b502fe00888b8817300440f740b78022032a05ac011209d02b600883ac8157004426940a98022286a052c011142902860088a78813700444c04093802226c2048c0111465023600888f2810f00444d6407b80222662039c011132901b600889ea80d700444c84067802225fa031c011142d017e00889d680bb004450240578022236a02ac0111239013e0088986809300444984045802224f2016c01114ed009e2328058803f17dc2fc800880373fbc1018225182d0046008801b004e17dc00f40278bfa004200fc0710cee002200dc5f900230154008861300f5003e01c8692801713d46b6800b004e3dd47c480570bc20f942ef801f001e3334426810100e2065c1598ccd0652006c02e8004804f00b400fc071199a198c02b8d6d0bd23c3c0e783c701d6007c0138207022a067c058836f1a0d00b600f83ea803724bc47a890312522434033892a801f002c038863303b9002e00784f500e2002c319814d1ed214ac04b400f89ea013c1f5800b00923e242c48071199a05342ae866303c206cc22b81ad035e06c47e480eb065209642c285e100ae00b41dc85fd037e089c26a820104f6145c297808900d604ec02f804500362c145a38b4b164e2c3424c843915f2059c007401b80c62e7c5d782130035018e0318c071b3e2f6a031c01b00c6084c62b8bfd18f62fbc1408167087212643bc406397ae367c602401b80b2006c4974045978e302c0228291028e22a202fc4f500e2002c6668f89009e0fac2c4804903c206c40d7814d005a0ee4331827b00d61574113852f0112135407582010b0a17f40df81ad03463f2412c805f00c501ae20481870a21018e2c2813b0a7e018c2c280590b9209fc035880100e5018e5728af700c62d32035cb03010e2b94036806a810f0aec039835f1812051c5ee407397422ec45c28b7b177a084c0b38433013500b6005804900e213d47c4858903c216143318413005a029202fc4f5009e0fac00580491f1216240388ccd029a15740f081ad035e06c40d18fc9072a03ac12c858500b2198c33b853f077217f40df8477044e1354100827b0a2e14bc581808900be050409d84d30f5e1ecc6b186bd045e01ac0368adb15aa2b645cc811f1afd01b60a3803706be2c2a035caeb15ea2bc45778ae902ce047c218896480bf013c26a82011606017a034caed15e5018e01b835e80bf11dc33b853f09a61ebc3d687b31ac61af4005827b09ea3e242f0858500e233342fe80570cc607840d98457035e068c7e4814d009e16d419481c104b20164787819b0b9204ec055827f00be01a4035806311be22ac45a82b911b901ae45b817b11d901a649788ef117604e404988f080c7113418e80fb045e08fc0908b0880bf231c46288cb063a2322027c4f5003f3334085855c801713d40058da90016076433184f51ee1002e331800b04fa007c348853101dd007e27a8fb9017e002e27a800a8037247c495831d1259002e2af84130b0a198c7b485310a5e002c0508f8900e23c3c09485df00ae17f43048e53010e39c400e801b003e013c16d84750ca5002e24f855c800b002c5278bcd0009002e4918071133e018c005800510f2017a031c5ff149e002c319800480171a7c523400594a201a4524800b00d6018c40980050a0a02e2031ca5100d62fa41ca80691492018c03881f1133e1f4c0cc8f2f12e217f4526406b80222942005ca510016398c008400b94a201a45248109000a204c3a087d300e2267c03181f1001607040c8406994a200442ff835080c7053c2e185f7149d017e52481cb0032292c02f8a5102ba0afc4ee800510261f4c063405f80b6292c524805f002a139c243845703020c6c4ee405f9496116c0c08f0f13b9016e2c28058809f007400f8576808f010c1874033844224ba008c0110cee22840088033017217fc4444033806617dc33b8011114100ce019800510261f4c2d080110cee1a745c4854711123cbc30480f48067004433b88a10bfe183c05b88888023011c1328d6d009e00cc02d805f0d3619dc038848302b2293c0a58c130ce228c45ea87a90021017e02780550bf200cc2c1405b80662aca027c033000a204c3dc804f0886224454f8517023a1a6c02d84ff19ee116c545405b8b0a1a6c06f404f80e200cc241869b0066013c02d800510261d0409b8091038201ca02dcd6d006619dc029804f015a16140198819000a20442fd8d0d062a06a2027c071000a204c2d08137016a00ce01c803302fa001430180151022340c0fa85430b0a1a440ca85170bee2a340ff80e4806700cc023c1f500721722019c0330212013c0388585008e278c4d288d514aa35b406b81891ba500ce3028032809f19dc038804e806701c433b8033009f04dc08481df0bfe01aa019c0710066016c01980710016) (ReplayFast.packedGroup 6 0x1400083d7091900160178082800300ec23b8013000a004465482b3005e01c410c81dd06ce30f405587b3186e2c4c02f8d0f007a0fac01f83a51b5a124c000830080271a7c002c011000a2992006c04514e100164be892f1a1e01c40058005007600840e38071007a017c017848d1b46121c2338395004e16d468782b30a32000400d809500aa08d2000c021187e015c00980010019019e0088065800e24bc34f89268003025c0004063813e000202fc89300010176163800080b707ec0004059832e000202bc38d00010156315800080a71a24000405197860002027cf890001012e6838000809333fc00040478d020002022c5db000101063418000807f0acc0ee8c3a807b0ce4000403b9e26000201cc665000100a601484bd04920d3a017c4ef0001002e0008007001621ea004c009060100b668e800080433d24000401f89ee000200dc2a713d1006634886931b9a3e82008c00b0001003e3288e3f071d0026276865708e500060388001000e182430280088003000400380a08003006c0078001005a181c0088071010e01242e280188037003c033802d0002006c0178048803701c4043400f8bfa01c400f4001801e02940488041007e001c038803900d6012c49781c7056600240108001011a01d40f3872d0e86217c173805d018e0db44488eed09d239c403e807f076e26ec6c48b8c8003008402d800700e200241598039009601ac49781c7008200fc01e802d07f200040b9803b008d000662880cb000e24bc038804b067a017400d8000807301c404380670072010600380b68073012401c80cb0082001c1598044808f30e464880b30679011601f8071188a325c1b6833c808300fc0038629188a0db4023403980ca3144036400f800e17f402980391a1e00b462880210122016c1fc800500b6118430380110ac601c4043800f00da0afc330887d046e13a4776831f0ca20e3a01cc0410042003c0168607002202441fc85630072001c0388d6d0d22011405685170f7635f43ea87a3002a40a40448134808b00e46b68691015a31d2021c0070a0500f62fc8071001e001c004400f8042003c1b7857e801f00f41228697001e008429781950ba5010602d8020807b321c1a74027804e121a01dc4f9081d00d627c84108033006415c40338cbe0412017c0190499008e00c823280432284003c02f0046180c03880210b6a00cc00385dd0bc2032c008815b1d1e1f6c3a4889f01ee01b2017c007179a029a011c5f70c0617fc01085b5000e01c42f0802d0022056c09b80711e960db405282b5113d00862ff85f7004600b4301801100e2008400380410cde04dc05280c1008a227a011c02117520102010c6030046008400384ed0075008e010866d004618dc01983ef041e028c70b8152804717dc0108663005a17fc31b80bb005e0ac2010c03318a200d43288fd7000e17dc04085ff0c0200f4042807103ba008c02b86870042032c008815b0b7602745c7403d9eaa01c40ee804300a100d62ff85f7007a314401981b70252001c040807104f2094402781db016218dc05d803503ba015202bc0ff008500f603885ff03ba31440198129040a001c2fb80810d260dc431b87f10f1641ec01e80e700ab1a1c028c0e3014d00f601280fd179a010c089402f86de1a5c094866d1a0e07d40038071052a00bc0ee803f02b6010c01e8c2a809f04ec65d80cf19ea194a020cbcd008101160e686171add01062ff8071000e004402080450396227a022c007014d010600880330196001c02087450fae3a3c2dd80a68083001c038889f0022011400c80f700810116038805100a901066b7805e806717640198636806b3d5402140338cd62f0c2ec8c451e620a6400380331f5e02ec78c808e806701c430180070bee00b430085ff188a3cc414c82a3019a035429a907b02b6087401980350126026c1318062806b08740168011008200d444f404180220e541cb8e81002900d619382c1014900ce6e58c4506da00d406b40078c02002c04885f70b0a0164005802d07f2001c6b680bf00721a4428b84fd0f761f5434985430bfe0044038804107463be4019899c808316d431f403383960112003c5f709d2002c01685ff0022161401980570bfe004400385850bca016403c804f0ac601042a5807280af17fc008858500b201e4020850500ad01ce03d80a90a7201ca03dc3f908c201cc02f82bf0cc2389428b8e75090d01ce160811f197e1eec3e087f50eba19546108d708067001c01980590c020244027802d00e2158c4ce8073133e19842308505116602d403d80af058a322a05ac007005a0164019860101220fe40278071133a141412a860300fe0314021821d1769013e02c8f4b06da19bc09b8071005a158c34885170c06013c80487bd0fde3bbc30980b8809f267c054804f039a0322019c0d300b200b4019809100f311dc01c869308ee00e42a1855700f2145c1d1859b0b6a18d2019c55f0065022631180d0806711dc0698091005a01641fc845b00e2158c01989c5011202d41e7862f17b502261cb845b08ee158c025808d01a2190c04483ce8067034c0198090811315e405e8906806700b402c83f9072e11dc01c845b0ac61a442ae85170a5e330404483a301b235f464c86230065034e03885790c0218240044051843a35ba003c0071b960162003c0070c02)) (q (ReplayFast.packedGroup 4 0xc00c40098016019c2b085bb0396003c0c0845908ba117c0f681cb0b76197c15f8561073611e4045802300421cfc026874d0fbe00cc02b803d002e03e410b8d5502da06ac220806e800b007c0274003802600440154001802a017c0028039002600fc00d8d0f00a20004004801d004a00a439e8be90006045200dc219003500ae34f89e0803701c400d800a804f0044021401b805a13b400980070022010c03281cb003604e4029856114e1006e34f89d3008e298200cc01313d1003e04c806a80070e941d884870c9211a40248013000200ac001824304920172001c3a51cc6009c2438649009200041d88469005617f401a81a304b200ec02080130ca2343c23b801b0022012c02d801900c6016419f836f05b2003c664827b0282000c036802f00d201840618031006e2b5c2ca8ade806f00dc6f8807680632cc40188ae6805f292c0178a710c5a2d445a48499160d01b65968b3f166e2cd458f8adb1672179c1ae406195fe2c040188ad280070aec03086b70d721c843628d3300ee000c06d80c316ea2ddc1448d7e804300847c0406b80422f0200bc021002d015e0108fdc808f008441f403b820200ea020c10b007500fe023803a807b00841814039808200ea017cb4f03f22d1a00dc0450076043c01c4013807a00ea000c05f005e) (ReplayFast.packedGroup 1 0xe200040038005001a00140088001008a1a7c530400180aa009c0008009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28208 : (runProg 6 (evenMask 217) (s28208,get4 s28208 0) p28208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h32 h64 h69 h74 h76 h84 h96 h100 h104 h118 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5501,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z7335,Z1899,Z1899⟩,(R u126 (R u118 Z2812 118) 126)⟩,⟨⟨Z288,Z4563,Z288,Z288⟩,⟨(R u7 Z1132 7),Z5736,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7637,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3106⟩,⟨⟨(R u76 Z578 76),(R Z5071 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1364,Z6753,Z1364,Z1364⟩,(R (R Z2319 u46 46) u61 61),Z3458⟩,⟨⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z6925,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2582 u54 54) u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z5582,Z983,Z983⟩,⟨(R (R Z1948 u46 46) u54 54),Z7493,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2878⟩,⟨⟨(R u71 Z321 71),Z4687,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1177 u119 119),Z5796,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2217,(R Z7753 u119 119),Z2217,Z2217⟩,Z3317⟩,⟨⟨Z615,(R (R (R Z5117 u32 32) u84 84) u96 96),Z615,Z615⟩,⟨Z1389,Z6808,Z1389,Z1389⟩,(R Z2425 u63 63),Z3517⟩,⟨⟨(R Z808 u96 96),(R (R Z5344 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1738 u36 36),Z6967,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2648,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5614 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z7520,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,Z4964,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5848,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2240,Z3359⟩,⟨⟨Z652,(R Z5159 u84 84),Z652,Z652⟩,⟨Z1461,Z6846,Z1461,Z1461⟩,Z2459,Z3564⟩,⟨⟨Z864,Z5397,Z864,Z864⟩,⟨(R Z1788 u36 36),Z7024,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2675,Z3741⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z4441 u32 32) u96 96),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1088,(R (R Z5633 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z512,Z5012,Z512,Z512⟩,⟨(R (R Z1311 u30 30) u58 58),Z6725,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u100 (R u76 Z2277 76) 100),Z3417⟩,⟨⟨(R u7 Z710 7),(R (R Z5195 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z6891 u74 74),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,(R u57 Z2509 57),Z3609⟩,⟨⟨(R Z914 u84 84),(R (R Z5436 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1858 100),(R (R Z7164 u74 74) u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u100 Z2709 100),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R (R Z5511 u32 32) u96 96),Z971,Z971⟩,⟨Z1914,Z7384,Z1914,Z1914⟩,(R u126 (R u118 Z2818 118) 126)⟩,⟨⟨(R Z296 u69 69),Z4607,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5755,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7674,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u76 Z582 76),(R Z5085 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1370,Z6767,Z1370,Z1370⟩,Z2336,Z3472⟩,⟨⟨Z758,Z5292,Z758,Z758⟩,⟨(R u65 Z1698 65),Z6946,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2602,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,(R (R Z5601 u32 32) u96 96),Z987,Z987⟩,⟨(R u118 Z1960 118),Z7499,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u64 Z2886 64)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1203 u8 8) u32 32),Z5804,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2224,(R Z7809 u104 104),Z2224,Z2224⟩,Z3322⟩,⟨⟨Z628,(R (R (R Z5121 u32 32) u84 84) u96 96),Z628,Z628⟩,⟨Z1394,Z6814,Z1394,Z1394⟩,(R u127 Z2430 127),Z3524⟩,⟨⟨(R u1 Z823 1),(R (R Z5348 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6979,Z1746,Z1746⟩,(R Z2660 u119 119),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4263 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5619 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z7525,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z4975,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5860,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2248,Z3376⟩,⟨⟨Z663,(R Z5170 u84 84),Z663,Z663⟩,⟨Z1484,(R Z6868 u119 119),Z1484,Z1484⟩,Z2463,Z3570⟩,⟨⟨Z877,Z5406,Z877,Z877⟩,⟨(R u100 Z1793 100),(R Z7028 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2684,Z3755⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4447 u32 32) u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5638 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z7591,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z518 u12 12),Z5027,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1316,(R Z6731 u74 74),Z1316,Z1316⟩,(R u76 Z2281 76),Z3425⟩,⟨⟨(R u7 Z719 7),Z5206,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R Z6895 u74 74),Z1590,Z1590⟩,(R u121 Z2535 121),Z3620⟩,⟨⟨Z922,(R (R Z5440 u32 32) u96 96),Z922,Z922⟩,⟨(R (R u100 Z1865 100) u104 104),Z7207,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R (R Z2740 u54 54) u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,(R (R Z5517 u32 32) u96 96),Z975,Z975⟩,⟨(R Z1922 u69 69),Z7413,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2832⟩,⟨⟨(R u7 Z309 7),Z4635,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5768,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2191,Z7691,Z2191,Z2191⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z592 76),(R Z5095 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1376,Z6794,Z1376,Z1376⟩,(R (R Z2345 u110 110) u125 125),Z3498⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z5310,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R u65 Z1704 65),Z6952,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2620,Z3679⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4170 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R Z5605 u32 32) u96 96),Z992,Z992⟩,⟨(R u7 Z1981 7),Z7509,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2897⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4924 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5814,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2232,(R Z7844 u104 104),Z2232,Z2232⟩,Z3328⟩,⟨⟨Z635,(R (R (R Z5125 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨Z1409,(R Z6828 u119 119),Z1409,Z1409⟩,(R u127 Z2437 127),Z3533⟩,⟨⟨(R u65 Z845 65),Z5371,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1753 100),Z6988,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2664 u119 119),Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4399,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u69 69),(R (R Z5623 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z2052 u8 8) u36 36),Z7533,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4982 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z6713 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2267 u12 12) u36 36),Z3384⟩,⟨⟨Z680,(R Z5178 u84 84),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6880 u119 119),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u64 Z2473 64),Z3581⟩,⟨⟨Z895,(R (R Z5418 u32 32) u96 96),Z895,Z895⟩,⟨(R u100 Z1799 100),(R Z7089 u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2692 u36 36),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4457 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5644 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7595,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z523 76),Z5051,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z6737 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R u100 Z2285 100),Z3441⟩,⟨⟨(R u7 Z725 7),(R (R Z5238 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1595 127),(R Z6899 u74 74),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2544 121),Z3637⟩,⟨⟨Z938,Z5474,Z938,Z938⟩,⟨(R (R u100 Z1870 100) u104 104),Z7224,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R u118 Z2755 118),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5549,Z979,Z979⟩,⟨Z1928,Z7464,Z1928,Z1928⟩,Z2848⟩,⟨⟨(R u7 Z316 7),Z4663,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5784,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z7706,Z2198,Z2198⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z5106 u84 84),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1384,Z6800,Z1384,Z1384⟩,Z2402,Z3505⟩,⟨⟨(R u76 Z795 76),Z5338,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1730,Z6959,Z1730,Z1730⟩,Z2637,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4203 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5610 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z7516,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),Z4948,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5839,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2236,Z3352⟩,⟨⟨(R Z646 u69 69),(R Z5150 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u76 Z1430 76),(R Z6834 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u127 Z2444 127),Z3547⟩,⟨⟨(R u65 Z853 65),Z5383,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z7010,Z1763,Z1763⟩,Z2668,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4430 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5628 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z7578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4988 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),Z6719,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u76 Z2272 76),Z3390⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5185 u84 84),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1553,(R Z6887 u74 74),Z1553,Z1553⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3594⟩,⟨⟨Z910,(R (R Z5432 u32 32) u96 96),Z910,Z910⟩,⟨(R u100 Z1848 100),(R (R Z7132 u74 74) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u100 Z2698 100),Z3782⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4463 u32 32) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u118 Z1118 118),(R (R Z5650 u32 32) u96 96),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2145,(R Z7607 u104 104),Z2145,Z2145⟩,(R u64 Z3088 64)⟩,⟨⟨Z531,(R Z5064 u84 84),Z531,Z531⟩,⟨Z1349,(R (R Z6747 u74 74) u119 119),Z1349,Z1349⟩,Z2295,Z3451⟩,⟨⟨(R u71 Z740 71),(R (R Z5242 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6911,Z1659,Z1659⟩,Z2560,Z3645⟩,⟨⟨Z943,Z5489,Z943,Z943⟩,⟨Z1879,Z7322,Z1879,Z1879⟩,(R u126 (R u118 Z2803 118) 126),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5504,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z7337,Z1902,Z1902⟩,(R u126 (R u118 Z2813 118) 126)⟩,⟨⟨Z291,Z4575,Z291,Z291⟩,⟨(R u7 Z1135 7),Z5743,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7641,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3117⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1365,Z6757,Z1365,Z1365⟩,(R (R Z2320 u46 46) u61 61),Z3469⟩,⟨⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6926,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2584 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z5584,Z984,Z984⟩,⟨(R (R Z1949 u46 46) u54 54),Z7494,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z2883 64)⟩,⟨⟨(R u71 Z322 71),Z4711,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5797,Z1182,Z1182⟩,⟨Z2220,Z7764,Z2220,Z2220⟩,Z3318⟩,⟨⟨Z620,(R (R (R Z5118 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨Z1390,Z6811,Z1390,Z1390⟩,(R Z2426 u63 63),Z3519⟩,⟨⟨Z811,(R (R Z5345 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1739 100),Z6969,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2649,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4243,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,(R (R Z5615 u32 32) u96 96),Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z7522,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4966 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z5854,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2242,Z3372⟩,⟨⟨Z653,(R Z5162 u84 84),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z6857,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u64 Z2460 64),Z3566⟩,⟨⟨Z865,Z5401,Z865,Z865⟩,⟨(R Z1790 u36 36),Z7025,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2677,Z3750⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4442 u32 32) u96 96),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5634 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z7588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z514 u12 12),Z5014,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1312 u58 58),(R Z6726 u104 104),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u76 Z2278 76),Z3420⟩,⟨⟨(R u7 Z713 7),Z5201,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6892 u74 74),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u57 Z2512 57),Z3610⟩,⟨⟨Z915,(R (R Z5437 u32 32) u96 96),Z915,Z915⟩,⟨(R u100 Z1859 100),Z7202,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2714 u84 84),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R (R Z5513 u32 32) u96 96),Z972,Z972⟩,⟨(R Z1919 u69 69),(R Z7388 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u118 Z2821 118)⟩,⟨⟨(R Z297 u69 69),Z4611,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),Z5758,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z7675,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z589 76),(R Z5086 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1372,Z6773,Z1372,Z1372⟩,Z2339,Z3475⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),Z5293,(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R u65 Z1700 65),Z6947,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2610 u122 122),Z3674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4147 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,(R (R Z5602 u32 32) u96 96),Z988,Z988⟩,⟨(R u118 Z1969 118),Z7502,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z330 71),(R Z4910 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u8 8),Z5805,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2226,Z7812,Z2226,Z2226⟩,Z3323⟩,⟨⟨Z629,(R (R (R Z5122 u32 32) u84 84) u96 96),Z629,Z629⟩,⟨Z1396,Z6816,Z1396,Z1396⟩,(R u127 Z2433 127),Z3527⟩,⟨⟨Z833,(R (R Z5349 u32 32) u96 96),Z833,Z833⟩,⟨(R u100 Z1749 100),Z6980,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2661 u119 119),Z3716⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4318 u32 32) u96 96),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1064,(R (R Z5620 u32 32) u96 96),Z1064,Z1064⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z7526 u104 104),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),Z4976,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5864,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2254,Z3378⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5172 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1485,(R Z6869 u104 104),Z1485,Z1485⟩,(R u64 Z2464 64),Z3572⟩,⟨⟨Z879,Z5408,Z879,Z879⟩,⟨(R u100 Z1794 100),Z7032,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2687 u36 36),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4450 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5639 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z7592 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z519,Z5040,Z519,Z519⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6732 u74 74),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u100 Z2282 100),Z3427⟩,⟨⟨(R u7 Z720 7),(R (R Z5209 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R (R Z6896 u74 74) u104 104),Z1591,Z1591⟩,(R u121 Z2538 121),Z3632⟩,⟨⟨Z924,(R (R Z5441 u32 32) u96 96),Z924,Z924⟩,⟨(R (R u100 Z1866 100) u104 104),Z7216,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R (R Z2741 u54 54) u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R (R Z5518 u32 32) u96 96),Z976,Z976⟩,⟨(R Z1923 u69 69),Z7417,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2838⟩,⟨⟨(R u7 Z310 7),Z4639,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z5771,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z7692 u104 104),Z2194,Z2194⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R Z5099 u84 84),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1377,Z6795,Z1377,Z1377⟩,(R (R Z2346 u110 110) u125 125),Z3500⟩,⟨⟨(R u76 Z785 76),(R (R Z5314 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z6953,Z1706,Z1706⟩,Z2623,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4177 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R (R Z5606 u32 32) u96 96),Z994,Z994⟩,⟨(R u7 Z1984 7),Z7510,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z4939 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5821,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2233,Z3339⟩,⟨⟨Z637,(R Z5141 u84 84),Z637,Z637⟩,⟨(R (R Z1415 u12 12) u32 32),Z6829,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,(R u127 Z2439 127),Z3534⟩,⟨⟨(R u65 Z847 65),Z5373,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z6990,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2665 u119 119),Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4411,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u69 69),(R (R Z5625 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2053 u8 8) u36 36),Z7554,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z436 u74 74),(R (R Z4984 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1276 121),Z6714,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2268 u12 12) u36 36),Z3385⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z5180 u84 84),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6884 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u64 Z2474 64),Z3586⟩,⟨⟨Z899,Z5424,Z899,Z899⟩,⟨Z1817,(R Z7097 u74 74),Z1817,Z1817⟩,Z2694,Z3776⟩⟩,⟨⟨⟨Z247,(R (R Z4458 u32 32) u96 96),Z247,Z247⟩,⟨(R u118 Z1109 118),(R (R Z5645 u32 32) u96 96),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u121 Z2128 121),(R Z7596 u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z525 76),Z5054,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R Z6741 u74 74),Z1341,Z1341⟩,(R u100 (R u76 Z2286 76) 100),Z3443⟩,⟨⟨(R u71 Z733 71),(R (R Z5239 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),(R (R Z6900 u74 74) u119 119),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2547 121),Z3641⟩,⟨⟨Z940,Z5476,Z940,Z940⟩,⟨Z1871,Z7288,Z1871,Z1871⟩,Z2764,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5557,Z980,Z980⟩,⟨Z1931,Z7465,Z1931,Z1931⟩,(R Z2849 u63 63)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4667,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1167 71),Z5786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z7723 u104 104),Z2207,Z2207⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R Z5108 u84 84),(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1385,Z6802,Z1385,Z1385⟩,Z2408,Z3506⟩,⟨⟨(R u76 Z797 76),(R (R Z5341 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1732,Z6961,Z1732,Z1732⟩,Z2642,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R (R Z5611 u32 32) u96 96),Z1034,Z1034⟩,⟨(R u7 Z1992 7),(R Z7517 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),Z4949,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5841,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2237,Z3353⟩,⟨⟨(R Z647 u69 69),(R Z5154 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u76 Z1436 76),Z6835,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u127 Z2446 127),Z3550⟩,⟨⟨(R u65 Z854 65),Z5386,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z7015 u119 119),Z1765,Z1765⟩,Z2670,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5629 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z7581,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4989 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1282,Z6720,Z1282,Z1282⟩,(R u100 Z2273 100),Z3412⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5187 u84 84),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1564,(R Z6888 u74 74),Z1564,Z1564⟩,(R (R Z2505 u104 104) u128 128),Z3595⟩,⟨⟨(R Z911 u84 84),(R (R Z5433 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1852 100),(R (R Z7158 u74 74) u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u100 Z2700 100),Z3783⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4531,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u118 Z1121 118),Z5715,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2151,(R Z7613 u104 104),Z2151,Z2151⟩,(R u64 Z3090 64)⟩,⟨⟨Z535,(R Z5066 u84 84),Z535,Z535⟩,⟨Z1358,Z6750,Z1358,Z1358⟩,Z2310,Z3452⟩,⟨⟨(R u71 Z742 71),(R (R Z5243 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6913,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2563,Z3647⟩,⟨⟨Z958,Z5492,Z958,Z958⟩,⟨Z1893,Z7326,Z1893,Z1893⟩,(R u126 (R u118 Z2806 118) 126),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5506,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1908,(R Z7348 u104 104),Z1908,Z1908⟩,(R u126 (R u118 Z2815 118) 126)⟩,⟨⟨(R Z294 u69 69),Z4579,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),Z5748,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7665,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u76 Z580 76),(R Z5081 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1366,(R Z6759 u104 104),Z1366,Z1366⟩,Z2332,Z3470⟩,⟨⟨(R u71 Z751 71),Z5282,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6928,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2585 u54 54) u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R (R Z5598 u32 32) u96 96),Z985,Z985⟩,⟨(R u118 Z1956 118),Z7495,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2884⟩,⟨⟨(R u71 Z327 71),Z4715,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,Z5799,Z1189,Z1189⟩,⟨Z2222,(R Z7768 u119 119),Z2222,Z2222⟩,Z3319⟩,⟨⟨Z621,(R (R (R Z5119 u32 32) u84 84) u96 96),Z621,Z621⟩,⟨Z1391,Z6812,Z1391,Z1391⟩,(R Z2427 u63 63),Z3521⟩,⟨⟨(R u1 Z814 1),(R (R Z5346 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),Z6974,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2655,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5617 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z7523,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z392 1),Z4968,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5855,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2243,Z3373⟩,⟨⟨Z654,(R Z5163 u84 84),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6858 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2461,Z3568⟩,⟨⟨Z873,Z5404,Z873,Z873⟩,⟨Z1791,(R Z7026 u119 119),Z1791,Z1791⟩,Z2679,Z3753⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4443 u32 32) u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5635 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z7589,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z515 u12 12),Z5019,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6727,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u100 Z2279 100),Z3422⟩,⟨⟨(R u7 Z714 7),Z5204,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6893 u74 74),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,(R u57 Z2518 57),Z3611⟩,⟨⟨(R Z916 u84 84),(R (R Z5438 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1860 100),Z7204,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2719,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R (R Z5514 u32 32) u96 96),Z973,Z973⟩,⟨(R Z1920 u69 69),Z7399,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2826⟩,⟨⟨(R Z298 u69 69),Z4623,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z5759,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z7676,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1373,(R Z6774 u104 104),Z1373,Z1373⟩,(R (R Z2342 u110 110) u125 125),Z3477⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5296,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1701 65),Z6948,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4163 u84 84),Z35,Z35⟩,⟨Z989,(R (R Z5603 u32 32) u96 96),Z989,Z989⟩,⟨(R (R Z1972 u104 104) u110 110),Z7506,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z2888⟩,⟨⟨(R u71 Z331 71),(R Z4918 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1206 u8 8) u32 32),Z5809,(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨Z2228,(R Z7817 u119 119),Z2228,Z2228⟩,Z3324⟩,⟨⟨Z631,(R (R (R Z5123 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1398,Z6818,Z1398,Z1398⟩,Z2434,Z3530⟩,⟨⟨(R u65 Z840 65),(R (R Z5350 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1751 100),Z6986,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2662 u119 119),Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4359,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z5621 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2033,Z7529,Z2033,Z2033⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4980 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5866,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2264 u12 12) u36 36),Z3380⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5173 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,Z6870,Z1487,Z1487⟩,(R u64 Z2471 64),Z3574⟩,⟨⟨Z882,Z5413,Z882,Z882⟩,⟨(R u100 Z1796 100),(R (R Z7077 u74 74) u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2689 u36 36),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4451 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5640 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z7593,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u76 Z520 76),Z5042,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z6735 u74 74),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,(R u100 (R u76 Z2283 76) 100),Z3428⟩,⟨⟨(R u7 Z722 7),(R (R Z5236 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),(R Z6897 u74 74),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2541 121),Z3633⟩,⟨⟨Z926,Z5462,Z926,Z926⟩,⟨(R (R u100 Z1867 100) u104 104),Z7217,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R (R Z2743 u54 54) u61 61),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,(R (R Z5519 u32 32) u96 96),Z977,Z977⟩,⟨Z1924,Z7428,Z1924,Z1924⟩,(R Z2846 u63 63)⟩,⟨⟨(R u7 Z314 7),Z4651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5776,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z7695,Z2196,Z2196⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z5100 u84 84),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1378,Z6796,Z1378,Z1378⟩,(R Z2347 u125 125),Z3501⟩,⟨⟨Z788,Z5325,Z788,Z788⟩,⟨Z1712,Z6957,Z1712,Z1712⟩,Z2632,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4179 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,(R (R Z5608 u32 32) u96 96),Z996,Z996⟩,⟨(R u7 Z1986 7),Z7512,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u118 Z2917 118)⟩,⟨⟨(R u71 Z362 71),Z4941,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5835,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2234,Z3341⟩,⟨⟨Z641,(R Z5146 u84 84),Z641,Z641⟩,⟨(R (R Z1419 u12 12) u32 32),Z6832,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,(R u127 Z2441 127),Z3545⟩,⟨⟨(R u65 Z849 65),Z5375,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z6995,Z1756,Z1756⟩,Z2666,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4427 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u69 69),(R (R Z5626 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2055 u8 8) u36 36),Z7568,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,Z3018⟩,⟨⟨Z447,(R (R Z4985 u32 32) u96 96),Z447,Z447⟩,⟨(R u121 Z1277 121),Z6715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2269,Z3386⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5181 u84 84),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6885 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2487,Z3589⟩,⟨⟨Z907,Z5428,Z907,Z907⟩,⟨(R u100 Z1846 100),(R Z7101 u74 74),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u100 Z2695 100),Z3778⟩⟩,⟨⟨⟨Z267,(R (R Z4459 u32 32) u96 96),Z267,Z267⟩,⟨(R u118 Z1112 118),(R (R Z5647 u32 32) u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2131,Z7599,Z2131,Z2131⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1346,(R Z6742 u74 74),Z1346,Z1346⟩,(R u76 Z2287 76),Z3445⟩,⟨⟨(R u71 Z736 71),(R (R Z5240 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),Z6904,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2548 121),Z3642⟩,⟨⟨Z941,Z5479,Z941,Z941⟩,⟨Z1874,Z7308,Z1874,Z1874⟩,(R (R Z2771 u119 119) u125 125),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z5564,Z981,Z981⟩,⟨Z1937,Z7490,Z1937,Z1937⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z319 71),Z4679,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5793,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z7728,Z2210,Z2210⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z599,(R Z5113 u84 84),Z599,Z599⟩,⟨Z1386,Z6804,Z1386,Z1386⟩,(R Z2422 u63 63),Z3509⟩,⟨⟨Z799,(R (R Z5342 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1734 u36 36),Z6965,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2643,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5612 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z7518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z368 71),Z4950,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5843,Z1235,Z1235⟩,Z2238,Z3355⟩,⟨⟨(R Z649 u69 69),(R Z5155 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6837,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2449,Z3551⟩,⟨⟨(R u65 Z856 65),Z5388,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z7018,Z1779,Z1779⟩,Z2671,Z3738⟩⟩,⟨⟨⟨Z141,(R (R Z4434 u32 32) u96 96),Z141,Z141⟩,⟨Z1079,(R (R Z5630 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z7582,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,Z5006,Z493,Z493⟩,⟨Z1288,Z6723,Z1288,Z1288⟩,(R u76 Z2275 76),Z3413⟩,⟨⟨Z705,(R Z5188 u84 84),Z705,Z705⟩,⟨(R Z1574 u32 32),(R Z6889 u74 74),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3596⟩,⟨⟨(R Z912 u84 84),(R (R Z5434 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1853 100),(R Z7159 u74 74),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u100 Z2704 100),Z3784⟩⟩,⟨⟨⟨Z284,Z4539,Z284,Z284⟩,⟨(R Z1123 u94 94),Z5722,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7623 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3091⟩,⟨⟨Z545,(R Z5067 u84 84),Z545,Z545⟩,⟨Z1362,Z6751,Z1362,Z1362⟩,(R (R Z2316 u46 46) u61 61),Z3455⟩,⟨⟨(R u71 Z745 71),(R (R Z5244 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6919,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2576,Z3649⟩,⟨⟨Z961,Z5496,Z961,Z961⟩,⟨Z1894,(R Z7327 u104 104),Z1894,Z1894⟩,(R u126 (R u118 Z2807 118) 126),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5510 u32 32) u96 96),Z969,Z969⟩,⟨Z1911,(R Z7383 u104 104),Z1911,Z1911⟩,(R u126 (R u118 Z2816 118) 126)⟩,⟨⟨(R Z295 u69 69),Z4595,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5750,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7673 u104 104),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u76 Z581 76),(R Z5082 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1369,(R Z6763 u119 119),Z1369,Z1369⟩,Z2334,Z3471⟩,⟨⟨Z754,Z5283,Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z6931 u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2586 u54 54) u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5599 u32 32) u96 96),Z986,Z986⟩,⟨Z1957,Z7497,Z1957,Z1957⟩,Z2885⟩,⟨⟨(R u71 Z328 71),Z4723,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,Z5800,Z1195,Z1195⟩,⟨Z2223,Z7806,Z2223,Z2223⟩,Z3321⟩,⟨⟨Z625,(R (R (R Z5120 u32 32) u84 84) u96 96),Z625,Z625⟩,⟨Z1393,(R Z6813 u104 104),Z1393,Z1393⟩,Z2428,Z3522⟩,⟨⟨(R u1 Z817 1),(R (R Z5347 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z6976,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2659,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4262 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,(R (R Z5618 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z7524,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),Z4974,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),Z5858,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2245,Z3375⟩,⟨⟨Z657,(R Z5168 u84 84),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6864 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u64 Z2462 64),Z3569⟩,⟨⟨Z875,Z5405,Z875,Z875⟩,⟨(R u100 Z1792 100),(R Z7027 u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2681,Z3754⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R (R Z4446 u32 32) u96 96),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5636 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z7590,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z517 u12 12),Z5022,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6730 u119 119),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2280,Z3424⟩,⟨⟨(R u7 Z716 7),Z5205,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R Z6894 u74 74),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2522 57),Z3613⟩,⟨⟨Z919,(R (R Z5439 u32 32) u96 96),Z919,Z919⟩,⟨(R u100 Z1864 100),Z7205,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2735,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z974,(R (R Z5515 u32 32) u96 96),Z974,Z974⟩,⟨(R Z1921 u69 69),Z7405,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2829⟩,⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5766,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z7683,Z2189,Z2189⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z591 76),(R Z5093 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1375,Z6793,Z1375,Z1375⟩,(R (R Z2344 u110 110) u125 125),Z3488⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),Z5301,(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R u65 Z1703 65),Z6949,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2619,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4167 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R (R Z5604 u32 32) u96 96),Z990,Z990⟩,⟨Z1977,(R Z7507 u104 104),Z1977,Z1977⟩,(R u64 Z2895 64)⟩,⟨⟨(R u71 Z332 71),(R Z4919 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u8 8) u32 32),Z5812,(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨Z2230,Z7838,Z2230,Z2230⟩,Z3326⟩,⟨⟨Z632,(R (R (R Z5124 u32 32) u84 84) u96 96),Z632,Z632⟩,⟨Z1403,Z6823,Z1403,Z1403⟩,(R u127 Z2435 127),Z3531⟩,⟨⟨(R u65 Z843 65),Z5369,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1752 100),(R Z6987 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2663,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4370 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5622 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,(R Z7530 u119 119),Z2044,Z2044⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4981 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5869,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2266 u12 12) u36 36),Z3382⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5176 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6874 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2472,Z3579⟩,⟨⟨Z887,Z5415,Z887,Z887⟩,⟨(R u100 Z1797 100),(R Z7079 u74 74),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2691 u36 36),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4455 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u118 Z1106 118),(R (R Z5641 u32 32) u96 96),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u121 Z2125 121),Z7594,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z522 76),Z5044,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z6736 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R u76 Z2284 76),Z3430⟩,⟨⟨(R u7 Z723 7),(R (R Z5237 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),(R Z6898 u74 74),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2542 121),Z3635⟩,⟨⟨Z935,Z5471,Z935,Z935⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z7222 u104 104),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R (R Z2744 u54 54) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,Z5540,Z978,Z978⟩,⟨Z1925,(R Z7463 u104 104),Z1925,Z1925⟩,(R Z2847 u63 63)⟩,⟨⟨(R u7 Z315 7),Z4659,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2197,(R Z7696 u119 119),Z2197,Z2197⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1381,Z6799,Z1381,Z1381⟩,Z2401,Z3503⟩,⟨⟨(R u76 Z791 76),(R (R Z5327 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1729,(R Z6958 u119 119),Z1729,Z1729⟩,Z2635,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4199,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5609 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7515,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2929 u104 104) u119 119) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4947,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u96 96),Z5838,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2235,Z3351⟩,⟨⟨Z644,(R Z5148 u84 84),Z644,Z644⟩,⟨(R u76 Z1423 76),Z6833,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u127 Z2443 127),Z3546⟩,⟨⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z7003,Z1758,Z1758⟩,Z2667,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4429 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u69 69),(R (R Z5627 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2083,(R Z7573 u104 104),Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨Z459,(R (R Z4987 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1279 121),Z6718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 Z2270 100),Z3388⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5184 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z6886 u74 74),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3591⟩,⟨⟨Z908,Z5429,Z908,Z908⟩,⟨(R u100 Z1847 100),(R (R Z7123 u74 74) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2697,Z3780⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4462 u32 32) u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1114,(R (R Z5648 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2136,Z7606,Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u76 Z529 76),(R Z5063 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1347,(R Z6744 u74 74),Z1347,Z1347⟩,(R u100 (R u76 Z2288 76) 100),Z3446⟩,⟨⟨(R u71 Z739 71),(R (R Z5241 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z6905,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2556,Z3644⟩,⟨⟨Z942,Z5486,Z942,Z942⟩,⟨Z1877,Z7314,Z1877,Z1877⟩,(R u126 (R u118 Z2800 118) 126),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z5575,Z982,Z982⟩,⟨(R (R Z1945 u46 46) u54 54),Z7491,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z320 71),Z4683,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5794,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2216,Z7752,Z2216,Z2216⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z609,(R (R (R Z5116 u32 32) u84 84) u96 96),Z609,Z609⟩,⟨Z1387,Z6807,Z1387,Z1387⟩,Z2423,Z3512⟩,⟨⟨(R u76 Z802 76),(R (R Z5343 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1735 u36 36),(R Z6966 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2647,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5613 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z7519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z386 u104 104),(R (R Z4953 u32 32) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1239 57),Z5844,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2239,Z3357⟩,⟨⟨(R Z651 u69 69),(R Z5158 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1447,(R Z6838 u119 119),Z1447,Z1447⟩,Z2454,Z3563⟩,⟨⟨Z859,Z5395,Z859,Z859⟩,⟨(R Z1787 u36 36),Z7023,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2673,Z3739⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4439 u32 32) u96 96),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1082,(R (R Z5632 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z7584,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z506,Z5008,Z506,Z506⟩,⟨(R (R Z1310 u30 30) u58 58),Z6724,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u100 Z2276 100),Z3415⟩,⟨⟨(R u7 Z707 7),(R Z5190 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z6890 u74 74),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,Z2507,Z3606⟩,⟨⟨(R Z913 u84 84),(R (R Z5435 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1854 100),(R (R Z7163 u74 74) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u100 Z2706 100),Z3786⟩⟩,⟨⟨⟨Z287,Z4543,Z287,Z287⟩,⟨Z1129,Z5733,Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),Z7628,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z577 76),(R Z5070 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1363,Z6752,Z1363,Z1363⟩,(R (R Z2318 u46 46) u61 61),Z3456⟩,⟨⟨(R u71 Z746 71),(R (R Z5245 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6920,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2581 u54 54) u58 58),Z3651⟩,⟨⟨(R Z964 u84 84),Z5497,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z7332,Z1897,Z1897⟩,(R u126 (R u118 Z2809 118) 126),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28208 ok28208)
