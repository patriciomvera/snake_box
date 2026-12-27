import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814492802809900) (lf 7010456379322219577356) (lf 57349)) (node (lf 125905692565667) (lf 1144019866924613672) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 900825483422728250) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 1103473177566429196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155085) (lf 1008916277022687304) (lf 8781397866791225835556) (lf 1155085)) (node (lf 4228243499) (lf 1116987273641361452) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 8265042170506912530496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 1103475377931894816) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 1008892084880834588) (lf 7969885257028256448574) (lf 117108525670533)) (node (lf 434205) (lf 123151745237044) (lf 434205) (lf 434205)) (node (lf 9224371956382669815962) (lf 9371927884122838220872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 1130512369530224682) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 8855473069064303984668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 1035953265466703924) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1080983764853407834) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 1103503968992739416) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 117653515960331) (lf 828759097855049740) (lf 1335435)) (node (lf 15436406946) (lf 963886874261880872) (lf 15436406946) (lf 15436406946)) (node (lf 6375989323) (lf 1008916274136809530) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713584) (lf 1103500665357533196) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046286980775231620) (lf 119856096428122) (lf 855785095410728998) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 1144008871808286764) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 9371900858127027437632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 1103503965234642976) (lf 2089087) (lf 2089087))) (node (node (lf 1319049) (lf 963856087936090140) (lf 1319049) (lf 1319049)) (node (lf 139650863194270) (lf 1080969471201902644) (lf 139650863194270) (lf 139650863194270)) (node (lf 69825364451415) (lf 1144024264971468872) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 1130522265537675312) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 100059182432296) (lf 1302683) (lf 1302683)) (node (lf 127007083520195) (lf 900819985864540214) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 1080990361923174502) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 6493974564656153624584) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 1008906381418037302) (lf 7010483405318030360596) (lf 9463472261)) (node (lf 58827831877675) (lf 1080983764853276712) (lf 58827831877675) (lf 58827831877675)) (node (lf 123158994157712) (lf 1117009263874179130) (lf 123158994157712) (lf 123158994157712)) (node (lf 2023635) (lf 138001058529300) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 774704900767809564) (lf 828759099868315690) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 8855464081656258527296) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 1103492970386636836) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1008918473160097844) (lf 1597507) (lf 1597507)) (node (lf 140202699579551) (lf 9150566961834990714964) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293515) (lf 1130511271360757822) (lf 3293515) (lf 3293515))) (node (node (lf 12953329823) (lf 864791188308672552) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 7822320307239519846454) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584145481) (lf 1103472077786349576) (lf 7584145481) (lf 7584145481)) (node (lf 3408255) (lf 828759097586614280) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205138888510980100) (lf 9329000506) (lf 7969714100451206758426) (lf 9740205138888510980100)) (node (lf 3288702989) (lf 136347495776296) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1080989262411497530) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1130496975293464602) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 909831590682116158) (lf 10403094675)) (node (lf 12953526455) (lf 100059450884148) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 8412670170690432434248) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 1103490771497566246) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 9150548916650155622428) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505183301) (lf 117654858416180) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 8486511197877514797142) (lf 15101305049) (lf 15101305049)) (node (lf 3227993) (lf 1130525565414785092) (lf 3227993) (lf 3227993))) (node (node (lf 11208532131) (lf 126450682773544) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8412697182392592056374) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196221107966115880) (lf 1103492968507588616) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 9328558120) (lf 6051198665889813790732) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548869) (lf 94567328989228) (lf 6125039685380314759180) (lf 548869)) (node (lf 1026915284114751620) (lf 981894675969933352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480331) (lf 981890277923356730) (lf 15906480331) (lf 15906480331)) (node (lf 69826438324303) (lf 1103478675124649996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767563) (lf 7969786163542802956324) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 9150404810258172526636) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8855337980866691924032) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437688) (lf 134702523744288) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1761427) (lf 1080949679992504348) (lf 7969885260326791331908) (lf 1761427)) (node (lf 69823350956091) (lf 131948912001076) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 9371954905720602493000) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 1130525563669954602) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489035404) (lf 9150666010240467468316) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7822338331541218279556) (lf 1144039658134208564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 8486529217773582450784) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 5460866824533992112136) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 123151745187851) (lf 972878683977744396) (lf 1597603)) (node (lf 26940786663461) (lf 1080980466318344232) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1080973869248479290) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 1130534357749841932) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385031) (lf 1035951068926492768) (lf 972878685722574886) (lf 385031)) (node (lf 105564995944592) (lf 8043645201829859950636) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 8265123235300205346880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 1103473179177041956) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1777801) (lf 1035913683047759900) (lf 1777801) (lf 1777801)) (node (lf 4362592305) (lf 954873077803057204) (lf 4362592305) (lf 4362592305)) (node (lf 105785658228184424664186910) (lf 9150539935839179931724) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3277119) (lf 134702926594110) (lf 3277119) (lf 3277119))) (node (node (lf 1826975) (lf 112155286732840) (lf 1826975) (lf 1826975)) (node (lf 126457260597442) (lf 1026920777309962294) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143297191) (lf 9372063008604333998182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539315) (lf 6493992579054663139336) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000375941) (lf 109955995090955) (lf 828753600833699860) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1035951066443415592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1144031961552699450) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1103490770289606676) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 900805692213231644) (lf 972878685991010346) (lf 9731940489)) (node (lf 12416639155) (lf 9150539918246993887276) (lf 12416639155) (lf 12416639155)) (node (lf 15101272279) (lf 8855473088855513284672) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 1130525563267301412) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 8412616103305648078876) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 963886874261880884) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446814) (lf 8486529211176512684116) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3457357) (lf 1103500668712976446) (lf 3457357) (lf 3457357))) (node (node (lf 15100813469) (lf 1035927976698888232) (lf 15100813469) (lf 15100813469)) (node (lf 119310502125765) (lf 9150485880549023481910) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912811049) (lf 1103475376321282056) (lf 6912811049) (lf 6912811049)) (node (lf 774704907143184412) (lf 972878683709308936) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13490004101) (lf 139647305891898) (lf 7969903251635556663322) (lf 13490004101)) (node (lf 97318390243469) (lf 819749693805723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1080990361923141690) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1130507970409906202) (lf 7986798679) (lf 7986798679))) (node (node (lf 1466515) (lf 774704904928591900) (lf 972885284000301124) (lf 1466515)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 9150539933640156676168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 1103500667102363686) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 981870487788011548) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 1026940568519524404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 8855464093750886432854) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 1103500669249847366) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 139646432919592) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8412724203990356328502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 1103503963624030216) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 112155286634507) (lf 828743704692031500) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 548883) (lf 9328607284) (lf 7969714092754625363980) (lf 548883)) (node (lf 1368103) (lf 109958276907048) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 105560230330426) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 1103486371706159116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95118293049477) (lf 1008922874092453972) (lf 972878685588357156) (lf 95118293049477)) (node (lf 35737416605713) (lf 963864884029112364) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 8412634137495366893632) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089211) (lf 1103489671583268896) (lf 2089211) (lf 2089211))) (node (node (lf 12282224787) (lf 7084369465202851627036) (lf 8781623067663315697738) (lf 12282224787)) (node (lf 96114251527134608856825886) (lf 918839882200645684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 9150611991234194735176) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 1130507971886301232) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 864785690750451752) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 1144040757645852724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024071) (lf 1080987063388291168) (lf 6913024071) (lf 6913024071)) (node (lf 3162479) (lf 6493884492663606050824) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409359877) (lf 7113965579) (lf 6125012668180596998164) (lf 1409359877)) (node (lf 3288670247) (lf 1026938369496236072) (lf 3288670247) (lf 3288670247)) (node (lf 16175079629) (lf 1035940071326974010) (lf 16175079629) (lf 16175079629)) (node (lf 1666396739890462770) (lf 1130491477332590612) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 1080989264223535204) (lf 7969849215037097885734) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 9150449846254446313516) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 8855419045659984740416) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443547838) (lf 1103478676735262756) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563942549) (lf 1144000075715264540) (lf 14563942549) (lf 14563942549)) (node (lf 106115691389105) (lf 1026930672914726964) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 8265105231896812109908) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162439) (lf 138001998348358) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 123151745187880) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 1103458883646619656) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 6494001586253917896712) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 119852807700491) (lf 999900282278887444) (lf 13221666949)) (node (lf 94569476931722) (lf 1080989262411497512) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 1080983764853276730) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1103503964429336596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 1035913683047612444) (lf 7969903260431649685546) (lf 11879456905)) (node (lf 135802102669479) (lf 8486484153190006341676) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1144019866924957760) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 1130496976098770982) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 9150503880653881835548) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 116555346772020) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818520) (lf 9150666041026793046100) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424597) (lf 1130534361105285182) (lf 3424597) (lf 3424597))) (node (node (lf 12953329809) (lf 105557411708968) (lf 12953329809) (lf 12953329809)) (node (lf 14564270277) (lf 8412670160794827784246) (lf 14564270277) (lf 14564270277)) (node (lf 8121000009) (lf 134702523547656) (lf 8121000009) (lf 8121000009)) (node (lf 85771235573788) (lf 8191210127429340741640) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 106507) (lf 963875882702389312) (lf 7969759139746015428640) (lf 106507)) (node (lf 1062946280693907596) (lf 954857684640104492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522401300) (lf 136347495776314) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 1130514567479771162) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 819740897712701468) (lf 999907981276201030) (lf 46732801187861)) (node (lf 532539) (lf 1116992771199516724) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 8486466154184659615816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 1130534359494672422) (lf 3195163) (lf 3195163))) (node (node (lf 1946329101) (lf 8412724189696705167388) (lf 1946329101) (lf 1946329101)) (node (lf 125907571876035) (lf 1117012562409111604) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 9150666042126304673878) (lf 15504023779) (lf 15504023779)) (node (lf 3211615) (lf 1103512763877933126) (lf 3211615) (lf 3211615))) (node (node (lf 15235113123) (lf 963875879145439272) (lf 15235113123) (lf 15235113123)) (node (lf 112163810721930) (lf 8855464076158700388406) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177933) (lf 1103463281961631756) (lf 16175177933) (lf 16175177933)) (node (lf 125353654517800) (lf 7453151215494289850380) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 1204357) (lf 112155286732811) (lf 828753600296828940) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 954875276826345512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738445) (lf 918844280247222330) (lf 14832738445) (lf 14832738445)) (node (lf 139654084813030) (lf 1103490769752735756) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 6346382602072256233604) (lf 1117009265149542484) (lf 828759099599880230) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1035922479140782124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134471) (lf 7896161332227578953792) (lf 14430134471) (lf 14430134471)) (node (lf 2007277) (lf 1103492970118201376) (lf 2007277) (lf 2007277))) (node (node (lf 1319061) (lf 864776894657544220) (lf 1319061) (lf 1319061)) (node (lf 140200686117023) (lf 1008911876090232884) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 9150620998433449492552) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1130512369932877872) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 1026915279751708712) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1117024657037197364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8855473108646722584676) (lf 7449927719) (lf 7449927719)) (node (lf 3342703) (lf 6493920521460625080328) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 136347495333899) (lf 7969687075554907602964) (lf 2483134469)) (node (lf 2751766537) (lf 1008926169741606952) (lf 2751766537) (lf 2751766537)) (node (lf 15101141137) (lf 1008922871206674490) (lf 15101141137) (lf 15101141137)) (node (lf 2007251) (lf 1103475377126588436) (lf 2007251) (lf 2007251))) (node (node (lf 10604380298) (lf 131950724382826) (lf 7969903258232626429990) (lf 10604380298)) (node (lf 12282388627) (lf 8265042159511796252716) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 1008911876761583680) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3252619) (lf 1130507971080994852) (lf 3252619) (lf 3252619))) (node (node (lf 12416458889) (lf 8043645193033766928412) (lf 12416458889) (lf 12416458889)) (node (lf 106115624272048) (lf 1117002666804314164) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862815) (lf 8265123246295321624660) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293511) (lf 138003608961118) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 131948911951912) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286983) (lf 8412580088802280210486) (lf 5973286983) (lf 5973286983)) (node (lf 8121016421) (lf 1103466580228128776) (lf 8121016421) (lf 8121016421)) (node (lf 3219847) (lf 7453232278088559411208) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 126450682773515) (lf 6125039693076896153626) (lf 581639)) (node (lf 3288703019) (lf 1080990361923141672) (lf 3288703019) (lf 3288703019)) (node (lf 14698602707) (lf 123152416636986) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1130491477735243802) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 774704901304713244) (lf 7969885249331675054128) (lf 1450129)) (node (lf 12282388647) (lf 9150611975841031946284) (lf 12282388647) (lf 12282388647)) (node (lf 14564368585) (lf 918844282260521032) (lf 14564368585) (lf 14564368585)) (node (lf 3260685) (lf 1103486373450989606) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 8486457122796149047324) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 981902372551442484) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 8855419057754612645974) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408215) (lf 1130514570298343492) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 117653516009512) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 8121098281) (lf 1103489669972656136) (lf 8121098281) (lf 8121098281)) (node (lf 94560953106439) (lf 7969885227341442498568) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1155211) (lf 1080969473014235200) (lf 6494001601647080685604) (lf 1155211)) (node (lf 3288719399) (lf 1026915279751774252) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1144050653250650170) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 1103472079396962336) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670547) (lf 918820090991247388) (lf 1071967774337515594) (lf 117108525670547)) (node (lf 532533) (lf 112155286782004) (lf 532533) (lf 532533)) (node (lf 9224371956933029675210) (lf 8265123239698251857992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 138001058709546) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 123152416636980) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1035947768177016922) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 1103503968053215306) (lf 3408225) (lf 3408225))) (node (node (lf 55528894308389) (lf 1035933474257109032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 9371981917422762115126) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1103469879031496716) (lf 15906480301) (lf 15906480301)) (node (lf 94561490010123) (lf 6051225687487578062860) (lf 94561490010123) (lf 94561490010123)))))) (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 7305604284502109274124) (lf 90117)) (node (lf 125905692565637) (lf 918844280247222312) (lf 125905692565637) (lf 125905692565637)) (node (lf 182524098150412) (lf 918839882200645690) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826572574823) (lf 1130494775330652172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 1080973871060746312) (lf 828755800930730020) (lf 42334217805837)) (node (lf 7449468971) (lf 1144008871808237612) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 8412616123096857378880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 1130496975696117792) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 1026906483658752028) (lf 8781541996272953114686) (lf 954848892909928580)) (node (lf 368669) (lf 125351036928052) (lf 368669) (lf 368669)) (node (lf 15101305051) (lf 8412724213885960978504) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 1103492970789290026) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084564) (lf 9150620974244193681436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311429) (lf 125351439925300) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 1144034160576118874) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309929) (lf 1103512765085892696) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597579) (lf 117657073008692) (lf 7969786150348663422988) (lf 1597579)) (node (lf 126456052375714) (lf 1008922871206674472) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 1026930672914726970) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 1103503963892465676) (lf 16175194349) (lf 16175194349))) (node (node (lf 253969) (lf 1080983766665396314) (lf 882806693175001126) (lf 253969)) (node (lf 132504104607917) (lf 7379562415175108132908) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 8043744292016778559552) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 1130525562998865952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1515681) (lf 981870486714007580) (lf 1515681) (lf 1515681)) (node (lf 1144019871287656606) (lf 1116998268757737524) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451407) (lf 9150666034429723279432) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 1103503966308384816) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 3892740136) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 954863182198292534) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 1117019159479009382) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424627) (lf 7231844327605877866504) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 105557411708935) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 32438747488291) (lf 1117012562409111592) (lf 32438747488291) (lf 32438747488291)) (node (lf 131955087179920) (lf 1144030862041055290) (lf 131955087179920) (lf 131955087179920)) (node (lf 2023603) (lf 1103486372243030036) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 85765396955164) (lf 7969786166841337839658) (lf 2214731785)) (node (lf 1396180759362289702) (lf 9150503889449974857772) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136903762043093) (lf 9150611986836148224064) (lf 136903762043093) (lf 136903762043093)) (node (lf 3547567) (lf 1130514568150859812) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 9371810766343270563868) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 8412724220483030745172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3342667) (lf 1103490773108179006) (lf 3342667) (lf 3342667))) (node (node (lf 15100813471) (lf 900819985864507432) (lf 15100813471) (lf 15100813471)) (node (lf 4899512329) (lf 8265042165009354391606) (lf 4899512329) (lf 4899512329)) (node (lf 7584145449) (lf 1130493675550572552) (lf 7584145449) (lf 7584145449)) (node (lf 3441023) (lf 7010555456314998652936) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760605864921497911300) (lf 131950724382778) (lf 828753601236353050) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 139646433312808) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 1117018059967332410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 1130500273828397082) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 7895981168451274506268) (lf 972881985465417790) (lf 12013707411)) (node (lf 136902151184567) (lf 864791188308672564) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 8486457146985404858440) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 1130512369261789222) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 9371909845535072895004) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 1080981565829988404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 8855446079352376918102) (lf 15101304993) (lf 15101304993)) (node (lf 3277145) (lf 1103512763743715396) (lf 3277145) (lf 3277145))) (node (node (lf 11476967587) (lf 7114014760) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 8855419040162426601526) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605658472488) (lf 1130514566271811592) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 9328607272) (lf 6124985642184786214924) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 286731) (lf 1080958476085461003) (lf 828750301761896460) (lf 286731)) (node (lf 125355399856260) (lf 1008916274136809512) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980237) (lf 1008911876090232890) (lf 13758980237) (lf 13758980237)) (node (lf 110620845065368920025317422) (lf 1130500272888872972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1080976070084001868) (lf 855785095276511268) (lf 95118293082253)) (node (lf 1450033) (lf 864785690750566444) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 9150485886046581620800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 138001058627616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1499295) (lf 1116978477548339228) (lf 7969903275824812474438) (lf 1499295)) (node (lf 69823350956087) (lf 136347495383092) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 8486529204579442917448) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1130534359763107882) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 9372062967922403770396) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 126450951569460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 8855464099248444571744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441003) (lf 5682227753418909384712) (lf 3441003) (lf 3441003)))) (node (node (node (lf 873787397950750852) (lf 123154631229492) (lf 7969885229540465754124) (lf 873787397950750852)) (node (lf 22542605918217) (lf 1117009263874179112) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101173961) (lf 1117002666804314170) (lf 15101173961) (lf 15101173961)) (node (lf 974947) (lf 1103466581033435156) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1080987065200279648) (lf 999900283486847014) (lf 385055)) (node (lf 131954281685164) (lf 8486367059599694495788) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287348809) (lf 8412697187890150195264) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 1130494776941264932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1777849) (lf 85769020981276) (lf 1777849) (lf 1777849)) (node (lf 4362592289) (lf 963880277192015924) (lf 4362592289) (lf 4362592289)) (node (lf 105785658228184424664121374) (lf 9150611993433217990732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 138001461477438) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 116553870114856) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575462789314) (lf 1035927976698921014) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365720846534) (lf 1117024657037197418) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 828752500516749320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 116553870163979) (lf 7969759133148945661972) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1117015860944044072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1026940568519524410) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1130512368053829652) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 981870486713860124) (lf 7969849217236121141290) (lf 10805715085)) (node (lf 105015777091751) (lf 8043744281021662281772) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043081) (lf 9371981922920320254016) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227913) (lf 1103512761596231716) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 8486403079600620503068) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530088606) (lf 8855464092651374805076) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3490125) (lf 1130522266477199422) (lf 3490125) (lf 3490125))) (node (node (lf 106113677893777) (lf 100062672109608) (lf 106113677893777) (lf 106113677893777)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098341) (lf 1130496974085505032) (lf 8121098341) (lf 8121098341)) (node (lf 85765396856843) (lf 999900281473581064) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 13490069641) (lf 900825487919087680) (lf 6494001599448057430048) (lf 13490069641)) (node (lf 130304007577741) (lf 94561892728876) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 1117019159478976570) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 1103489671180615706) (lf 7986798647) (lf 7986798647))) (node (node (lf 1728659) (lf 8855211860285916020764) (lf 999906881764573252) (lf 1728659)) (node (lf 4228341787) (lf 1035927976698888244) (lf 4228341787) (lf 4228341787)) (node (lf 1558297154224275530) (lf 8043744296414825070664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 1130522264866586662) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 8855419025868775440412) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 1035947767908483124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 9150611998930776129622) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 1130522267014070342) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 900825483422728232) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 9150593966940080570422) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 1130525561388253192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 116557561364520) (lf 7010429357724455305228) (lf 116557561364520) (lf 116557561364520))))) (node (node (node (node (lf 548899) (lf 105557411659787) (lf 828752500785184780) (lf 548899)) (node (lf 56628540153895) (lf 1080973869248479272) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738501) (lf 1080969471201902650) (lf 14832738501) (lf 14832738501)) (node (lf 139654084813030) (lf 1130507969470382092) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 112710479093893) (lf 1026937272601968724) (lf 7969885242734605287460) (lf 112710479093893)) (node (lf 62126769446957) (lf 981879282807029804) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054551) (lf 8486421113790339317824) (lf 14967054551) (lf 14967054551)) (node (lf 2056411) (lf 1130511269347491872) (lf 2056411) (lf 2056411))) (node (node (lf 14429905043) (lf 7822239228152575868956) (lf 8781650089261079969866) (lf 14429905043)) (node (lf 96114251527134608588390430) (lf 954868679756480564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 9371972920119112007752) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 1103489672657010736) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 900814488306286632) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 131948912394292) (lf 1630279) (lf 1630279)) (node (lf 6913024039) (lf 9150666047623862812768) (lf 6913024039) (lf 6913024039)) (node (lf 3244399) (lf 5682263782215928414216) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483101701) (lf 9329000500) (lf 828747003763834900) (lf 2483101701)) (node (lf 2751782921) (lf 1035945568885194792) (lf 2751782921) (lf 2751782921)) (node (lf 15101173905) (lf 112157300195386) (lf 15101173905) (lf 15101173905)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1117018061242564708) (lf 8191210143922015158310) (lf 1187979)) (node (lf 3959857203) (lf 9371810775139363586092) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 9371927879724791709760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 1130500274499485732) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 7379562406379015110684) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389089) (lf 1035937872303685684) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 8412679184486756958292) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 138002266783818) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 125351036878888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 7822284278442500816950) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 1130480481410842632) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 119856096297018) (lf 7969876226739257507860) (lf 13221798021)) (node (lf 11476942986) (lf 1117018059967332392) (lf 11476942986) (lf 11476942986)) (node (lf 14698586323) (lf 1117012562409111610) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1130525562193559572) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 1080949679992406044) (lf 855785096081817648) (lf 1187977)) (node (lf 16577405111) (lf 9150566939844758159404) (lf 16577405111) (lf 16577405111)) (node (lf 136904298930389) (lf 9150666030031676768320) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 1130500274633703462) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 7896161312436369653788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1080980466318344244) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 8265123247394833252438) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473749) (lf 1103490773510832196) (lf 3473749) (lf 3473749))) (node (node (lf 15101075617) (lf 109955995090984) (lf 15101075617) (lf 15101075617)) (node (lf 13490495625) (lf 9150539923744552026166) (lf 13490495625) (lf 13490495625)) (node (lf 8120999977) (lf 138001058430984) (lf 8120999977) (lf 8120999977)) (node (lf 864776899690758172) (lf 8781505937789120135176) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 221195) (lf 981890281211904064) (lf 7305703374689027883040) (lf 221195)) (node (lf 1062944631225090188) (lf 963864884029063212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 139646433312826) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 1130522264061280282) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 85765799706652) (lf 1071965575314260038) (lf 10182981046450943836164)) (node (lf 483381) (lf 1144014369366392884) (lf 483381) (lf 483381)) (node (lf 122610245066907) (lf 8855401035659521736776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 1103478677137915946) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 8486511165991677591580) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 1144034160575987764) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 9372062999808240975958) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 1130534361642156102) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 119860459298954) (lf 9150611981338590085174) (lf 119860459298954) (lf 119860459298954)) (node (lf 16175177901) (lf 1130484879725854732) (lf 16175177901) (lf 16175177901)) (node (lf 126453166161960) (lf 7969660049559096819724) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 1335429) (lf 112159514787892) (lf 828755799320117260) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1026932871938015272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480269) (lf 954873077803057210) (lf 15906480269) (lf 15906480269)) (node (lf 17047609574) (lf 1130512367516958732) (lf 17047609574) (lf 17047609574))) (node (node (lf 7526974222789667537028) (lf 1008923973604081750) (lf 7010555472807673069606) (lf 7526974222789667537028)) (node (lf 91882494582086001678942224) (lf 94565114003500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967038151) (lf 8265096213702441074752) (lf 14967038151) (lf 14967038151)) (node (lf 2007261) (lf 1130514567882424352) (lf 2007261) (lf 2007261))) (node (node (lf 1220745) (lf 900805692213379100) (lf 1220745) (lf 1220745)) (node (lf 140200551833759) (lf 1026926274868150324) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034775) (lf 9371981927318366765128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 1103492971191943216) (lf 3211569) (lf 3211569))) (node (node (lf 1319071) (lf 1035922479140667432) (lf 1319071) (lf 1319071)) (node (lf 98531217821732469624815622) (lf 1144046255204073524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9150621013826612281444) (lf 6912794663) (lf 6912794663)) (node (lf 3457393) (lf 828743704423596040) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 136348770959412) (lf 6051252713483388846100) (lf 4630618117)) (node (lf 3288670217) (lf 1026940568519524392) (lf 3288670217) (lf 3288670217)) (node (lf 16174882961) (lf 1035944469373550650) (lf 16174882961) (lf 16174882961)) (node (lf 2007219) (lf 1130496974890811412) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 136348770959466) (lf 8191327237512327004198) (lf 1187857)) (node (lf 100067571941522) (lf 8412616112101741101100) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691900403601495457864) (lf 9150593972437638709312) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260675) (lf 1103489671851704356) (lf 3260675) (lf 3260675))) (node (node (lf 14564139169) (lf 8412580074508629049372) (lf 14564139169) (lf 14564139169)) (node (lf 106115624272032) (lf 1144024264971190324) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612375) (lf 8412697198885266473044) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162443) (lf 134706147819630) (lf 3162443) (lf 3162443))) (node (node (lf 10805829789) (lf 136347495333928) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 8486367065097252634678) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040457) (lf 1130488177992351752) (lf 6913040457) (lf 6913040457)) (node (lf 3416479) (lf 7969741112153366380552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 126453166161978) (lf 828750302701420570) (lf 1122313)) (node (lf 26941055131661) (lf 1117019159478976552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1117015860944044090) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 1103472078994309146) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 774704901707366428) (lf 7969903263730184568880) (lf 1204243)) (node (lf 12819292327) (lf 9150620983040286703660) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 9150503904843137646664) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 1130507971215212582) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 9150539909450900865052) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 1008923970718318644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 9150566962934502342742) (lf 15101321433) (lf 15101321433)) (node (lf 3424599) (lf 1103500669115629636) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 119852807700520) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 9150548930943806783542) (lf 50033081294923) (lf 50033081294923)) (node (lf 7583899689) (lf 1130511267736879112) (lf 7583899689) (lf 7583899689)) (node (lf 94560953106443) (lf 7969903241739952013320) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1269899) (lf 1116998270033264704) (lf 828753601907441700) (lf 1269899)) (node (lf 4228259887) (lf 1035922479140732972) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 7527172407557188288576) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 1130493677161185312) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312389) (lf 954848888547082268) (lf 1071975470918910040) (lf 10537312389)) (node (lf 532525) (lf 116553870164020) (lf 532525) (lf 532525)) (node (lf 9224371956933029675162) (lf 8412697192288196706376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 1130507971483648042) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 9150611967044938924060) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 1080987063388209204) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8855473103149164445786) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 1130525565817438282) (lf 3440993) (lf 3440993))) (node (node (lf 55528894341157) (lf 105560230330408) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1116992771199942710) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130491476795719692) (lf 1957999) (lf 1957999)) (node (lf 94567328546860) (lf 6125012663782550487052) (lf 94567328546860) (lf 94567328546860)))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 7969687071156861091852) (lf 155653)) (node (lf 94569074278532) (lf 954873077803057192) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980293) (lf 954868679756480570) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 1103475376589717516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 80999653353768227677749252) (lf 1117002668079775816) (lf 7969759141945038684196) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 7084369473998944649260) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 8486403099391829803072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161176) (lf 1103478676466827296) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302675) (lf 1035913683047710748) (lf 7969903271426765963326) (lf 1302675)) (node (lf 1564735) (lf 126450682773556) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 8486511190180933402696) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 1130514568553513002) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084556) (lf 9371981903129110954012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 1080989262411497524) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260036) (lf 9372026973210245202010) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342697) (lf 1130534362850115672) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 855785093665898508) (lf 1335443)) (node (lf 15436529831) (lf 1026937269984591912) (lf 15436529831) (lf 15436529831)) (node (lf 6375989319) (lf 1035937872303685690) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 1130525561656688652) (lf 16175194289) (lf 16175194289))) (node (node (lf 385041) (lf 1144034161448697946) (lf 891813892429758502) (lf 385041)) (node (lf 132503030833297) (lf 7527136367765052981292) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 1103512761327796256) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1777825) (lf 1008892084880883740) (lf 1777825) (lf 1777825)) (node (lf 139650796011678) (lf 1144019866924613684) (lf 139650796011678) (lf 139650796011678)) (node (lf 69825364451359) (lf 9372026963314640552008) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424567) (lf 1130525564072607792) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 105557411659816) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 963870381587251254) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 9150666050922397696102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473779) (lf 7305631303900850290696) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074084997) (lf 105557411708939) (lf 7969714097152671875092) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1144034160575987752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429389968) (lf 1035945568885194810) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056419) (lf 1130507970007253012) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 85765799608348) (lf 855785095679164458) (lf 3288473609)) (node (lf 105015777091763) (lf 7896161321232462676012) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 9371972915721065496640) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 1103500666968145956) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 7822320292945868685340) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 112157300195380) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973726) (lf 8855446078252865290324) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375437) (lf 1130512370872401982) (lf 3375437) (lf 3375437))) (node (node (lf 10805813393) (lf 954863182198259752) (lf 10805813393) (lf 10805813393)) (node (lf 5973286921) (lf 8412616117599299239990) (lf 5973286921) (lf 5973286921)) (node (lf 8121016393) (lf 1103473177297993736) (lf 8121016393) (lf 8121016393)) (node (lf 3506559) (lf 7305703361494888349704) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9740205152082650513412) (lf 136347495383051) (lf 855785094605422618) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 1117024657037197352) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1144039658134208570) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 134702523695130) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 8412490002516081475612) (lf 1071961177267748926) (lf 14161191059)) (node (lf 16711622839) (lf 954863182198259764) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187843240136) (lf 954873079279550536) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293455) (lf 1103492970520854566) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 8265123215508996046876) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042086981) (lf 1117010363385823284) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 9150593984532266614870) (lf 15101272225) (lf 15101272225)) (node (lf 3359067) (lf 1130534361507938372) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 131948912001064) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 9150566945342316298294) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282196226605524254760) (lf 1103500665089097736) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 105562444922920) (lf 6272559594774731063308) (lf 105562444922920) (lf 105562444922920))))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 7010483400919983849484) (lf 548875)) (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1026926274868150330) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 134702523580428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112710479126669) (lf 963886874261880843) (lf 882806693040783396) (lf 112710479126669)) (node (lf 35737416605737) (lf 900814488306401324) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419557713788998) (lf 9371846814931498893376) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1121531563521802424) (lf 1103486373048336416) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1761439) (lf 1144000075715215388) (lf 8781623065464292442182) (lf 1761439)) (node (lf 69823216705591) (lf 139646432919604) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1026930673317609544) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 134702523875376) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 94561490010152) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1080990361923141684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 9150612004428334268512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457387) (lf 5903588682303826657288) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 125351036878859) (lf 7969903243938975268876) (lf 1089541)) (node (lf 2751782949) (lf 981902372551442472) (lf 2751782949) (lf 2751782949)) (node (lf 16174915785) (lf 1144024264971190330) (lf 16174915785) (lf 16174915785)) (node (lf 974931) (lf 1130488178797658132) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1117015860944044043) (lf 1071957877524906022) (lf 647199)) (node (lf 131953275011216) (lf 864785693569187884) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769431) (lf 8486484164185122619456) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443678942) (lf 1103475378200330276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805747849) (lf 1080949679992553500) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 981894675969933364) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 9150666036628746534988) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195205) (lf 134703329247300) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 117653515960360) (lf 1318945) (lf 1318945)) (node (lf 126458200129735) (lf 100062672142390) (lf 126458200129735) (lf 126458200129735)) (node (lf 1108016365720846502) (lf 1144050653250650218) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 8191093033839028895752) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 7969786154746709934100) (lf 13221601413)) (node (lf 94569476931722) (lf 1035953265466703912) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 1035947767908483130) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1103492969312894996) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1008892084880736284) (lf 7453367404769078444074) (lf 11879456909)) (node (lf 12819308727) (lf 8265105209906579554348) (lf 12819308727) (lf 12819308727)) (node (lf 14564384969) (lf 1080969471202246720) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 1130534359360454692) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 9150485866255372320796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 1103503967247908926) (lf 3375445) (lf 3375445))) (node (node (lf 123705863938193) (lf 1116992771199516712) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270279) (lf 8412634131997808754742) (lf 14564270279) (lf 14564270279)) (node (lf 7584129097) (lf 1103478674856214536) (lf 7584129097) (lf 7584129097)) (node (lf 85771235524636) (lf 7231979435594699227144) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 109960827576452) (lf 918839886428602432) (lf 828753601639006240) (lf 109960827576452)) (node (lf 130303739076749) (lf 864785690750517292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 1144040757645852730) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 1130511268944838682) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 909835988728627270) (lf 14161240211)) (node (lf 3959775259) (lf 100062672109620) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275482) (lf 8265105225299742343240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 1130525563401519142) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 119853881704500) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 9150621006130030886998) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 1103503967784779846) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 918839882200645672) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8486529194683838267446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 1103512759717183496) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 117657073008680) (lf 7231790286609372577804) (lf 117657073008680) (lf 117657073008680))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922932) (lf 7969732107153134878732) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1117002666804314152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906480325) (lf 1116998268757737530) (lf 15906480325) (lf 15906480325)) (node (lf 16108085478) (lf 1103489670241091596) (lf 16108085478) (lf 16108085478))) (node (node (lf 112711552835717) (lf 1035944471856726100) (lf 7969903257133114802212) (lf 112711552835717)) (node (lf 35737416572945) (lf 1008900880973905964) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564384967) (lf 9150503900445091135552) (lf 14564384967) (lf 14564384967)) (node (lf 2056429) (lf 1103490771094913056) (lf 2056429) (lf 2056429))) (node (node (lf 14429905055) (lf 9150404801462079504412) (lf 14429905055) (lf 14429905055)) (node (lf 106115691372703) (lf 963875879145439284) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 1035937872572366920) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 1130511270421233712) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 954857684640038952) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 136347495776308) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 9372063005305799114848) (lf 7986864231) (lf 7986864231)) (node (lf 3285391) (lf 5903624711100845686792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 131948911951883) (lf 7010456383720266088468) (lf 4630585349)) (node (lf 26940786647049) (lf 1080981565829988392) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174915729) (lf 1117004865827602490) (lf 16174915729) (lf 16174915729)) (node (lf 2056437) (lf 1103473178103300116) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 1080990363735162982) (lf 8781505954281794551846) (lf 1302673)) (node (lf 3959873587) (lf 7822320301741961707564) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 8412724209487914467392) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 134702523777060) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 7527136358968959959068) (lf 14563844233) (lf 14563844233)) (node (lf 106115691323553) (lf 109958276907060) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862871) (lf 8855401042256591503444) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227975) (lf 134704671424600) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 126450682724392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 7896071254737473241142) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1103463281693196296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 7010510420318724866056) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 123154631229498) (lf 7969903248337021779988) (lf 73735)) (node (lf 1417261) (lf 1144039658134208552) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1144034160575987770) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 1103512760522489876) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1116978477548240924) (lf 891813893100847152) (lf 11879587985)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 9372026958916594040896) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 134702523793446) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 8265096193911231774748) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 1117009263874179124) (lf 15235342531) (lf 15235342531)) (node (lf 193520556769312) (lf 8486484176279750525014) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490133) (lf 1130512371275055172) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454609) (lf 112155286781992) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270217) (lf 9371900852629469298742) (lf 14564270217) (lf 14564270217)) (node (lf 6778593321) (lf 1103486371437723656) (lf 6778593321) (lf 6778593321)) (node (lf 981870490002604060) (lf 7305793433487435923464) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 352267) (lf 1008911878976176192) (lf 7305793446681575456800) (lf 352267)) (node (lf 1062946280693858444) (lf 981879282806980652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785989) (lf 1117024657037197370) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 1130525562596212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 864776894657495068) (lf 972888582535184458) (lf 10537312403)) (node (lf 483373) (lf 105557411708980) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 9150548940839411433544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 1130500274902138922) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 9150593952646429409308) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1026943867054456884) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 8486511200076538052698) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 1103500669518282826) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 1008911876090232872) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 9371972910223507357750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 1103466580496564236) (lf 15906676941) (lf 15906676941)) (node (lf 131950724382760) (lf 8191020978444014092300) (lf 131950724382760) (lf 131950724382760))))) (node (node (node (node (lf 1597573) (lf 116553870114827) (lf 7453250294686092181516) (lf 1597573)) (node (lf 127005875298467) (lf 1035940071326973992) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 963880277192015930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1103492968776024076) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 1035947770391609434) (lf 7305703377987562766374) (lf 7527046280383705464964)) (node (lf 91882494649641645491191824) (lf 1080958476085575724) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577716439) (lf 954868681233039424) (lf 16577716439) (lf 16577716439)) (node (lf 1941725) (lf 1103500666699710496) (lf 1941725) (lf 1941725))) (node (node (lf 1515669) (lf 918820090991296540) (lf 1515669) (lf 1515669)) (node (lf 105565935550622) (lf 1035933474257109044) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701915) (lf 1080973869248757832) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 1130514568956166192) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 1116987273641295912) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1144050653250650164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365639) (lf 9150666049822886068324) (lf 61029808365639) (lf 61029808365639)) (node (lf 3482023) (lf 5903651732698609958920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 100064886734902) (lf 6125039689778361270292) (lf 4630683653)) (node (lf 1400875) (lf 1035947767908483112) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 116555346772026) (lf 16175079569) (lf 16175079569)) (node (lf 2056439) (lf 1103478675661520916) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 1117024658312331376) (lf 8781623047872106397734) (lf 1140957193)) (node (lf 3557072917) (lf 8486403088396713525292) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987498056) (lf 9371954901322555981888) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3318163) (lf 1103490771363348516) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 8486367050803601473564) (lf 14564139145) (lf 14564139145)) (node (lf 106115624206496) (lf 954875276826345524) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 8486484175180238897236) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195211) (lf 138004682702958) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 139646432870440) (lf 106113677910173) (lf 106113677910173)) (node (lf 4899528713) (lf 864791191127326774) (lf 4899528713) (lf 4899528713)) (node (lf 6913040425) (lf 1103469878763061256) (lf 6913040425) (lf 6913040425)) (node (lf 3359103) (lf 8191102041038283653128) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40134925950981) (lf 7114014727) (lf 7010483408616565243930) (lf 40134925950981)) (node (lf 24741897609229) (lf 1144040757645852712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1144037459110920250) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 1130493676758532122) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 7084324429206577840156) (lf 882809992917844030) (lf 1812111379)) (node (lf 16577454263) (lf 1116987273641803820) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930377) (lf 7896161336625625464904) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 1103489671985922086) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 8043744272225569259548) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1026938369496236084) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 9371927891819419615318) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490135) (lf 1130522266879852612) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 123151745237032) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 9371909859828724056118) (lf 58829174317131) (lf 58829174317131)) (node (lf 8120770601) (lf 1103490769484300296) (lf 8120770601) (lf 8120770601)) (node (lf 94567328481320) (lf 5682263784414951669772) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1400971) (lf 1144019866924613643) (lf 7305658340891777351716) (lf 1400971)) (node (lf 7449485359) (lf 94565113954348) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 7822320312737077985344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 1103473178908606496) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 963856087936040988) (lf 7305793463174249873470) (lf 14295474325)) (node (lf 532509) (lf 117653516009524) (lf 532509) (lf 532509)) (node (lf 9224371956933029609626) (lf 8486484168583169130568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 1103489672254357546) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 9371972895929856196636) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 1117015860944044084) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9150621008329054142554) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 1103512764146368586) (lf 3490145) (lf 3490145))) (node (node (lf 88253503491431971867082756) (lf 1080969471201902632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 182524098199620) (lf 1144014369366818870) (lf 182524098199620) (lf 182524098199620)) (node (lf 62129856929895) (lf 1103472078054785036) (lf 62129856929895) (lf 62129856929895)) (node (lf 94561892663307) (lf 6272586616372495335436) (lf 94561892663307) (lf 94561892663307)))))) (node (node (node (node (node (lf 286725) (lf 1026915279751708683) (lf 6051252709085342334988) (lf 286725)) (node (lf 125355869642914) (lf 963880277192015912) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738507) (lf 963875879145439290) (lf 14832738507) (lf 14832738507)) (node (lf 69826438324327) (lf 1130496974353940492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 1026932871938015243) (lf 828759099465662500) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 7379517379178834346028) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 900825485704495168) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 1130500274231050272) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1499283) (lf 85769020932124) (lf 8781623061066245931070) (lf 1499283)) (node (lf 35738356244535) (lf 7114014772) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 9150593976835685220424) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 1130522265135022122) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 1116978477548781596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167502018) (lf 1117018059967332404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260004) (lf 9372063002007264231514) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359083) (lf 1130534363252768862) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 119856096297012) (lf 891813890684928012) (lf 1597587)) (node (lf 126456052375714) (lf 1035944469373550632) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 109958276907066) (lf 7449731143) (lf 7449731143)) (node (lf 16175177905) (lf 1103512759985618956) (lf 16175177905) (lf 16175177905))) (node (node (lf 647185) (lf 1026943869671735392) (lf 909828290939273254) (lf 647185)) (node (lf 132504104607889) (lf 7822284272944942678060) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106603593) (lf 9371909865326282195008) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640382) (lf 1130534359092019232) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1515657) (lf 1026906483658801180) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 918844280247222324) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 9372062992111659581512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 1130534360165761072) (lf 3522871) (lf 3522871))) (node (node (lf 1564831) (lf 109955995041832) (lf 1564831) (lf 1564831)) (node (lf 117661167575234) (lf 981884780365168694) (lf 117661167575234) (lf 117661167575234)) (node (lf 135805726941351) (lf 9372026979807314968678) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506547) (lf 6125057697579801018376) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221568645) (lf 105562444922938) (lf 6494001592850987663380) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1026943867054456872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429357200) (lf 1117010363385823290) (lf 131956429357200) (lf 131956429357200)) (node (lf 2056403) (lf 1103489670777962516) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 864776894657396764) (lf 891813892698193962) (lf 3288604689)) (node (lf 101717107957927) (lf 8265096202707324796972) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 1035933474525855808) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 1103503965503078436) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 9150593983432754987092) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391821) (lf 1130514569895690302) (lf 3391821) (lf 3391821))) (node (node (lf 12953329821) (lf 1026920777309929512) (lf 12953329821) (lf 12953329821)) (node (lf 13490512069) (lf 8486403093894271664182) (lf 13490512069) (lf 13490512069)) (node (lf 8121016361) (lf 1130494775062216712) (lf 8121016361) (lf 8121016361)) (node (lf 85771235426332) (lf 855785093397463048) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 9740205152083120300038) (lf 136348770959418) (lf 972878684917268506) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 1144050653250650152) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 126450951569466) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 138001058578458) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 8486276978811053899804) (lf 909834889216999492) (lf 1269907)) (node (lf 16711688377) (lf 963870381587218484) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 8855392028460266979400) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 1130514568285077542) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1008926169741606964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764448) (lf 8486529212276024311894) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391835) (lf 1130514570432561222) (lf 3391835) (lf 3391835))) (node (node (lf 15235063971) (lf 136347495383080) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9371927874227233570870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130522262853320712) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960491499560) (lf 6493920523659648335884) (lf 109960491499560) (lf 109960491499560))))) (node (node (node (node (lf 286739) (lf 3892740107) (lf 7305631306099873546252) (lf 286739)) (node (lf 125355869642884) (lf 1035937872303685672) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 1035933474257109050) (lf 121509793849485) (lf 121509793849485)) (node (lf 110621361578709332299202606) (lf 138001058463756) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112711552868493) (lf 963886877818667092) (lf 891813892295540772) (lf 112711552868493)) (node (lf 62125695672361) (lf 954857684640153644) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 8265060184905422045248) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905573990584) (lf 1130507970812559392) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1761463) (lf 819740897981153308) (lf 8191327257303536304202) (lf 1761463)) (node (lf 96111964126363120197550110) (lf 900825483422728244) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 8855464086054305038408) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 138001058758704) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 94561892663336) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 1117019159478976564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 9371981940512506298464) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 6124949611188743929864) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 126450682724363) (lf 6051225691885624573972) (lf 872488965)) (node (lf 26940786663433) (lf 1008923970718318632) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758963857) (lf 981896874993221690) (lf 13758963857) (lf 13758963857)) (node (lf 811091) (lf 1103469879568367636) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 1035953267949748324) (lf 7305766428382346068006) (lf 647215)) (node (lf 131954281685136) (lf 8855301941074556616748) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526426882121) (lf 981890278997311552) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443678910) (lf 1130496975964553252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416458901) (lf 1116978477548388380) (lf 12416458901) (lf 12416458901)) (node (lf 4362477601) (lf 1008916274136809524) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195735) (lf 8043744303011894837332) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342661) (lf 134703463465030) (lf 3342661) (lf 3342661))) (node (node (lf 35736342749213) (lf 119852807651368) (lf 35736342749213) (lf 35736342749213)) (node (lf 126458200121538) (lf 1116992771199549494) (lf 126458200121538) (lf 126458200121538)) (node (lf 1071983720075411622) (lf 9372063014101892137072) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 8781388844198808289288) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 117653516009483) (lf 891813891221798932) (lf 11074183301)) (node (lf 11544125578) (lf 125351439925288) (lf 11544125578) (lf 11544125578)) (node (lf 6107619411) (lf 119853881704506) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1103500665894404116) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 1026906483658653724) (lf 7969885246033140170794) (lf 1187981)) (node (lf 12416639143) (lf 9150548925446248644652) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 1116998268758081600) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 1103475378334548006) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 9150621005030519259220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391829) (lf 1130525565012131902) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454621) (lf 1144014369366392872) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512009) (lf 8265096208204882935862) (lf 13490512009) (lf 13490512009)) (node (lf 7584129065) (lf 1130500272620437512) (lf 7584129065) (lf 7584129065)) (node (lf 85765799510027) (lf 7305766411889671651336) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1138699) (lf 954868683447631936) (lf 7305658338692754096160) (lf 1138699)) (node (lf 1062946280693907620) (lf 900814488306352172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531270608053633044) (lf 131948912394298) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114800375) (lf 1130512368456482842) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 9371720694350722990108) (lf 972886383511928902) (lf 1220629)) (node (lf 34638576050203) (lf 1080963973643681844) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 8412679177889687191624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 1103512761730449446) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 9371927859933582409756) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1080983764853276724) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 9371981935014948159574) (lf 7181492323) (lf 7181492323)) (node (lf 3162463) (lf 1130525565549002822) (lf 3162463) (lf 3162463))) (node (node (lf 12013887651) (lf 954868679756480552) (lf 12013887651) (lf 12013887651)) (node (lf 981896882577490058) (lf 1026920777712959542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177957) (lf 1130534357481406472) (lf 16175177957) (lf 16175177957)) (node (lf 119856096297000) (lf 7305577262904345001996) (lf 119856096297000) (lf 119856096297000))))) (node (node (node (node (lf 1138821) (lf 109955995041803) (lf 6494001588452941152268) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1144024264971190312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931085) (lf 1144019866924613690) (lf 13758931085) (lf 13758931085)) (node (lf 17047617775) (lf 1130511268005314572) (lf 17047617775) (lf 17047617775))) (node (node (lf 112711552966797) (lf 1080980468130512980) (lf 828755801064947750) (lf 112711552966797)) (node (lf 62126769446953) (lf 1026915279751823404) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038163) (lf 9371864829330008408128) (lf 14967038163) (lf 14967038163)) (node (lf 2056413) (lf 1130512368859136032) (lf 2056413) (lf 2056413))) (node (node (lf 117659959279762) (lf 9371765730346996776988) (lf 117659959279762) (lf 117659959279762)) (node (lf 140200686117047) (lf 981890277923356724) (lf 140200686117047) (lf 140200686117047)) (node (lf 8265136760400524181660) (lf 8855473093253559795784) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326251) (lf 1103490772168654896) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 981879282806915112) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 139646433312820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 1035953265735155812) (lf 7449927751) (lf 7449927751)) (node (lf 3309935) (lf 6124985639985762959368) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 131950724382772) (lf 7305604288900155785236) (lf 1409392645)) (node (lf 3288670245) (lf 1117010363385823272) (lf 3288670245) (lf 3288670245)) (node (lf 16175079625) (lf 963886874261880890) (lf 16175079625) (lf 16175079625)) (node (lf 2007267) (lf 1130494775867523092) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 1144040757645852683) (lf 7969885243834116915238) (lf 1302667)) (node (lf 12282388643) (lf 8043681230626878980140) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 8486511185782886891584) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 1103486373316771876) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 7822284264148849655836) (lf 14564139157) (lf 14564139157)) (node (lf 869299194036617376) (lf 1080973869248479284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260743) (lf 134705074077790) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 7113965608) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 8043645207327418089526) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584145509) (lf 1130484879457419272) (lf 7584145509) (lf 7584145509)) (node (lf 3187075) (lf 7305658325498614562824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 125351036928011) (lf 6051252716781923729434) (lf 319495)) (node (lf 26941055131685) (lf 126450951569448) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1035951066443415610) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 1130534358286712852) (lf 2007253) (lf 2007253))) (node (node (lf 1319057) (lf 1144000075715117084) (lf 972878686393663536) (lf 1319057)) (node (lf 12819292339) (lf 8486529189186280128556) (lf 12819292339) (lf 12819292339)) (node (lf 136903762026697) (lf 9372062987713613070400) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 138001058676774) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 8412670146501176623132) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1144030862041055284) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 981902373625217110) (lf 15101321437) (lf 15101321437)) (node (lf 3359063) (lf 1103492972534120516) (lf 3359063) (lf 3359063))) (node (node (lf 8265006124671624773776) (lf 116553870164008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 972888033719779464) (lf 8043744286519220420662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098313) (lf 1130507969201946632) (lf 8121098313) (lf 8121098313)) (node (lf 1080949681804935196) (lf 7969876220142187741192) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 614411) (lf 1026926277485690944) (lf 7969903254934091546656) (lf 614411)) (node (lf 3288719403) (lf 1008900880973856812) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1144046255204073530) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1130534358689366042) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 900805692213329948) (lf 999910180299456586) (lf 14295408787)) (node (lf 483357) (lf 109955995090996) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 9371909869724328706120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 134702523826218) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 9371954881531346681884) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1035951066443415604) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 8486529214475047567450) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 1130522267282505802) (lf 3375457) (lf 3375457))) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 119860392116362) (lf 8855473083357955145782) (lf 119860392116362) (lf 119860392116362)) (node (lf 15906676909) (lf 1130488178260787212) (lf 15906676909) (lf 15906676909)) (node (lf 136348770959400) (lf 8781316788803793485836) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 1204363) (lf 116557561364532) (lf 7969759128750899150860) (lf 1204363)) (node (lf 12215181474) (lf 1117004865827602472) (lf 12215181474) (lf 12215181474)) (node (lf 5302214727) (lf 981894675969933370) (lf 5302214727) (lf 5302214727)) (node (lf 7584210993) (lf 1130514566540247052) (lf 7584210993) (lf 7584210993))) (node (node (lf 7527046286980976582794) (lf 119853881704455) (lf 7969786164642314584102) (lf 7527046286980976582794)) (node (lf 91882494649641645491159056) (lf 1116987273641410604) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577650887) (lf 9150539929242110165056) (lf 16577650887) (lf 16577650887)) (node (lf 137455329968348) (lf 1130522264463933472) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1777813) (lf 954848888547131420) (lf 1777813) (lf 1777813)) (node (lf 139650863194294) (lf 105560230330420) (lf 139650863194294) (lf 139650863194294)) (node (lf 69825498701911) (lf 1117002666804592712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 1103500667773452336) (lf 3260721) (lf 3260721))) (node (node (lf 14966595743) (lf 1144008871808172072) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 864791188308705334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 9372026978707803340900) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 6125039683181291503624) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 954863185889493046) (lf 828750302298767380) (lf 4630814725)) (node (lf 32438747504683) (lf 119853881704488) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429390024) (lf 1080980466318344250) (lf 131956429390024) (lf 131956429390024)) (node (lf 2023651) (lf 134702523645972) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1144050654123114616) (lf 8781650069469870669862) (lf 2214731789)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 8486529200181396406336) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1130512369127571492) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320413320) (lf 864776897476165660) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115221553312) (lf 981896874993221684) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699612319) (lf 8855419056655101018196) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244363) (lf 1103489673596534846) (lf 3244363) (lf 3244363))) (node (node (lf 123705863954589) (lf 100059450884136) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973286981) (lf 9150449851752004452406) (lf 5973286981) (lf 5973286981)) (node (lf 8121098343) (lf 1130491476527284232) (lf 8121098343) (lf 8121098343)) (node (lf 3383707) (lf 8781397851398063046664) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061023700435124228) (lf 7114014731) (lf 7305631313796454940698) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 131948912394280) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1035953265466703930) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1130494776270176282) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 7379472334386467536924) (lf 891817192172601406) (lf 1220755)) (node (lf 9076653869361651925158) (lf 9150666019036560490540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 8265096218100487585864) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 1130511269750145062) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 8265105201110486532124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 1035945568885194804) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321377) (lf 8412724221582542372950) (lf 15101321377) (lf 15101321377)) (node (lf 3178841) (lf 1103503967650562116) (lf 3178841) (lf 3178841))) (node (node (lf 2886000675) (lf 125351036928040) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 8265123229802647207990) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282160192310947151912) (lf 1130512367248523272) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3489988619) (lf 5903624713299868942348) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1663115) (lf 954873081494143048) (lf 8191102056431446442020) (lf 1663115)) (node (lf 3154468903) (lf 1080958476085526572) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 8043681241621995257920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 1130494776672829472) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 981870486713958428) (lf 7969876249829001691198) (lf 14295408773)) (node (lf 434221) (lf 119852807700532) (lf 434221) (lf 434221)) (node (lf 9224362949183415074970) (lf 9150566955237920948296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 1130511270018580522) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 1035913683316555804) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 1144037459110920244) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 9371981937213971415130) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1116998268757737512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182524098199564) (lf 9372062982216054931510) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574827) (lf 1130493675819008012) (lf 69826572574827) (lf 69826572574827)) (node (lf 94567328596012) (lf 828747003226963980) (lf 94567328596012) (lf 94567328596012)))))))
set_option maxRecDepth 524288 in
private def p35847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c14f528980fa093c129825503b247c2943c69307e649cc1fc802f010d4a160ef859f04354a0e02b91bf0432167c78052818f561c1293fc229045e370a93ec25f04b63aba93ac691034e49be1668324a4631bec8ebc7ab0d95470e3498de322ae377a71bc057045e49ba037d19304fa2024348927924ea01bc0d3820f059a470c72f831f1cfe0c9c0c68127023a371c71b805502d2475a037c06f00e601d472f8ed1034648c293ac0c724ea39fa93dc5e71dcd49e63498423084e49de77391571dc549d606281391b8d49ce349807f22ae0fcc2058e1a9b43165c6d0521f818e03146df4cc78d22331c90f860319a149c612b8dfea4df00c402f526d9dce167c7b3526b8f721b528dcd1b9053549a615f91bea4cf1a4c72f8e710b3e455c7375265819e498e0258098a4bb01dc9318057034e48cc7848691032a497405891bb0dc20c9c35c831f0e0a0afc10c5263818e031474192618242372a92ec1a724663c240ca807700ae083c12a925d016202ec06280c11b96381c92fd2492499497602b86910dc21ae4382821924b70afc19247038e0649663dc870ea437486c382525780ae48d292ac5ff1afd454e7738de3246a03148a95253831a05ac058808724a31b743db86d2a49f030412f829aa49b01e40208098a4971a4463685ff18cd492634b8121248f046c0c152458d2e01040218186a423108c2138f668d7b1c0438486b30d7a1b1c39c9210a4871b84058524181621b7437086b30d721b1c39a9211a422018a91fc7ab0e6948e60d3820f0d220c841928327057e0a7c38c86b30dba1c040588219247148f638487750e7148ee02b80591dc548e60a48e5ea46f3a8c8e18f38a46b077c10b51c780f21a4c8e352338d261a449165231a33248be0128252a45b126c2a5522b8d26108c21392259e3a455c78c52218bce0d1c27483ec841f01ec107520ba2ae3dba404d20b23d247249108ef924421a44404833f05b60c7a707ce6f22ae39c2404d2252326482c91091e9033a20247074a5f94be09044f25215a42a02c2404c25b101248a606b80b8901301fc40485e71e65489e36a87b90e3548969108f0ea44701fc05c52218d220b2c8d5521f8d22335466686071991487634889fb140217fc4fe521b8f561b8290cc23b1ba5485e03c80b8a42b1b9414e92138d7a1c82908c0090731483e322863d0b560882906c07300ea3982905c0790d22069c19282cb234602e2904c05f236b02c48da86c6a40f0b2c10f46f58f2a1bd2902c1c70131480e3489201834e47fe16d8324a3471a4405a80cb234547f6348824113d2181c4f051fb83d2094a8fcc3c7071547de8f186f6a3eb1a4419882cb063d47be15f832723dd47ce0d380b8a3e309e402b8691016246ec37083270d720c7c38282bf042947368e68700a3df0a648a88214a3db1edc38051eb8f721bc28f4c69504e209d48f2c07d23c9479e13a91e583c6094a8f1c7b70e61478637891df8f721b7a8eec19d0d22476e19a8320a3b31bdc0da51d78366475605891b50ded474e349816180f605828d9d1b302d601e471451d1864202d415451cf834646628e6c7b70d8d472e3dc86eaa39301f412751c788160fca8e2c6bd0e111e263e087bb0f1146f638480b10d7a1b92107c6932379081e103801b041d470e34882cd06660c7a8e0c07b237946fe0ef8214a37b039c0b251bb853246e605891b78e3246d63db86dca367059c0b4816b1cae38a48d8c049013146be3498425084246b67b991571efd464e8c986912357069c19251a98f363b328d3c691234b02d4192479b83c2087a35fc6bf0f35468e19f8320a34300748cfc02904094676023912ea337032403651998d26465e03d8164a32b06ac2a55193859a3cf28c8c6910c35463e30886ae8e4f195c1bb851108f91b0e361872683d707ac0f68650811b1454046518d8ca6135c343518b88da1b063aa86850d821ed2362c6c50f79462632d86a88d8b1b143d68684a30f19a41ca848aa30b06ac2a45179a2f2154a8c1c65b0d0946068a4802aa2ff154c225877b0ea211b28bec6670d5145ee2a891798e9e1eec3bc5177838a45d607e8182898b195c22884c50a2603f423f51738ce645c626791688f471e8c31847518f661d428b7c6910cde1aba8b6c0d7067d45ae3a687658f7e1d928b4c6530d0d459e245874d0eaf1efc3ab5165867a0a9e15380b8811b072c0468184a2c715443d887b30ef5458632a85850d3a11f28afc4a722bb112c235515b8032009c1c4515986a20fba8abc07f06a20fda8aacc690b8e2792000c007000209e410b91538536454638087b70e31453e0d4849b0a894536348869ea2970ea433e83a6a29307940f38650a28f01fc1fb51458cde19cc2a15143833e1512346c6710d1945062738691225a44ca3b7c7b70edd44fe2fc869e8d1f194c347513d8ca619bc345513b8abe111a89cc69118e544de068806c87df01fc1f751358aae1a7a899cde309d237aa894c07f069644a2898c3c706920ea2897c0d307a601b2896c19f0abe151a895c3cf075144a620283eea24f0f3c1d351258a2a1a7a126c1e90499448e286869ea2430f84278511f887202e288ec6a722371eb46b1c7bf0f7935163258641043e16c269acd351a8a12a46b14d35895a12cc69a51198cc21a1288bc45508ae00aa113c1e9044d445628d844f09d5) (ReplayFast.packedGroup 6 0x1cc05b8efb049e4b7c12a93131c2537fe99b819b0316191431e852d0a56121c2a78dff1e023c1c1e685ad075937fe10786970d261a4496f92d3030a25bc0b593191bfd4cfe34b86930d223b6c7738ed10d4613a496f81851c0605ac4b7533188524cdc0c5805500e602c437087ab0e6a017419581a70d26191431e8691072616d49988edb1dce4cf635184e926770bac62a53318852062c02a807301621b843d587050dba1edc36980b70b3e4a1c129824f25be4b4c0ec8255042e08ac9898dfea50f1a4c3488efb1e0a1a8c2748d7e865702dc02a869307b20fdc01483410696094c77f8ed126621ae202ec429266e062c02a807301621b8c3ca87290dc21eac38287350dba1edc369819b034e02dc349832b22ae0fcc1fb83f906820d2c8e3933b267a017470d816b250d4cf60398edf1c0600d40b5808680bb01cc02a859f246a0e6402e83b724a6385a99dc0551cfe3a5c74993318b3e4bd2195c18b0d264cd419593311e8d0cae35182ef06560c4299ac693266a3a3a99cc5e7189d4cde0cd81a70352083c34980c3018a02f472c8e8f1d463a9c7438dfb25be471c74193359d364cce17785e709d2313a8ded1bd042d4cc6274932f8bce0bb4627532d861627a2995c6930846109c97753298d22186c30b858f0c3a4c869908218a64f1a4495953258bce3bea663c28700aa031405886dd0dc21edc3d587190e0a0a7c10b861d0bfa163c663532384f21a4430d86170b1e187410b9321a2a20a7a98fc2531d054c761d483b100c51e863dd87a10c6126fe18489bea63709541224ba78d261a445d38307061631525dbc6930d222edc659830d18114c6602a822b0066017a98bd1d70e392ef605b81d903be2ef2989c02f26254c562c7861aa62705ac04253119e164b4c766530f8c363c9a986d1c71e094c2e9598ef4a6130a0413b8f10a60f1a4420f84231ede3e1c982c5a90c354c0e2f38f7aa603189476952ff80aa00d41e18060a4ef1a4c93b52fd85123c2a97dd2d50d2a187431485a91e023c6474b8f450502031497cc32d053d4bde96a879b1d5d46a615f91a8a5eb0edc1cc52f38b1e0882978c18b016a1a8c30783130c3a0c9c157521b885246ba5f3d21b04312e9e349869117ce0c245d352ef9d36455c74b52ed8f2a1ca273dce8325a639ea975cbad18211c563ba87149d673acc8f28ef4a5d30b3495852e5a5ca39da969c1e325a54b9e1fb8ec2a5cb0bbc78552e387ee3c72970c1e304e14b7e03c8265049d4b76179891aa4a3494405852db8096099c0f18204a5b31b7c05851e185de02c48f0814ca5af3bd41778f10a5ab01f48fd52d380fa098c12852d1a46206ca967c2cb0679481e0f0920698c30bcc630528b809e4a2a966c055017a021403092cba3ae1b5a964c2ef048913b6227851b09d94b1e226846aa58b0bc464352c397260bcc6375139a27202c2960d19901c2062295fc07b0d2e1a4c00c804f0096058c0b2819903114aee95d8b06a57b0bd458352bb85e22c7a94fc20f193b3274716811b253d4ae634986910a954a7e94f8dbaa56f033413482a8a53f30f494f82331cce0b3c72f4c9d9cce048c64e8e630d2e03bc0c18e67187a0b8495b8e3124c639741678e67253e397c11581271b754ade49f82f11255327634b80ef0306327495ac907255f0bcc4954c9d9cb21a5c0778c3d1cce0b8494f86350c8e4abc23f8c9d065a39a416582311cbd327664e8b1ea55f04ac7334c9d81e23272931c079019a09a493152ada3ba398a955c1c7030547568ea81b6a2731e543714c3d987a4abc61e92ad0d220c349554c3da55a2eb494d8305187a316608e8119067530f610792ad175a4a6c34986911c5a316473a81a90a8e1a5c31a8647227230f426a847ea2731a5c0e98183125603c45834c59841e1a4c6279139255a2eb494d83050d46147473b8c5903a61a4419e92b38c4a185a958c69106620c7a957c2f315d94ab634892a7064a069c953406f80de3b4a3b3c7bb0ecd4aae1798b968f631ecc3d852a98dca02c2953c20f1cd14a968ee91e8a547083c733474f8f761d3a950c4c90acd4a7e4f182f3136d4a761fb8f46977b094c77d4bad864e2ef45d69138a5372ef46084bfd8662399a5dec691177a0c1c1868cd0977b1a445fe830917792eb61858baca533073c19e5297853e1874309528d8cca147c3545239a4e63d1a901cf4708463d424cfc1a3064923061e1803500c5083e0d0820e8fbb105c04e47bd8f7e1ef48c446eb8dd61ee436441d583aa4a323ecce610bce39c20eac28b03aa202493a82311dad075693a828b0d22069c190833f2406075476b822f0242374a291d1331b7507568e481a70d2249d4901820f241a4a441458321067e1a4c4cf898f132e1f743ec861b0c2e02e42c7861d0176072c0ea92391182151c29181471ce94a560a485251ce94a4e349869122594a4613b82791da149de212842124ed4a3e07091cea51b263c179898ca5170784102527d85e6236a8d8c0b5016e46c2718ce3124fa37cc0b48df6a4fb05bc0b58e2c9c6338c472c816d1bf549be348926ea4e3091c8efc0b123be1c3a386c7b70e1947f693e92711c0d47c6213842324e6484470f83cf233701048cd46b98d263c148ab8f008d67015c13e80b10dc21ae438286dd0d661c6434881df246a46fc8f8858f057e47f418f8a63064e)) (q (ReplayFast.packedGroup 6 0x180634886010c0a334252fc6910c2e0a4c1478a5f243a3d4252fc28f0526274414782930d22185c107805d25aa487497248eb835a017434886cb0c2e202419e92d511d6297c66a8c13199a09047858efb0d464d0252fd2d5065a0a3452f8efa91d7017496a86910d96185c404920b035a0cf4107818b00aa1a5c34a931d065a48e4734808102d6061413888eaa63b4834348921519aa304c666860925ca3d4291cc32d1ea24c74211842724714c76196820f00ba4b54906818b00aa46e4908c23526391b2e34a86cb0c5146de9088f73083e3dfa3eec1a91e9d1b2e8db820f00ba4b54906818b00aa1a4430d85a9267e09549a1827704b61b2c0d5823b1c4a1f748e386c71ef61edc98393478dba02c2365c23b267e4d0c12d825500ba1a4430d85a90fba4cfc9a1825b04ee0174348861b0c3a06b410792d5241a062c02a86c70d961edc3d586dd0e3a02c497d92f9083e384c9a2d1c71e8d1f7605a80b700aa019c97f805f077a3d5401687dd1c354d0e02e91b725aa4d060d48f08a67f1a5402e86910c3616a48db861d041e4b54906818b00aa4d0413891c7267e3c247808f05035608ec20f920b23714cfe34a805d25aa4d0413891c70d22186c2d491b70c3a083c906818b00aa09dc9a281ab267e4d0c1968e6f1ce2107c90a534580ba1a4430d85a9041e4b54906818b00aa08ec7b78f7b083e46e29a1c2770d2a017496a934104e2471c348861b0b5218740d6820f241a062c02a8693067a4cfc19682ef242a0a746048c110e3a1c6c1f187ab0f723d9c365870f04760ef4122800700c54d0602e861d035a4b540ea833d24164cfc196823b13214cfe02e86910c3616a402a8f4504760ef414d872100ce1dd4367531f865a0bbc54551b7835a017496a820f016e1a5c34986910d2a46dc2148421084a383c8d786b90c3616a47b383f3238e44a4939842d030a09c47aa816b04b60f0c46f51b78c3a46da98ed31d1d7146de107805d25aa48340c580550476069c90580b1236e1b743db871925f24c7679592ef859e1e6a905d30904f63bea8dbc0b123721b743db871925f23bec12b8eb8977b46dc058405d841e062c02a86910352069c0cd805d0c2e18749058bbd1cbe39fc76d8eed24ee01cc06180b10dba1edc38c92ef1da608ec97c52ef8d224acc02e4bbd80ba066c0d480b700aa2ef49778ea3018608cc9938f25065a4c8c0ec81df04a63c22977d20b0d22017430d858f0336083c0c580b700aa1a4c11992ef1cb2030c707931d04a600a40ec83f7237a01dc738531da41a39840ef91bc9c1f1a4c21084251c1d4bbe119920b0d22017430d858f0c2e066c0c580550d2601cc98e931f266e46f4210842525dd4cde06286251d0d4c7e05b81d903be4c7a98ec07304662ef4905869100ba186c2c78617031602dc02a86930c8a18f406185b10726455c98e81d9000e077c12986b90842482298ec61d237a085c21087010f6e189438c92f91e3946de8db829e977b482c348805d0c36163c0cd81a70352062c02a92a71d1e2ef47a7807301864bd4980c23323794bd63498421084a3d1c8ab8f44a4171a4402e8617034e482c14282790c4a3c42905c69100ba185c0d38edb04f64c0202ec1a700ba331e663828705123b6a663cef1050a3d4202ed3370336069c0d4820f031602dc02a805d1de239dc7538f511f0e46bc03980b10dba1edc3638cc71e16094c0f193191d99331e1078e7700e6062c02a91af01621b7c3dc870f0de202d405b869305de077c1228255236605340a8800509d23dfc1f983f924a60cae8e38e2880bb4cdc0d381a9041e1a4c02e8eed1e9e39d41958f0905de331c21184271bff482c7bd4cc786563c240ef820f1cea01cc0c580b700aa1a4c05886df0dc21ee43d5870f0e6a092c2f38f7b22ae0fdc7b783410696167c43ed2f51ec10cae1078e7500e6062c05b80550d26094c01481d903c60fdc7648f7b045600cc21191bd0162163c2cf86dd1ede1edc73d405da66e066c0d3818b00aa1a4c34884291bfe0cf402e887d00e602c437087ab0e6a0cac6638e7f1db63b9c76986a326394cc61968cb2998f4cc4663822f04563aca998c1a703360cf405b86930d2207640ed8bbd04a63acc3518e831e0a4c7619684e91965331e214818b00aa01cc05886e30f2a1dcc37087ab0e0a1b743db8719034e066c19e91bd042a167c15f93310d464c746638e9b09d22e9a998c58f0852062c05b8f471e8a3bec78884e904a6093c0148255075e0a6c24386030a594c763518cc7065a4c4c5d34cc780e610a434986911966331c989c4e91e3921f60d3819b067a10a4107818b016e1a4472f8e691cb2398c73086a3045e0cb4129887d03b2331a02ec1a7033637fc19e8429041e062c03a805d1cbe39a472c8e6303be08bc1968cc69bff10a499b820f031602dc02a86931bfe4a7c72f9313241a39843ec80b10bce455c1fb86e124ce39bc1a0834b0f5639b439a92f4a627083c0c580b700aa094c96f92d3005207646fb8e5d00e200bc11580b1237a1b742c7859f0f6e39bc73dc6c7263937fe21493370336062c02a807301621b743db86c700ba37fc73f93191cf537fe21493370316015403980b10dc21eac39a805d06561b8c3ca87730dba1edc36386d30336069c10780b726624cfc9a086a31bfe13a4782824f25be09549898e1ea683) (q (ReplayFast.packedGroup 6 0x191431e869100fa47ec959c5b10c350c3e37091d700c50176348820f061e031405e805d1cc637dc8e392b325c94886348861714be189478c405d833601728fad1c71c4946be7a78e1309d24d12729cf091c0e13a49864e458c4a382c79291c726250c4e3128ef480bb0c3c06280c300ba3a1c18991f51d150c4e18780c3017a37ec8e3805d25aa3a0c1898ea7266a06a47514313861e030c34893370c2d0c3e02e820f0d260c3c1898e6f22ae297c972431383360c4a71dc2ef02a50c4e0d483129c2f3a5c97391b698bb0f941f6431380ba4b5462e91af061e48848c98283062647d477c4c5da35e0174189830f1ca6317410792d5241a062c02a80b1034e1b8c3ca87730dbe1ee439e870f0de248340c580b50d26385c0a8814f002214ac1778f451ea2455c1f68f468a571b8c3ca87730dbe1ee439e8efb1e021ae47418f091e160f9c35183f90a5615342a78f07079a110270bc18b016a02dc349816718b238ec70b8f451d1e455c0b4816b1e8e391470985e700920fac1fc809a9c2f1a4c34882ef1c2e3154627915723671a8c9814e3b9d4e3d448d982ef04aa054c007824498b31a4c3488efb1d0638ec7848f0b0d4614ac0d88c5919651b9e37380b098bb066c62e424985de179c1818248a5fb3e1c27491ac98bb06a462e52f7a5aa3c0452f91b0a443488414082831e8a297c7a85221a5aa3bec7808a5f248146c635c84231e15392e92092209c2f059c74b816902d6392c70d92632362385c75f52e782d649ca62ec05d06260c3c72992d52422083c906818b00aa1a4c0d392f305de0a040588c5d0dbe1ee4378870f235e05340078245049609549738f6f1f0e455c98152e7841e017496a920d0316015405886e30f2a1ca41878313016a13a48d686a325ce0c42729c693264e486c7b793070d9531760b3805d25aa0c3c90881a725e60a04177820f241a062c02a869301621b7c37187b90f2a1c3c39491af18ba3dbc7c38ea322ae05a40b58f7b1ca638942f391b104aa092262ed2f305020bbc34984e9235a1a8c1888c5d1d2e455c99a4c5d8d2e1a440b481b118ba159c095811f1c8146b634991aca5e71a4c7a28f4f22ae13a47a352118d7213a4784430f841e017496a920d031601548d79211061e39dc73092f3050602c2910cefb05063d42187c30f242246bc107805d25aa48340c58055034e1f7477d8f51050602c436f87b90e7a4bdc9108f46a5ef083c02e92d5241a48440c58055061e46bc7a88efb050602c405b869307ee48e41a58f40a5e748448d7805d041e02dc34992e507ee48e41a58e6ca41f0fe41f94e3b9d0605a471d4e1783ba4c6a187c05d25aa46bc34986911c2e4b941878f0b1e0a06a499e8f08861f46bc70b92e5041e017496a920d2422062c02a924101621b7c3dc870f05de483c1228255061d483e8d7805d07260764907430fa35e385c97282ef041e017496a920d2422062c02a924101621b8c3ca872907260c4c05a86450c7a16ac11282a9057e0c9c18752e7864e0aa2972c05d25aa083c971d29f0fb239da1f6c5e707d94a7634986910d4613a44b7524185024bf270bd211235e083c02e92d5241a062c05b80550d260fcc1fb8405238e0fe470b8f0b1dfe0a2491c80b09c2f4844107805d25aa48340c58055050202c491c8e6d1c2e00bc929819b1d2548e637087ab0e6a0d040148055076e4bcc1cc521d9cda00d41db8060a42346bc213842503523e1a8d7d327062521f68fa8f3886270c4c43e81a71e2121f602e92d506263bd41078e63016e1a5c349869105de21f49158f270c2e297c78c83bd084a107c7928f1d033e0fcc8e38e87085a061470591a982d6246a43ec05d25aa0c4c77a8281041e398c177920d0316015434980b10dbe1ee4378870f10fa3c648ab8f1d14be3c9c666c5e70496092400783030299297e348930487cb0a0417780110026054c1f2824a90fb083c02e92d5241a0c4c77a82810316015405886e10f561cd405b8693077a21f41cc8341068e4b8a43ec6910b1e165c987431383360c4a302c23b077a23aa189c87d04f61a4430286170d2a017430d85a90b1e0c4c10792d5241a062c05b86931cb23a0c74b82ef04760ef4475841f1d360fcc8e3842d04e237ec12d8a8c91d70154920487d8626066c0d38e8e8c0b0c4c02e88090c0a297c02e92d51012482c189820f241a062c02a8691199a23ac058819b0dc23964741833d0f560bbc60b8c110e6a179c43e48eb884623aa666c20f00ba4b54906818b00aa3a9c78592e5033e3e1c8d780b10dba1b8c3db87950e321ca418791a9046a095c14c4a5f80ba0c4c40483290c0921f647580b700aa1a4c351860710fa067c74d915707ee3a5c1a0834b07320edc749487d816e01543498f7b22ae0fdc7b78341069621f2475c693265610a4213819f1bfd1b2e8ab8f7a8c0b066c74746018bce4a72189c05d0d221b2c30b880911d60c4c196861f1ea10c4e365805d0d22185c40481ad067a23ac52f92d52416083c34a8605062639dc785931f04de078402e821f059e3cf2189c20f00ba4b54906818b016e01543498601237608d4189821f25ee4a6c01481e10bce4b9a189c20f00ba4b54906818b00aa180405886e30f2a1ca436e87b70dee1a4c15f8313061e17fc64e8caf028e06ca302c20f00ba4b54906818b00aa3d4430092112375) (ReplayFast.packedGroup 6 0x5148ab8f6f084e01fc0398f0923f63bb4143859f0e5209247a781930d651ca69a181448d6701fc8fd8eed0d661a4c8ab8f6f269623ac372c22f1e491ace34991571ede0edc8948f60828b0c4402e8145017602f490b8e2487eb3bb47c386450c7a3dbc2da832b8b3e319a0a2c14b06223e1c7bd8423028a3d3c1248f090bce0cac1efceed10fa2022195c14b06223e1c1248f0900e6050434883291e4a08bc53186b3252a278a194c05d0d224cac190424980e6017402a869100fa47ec8e48eed04a60c941908255050e07640f182bf064e3b2411582150e121c043ba87b70dca1c640588299031a3c948ee8ea2828b052c1888f87084601cc02a8193051202c436f87b90de21c3c0a292d51e12179c17782490496003c0a6414582960c447c3842300e6064c02a828901621b7c3dc870f1dda051478485e705de077c125414586223bb40a58f87084601cc0c98055051202c40a28f25045e187c14480b10dba1edc38c8329053d051603e86df0f721ad436e87b70da60c44039805525be093c1298e2504aa07640179337010a0f7c0a280148623052c02e87e324220fd4188832b017a46bc9a68808865748440a587e307ea0c447a8828300fe486c0ca807300aa1a4c05886dd0f6e1b4c9a788091e223b7c8d74311832a01cc1779343050208f4349915700fe486c02e80550d221a5405886e30f2a1ca49a5832b0d460c448e3912925ce09c41f980b918ee2a8421782931e2a30b41db8f188657486c140805501621b743db86d31e4e01fc349832b1dbf096c90793369b23165c77143f58fc601741fa934d24710fd6908814b07ea3d44141863d0d261f8c8ab86450b6a486c0ca807300aa02c437087ab269e4cfc6c88f510d223b7c2cf82ed18d93b7e76d806f80de3b5a6c8c28300fe0174349851d22524b9c1f983f7068202e476f84330c0e180c6c8533f9ea23d14771933f1e314d3e9a587e2a69b01fc9a243f5829618f434987e322ae19142da9211032a01cc02e869105de0fd43518c6d18e617f49738c7687eb0fd405e832a87eb3bc40ef82810d26455c03f921b00aa02c436e86df0f6e1ee4363870f048a4d2c7938f6504b60d2c714840d07e94d2e03f934980ba4d1606c80b8a61f47fc77d5211a4224c0c3f14f51a3263d42908d2111df649d477c5239a38e4c827b2c0551de23dcc7938f65045e00d41db8062a4231f8c03f814b2436065403980550d264d0c98792d52422490405891291dfe48e41fb534380fe4d0602e931d817602e2987c14b060a331c34987e300fe486c0ca807300aa02c436e87b70da64c3c98e825300520fda99bc02f01114c76351814b0c7a1a4c3f191570c8a16d434892111da2167c1758c6ca61f01fc03986931e16093c12982550052078c1fa8ecd07f2102c01980891c5139ee09182de90d313a477381df0d460bbc0ca80730dbe1b8c3dc87950e1e1ca499b47e3829613a47bf921b032a01cc02e80550d2239ec782828310d23d1c192930f01621b7c37086e30f721eac3ca870f0e0a1ca416d87e2a61f030c062931d1d3521a6782869105de1a8c43480b901b24c3a99ecf7f0c8a18f4348933c9cf7052c2748f7f243606540398e7b018a02f478e92df1c3d4cfe11786b2a67b16d49368c6c8fc70a0c02e86911dce4cf47a3832506420afc3f1533d9dce077c141819500e60bbc3519337848a0bec1884e7b80aa01f48fd82531dce00a40ec81e3050e3b0c058822b00661b748de87b70b1e39ec93647e380aa46fc1178f3306623c720a5c05d02961c8634892e70c2d052e3908f7b029601cc02e86910c2e189479286d504763c2499b818d1d46035c3f180b8a66f09dc11d80c50d22186c2c78055266a3dbc52f8eed03be48d48de870507c61eac388824aa66b031420f860484b3184c30e825923714546117829f22a246fa995c3311e714c8606280bd1c153b7e02a87350e0a0e641db8edf1e2a077c11782169ca70314212859b0c090c3e18780b08e4313a40ca807300ba01543488e530c2e186c30e86250b1e1b549738f471e0a3c7419080c504ee08ec193829f0e3a1c843d587750e0a1b9491a80b11dce109452f8f66a63b477478e4e5389d2052c02e86910c2e186c312858f0daa394c973931b80ba1a4430b86250daa4c3c05c8f1d0d2a4c6a729c4e9032a01cc35c8e530626109405e827b0c094c6e03c8e1f04e2096c3ff530f9e3a3c14182869501ae033c74d833d2617387c138930584b64c7a973c69300fe4c341f946d58d2a01f412782530172078c98246b7800a0182121c25703a9052e0a582431e9e49d479c424380ba1a4434a82ef26163c220a5c05d00aa1a4c34884e925ce052c979832506420afc16d83272626185c30d91570c3a18942c78ee704663c7406282792641052e97384e90296051c0a4807300ba01543498393084a4c3c98991af1e8e02f4017807f07e60fdc1fc8341010e1b5c36a87ab0f721adc36f8015048602c2989c6450c7a1a44192861b05b616c2987c05d0d261a449728f0500fe0fcc30b930d886a02e2973c05d0d221a5417792e724224c2e03e824f04a6078c30b80b90c4a4c160678274a60701f412980290d260fda973c2ef09d201741c992e701ae4b949118f04a5cf10941c984e900e60154349869125ca3c147418e5300fe0fcc061802f07f2494c13d930aa5cb)))) (q (q (ReplayFast.packedGroup 6 0x64c004807326a54d5635185971afd4d4e18982ef2473077c91c8150a6a31ee439e534f80fa02e29a5c07f07e51ade35b8152a6931a4c322863d0d223dbc7b985b50d4635fc62a8d830bfa0bbc6c293411e014d0e02a80b10dba1edc3638063000e46f29a0c07d049e4cee15280b8a6271a8c99d52b39da24b7c701526f8b363bc2398c393072e0e741a08347267e49b47bf41459c264b7c77d400980ba0514959800886231bdc0dc400980121a4c0a2869100ba152c087832482871a4402e83210d2644b4937833e801300240a2805d062248cc7a24009828a1a4c348805d0a96121c2a3831100e601540a193430e623d4440484271e224d04907827d0776063405886dd0dc21edc3d586c70e6a018400483968e630e4c0a2869100ba0c44039861b0e62163c9498721261e4c4c7889309266a3d1a9a1c14307260c440a2807300aa1a4c322863d0d224cac7a885b5084e3bac98087350f561b84058818d029246a48968e7f0b3e08bc4f0520f8d261a4490753418ab63d2a995c3931999483e8968e8e82870e4c34981450d2201742a5831100e601540a1934d25264c9c7a891b70e620a0c98780b1241e47fc7a3530f8d2206348ff8e8ea41f0d1c243805d00aa1b843d58735073e163c110802126891cc696a8691261d050e1c98311028a01cc02e8055199a3d44213932b1dd61cd43d586e1016206340a19293269a3a6a0a1c311072633347a8842700e601749958055028a3bac39a87ab0dc202c40a18149031a1cc43db86d302821a5c349869107b2483c7ae8081005e021c1f0892b225a0612775c42707261a4c348805d0a96121c2a380551dd60d041a3933f24da3ddc1ce533f8d26451a995c283050e3b4498ac07d26893bae21386930d2201742a584870a8e01541cb839f0776167c77553118c3a1a4463986032497492c634530184fa0a1c76952b38186031405e91a9256601e49a24311828a0c4406180bd256601e49a052b38d261a448968dfaa41f0e4c34986450c7a1a4466685b5225a3a6c7538e7f0bce0caa8d4c6930d2244b47434f5d8d261a448968e8325be37ea78acf0b25be38a2666c6450c7a1a4495943db8de21c3c666431186220bbc1ed8f1500fe1a4c0a291570d22017411e81410d2e1a549a28f1924e6020412d912d04e23a5c0c2816b11b53c560a283db062210ce03f869307ee0d2c348805d0a8e0fcc177823d060a1a549a291c7225a156c218842b04e20cf42198c3318522a341498c0098670eec1db8f5c88671a5c0a081851e2a382c74383b723510f6e188814500ba483c94a92fb028a0c4490786930d2201742a382ef07b60f8c6198861086602e2972c32d18214a561778393083e4c6c8db520f86220a040c9814500e6017402a80b10dbe1ee4378870f241e4a5466692faa52b483c188828100e6064c02a80b10dba1edc38c8305028a017497392e5252a4bee9198f66a5cb1a4452f86170c364b9478c929304764bea973c05d11d54b961459220a52b1a4c0a2869100ba151c188828100e6064c02a80b10dbe1ee438782ef0c6a18f477181df04960f8447592410c26156c21884370d0e30c460c85c51869490602a858f2601483e188828100e6064c02a80b10dc21eac39a86df0f721c3c37882ef028a01743498691241e33342a58547090e3ddc92083969eef0eec2ad8f76a4831c3c37880730022004c0a6923986060912666c2ef0502064c0398ccca41f0c44177920f26363dfa907c311050201cc0c9805501621b843d587350dbe1ee438786f1028a0f943f151f587763e123f1c05d00aa1a4c348854b0a8e121c1cb839f0776163c30d855b1f090c460c9814500e61a4c3f1807f07ee00a418882531d9301741ec86b9084e1c8478543118d2601fc1fb802904a61a4c02e807f07ee0d041ec80550d720c4439a87ab0dc202c439092408fc7051402e82491d921f8c1448193028a01cc02e805501621b843d58735241e4b5478291f5246f4b541a3831180ba015434986910a96151c243839707760c42907c7e3028a46bc90792109dc701749198ee2a423017436a4eeb8ab63baa7b0c34700aa02c437087ab0e6a017434986911ec1483e03e9348a35f0a24039819300aa02c437087ab0e6a01747828ed1235e47d69198f00a35f017402a86930d220d1c7b0c59f06530ca41cf47e3828a092402e8f7f0fc63b2691991b68fc73c2c03e91fb060a331c0c9807300ba015405886e10f561cd43f188eba4663dca3f1c05d0d261a441a387e307763e1443ec55b0a8d1f8e02e80550d261a441cb8329890e152a189c6dd0f6e1b1c785807d23f63bc498c93108493064c03980550d220ca496a8a5f0c2e3c0437282490e6a1eac37080b104f60c4a194c05d264e0f7c1948729a4661b960a592e51e01052e1c9841f02950f7e13d82851da50ca602e9327032601cc02a869101621b843d587350e0a0924919931500aa3b8c7808f1900fa094c11781d9042d0926349869100ba152c243805504920d1c98a839e8623156c78342498726052e9728f04828b1a4c0a58311028a455c7b782490e521acc7a78329031a48da194cf8707be0a0c213807300aa077c194859f0dca46f2359c72900e6064c3594729817a47d2359cf8705061a4c8ab8f6f084e01fc02a80b10dba1edc369934b1e4a471c76f8e248493052c1888f870d26) (ReplayFast.packedGroup 6 0x1ee438786f10dba1edc36386b707261cc46c082ef1db63d44117859f2469360631e86450b6a0c4c00480730d261a446278c5510a6054c0a88c4d001e03740b38607048a395c7b2825504b601447148099819e0262398c63d118219141c985b5198e380c35b800900e6015434986910e623b6c77d8f51045e01f42cf8d79237a35fc0ec85ff04a209548dc47318012230431e8645072616d4701807300aa331c05886e10f561cd434986910e623bc477593551dd91cc600488c10c7a19141c985b51c0601cc02a8cc701621b843d587050dba1edc38c86b7045e361403e87310c3a46e414f8255174e094415f81d904291cc631e8645072616d400486930d221cc42cf91ff1b011cc6039805501621b843d587350d6e1cc47298f869b0b0e4c34986911e164a0c2cf8c4d061a35fa568c25315a2093a460ce030d6e0c4c0398055265639ec98480b10dba1edc3638d851e8a3b6c11781df248244c44608f409b0b01cc02a80b10dbe1ee438786f10d6e0024349869105de3154429815302a2003c0b3824504aa096c12b8d8500aa02c437087ab0e0a1b743db87190d2208bc8df924106164a5a73dc31300ba39ec759c6d51df539ee70186b70626002403980550c9218f413d80b10dba1edc38c92111da208bc755861d053e4be45d38e7b1d053aae34886169c07064c0c6920f1139361670192651d5531762cd923495a3076412a92928d6f0c4c004805d0d261adc62e8f2715a2489436a932f1de92b464048ed31e4e1a4c322863d0d2a0e4c2cf85b51af2313451e822b1d6608f42f382411e3a2b448e3827098bb1adc189807300ba015434886d5064a186c77a82bf0b1e31749108ed3028608cc13f8f25032a2f9a62ec05d0d22186c19286450c7a0e4c2d882cb1e1d1ade189800900e60154788819324723c9c14480b10dbe1ee4378870f0e7a1adc78c92251b0a4b5462e8ef49b0b3c4479380090d2a4954792887d8d4618a434986911b06191431e8d850bfa16b46bf46b786263c440c9807300aa48e4793828901621b843d587350dbe1ee439e800900ba1a4c3488f7725aa3bd435b88a107761acc43e8f209eef3c9c7758f76a4730c4c788819324724b549108ef5077a1ada91cc3131e22064c004807300ba01541ef8ed301621b7c3dc86f10e1e1b5477a92d724714896349922480df08bc037529380e6015405886e10f561c14004822f2376085415f8ba6a4ab017491951ffa4aa35e27bbc3930c7a19142da86930d223c447698f271e4a38ee351859f1afd1ade039805506264c2405886df0f721bc436e87b70d8e08f400492d70d6d360634986911b0a36043038d7a91433c443f18f2687cb331c98091928627002402e86930d220a2c1f283131eee4bdc9108e3b1ea2036405c88a50c12228271dc00900ba38ea7bbc393269a4c9c8db431387ca01741898193261e4774949889c86270f9402e869123fe0c4c1f292d50516002402e92211ed64b9c71d8d569ed73d4406c934d1ed538ee34993249aaf1a4c3488f0b26a63bea3f1c6930d220bbc3518c5486270f9402e869123fe0f9496a800900e6017402a86930d224c9c72580b10dbe1b843dc87ab0e7a1cd498983131c761acc2a3934d1aae3ddc1a38f310fc50c4e039805507ca4b549938e4b0162002402e8693264a0c4a989cefb1ea24d347988f4686270024349869126260c4a973d2d5001201743498691246e152c973932585de214c9a252e789363c0291bc6931ede3c247c3915705de4ce47bd4e3b8dc21eac39a86df0f721cf437883e525aa0024039805d00aa1a4c34886b30a96121c9a683971aae004471d46b3801201cc7c38f090d663dec798c34707d90e7634986910739355e37087ab0e6a4b5491b8f04873b355c1ce86071ab922760c981951e9d0f961f2805d00121a4c44e80d9269a4c9c05c8ee7232601f445085e71da122761f28009264e464c02e869106420cc4349889d1e62455c06c8f33017201f445085e71df122761f2805d00121a4c322863d072633348c985b50b3e22749a251f580ba1a44190833123ba3a2a5f3cbe7016146ce13f91be87cb0f9406c800900ba1a4c9938f510d963d148ab8f6b9e8e02e475fc69300fa4c9445046cb9ea23b6c34986450c7a0e4c2cf85b5113a02e21f2c00900ba0f9436593271d7e3d569198e178d261a4402e85470012050434b91b700fe0fcc8e39129225a156c21581851eaa385c7b583c1128d3afe02e8393269a46da365c693264e486c7c3842708461b2c9a443e5832601cc02a83e5264e331c05886e10f561cd43988eeb1dc60f940c9807300aa01749938cc701621b843d587350e623bac36e87b70dee1b1c34986910a8e153489692331d2e06d498c816702d63afc9318e1a8e631a4c348805d0a96121c2a3805525ce156c8fa873087cb002402e86930d224c9c1f28eed26a63bc21f2c19300e601549938cc701620024349869126820e4c8ab83e526ae0bbc62791b318a94d5e02e935726b34c54784535780120174349869126a71a8c4529344a35b05ac94e43e5832601cc02a80b10dbe1ee439e870f0de200243498313235a036417781df07ca0f9c4298151048a0fe4041816704aa027c7145341998e002402e86930c8a18f434885b526924d4c2cf8d79189a35fc17786a30bfe3c249a08d7aa6a71b7c3dc870f0de2)) (q (ReplayFast.packedGroup 6 0x592369d327198e001402e80550d261a44369854b090e1cc41ec807f07ee00a40138341233239dc72f9267084e0e7c39c87750e12094c00280551cc208cc91a47318d261a4402e86d30a96121c9938cc7041e0e4c8db800500aa39dc72f8e710d6e167c1a392d3073e397439c81db04561dd438482168da718f49938645072616d4663800500ba0154349869100121ae41ec807f07ee009c1a0834b233239b473b8e7524ce0edc21386a3073222dc39a87ab0dc202c405e91c71bed1ae6993805d0626017498a86b686271a5c34983128d6f001497146b3800a4a7c02e8e77269a1f62219cf0b0b3e3b421eec2851da10c4e03d91d302ca038405c80cd01aa0622037d1e30d8d003e002805d0d2639a477d807b245e0592004c197041e39d2002c05d000a02ec0078009000a030c8fa4009800a0314061800900de0c4c1ee91a911423c921eec00900de0f7402e8f6a87bb01740048005062602ec34982ef10a602e2194cedb1ea21a4c322863d0b6a3d142cf8d788627002400280c500de030c349869106524c848d48f111e4e3bd403c8f2523f61a8c1898ed2865301740048005017a01bc0618f5d028a0ca496a8d571e110ca600280bd2566030c7ae806f1e2a017400486930d224d643518313846629120a5c6930c8a18f434883930b3e16d46bf86a326b101be00280bb00ba4c9c007d21726410016004805d06260014057800f0296464c404806f084e49e436a91b1045e0ca20a5c00f000a0c4c004805d00b61a4c3488321064a185c19382bf0c3a052c390843305960cfc06b912d01720f7490c87ee886702bc0a183dd086649dc776443380aa45421eecf1d08423c920a5c05d0daa1c84782842102863c22007c005062600243498691001e052c90d806f07ba0bbc6278c550c123e1c896833d1d4e0fce1968c0887bb00140a5921b0d26480c7a88f4f22ae109c70b414b801e001402e814b14be1c841ee8f45083e3d1a1eec6910c2e017439080090d260bbc98d8c4f10a60f7405c8435185d052e002805d0d261a441f9814b25ea3d3c9168f4482970fcc0a5800f0626002402e86930d220bbc219912d067a30241968605a4663a5a219c4330d26002400782ef02963bb411789da886700140a59277045e003c17780090d26276a1f9c14b001e0014004814100ba1a5c3498691083e10942198f4f1e8e151c907912d00fe471c89483f30ab610ac0c28e13186605ac4a34433800a109420f831300120bbc30284332529181611e86930d2a3dec8e382711c4a0fae12d8a9282970c4c788800f000a01740a58f19244a10849198f2487cb2e9c5db414b800a0c4c20f84251e3a10cc792400f800a0c4c004805d001e486c037814b084e108c7aa815084930cb45db41518d2637fa0a5c6930d223d447858f8700fa47ec8968ef1067a3a9c117832d13e501be9158f26801f0014189805d0daa3bec00786b907b210841248f08801f3b240a540058626002435b8005001e464c40483e502a201bc194c05500b61a4c322863d0d22276c5228a3f0c0e09042f385ff147a454c8ab85b482a30c4c002800f10120f948c986b70012017434986450c7a1a4436a8ed1045e291451f8607147a16d41c9925d0d71003e00286b70626002402e805b0d261a441908325001e0b2c19f92190fde48a2007c691000a0c4c02e86b7001e09dc0a886170c3a0c84193807300aa050c776823b032a2ef20a8c6b7001e09dc02e8691000a027e19282bf06420c9c02a822f237e1c043db8719053e026630e8616801f01743488005064a0b6c35b805d0626001436a823b0d22186c2c787211e0a191431e8ed10b624a4492e40058d6e0c4c004807300ba01543498e03000a4b5490580b10dbe1ee4378870f0e7a18143988329001e3d447a291571e8e3afc2f383ed07d6004400983f9029e091c0b3825504b6384c067809e801f482c70180730d260bbc627885302a6054400780dd02ce091412a825b04ae49cc04c87e30bce4bec91b43298e621814701807300aa1adc189800525aa482c05886df0f721cf436e87b70da6002434983291ea23cc47a3807f238e3b7c70943298e621814701807300aa1adc189800525aa482c05886e10f561cd436f87b90e7a1c3c378800900ba1a4c34882ef189e3154429815302a2004400780dd02ce091412a825b04ae02643f1860706521aca04cce571c523b3402780988e63001496a8ef9000a4b5477d831300120b3c5d38bb702460cf2302ce0300e6015435b8313000a4b5490580b10dbe1ee438786f10d221cc443e861b14be163c3028f4490fb0024039805d0d261a44177885302a6003c122825b0e42186c05c931b0b1e033c52f93351c351cc696a86910c36297c2c786051e01001670186b7001201cc02a86931182331c05886dd0dbe1b843db87b90f561b1c378870f0e7a1c14398887d000a3d1476d8f5122ae08bc7a3923507da163c1a291311e8100160048cc71c0601cc34982ef189e054c007824504b649cc002927b1de10016701807300120bbc0a9800500aa08bc02f487d86260174759873111820c4c0048695114a3bc4771887d1dd9229670188c1198e2b4439888c10d6e0c4c004805d0d261a4478586b907b246bc91b86a3114a02e406b833d26623a0a568c07d15a21ada398ce0300e601544608cc701621b843d587050dbe) (q (ReplayFast.packedGroup 6 0x39c472f807700ae0a1499392e31cee4b4c96f824f04a6108c72e8df704aa006c01c8313002202fc0cd8e58862700146dd83fb225e39b20a1c009016e0014322863d02860c4c6eb932707b60ca477d43db86264c9c7a880091e8e050c2f380b5033606a4055432984a600a41944313862600140a5c14b1bc50cae2f392ea865316b48954313a64e050c1c98009016e066c0d48151079e4924189801b0082094c12c4313816a01b212cc69306260bbc19492370fc6248c12c8ea6865313a497e8ea31c4a179c0b5892a86273c2c7038e83235a3c220a8c0050d2e37bc2918deb1b7e1f8c6e592df030a05168d68db2828700240a18f471db633347a88f450b3e18f432285b50d2e1a4c0cd87dd1d1e13a419485e71df6051496f816b030a259a0a1c009028633347bf926d0c7a19142da86970d261a440cd81a91ef61a8c99e8d7f05de051c782898525be06120a1c63d00123334324819b0352050c09382df0676003c1f2414981a202e2004d3150011050e31e86450b6a001434986911b8e37bc6ef85231c7637aa008d25101110026322863d002200249718193113a3d1c76d8efb1ea248cc2f385b51e8a0ca42cf814918cd00260a88e69028600220a8c89d028748cc66640ab800a375c1c9869325e60f3c0368043008249147188968813f243c185891880bb0104036401180224c9c97180ab0242004499392e3028648cc1c980ab00ba1a4c0a88f471d1e4bcc7a885e7079e492404f896902d6384a0a8d23307264b8c906831306563b9c74d815100ae486c3f18869079e02c404f80bf1c3d0cae17792330d26108c2f3885d189e13a41ed8ea30f721b7c05880bf1c4a0f3c04f431385de48cc1c986931d4e4bf41e79249013e248c12cc16b1c51050e05581210c7a19142da80ab01a21a5c0a18f471db63d147a886cb0b3e179c6338147248e25fa0a1c63d0c8a16d4349869105de050c7738f671efe4cf42cf86a32496216c7bd82a70a96303c185810f1755050e177863d0c8a16d434986910286151c2a5849304b2179c63385991b21096631e86450b6a1a4c7788f731f0a0ee42cd8c4d18ce30941f0842b1861050e17786910286179c63986a307e9050e31e86450b6a3dcc7c384e9028505962f3931118dd052e0938f3282871a4c17787e324de3132055c0050d26191431e8dc71bae378c6f782ef0bce313c29192330b6a0cac6ef40a3824e3ce2008c0051b96048478293271e16108c7688057000a372c0688e6100ba483434b86930c8a18f43488e83002202c405f8e0700f2010404f85ad0b324a1c78485470856491c04d409f808244da008cf0b08463b4402b86930d221b843d58735002248cc2a58f01090e0d1c219839e80231b8c3ca87730dbe1ee43788f0b084600146e580d11da23bec78484e918b2053c0a580110a55017602e828104fe3b6a02ec3dd1df5003e2748f38800b001400783f700ba027c03d91d30d220c8419282cb0e11027e00786d3000b0174349800500fe059412c8005841e0fdc0a180a30156003c002805d00aa1a4472f8e63045e027c03e91c904a60954190832503b247ba04fc0050286028c055800f00ba1a4435b809f1cc1050e007805d02861f64189872110110c4e189805d001e1acc3ecc14300fe01743498165028609661fb80051cbe398c13c82588e03071c19f4143801e050c02e8691064a0b2c190870100f6474c1898709867e072c05c431380ba0c4a380c00f02861b4e02e86b38d220c9416580051ccd050e0a1820f018a030c0078005255a39620a1c143041e003c02e86910642001472f827917fa398a0a1c7d907ee003c0028e631ce2397c3598421028639d2359c22f000a39c403b800f00ba015434880b125121b8473087ab0e0a49a419243f7801e001402e869106420cc4951400f800a003c953402d883e297c7a2400f801e001402e86930d2200b41fb92d50c021c84359818f0012151c107855f1cb11ace349915700fe001402e8709000a01541078e63241a39dc062842701621b743db86c7267e0d2c90e43f7801e1acc016416582ca009c1fb46b387be09663499157000a017402a9303267e009c1a591991cda398c7378e5f1cc200d41db80c5045e018c36387b70e023172016c2590da61acc12c800f198e083c002805d1cee1adc7318e711cde397c03b8423005a48cc004402d818a015405886dd0f6e1b1c11780c5000a00b406f8e371c5900b603e800500aa4c6402f8e5d005a00d40f1802b069239b2359c2590d661b4e96a820f0d6d1ae619681b28d6709640078cc7041e0e4c31e86450b6a46dc00286930d2239dc7388e5f0d66167c03b80051cc608bc06286911ec239d43518a5c84b3001402e86930d72096452f8e6f00f6474c0b280b901c21b4a12cc00f0d7209643ecc07b00ba474c349816501c2017405c86d38d2e1b4a12cc3df000a017434986911ce239bc72f922d000a017436a8e6103be01dc731822f018a015434880091cea383c92082588d73017434b86930d7201ec8e9816501c21cc605c86d381ae033c0c446b9801e001434986911cc639c413d80770c36163c99a86b3831e00248968e588c034c249058ef4801f001494f805d0d264c9c3598e691ea201ec0b280270c02003c359d32700ba1ae496a83130d651ae6002805d0d261b4c35c807f22ae1c261fb8e6f004e) (ReplayFast.packedGroup 6 0x8842cb801b03c244bc75c85871e8215f46cb40aba64e028c00492d5000a18d4322863d0d2a02ac6f18f051efe0bbc0a88f670b5608842cb801b03c244bc76185871eb215f462f40aba64e028c00486450c7a052c0a885ab04420084055415181a21a5c34a83cf00da005c00e8041008e4d14893841d0a6e11020a5d2d5000a37bc6e585e705de2184055c1a92689028e00492d5241a0014349863d0c8e22740518dd71e8e3bec7478f4f01a2108427493271ea2392c2f3889f01563d14798873f0e7a1eac3dc87350dbe02c405f8e13008201b409483b11e961284244839c814700140a5800925aa4c9c0a880a304b209247c38f09059e0a52124d2d50492096679c84e91df21f8c79e424989d20b3c1f240a3a5aa1a5c322863d0676028c0c28259072616ac170822481470344322863d008201b417083cf0b560892004c009014602667338005027236ea004c0a31cbe015c7388077001239a41ef8e63193a0cf472c818f065a031c04c92e31cee01f421180b10dba1edc38c823123764be412a85fd04a207648de4099818e39a41968e5f00ae327404c83e3049208c415f9328813301dc04c80c7031e015c05886dd0f6e1c6411892f8848b001409c8dd68147028c1228f2a87d706a42a3432b808a01b204cc6910131091600281271bad028e3498691014644b4122429585de0caa122c0a3048a00141f9424581460024002824507d637aa122c4e90529050e0028dcb0a461f8c6f540a3814600241ef833d048a050c7738f1d1d36015c19680c707ee06a47bd4143848a06a40048005028610cc6e7424580120cf405183df032601cc00286930d2209146f18ee71e3a3dfc74d8057065a031c1fb8f7b0c1202042a382eb0dfa1e5437191f10161182678e8e9b018e01cc34b86930d22387c0c2816b128624fc2a386090a9a47521fbce9b1efe064c03986930d22486c35180b11966305c36e81470f6e0ca637b81b2848b002405186f1028609147458005024e36fa122c3df032601cc3498691065a031c1228ef124f2151c17586fd0f2a1b8c058923324750916063832d032601cc349869100ae0ca4211824501610ca602b80c7065a064c03986930d22151c17586fd0f2a1b8c058841f11d50bae2a681b88287002419e80a302861acc1fb82eb06510fde1fb8ea285d7032402086cb067a0fdc196852b0c8a18f42da8f6f0b3e0bac60746cb87ee3e1a359c0050d261a446f78dbf0a4637ac19681458d4632ca0a1c33d0d2e06140a286b30d2e06140a28ea71d4613a494e8143026638c2359c32d07ee3894302c16b05d624620a2c0051bde36fc0a28dea849f01f434a91e7049d08560028def1b9636fc2f382ef25c9028e10a80a287e70fcc6f1421583360852051c6950012028c03e824f04a6078c13a8215019602e210ac0a300fa094c0f181d9001208547738f1d1d863a6c02b8229065a031c99142158012028c03e824f04a6078c12a86910daa186c0d4833d00520f7c0c980730c8a18f430282150b6204348934215800a37ac21082148c0b00a400286450c7a373c79284e90b620f9408a9126842b00146e38dbf243e49fc02b832d2375028e004821501463b9c0cd8f0503be015c78e8e9b065a031c1189322814708540cd82150352028a295c3cf00d90fd634a8271000a372c3598dce86530fdc77642158012001410a8de306520fce09c8f3286533c1417780051bc63c743498691067a3a6c196831101920104189854700da191431e8691079e10dc19443138d2630243488c170d2e3dec290851d180e4a8460543119e0a3c7434a930a842b002410a831106261a4c348912d09d20fae09c8f3886231a4c348912d0012001429182958246050a148c0050d26148c1f58db2842b00241ef819300e61a4c348833d042a3b447698e7f05de0cb40638843182230241f184e901623bb4122c6dd0a8e1edc2a68310842b002419e83df00e61a4c34880570146151c2a5854d0ab60fcc06783f505de077c384870f008214ac3908e9f0c0a1b2c3698291052a091438887ab0e0a4cb410a46d398220f84601841708561b4c7494605883e1812390c32d18220f84601842b00d91c3e2ad80050d2636fc6f3832d182230241f08c03082e10ac6ed8c0124660ecc6ef470980121bc60028dcf024e3c3a369c3bf18011b2e0ef82ef00ae064c03980b10dbe1ee438782450d6f095492f43f58d261a442a3855b0a9a152c19e83df1dea3a0c783832d018e14ac1fa8c1107c2300c919841708563c0477f83b3180114ae08783e487eb064c0398147036e1bf43ca86e30e5202c21f9c057032601cc34b869504e206141f982ef03be14ac1fa86b71bf6096c0608a9b048a0f8c8ef46b78d660bbc34b8185065a246408d8e308d6700146df93051b6514ae17786911d0e382c0b5893112320c2c087890e87e7064c03986931dea381c741816b01820cb40db893f12721bf41f1913887b71b8c05840a380120cf41ed83f309d2028a219cf2507ef13a41f9c12702850f7634b869504e206141ee82ef07e60fd42748ea3260a38921fac69318122a4c196825b1bf50fce3498e871c163c940b584e912450f763498ef51c0e3a0c784816b065a13a449c43db800a1a4c6e58dcf1b7e148c17783f2865316c430943138272050e324863d05be0ce41f24009801202dc0c581431cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9e33c85350d591e968eb805e8f471d542a8479f8a2606123cec0d708811e6691e83988f2f10a4978401180e200423cac05723791e4602b8be68f1b02fc92946bd80b21af23c3c07525911e1613d92f887db01dc1f6478380b24a123bfc07125991df603893368a4700142914775809e08123b9c0052265018e02a806280bf015402f406580aa0192030c05500c1019e02a8066811301c4044424780ea091a0a7c073029d054e0398152873701641cd439980b20e62042c07101090fa603b83e8872f01641cb439f80b20e7a10dc0570435085e02b82168433015c10c43e780ee0f9a043c071010d092e03a824a852b194c14a476d8f661e8a3adc7b30eb51c963d987248e8f1eec3a347618f561d82376c7ab0dd91d8e3db93468ebb1edc3c8473b8f6e1cea3aac77f0ef91d2e3bf876c8e931dfc3ae47438efe1d5239fc77f0e951cf63ce878c8e6b1e743a446bb8f7e1aea397c7bf0f0d1cae39587988e5b1cac3c247298e561cba390c7750f2d1c463ba87828e1f1e543b947098f2a1d8a37ec7950df91ad63dc86b48e0b1ee439646ff8f721bfa318c7a90c611bde3d386308de31e9431846bb8f3e18c200ac6bb00291ad635a80148623030c02a83108ddf015c8d946e58a2645da0a6c18d02991b8e5d6929a8dc31a448c7468d8ca61a3236fc0d72275028603c80a0813b01e404e45878caa161a1f8c07f07e1093603e824c84a301f412846af8d221aba356c6910d591ac634886b088ff195c23f44fb8d2613ea27ec69309f913fe34984fe89f31a4c27c409b80f2026a2c2c6550b09163632a858c8b1319542c4458b8caa162a242c6570909120632b848088fb195c23e44838cae120a344c6530d111a2e329868a82bf01ec0af415d80f605720b1c07b02c514063498500801f0f64007425380fa094a36ec00523851b5633891688da70d441d346cb808a44da35bc0051bdd1ace0028dea8d0f00146f34609800a378a302c0051bbd18060028dda899700146e74433800a372a1fbc0051b8d0fd60028dc287e700146df43e5800a36da1efc0051b650f760028dba873b00146eb435b88361a7a189c57306b50c46968805e829b01cc06e816902990bae2fa869e852b132c3398686852309ec063832d053109662af914282cb151c2a4845909fd003e10780090d22003c8d541518a3e2b2a007c00923ba1a5c31a863d0d2205440d38321048a059496f91c9030a0a8c08d8e310252043c34592b904b2003c73342598d2625ac46585d912d90596122800923ba09640b28697030a046c71892b484b300240d380d1242d0926395874282cb00240a881651df109160a8805c842b1edc37741658bce4c9c8c94151a5d200220a5c025043d050e03880c104be00e404240b1804e0e3a04cc07b034a4d1202ec0051ba500261078008805b0384015400980124b540168e7125c6297c737841f068e017404c92d5241a39a472c818f14be39bc02c8e610502398c06380b10dc21eac39a86dd0f6e1bdc196833d000a36ec0a181e10442163c0dc812907320e7c2558e728287398c96a8e610d2a39741378257046e264202ec02d00124b5499392e2805b0174795805d048a00b202ec02d024201741778143005a002496a80050d261a546e7814b02a2276c604828d1526374c977826e82a300148a0414b80120ce40a8801b25aa052c06580790d2a05440f0826f24090546167821e829700146e786930d221a54138912d0521050e0168009264e048496a80050d261a446f7912d0285051610f8021017102ae0cd80b8814700a41c7405d801200b400292d524c100b600492d5241a001434a80a300ba375c7a38f111df600b47a885e701a602ac0368043008a0104922826f23fa38c447440ab9ea23c440028dd70c8a18f434a83cf0c5216ac7a2861f1b4100b67888e8f018e06340028dd725aa18043488a5f005a3d1402c834701621b843d587350c36163c1cc83b5233a3d0202ec0a3067a002496a80050d221a5402e8de31e3a3a6c7828311065a0bbc60b8c11062602ac7bf85ff0c52304a055c0410d22085430b405d81460cf400480ab0296034c02e82ef049214ac00480a3067a02ac0a5805d05de09240a280ab05de092406992d50d2e18d43228695225e16140a8826f248e49320a8c1e10415051696a83dd25aa1a5413882ef0c6a191431e912f042a16ac2c2814502ca1a541388f271d4e47f498f414583c2082202ec0d3067a4b543008ef51e163a0c1968145079e01747418697030a18147034145a5aa3bd4741832d028a3c2406384230326483434986911e02016405886dd0f6e1bdc17583ea828b1a4c34884e90289052e00480a3067a02ac0c992d50c0248343488a5f01a6185c30d861d0b1e052c0a882ef042a092634b86930d2a010c0209245008e38c420e892312560f8448e421581a61a4c348806d086e0faa0a8cef51d061b9478080c700b20d1c05886dd0dc21edc3d587190e6a4be41cc823707620cac757414b8d22185c30e80d314be064c19e92d50c0248341ee808100f202e408583e509d239147518f6f260e0cb406380590d6e4852055d2d5000a1a4c3488dcb1b9e36fc1fa82ef042a0cb452f8c111812185c6ef83e1180610b420b8c01076a376a051c00925aa001431a86450c7a1a5405193270156375c7a38efb1ea2179c0a88f450b56) (ReplayFast.packedGroup 6 0x3042547c513180a216e25285508b3b2bd417f8a8b060224643388ea30c6618f4287869f0be62a82237c6730cde1964077885b15e62a3c548859d08de0c0417c8919180e304c07e8603180a30ec5c88c0a98773a9c28f874d1863358c3524b9190b62bcc547859d08de0be4550cc1305fe2a2c18089190c6618f4287869f0bee1aee2db8c0c88df16743378af3151e2a4442d80ef0cea19cc32c86330c7a2bf45708b0915ea0c2c30182fb05fa1a9c53588f30f8203f43a78afb1d4e112c580846f0a1e1a7c2fc85f715f20d94581459d8cde2bcc5478a9101de19d433986330c7a167457e8ae115ea0c2c17d82fd14d623cc2f980fd0d3e2bec2878b91160116763378af3151e2a4442d80ef0cea19cc32c86330c7a0c0417f82f912322a2c5cf8c0701fa17cc1588c050d3e112c284850f1812302c28d8ea7094a1d346b187570d761a942ce848a9523305c17c8b0c951f2bcc07786750ce619bc1738c3b038e03f419d833f064a02d40d58c310d1e138c22382a3151e2a447648eaf161a0bfc5504ec996020bfc54a4a9195220bfc57e4a8f95f60bfc5474c3b85ce2bcc07786730cde3b24180892112622d8c4928eaf123f30ec48f4b6385ce2d8a764c2e715e603bc339866f161a2bf47618afb1d5e2d8c5804ec385ce30ea579c85b1d860b9c5798c3b89b61a3a579c85b1d860b9c17982f701de19d4339866f15e6243447e88f111f60c345c8890116c713843474af390b63b0c17382f505e603bc33a86730cde071c19d833f060a0c940d58c3118760a8c7688b6315ca2bcc5c88ae696c719bc33982f305ea0c145b18c3b94ee29cc5388b9115052d8e18286750ce619bc33882a30c32089461d8b630b8626b261dced11d9230ea768cb7b1d9b170c4d84ec997222e6c2e189bc98772d5c5a58b531356147c61d4ec385ea0bcc17b82f101de19d4339866f0c6618f45368ae311ea2c9458a830d01fa2c4c5c88b190a1e3afe34f85f30bee2c842db8b1a9d73247c17e8c049d6712948bf4eaf9722129428f8ea7060a1d3c19d8779035a154a753c44b094a11b261dc2130c0642fa5c8c44b1875216e33a86730cde19c45c8885a9d37129428f928d0aa6315e3aa87c497230bcc17b82f101de2c745c88b5f120a2bac17381c701fa0c3419d8b4f08960c940d58c3116ee30ee252928d08da1d463a887c298631384287856690b719c4582830105f224a460782e710b619c43398c450cde31b40778659038e03f419d8c3b060a112c23687530e9a1cd46b18c310d51216e338885b09463a6c5828c5706020be44948c0f038e143c1738e729d4719d43378b0506020be44948c0f1d3f071c1738c4da3560cea618c673188a19bc63686330c7a190428c85210a3e313462b850309f613e434f8c9d07b2159c26e8409184a30c41af83fc9d373a7c63584b3095a30ec62284c51d353a7e2518673188a129461d8e9f01fa3a6a74fc64108fe144c74dcb05060224a274bc50b0d3d3a4e285847c9d1f19d43444e8b88b213ea743c0e102b93a0e32585849cff114c23e4e7b85ce1a2a73bc351075139d632091689ce7159c19f894706750e4671d8400870f0e1c00e83909ce3033c04e4e6f809a1034736c34b071139a6282845308fd399e2258e638e9e11aa730c6550d3d397e22984829cbb0dec242434d8c96161c2c28053069a0e2272cc45108fd395e1c0858a9ca712a48c54e4b839e0cea722c5730b0938ee39787449c6f1d3c718c51f1c5b1de42a84e2986f64582712c5750055387e3d786849c37141c32a82ea9c2f05640154e138aea15cc01541cd88a613e20dfc1cd037e02e2707c0fd08fd2166151833c905f20bc17988589c171cd43b54e0783c609426fbc07700ea37da701c7691bff1ec43424dfb887a02e26fbc56d0bd937be22684f09bd7015c39c923f238a490c00582169bcf01dc21187629bc70064102408d8a2a023405c80790309377e28384fe9bb70d241e483a69baf013404d4dd3809e082a4c2c0d71309373e11d8dcb868e0ef46e3c3991b8701bc0314dbf833e48a26ddc16f010936de32a820a9b6700d4062823b0786018a6d0c0c107f600ec0444d978a1e06226c8c035076e0e6403780609b0b010404d4d818c4a18526bcc1a101ce05726abc5f90839333633c86ae9197021446581b4998f0cb40c7831099671164281852f09f13276070819902e60572639c34918df126c1d34c678ac21a7a62ec03300c531662d085a50ca1313e2888c338cae1a7a5fec079030d2f9e289869e86ab0d541a98650977b01d414091e0976f473410b4bad883205f404d4ba7869e0e223dfc26b0f7d2b463b6876909d52b2e22684ea953712541d34a5f8cf214d43584a4580c228fe96580869323189c34f49858abe075a4b5c1ab063925a62f98272928f06ac9a24939835602e2495c343072d247606f811691d7014c1c448e9836a021c465d26b0df1230616e82d70ca122de8888429221d229635586189143144423f489f805e017a44ec029041521f6067817f0832026a434c34907112176329869e90871d8c8ec47e388d203ca3eec349075d1f66136869e8f7f106c04e47bb8cf21ab23a4c7490ded1ee620c869e8f6f0c9c18e47a5810a1e9436b47b3a3ae019a361c18d02d200c418846318d8618c23d5c0cf082e02723d4c34907190d3e1a7834d0ca1)) (q (ReplayFast.packedGroup 6 0x3e82835c233047641aa8d6c5090d3d3e667cc8233208d46ae8bd846aa35308bc1159086a33317dc2c6518f8ae216c23a4c6690e92461a8c5c44b230e15443ab8776a2ef09e43ca46bd8d7a085a8b0c5090311454e1a183b3072d45460ed9141850e085a89dc51308f944e61a583eea26f03740b6814ea26719ec357512f84fa0304921512d89e6465a895c1eb043d0fa61f4860b0e421d02888c3590ca1443e059834b00a200aa85fc4f522b1086e13f821aa0cf0be4584506585f22bba82ec1851b2e03848cb50418e7a1daa81fc611206b19dc3565033875e0f5a80dc67522d1403626b8726a00319ec18b86b09f0f06749a7462d8a3a3e1c317862d0bd21e243524f878a3a18ac7bd4f85830a060c024809c9eff15c42c24e6d8b0e16140298e6c9ef714742754f778bf2025c1384f7386e20dfc01540b1803202c2050c04d01413dbe7d990a3076e42923f9c5d90b7e1fca7a5c4db0d153cce03c807b038e06025dbcbb700c51ffe7a58f330ffd1b8633b86e09ed7097c80d4f678a1206127b2c07f00f6142427e4f618ce21a227aec4c71e0d3d2e17a8f4a9eb3074c19f4f558dee1d0c2354f518bde1a7a7a7d03f206605ac7f44f278a063c9a7a5c2f30ff53d1e03c801700fa008410582729e8b134423e4f4180f201f41518efe9e7b1a741384f3980f201ec28980fd030d3c9603c807b1e493cce17f88109e63142c25f8e589e5740ec0b58fe09e4f01fc03d853109f93c9628781cf03093c8617982ff0ffd3c761f084ea9e33130c788c67322d1214e03f807b0a0a3c423e8c8530fa1213642688669e2b15b412083e10bd93c4622984fe9e1f005c01082049e1701e400b807d00424534784cdb704e53bfe2f982709b97107c6e54efb84e63be600b8021041521ee03f807b08b214ec28048558ba6172c3fa483d907a3be4820816d201920f677d905c811b023441e82f710a70bcc3e6484180fe01ec41fc45909fd206e01782ed80c24b2c3be408d907a007c05b81171e0a2154429883f10a6007c05b8f05022e131441e807900f60c740e3808d1082061428482f3103e206c4158827096620cc03f807d00f60f8486882ed20d120fe41f8875838e0cea41fc87b098a01f403d8841107e43141769064908301e403d850f0392061241fc841096621bc183883e908321d4183884090f701f403d906721920bbc871485580f201ec091811d0301214e00f80b71e0a045c41e8853038e048c78382f110f5214e00f80b71e0a045c03c807b03020474783884d85e620ea41ec01f016e045c77f87d11e0a3c2408e883d1e0e219a41eceff0fa2007c05b8f09023203bc08b84c5109a20f403c807b0cc20614284850f10a6215422684b323153c2677f87d100f201ec0c081c7108f211c17c88109e0f19cc3454f0580f201ec08f812503013c0633984cf0d153bfe18088109df740d40b790009df305a40b58fea9deb05b48084ef183d20882776c04d013928665128a1906c228120f7c1ef03e21942775c1e104413b9e2a48ee3816a111276fc0d908893b4e1f891470a0e3a2a768c07708421d8a764c285032e490a75fc49906a60eba757c1a302b9035606a8ea7833a02e2751c0d5033e02e23dec7bd0f5915fe2b6857e8e2f1cac38b47e3807a1f8a306c5e70c193a7e28481869d3711a425c46eb878211a403086eb01e5106e20d809d0be61112626c69f083639c261dc05300552e462bb8af38cfe1942047c2a10bf2023c1384aa1884e165c1cc49258342039c08b492189220eb2315c74b0f8a1dac39e85ff0bd218ac352491f819a027235dc515012e06222cec59d0cb319644dd85cf170d19662ec85cb136516765cc89b90ba62e12237c66f0cea11bc2ce82f105ee0bcc35d891f0cb2249474f89008cb30bcc17b82f10cea19cc33886590c822c7458a88f515c62c64287830d056a13840e4856708fe1464589917d08962c7c3e0856f0f41247e33786750b3a0bc417b82f305ea1aec33986710c6618f448f8b1d162a23d45718a6d0a3e0c3494687c50eaa3afc289885b1625247e17a82f305ee0b9c48f892111b1247e17382f705e63a7c482891f067e2bcc19c491f854624242e188c28d772c9474f890c8b3b19d4337859d15420c0448f86bb1d3e24c2550c66f0cea16744928b0d0d762c02492c2e703a6313248fc59d0cea19bc1808e9f16c6249246dc947067d1aee2ce82e70cea19bc35d830105fe247c46d8921838e313248fc6bb0602167417386711d4619d4339866f1d3e2484550833f067206b41828e9b123d2a8648782a3125a2314112860304262a4630c90ac8d77167417386711d4619d4339866f15fa1aec54888f3060629ac5c88aa106712e46479830314d62a8419f8af383820c92550c2a31612170c4d14a918a3e071c19d8305251a1f143aa8aa08d7711bc2ce82e70ce23a8c33a866f0c6618f434f86bb14d60c0c47981c706762a3e4cf81828b3b19c475186750ce619bc319863d1522167417d82fd05f229ac4798afd15c20c2c5478b010a3e4a343e287550d761a7c550c51310b62bea547c59d05f20bf447982fb14d619c475186330c7a143c34f86bb8be617dc58485b7160516763378a9115ea1aec2ce8c0a8d770bfc5458301123219cc60386711d461964319863d0a3e2a8435287c50eaa2a3c34f85f30bee1aec6094aa18c0e) (q (ReplayFast.packedGroup 6 0xbf45884f7b9ef60fc2984c5fb0c514c1e33d86b0a2ff147c8bf53059b1a12946b5530386ca4572980c67d0b554a9e9538b96a5fb0d441f852fb8952257a3e7c30105e61f3a3e5c7cb05ee203a97cc511080a11f422a8453228d4b762ee85c514992ef65de830125b94bde17b88f6a5eb03e401552f38a4213aa016c07f08fa11fc1a5802c9b774bcc6dd4dff8cb637fa979c2f905e63002978c2f3182538b60e78bac8ecf1d9c71652eb81a601b2974c2f116094b9e58082f116314b961798c14982f0bcc60b52e385f20bcc6044c5585e6315296fcaff05e22c5a96bc1c706794b460a08184a59b10bc05c52c98cce0c2c35352b9837602e295ac359228d23fe17b88fe8f031d0c3c0529fa28e3dee1ac929e83e307c40f185869c07196c2598e031ef54ace48282fd16394abe325863f09414ab61bc8f7e82c306840b052a786162bb2951c35d1efd4a862eb8b34a53f0d2c2c2529581ae111a4a0c30105f2250293bd29524ed4a761738688a537198c30186a4a52f036415752678ce216aa82ed05d24cd4a5618082f912854a4e2ff86071a2d4a2628e851f1a5d4a1e25684b719b93dee2268f7aa50b117432852838a42358293fc053041549ee2719168a4f30074105512f854209d257dcafb05e60be46024afb95f60bc45894ddb85e22c323dec7bd0d0934768978dda9a2b345468e4e538cbe394a93bc90d05fa2c92939c2030b1549be7288e430d463952936c76d0f1549a625884b31a21373e48c8dcea4cf241c932c2fd163d48761e685aea41b0bcc62351f196120bdc4844cf5896212cc2528cf4a34706640eb512f86024aba48cc2f906020bcc48c505d85f20c0449f4f4596060bdc4814dcf9e02373a784c4b3094a2d92780c2fd05e223ca764c2e91e6937de25884b31671376e58382f7120d373e47a82f715e936ee58782f115ed2ef647b82f715ed0fa621183e8975b143c82e4985883e373a465c0bf119522260c98bbc910f031c906487d8d323c2242fc071225d215e02b8ec881e7030c0da408981ba03ca01cc03901111ad602b86b4908b0ef48f8462d8bfe18b220dc0cf083520d601b8dba8f0f0a043c34785818e1e121f6c42307d91e0e14187828eff00bc3bf48318a163d12416c1a524391bce01b86f290530c2c8be4819833e26123dfc0cf0f7d202e0658bac8efb02f43be4807819a468a401c69302c6009c0b0914703460022076c1a501d91ff61738f008ff3012443e47e98b3e1af23efc25100520fc23edc4911bb51e3e07e84828e7f0be4179884487ff10041ff82f310bd13c60e9856687ff0bcc17f83ff0bee1ff21ffc2f309e201dc03880750fb617b43c7873f07fd1f6e2b688568e971a248b485ad0b560b2c2488ddb0f361622278c4f10bee17d43ed44f189e2221c2fc82ff100d13c6278874b0fbe17c417f880a8fbf1d2c3edc2ff10051d2e2f985f9111113c617f84f10bf2173c3f444f18b9e1f6a200c4010fbe20d2200c69d00e601dc03885f10bde20c440c882d1bee1e3c39f874b08020d741b08365102e20743fc882924ca2094278911508922084260847ca4cb1a7441885ef105a37dc3c7873f00ee01c42f8881908020d8440b8365103a0d743c587b108a611f425184d7098220e48fe88208ff301cc03b835d06ca2074268847d0892114c27888248fbf1f7c93287f90bee173c416526585ea203a899c3172265498601280190415497e0f08222a4bb031435e52578062331a92ac3430735494e48e813e9b8f095c14846bd9b8e1af2928c1ab0d56151a10dc1df0435418633c84590a76128275cc04f020524de75c82f105ee24da802c30106062a0277ad0051dea4182926c50b08fd44b62e6912ca497345468d85fd1a41345630185ff1a29492633f85710b55490692085bf0bb2283a920ca150b8634624a4cb3119c203c44a4523da25a34442ec8a0ca25b176c2eb8a5294070d941b18a028f4b00bc3d240ed81da44b26c2c0c91b0908260f18208a477114c27d52398ca20d3c91bc579005548d65c3923385e6318a917c349074d1e9605e87a4a45b143c8ec51418b3e4502915c515031148360b7920c8d8b1b143525225810e059c757522189ce151290ec4f502bd486e102858aa4331584730500582de05a480252178816026a908c4052252483e7348388a41b097c042429b85f60a6a884c363094e4422905c3c31ea51bce0b786f28d6b01d40ef86b48de702fc04340f3806e05b407946ed8dda1bca902c6250b5d480e28883811d06120a044c25f011147fe02e869ea3fb197c34251fb8d8e017a8fac6870d3d3f561dc83bf1fa947c61e183c5221147be1de8f6907823d4a8f3c1df0f29478613f9256a3bf19fc17451d98be61a7a7ebcfd71fb1090e12184329faf0ed47eb44c78ce6131c8b4505f8ae2161a3c6c0730f1916ce6f386c68b5f16cc31f85aea007431c12d90d49f3b3e7482f816d201d3e760b7816920053e5632d86a49f270d1c1f34f8d8a0a1a7a7c5cf8b1f2a3e240b58f929f173e2c7c6816d1f393e2e0b781691f1547562f883f09b8f004c0038dc6a3a719bc34451c38bde16128dfc03500c20da61b491bd8e0a1b228c3c44b230d46e6151833ea36f17dc8a642e38cea0b8c3444d91868636428d9d317053546c63379168986315442fd8c310eed46be3548fa18f461f127cfcf9f0462) (ReplayFast.packedGroup 6 0x42a48778fc90182166c0178984a84f10ec05c468182aa03d40dd818088bb1a0422e82b90ca150962899117005603e423f540fa81e0bc417c89a2a81f503c4d24d3998560bcc59c4d278b8a269a59dcb3b14ce349c2e48da8967734e417c8b3b0bba26f26a3c189030e06ec8cb4cbb9376327e17c89fe9903320417c8df696af2d5c6214beb9f921e948144ba586120c2c5d24bd397d62f4a640cc811916327c2588cba9903351c25a84b3190134e666b8ccb0b8a3232698cd310a4234e2a11d09923523f02a10c2bb069d4b9697282f905e22c2a972d2e516452ece602830d1765507e1858309175d2d5e1798b56982f305c592541d8a1e2172a0dc0e301ca19425edc65b17b5506697885d9281d07160e2806ca573071495c540ba81642641198fc0a82f061409881869aaf14546ab53dba32e06029dfc67527b52c6628484f8962f0bcc62d4b1396322c3c58b8b11162614749df4bad837e02e40458baca82b0c244d1541385e631d2a08c2f313cd503e17989d0a81b0be44e0540b846208ec7d954098a1e1a7aa03c08b054209c2a02c4090d3d500e0e48566a80319f42d653ff816a0c8a9fec34907554fee2b685e8a7f317442e985cb14253566226844b1ab1336e1b28cda8a6b14d481f53f789c21b529fac7c3259115fe2bf92c697b719943338bda9483175452053f38ce24c9a66dc36319b54fc6226844f1a6d4fbe289847ea7db12b469953eb854e0cfa9f4c64b08aa4de29f2c67d0ca248de2bb9236a47319f491c47bd8cb61ef26ffd28d1bfe1f0a562c4ad09662b12569d3e515a54f9e15886670ed9387e2268e1ea7cb0bfc5b853e38c2240fc4a38628a7c3173c4ff537f8b72174c5244e1f8cc2387a37bc66d05621bda3c0c2a726fe02e22bfc7810afd4f7e1ed870f0a4d4bce1f092f2932f07e44cb53dd856219b43b65303894a4c0a9b6c51526d92d66173887482a3054417f8b58a7b70b9434441518a3a05429ecc0fd09b611fa9ebc2f919914f5617c8cc0955f0be417f8aaea7a7173c4f553d1823a048c0c153cf86ee4e02820d0410bd14f360148462a7972cc417c8c828987130c8d8532187c20ff2554caa9162d4c7e990931e954f2a9c5894aa5954a0bfc58853c986aa0eba9e3c35d23854f162c2805304094f0e27191b0a23b4474342474b8ae21d2a8e5c5fb0a324ca2399d1cb0e654f062588e3722bd4efe1af84b122f745ec96353bd85ce474a9ddc4e3270d4da628f929aa2434da4317c04d030d13be1f0912109de18bc28c85e90bf64ca29dccf730b09467e029919f07114ede0f085b0a76b0d7c8af53b388b24de29d8c5190aa14ebe2b88588a75b0e8c98053ab8bde417a9d4c5ef0b194e9e22683e109620d7c23583fd274b1cd43a953a3a2c61a129d0ce0b07f94da60c18187019602729a9c01b00520e229a4c10f19e92bce32a857115e5380e1f08e029ddb3bb42e285c714094a1e9a993689ddb338c2ee8a26812714542fa801d01260e0c9c94beb97d612c45e44d479a8e326a6fbcdf716722df42588b549bef3bb46fb84b716513bb659784b51695351e25b8c7c979f2f3c25a8bc29a0f02cc2234cf59a0e33d49438eec9a0f351c9a48d069a8f34c46a384af19bd4d2625484b519d935961d385ae9a0f341c2538d649ddb34dc2558ce88ecf0f849a446a58a3a1a92372c51301fa1b94776818689db13b428d876694d30bec53445eb8ade17f42f5539f94e60bec58a4b598a3e14745ac462b87c218aa9cec2fb16414e6e0ce8182a7334e642eb85d9134d4e664dc85dd166d4e5e2ec85c717192ff603d8bfca72b0f849c25393a28e10729c8c0cf088d4e3e32a8f50a71b17d42c2538b87024e261a583f08c5b0f84316538785ce1a3a9b9c51326e54e1628d876722294e0e28984a326dd4e0628980fd09b212129bfc1cb06794d5e07e93568d4b0f84352537d8c8211cc8b4537b843a4de61d385b0a55b17d495653778bea0e042c2462b889e148431584eaa6eb452410252f3889e4bca9b9c4db26dd1a36271868ca2ff12948bf53718bea4492990c2f926414dbe07e8484a6db17c442e536b86164a329b4d34d16454d9e33f85790ca14d960fd81f913394d8e290851d1ac94d86289878ea6bf17444f5535d85fe2aaa4cbc1fb132d4016802890aa2230c04888535b8bde3dfa995c67d0ca14c8e26c847ea43719fc91c47898bde486a352d3230f121a9298fd32b14f923d62258d5a91bb237498f88f491bb0be418088dc91cb0c0447248e78602239a9accb1d05f629ea9abc1c703114d4e17c9352a6ab014c1c646a58c0e198c3524e1f85621e8470f535385fe2ac2554c2ff15514d3617d8a80a6932c5c17d8a7495674d2417c82ff15654d2654182fb16494d1e218934aa6831c4439c533d8036087a94ec67125394ce62d78579043d4cde28f86a492070c0c4814e258b1a161c1c18e24a66b1d54998c51f0aa14cbe58785dd13494cb617c8902a6570bec58f53298cde1ab246ec2ff11b923d646c82fb11e94c9e26e9168a2230bfc476435786ae4442992c4a90966357a90dc029003a486a991c56f0c0e17a2154c0d905514c7e17e931e954f0bfc55348e585fe2392990c2ff15594c7e1818a6ca4370d641a5921aa637012c04d531380964c3a988c2fd06022c62987c0cf01354c2e17c893c992b0be464a48f991f2)))) (q (q (ReplayFast.packedGroup 6 0x358ca2b830905e6462453b851d14e91d9e8c187af0ece50ea381c7750e064a1a552d1d1286d1d9e588931f154a0bfc3b34b118e8e300c3a382f307fa2c42601c3fd18053dae33e92848f131e243ba92869acb43047b590829567432486b825b2051090e8ce8242952b01fc54a47898eea1e245594adb80121a1c8e794168f131e243ba81550bde1954381935b20be15c48cf83730706378c9e282050042078456d919d1aca17ec81184e526f20e9c8ef9428a047447418280090cfa48e424c85b095b7467c202935a8e072b6c3ba82fb0e052b6e56d944d289d405680a90c320460974844501f8eea2aca80ad01504ae097c80f5015a02a096c84242438996002412183f4a8b306140978186a87750ec545545785f229aaa2ac2f3180d4ece1f885731cd90fa61a385e70b3e0fa2997c2f905e20bec5354c098c824eca3c4c789251e3022381d32f0e051e263ba91d1251e19543c48009132150062ee85c514b93596a008d64a5831a7c960818482cb059427e54538eea32028cfc5ef233d4a3e2898515251e17bc737919fa6b6467c82f4a6985f229a20e2c04703894aae77684b3096a34142e38a0aa51f143c28a871a8f6b17bc2c3477582aa17bc32a87b50a1e073ca04818503121dd494788588f6b05542f787b525560a8c0bf82712887080412952ab8bde144c0e387748f131e248a341d5a392075412d84328eeb195434f8645162e1dd42c547b582aa17bc32a87b525561a7ca2182a323d1510e0e38775830a0624a288774a557071c95553c58c9a07949e252aba5560a8c19e91b90a2a0b8485c8324a613068c8cb52ab8a2a1ed42f792ab01f60814014857507121612955c5090a2a1ed40aa81811bc6465c85cc0b50881378e0128de29fb742e47ed822f21b51a9e32d91830f5a358c98486a6a2eb014c2c247b582aa17bc32a87b50d3e19142c581c7162f06140c4807b28a20384947805100122a561a5802a900f201c61084b51871201e25994428fb30bfc54a47b58f6a17bc82f861a8f6b14542f786290e370364220429d96e20bcc629417f854609d20aac155233617bc32a817f0a261a7c3228693053a162c72b804d269600243da81cf0fb2073c1fa85130662132c121871b28a245d23dac1550caa17bc0bf85130d3e1a4c322829d1cae4d2c004919b0f6a0ccc02e47b582aa19542f785130d3e0024322858b009a395c3da87d9a372201c04e47b582aa19542f785130d3e466c00486451cae0fd419884cb0f6a090a14ec1550caa17bc0bf85130d3e466c3ec81cf053a2c5c0aa86550bde144c34f86450c7a191c198920701fa17bc2418f3106ea4de4737c61b0c512c5e19f91c704891f660aa86550bde05fc289869f2336017414e833322ea012c323851302ee5144241820507021ed214ec6550bde144c34f91c7001105fe0aa85ef02fe0a7428a93a9009a50b238dc2a304a609ba14ec5ef2336195434f864500ba0fd42c58e6f00120cc419984cb053a04740c14243a392090a14ece6f0012473ca28915b012e0944121417f8bde19540bf850f28120a74322858482ff012c0bf829d0a2a0e2401487b504090a763ec87aa82ff466c2f78655053a05fc0bb869f27a2017214ec15523360a7428a87b5182d1ad658b8b7c853b4b6c02583270bde187432a869f0d26180402e843307ca00f4955820504aa025c151934b099600243048277240e0ccc1a283f70306487c8e7829d01b61ad438d52aba55651460148025239e376e99f8008982f012c7384bcf982e0be46ed478fa22e1e3a5e1cbcf096e2f0aa19cfc921ae08bc85453f182560b7a8d6d40900ba04ac34351918d265022722c17502ee04fa604c693271d202632a8d408e07303c2e28c0082ab3914025870302aa17bc10285750b091e0e63c830717fd1c0e0aa935b233617bc32a8255012e3024a19850f28121914349858b07de099c13491910c12002421984cb0d6e0c7c40482770752179c15f83f70c0a077c3c18703048d39160aa93a8982314246084d418d2646b2608c46102b20fc427f48f5a7e223d46a04c0982aa17bc7224c0582ae13ea589cb1305e630146008c0b181230449d38c0297872f045e184b31791513e56d8992a89b171c55e542b82fe05f409f4155809a01e42f7942b20be513428787ab011608043ec8375005602e40df80f902a91f6673780790caa022c3ec91f300115136a1987aaa83f19fca1a8650977f507c5df47b5811611022aac7b50eaa1552a25c30917414cbe179932ea893179c1f454479a36171c50b543185ea279a8d4c9cf13d20c1c50049bfa86226fc4e0422984523eac8d4907aa88b114c58c5443896e306aa20cb4b05e630e2a1fc0b506412b6e56d85dd287d50aea1587aaa87f17144cd4adb95b617244ce543d957212cc55a543b85e629b2a1ac2b728691eae02687aaa8732b0456a84b115912a561798a94a323464434f543780121a7aa11c459163108a61149422a85f150c229942ea86b0ae4015543186160c344e8542b8caa17bca158269286250ce0458097088150c6a0491910c51447632d911ca85f150c28484ff02ae1522362c65b0d892efe60a830d177d4a26122869e9ab7147c6ad4d31a51234c20aac155030550b61c485730b0d50ae0268097285508a611a82291f6550ae2f786550b0e19142b98be7071150a681490d721ea) (q (ReplayFast.packedGroup 6 0x3662a38c04526e951bea378d9d0b86366aa37c5bd0b9e3692a36c5d51b39517e019945ea8d708ec0335469806601820dbc1b70dfa1c7a168c22504420b440f55467805e0212a32c2e101194e262029388a8c7142c6195461a62e0a62a2fc23500bd517606c8442a8b70f1c9175459868e107c1cc5457805e0182a29c0b508853cc6798850b09aa04fc2b3847f05c206a4a27c0eb022d0e2e00c838a953b0bcc54e5445a4261e121c5c027071550860148027284150fe022820b040a50ee2fb858483d307a410f54379b1235242598d9aa8670d441d7515181b214aa385c59922a21c2c39685de9bd737ac1cc800d00261e52a17c5f304dd50b606291b300c550a630885aa841b014c1065417a6f237fe10e82048aef12b46ff43a58aee0e942d853e38d26142442e53d98a4e053c8f58770a74b445c23e538383820c5419b536f8b520f5a997c53b28450ff625283fd274a45728eec4a923b94c7e2749062a4bb09e492e52f5833201ec9144015868a00fc00a51db833a476a187c055061d2f0e01880dd02d2030c0a78bc300c1454e2129152a56b034c49c52a5883e0d1c1cb528f81ba06340a74a4587820fec52252898a9e0644079528781ce20b2375c0310dd54a161ea80d30ab6110291dc505247549360628062a4730dec2fb8f7e8aab15548fe4799884e076c3cc4e0f8a26383a90dc51301fa4c8a902c3f109f147fe1bd91c2a3eb0ad418382c0a3bf17cc1518628a3bb460c73387aea3a317bc8e7c37b1efd46b60f78252a33f16a41104887806e221a6abc0971aad450628993d89e031a449c74e578bea395a060c2f91e0100e60608038906b02fc41a452f8a0614ba1c1c5f7070539fe2828e7ea18319d417290c08f2f0a243cb474b8ce21d2a3ccc59f0f3245028c8c05f000e085a8c4c43107e145f6022918085430a8405c512f8aee0e9a864c5ef21874f8c37050c189c21a2a844c0510711421634891d8a10713549265029a0463a8e358833b1d460ce2811c3190171407e26a84f08aa706c42a94fd78a3a45f279cc08b225d385e03c807f0839356e03d807f09fd335e4228fd68193032404e4c038ae60dd42c24beba85a16325e9d1dd00112f0e8f586c88b4f169c3284789839e365a3bac1ab06410b1e33f85b0838b2f0c5e94155838a0554163877507021e2410082031aae01fc28991c30c9615cc97a84828f1f114c22b91968eeb07140aa87750f1208041638f390406144c3c74775858e144c0e281550bde19541ba877528121a4c58b92a515b70fbc0044775838a0b1c79c85ef02aa144c1ba8383070a00ac07c879d03110e0e2ba82010b0d07c60f88252858f07140aa85ef0706417c1008b1107064d6c1638373038a055432a87750a2a264458b92a500111dd603f85ef20be0804101802b0d024cea163c3830ae217bc736935b038a417c10183890692008c1a6915b04021dd40aa865517d6300c12982710d9647fc81182c719ea2b6a5f5c3830bde4d6c0e2905f04060e241a48023069a456c10081550caa1a5c58892050f360b6490d42c785d219fc90d82c70b612c4e15c91968d6b4d8c6ad86b48f071e0c66b46e5833a06021c1c1c504aa05542f786e50a2a2fac1c182030402407c138807d1de240a46ab843109ca33d458991c30ae6385c95a50298dca10c42f786e5233a2fac28a86552051407e37285150bde195480f81c502aa1b941c18beb0a2a17bc32a908303922c5ca0450838d961454814c4e519ea47d2678cc1f165b0bcc59643838a2a17bc32a82750f120a941c1806d0486009434f8693162e01740978d4697d71b9467881c5040205542f78beb1621407e2c2864513212fae3ba86e519e219542f786cb0a2a2faa678c515038a1dd40aa85ef0caa09d43c482a5070601b45f5d02323fd2c4e0b38187030a5164096943317d51b960aa85ef0caa1b945898c03839250246cb81850d2603d49848b3ba6960022589c155038a1b9480f8b13040217bc32a84e519ea2cec13886cb23e92cee9698b1096271b940aa85ef0caa2c4c0e484c90ace14dc9604b1382aa1dd40e286e5203e080410182550bde059c81485850ae6094c13886cb1dd6408c087831f18062c4c4208c1100552c4e59d8cf1162540a60aa81c50dca17bc80f82010caa1604736825304e21b2c9445023821e0ba2372c50f038a05542f7902304022c4437281c4a04707140aa901f8bde090c2ba87b499e30be4178830b15c1300e81290a11f8e08cc3d24b1184a609c23c4c5ef04e6162c2ba82528dcb0a94220424384a609ca0e2c775250e1b9412184a3251e05542f786550f1250240e286471d252a9e2e38c848f13090c3ba932f0f112a961788a6a8f1336ec25a8aa68e07171c678452f8a5e3a2a372c775251e090c37284a319020e049b746e58dca1c0c12184a301fa39a2381d45304851b963ba82430dca4e0c64046e58eea090c947815519021b941c2837500f6128ca128025232e066407e8188838b191c58b847f038a04bc02e42438e0610c432a85ef0e06464412141d5899607541ef4243a69619542f78703251e1dd4a048243001246b4a1f832a848717bc32a94090c8a162c552824328111d9e0d281808e07407c3c487750bde1954381935b20be0d741c083851bc64f14102802127161d9c3498453288a48e4a174767a50e1d9c17d91830f5a) (ReplayFast.packedGroup 6 0x222e2fc87fe8dbf01ec03f85070dbe13f2440c07b00fe141c27e85191bbe11642248853109a1a0c01184310be2059421683a719ea225444585c510fe46ac44048958c961904a14488b912a46ac4544837904e528c4138f3320751f563ea8301104d1f1e03c807b03021f1c41b87cd05fa3ff2431c2fd102920de41b830100f201ec0c094a4906f01e403d818105f20c043e9446d889612a423647c780f201ec0c087c7114620da3e3c84d00f201ec0c085d90f8d21861bd93ae901b203443188611115225e2fa949e9127213444b85cb11253ff640a8f410ff70c0c3fd486180fe01e403e807b010640747fe83e1028e218277acef5206d1e7e03c807b0f3d52967a087c985fe1f22a51c3010fa93a0e1bd8e83106152860598445293f14441c08e1691470c043eb47ef914617643f7549d8a16134472e4969909a20dc2ec87e0916301e403e896890ab08149d547f190aa1fc42ec88b090ab2154426504187c2410427541658d2602dc03f807b02c946ae70b835d235545c63389170a08f08cc11d90468f8f1f8418087c6a93719c493d481185e2204282bc82720770be4439502f8bf24492396c21f0b59179601785e5208a1cb43684eff80f201f477f4f2b9e5640ba803d00720ae05b481d5079846608ec11c9078909b02349df884ca06317d468383791c2d40260b69008a007400c8134f9d9f3a40c2a4bcfe10afa3fb2a1bc5490a0613fa45cc16b0369218e40688b90482218aa01c4590a0138962fa8e24a7bb00a401382ba90bb17cc42e5273889e0f849ee878b0bd149a62898f00a41b17dc7304e7d8bee0e149394d9d84e6033404d4d978aea080472b4d8b8a761eea6b4c6551a6d1df6965877c9abf3d043ff4d4f9a9a07e45154d4980a622741c64d3784d2081a681c2f3175d33be061806098d7478c3af4bf38caa195c6a18a2303f22d2a037c06f25492e3e20580cf088528d60e7856683b7076c13c82168de749ac3794a298a9a11124b8c40d071d255e1eb88bd819e105c6eb42c38caa194c161897a916719543298b8701e225ea457cb5b05f232920e1c69b038614dc2b348998ca6195c6748b3901e225321f4ce951d4a3a0473e83e91d31210632986571bee1954a1c81fb1a9a49a46c647eb8d36195432b8699002e008c03c80b310820e349c984408c63011c3d444678caa195c3d442c38caa195c4ab84b312e1051625186530cae051423487eb0585051632a8653028a119c3188a37146212d425985cb140e28bc21b8a348c6318c4329920d16c918c632a84b5096617642e98d5f19de10dc6b444678ca6195c161d4971a6d051625187eb028a119c25a82c30fd619543298731113203c42ce89b30c6216e44da48998caa233c2e585b911a618c44684731934e03c446442c381de1a6c5fe82c288cf051432984a30fd626ec07888d50fee0b0e0778466828b128c0a282c28c6318cc31b83a30c7212840d485b1087622620a2c7eb0b7a174c2ea85cf0c6203bc34d86550ca605142ce88bd01e226240868730828b10ec0a28653110b2e3c1798c6a828b18dc31983a30b62043c08681448c6303bc3298b39110a03c44a68467a5721a6c0c4810d019e02e2161c4a30fd603bc32a86530cae0b0c1d884b509620f148968b871b1a3674078897b0392365c8cd8431070e3762161c4a30fd6119c077869b0caa18dc31986530c7222bc5c38d11116603c44bd8a29094206a408782c30b6222640678591a5720622161c6530caa2e1c5f982b11b360894109866b1dc20b0c2c886309453194c32a83a31b36043c1128bf3042644c476e48af89461fac25985c70bb222bc24d84a314520e8c6a44a298d36195432b8d0328062522457c4a301de1a6c32a86370c66195c31c84a1035222bc6818d0b1292043c2d881c90312033c0a248af8c7218cc25184a10352195451488ae9a9319543298657286e10dca3748af8caa18dc3198899017216c44574a29887610e46c54899821e05123f5c6550c66194c32b86390fd622644498d4d0b8e17742ec8ce11a92526c6a548998c66194c32b86390b7a174c2ea85cf1a9e2264674949d1aa11fae32a86330ca6195c31c8a250fd628ac2e585d10b7228a45028a27293b0e8ca4dc4a1293306a4a134d498caa195c67083a31a91525e32a86571a66174c51054958d3618e46adcd5b0a892f9e32b8be683df07bc12854938726459aa48c5f72341523e2fb8274a2df17dc2c3474ba2de1d2c994548d8a220e0423e45418cf21504358548b80aa031413b83daa91307846e95461a8be08d4a304f8d8cae1a4c7c65487a652251c8b7548589aa1212a41c5030a1e057a9d2c5132749032602080c89bb7376c1a58008a8f7014423e5167a2ba112c8b3505b889e3c727ffd47b20b63ffaa40c5f50b1951fe2898482a8fb01f4914547b82de3ffa7fdc16f02d23feaa3cd0df0b364282a39c28504312eee6658c0f061a2eea3f4c4270fd10da601a834507f60da4822c0bd00c5410e8218237045a4262821d087046241ea81ed0230d6140c68188feea017402c7f15039874e007403650379fe640e40b59044a063410c0b59036a01740c40b5903c9fff402c0b48ffea0b705b482d546fa8e651bc5298a650b6e296aa3bca53137607ec4ce547583ea07dc5c35473a8e651d452885bf149951d62dc85cb14b151ce2e385d30bb2))) (q (ReplayFast.packedGroup 6 0xfc42d58e991dd60fec1f442ed806a1fa41fc82ec8023189475282831bf23a4423386530cae0a8c00887e9086232023f4c3f11d320fec2f38cd8802318947528255085a0fc443c8e990316108c1fd80108b67028c23386250c6e18cc15185f304aa1fa42d685ab10f216cc75d92b703c236dc70a804f0efe05bc72345b38316015401a883704ca09a47568ecb0506213476085b300c120de41b810b0f3520de139810b03d11fa6233862500aa195432987e91dd608847788ecb00520764756883707523af42cb888a906f1894765828300ea095421683f110f23b040c585e7084649c23f4c0a308ce189415187e9256e098c41f88830752195432988371117346450785d31a15220e312846701461fa413182a3256e20fc30e842d07e221e40c5865311063d8c7778e271efa08cc1b483fb110216e450f4883910622041198edd1c023b3c7728283068a0feca24488380aa16647008ecf1dca515c14185b2910326d443bc2f313c11fa632a86571d963aa475d8599046629345078a27085a0d9450e40a388ce189432a86370c66195c43b8387078e16ac051822124fe3b2c75e8ea9050e08cc3f440a38caa195c00d80a290fb0a1c119934290f3195415285f326764d3c03c8efa90ef119c2f9825507f210b420b872d04c6206c6fe48738ca63b22438c1450f2f194c32b88710f2e12942568b548f2f21c4329879717e521c632a865310e22fcc2548d8d03f2292a438c6550ca6195c25284ad1a9d211e152884690df2894529886d895228c242acd6d0ba628ca423c01f020a02e241bc8370b32166c7b848379dde165c770482b85f22cc23fac65305d237423cbc4a916f91cc621b81d68dcf1cc4502446790aa119c3738f5307720ef47ad81291bb11b9e23382a310aa1b9c1d886550cae0a942f98387082e1cb4085934e8e5b195432b8273107e4d52395cef11dd609ca373c65305d23cbc79683bd233a3742233c855076218dc31986530546189437382e91e5a119c898801b0e591b9e41588550762195432986250dce09941348827108e3bf475d8dd91ec61b4c11c8f570bce293c2e88a608dcf18944158855076218dc31985f30dce3764233883722611b9e236934510aa0ec408a922f0da60e9c70a8f570e561b9c41f472b88da0a948f946e784c60f143128855076218dc31982a504aa1b9c7b1913125aa16b2373c6330d5e00bc05e807100aa11b49a2818b057e195432b842310da00441ed86e707f24bb4395838708823d6c75d8f3f0ab608e47af87970d461fd2436c289050e4b5476c485587862152431c49502160e9c011934490ab194c15183b510aa0ba4797882b1ba12156236810b2689213620592fc908f209c8cd8dd9078a12547ad483f8052007443e48378b5a014c96a827290570ec4152806d003a005c9a2810d074d209e02684668c1b0a0c3064823904608cc1168faa904741ec11c8fb2903f13848b44815902a3e441188f8e902b08cc11d9016902341ac7cf480da78a081a402c13d0fa91fee067841908811fd652a85bb142d1fce11682331f5d1fc618691ae82cb151c0b280b88faf3e6482382311f2d1f563eb90790faa1f5c83c8fa88fdf0c2ca2547ed97aa310c1838ca08fcf31245ee8307194d1f5e11b8239045a3ec23eac2311f4d1f4e17e82f112351f4664282f916651d463a892c68f9b0344023806c8f93138426785428f8f39b41c3420d871a00a4106455d802e008442a446d88da211c23682f105e62052236cd5f08d91566228932a8a5f0f1c2c244fd8be63d1a236c84d0fe21ffc23685f7016601e403e82af04e111b629784fd08da157495685588dbf185c92445598bee51942b884e70dbe1f1c924861720020c5c785833b10ea156428b47c78bee15c47bf86df09ce02dc03f8023003e008403d83cb0746118c3e3919f2266152c29182d915e51f1e00f802308c619fc2fb807900fa09c4a328571016e01fc12285ad15e6185c16b90011e160cec2ac85448dbf02dc00f8021043e1b7c1d181168dbf16c42d786770c2d157642687f30fea171c45a44fd8aba13f436f884d0bb2005c01082050fe621843f346df89fa225c236888306f64e0440687d68abb17dc2978e83294114be42684fd110617643f344fd909a17742eb87f488db01e400f801700f613f4236852f02063d9c413884d05f20bfc43988051e821fba297c85309fa209c07e94a288db13f4426801f002e14bc236810310a61fba236c52f09fa06b4077807f00f607240bd81c701fa415c7b2883f09fe1464224855d109a22040d688790bb21fb42368e53112111b623682f910dd11b68bc846c8abb207c4118eb3105514be27e852f02f6071c2ae8f21102220522aec07f0be622c477f8ef917a63982297c4fd003e005c08188530fa913f63e388370fa213f4297888b0aba0c043e4455d8ff61f32297c0b701663d0444581d689fb1f4436f884d00fe01ec0e981c90a5e140c27e855d111e1f4c43187cc8fa7005c4298023071e0be4437887710e221b43e98365095203c4829488f80f601fc27f86390d263d4243cc2f910f2071c45147d18fa2222e03c807b1d3d220644084a90966226a440c88f095a22423e8c7d1060225a236fc853109a01fc03d8ddf0a0e112422c84fd0a32220436f888b1c2e10ac1bc8893115246ac45585cb114d22a669a85cb2649) (q (ReplayFast.packedGroup 6 0x3f747fa8ff305de12244ec48a78eba3e2411c8fe125de3fa243ec46d01711bfe0d5887c88c7069c08b41ff85b219441a780eb222e118a051c3cf014507ce0f980d31f1107ce0ee81f30b523fbc2c780bb00660ef411c80631b961b247f880d90dfe3f9c12b81ff2712525a3dbc27704ae1edca3048a3878a1fd606287f4913750dc2a548999fd2481c7f04893831e09ec3b1488380ea0a0492145df8bbe224444181231fd122460958fe88bbf04a42ef4219a39a0862447c27904fe3f9c98a8fe490fb1aac2ad85488bbf043c6f98df1024221f47f582d705ba222c2ef8fee91170d548934883827e0b347f5887d9fbe043c0858ff310fa02cc06c80d31fce3e2409f832d059e0b841728fe3045e27fc4f884ad095e27d488f89ea90fb043c08582bf014e37cc6f8875d1f1204fc16782d305923f8c43e8fef27920d542c783a7078e3fb497f82330d8e47b4a39487d883e488c7f848799fd20b3c7f14837869e30ea295c0d3003614aa2efc425106e3fd21ccc5df073121ce1678fe88bbf4d042ef4717a67a01b2305c79b1fc1091e14182470e2e182a438c2cb1fd1218e03a91e6800708643c891ed000647ea09cc1391fd1211e9c48fec907f13d49a54837883e3fc403f92b4903713d48ab481984a63f92005c59910fa000c0058bb68feb1b1ca3547e99fd21e0e093812b1f120eec7f9475d824e3fa2148c46d0c3e4d147f341b785220cb40c781b68e7309a43d5473181160622396c97d05ee3192356c09905ea0bec57a45b39ffe3d3a233cbbb18da0c1c5fc43ed97ea33141838c6485870b0c5dc830d18190b0e18583091751086e5dd830b06122eaa0fec5a9044907165df878283331424602409985f20bfc1798a8a8023004404c81991b7a048c0088dd10333049c04c81211d11026600882a301320afc3fa811b0546004404c82bf0fea194c17481ad0d36095471f81990312383441a86d7247e18948ce84671e763cb42d983cf1e5e0d0c55041998546194c04c82bf05d238fc00887f504d2466c75a843710e20f5443940998132066400886370c660a8c31281c50b56089409482cf1ba1071624a83cd0586218c3fa4099833206b410d86250c6e18cc0fe8099038a0f3c43c85ab0216089204cc2a3013221ca0e2c6530cae4d240e242c3a24e00748a842bda33e16a401483ae833300440cc8dc5024e3b520ccc19904370a8c00880990fe9066608d81271c7e06b4151811b025207f409381991e6907f634d8567035221e20ccc1ad0d3609544388eb5256e098c0c48e0d1dee05bc41a82c30dae4a0437785bd0435028e036801d07510046151865300220ba404cc10b10f10046008809900f20a940554011802208e474480c3002202641328ef703ba00cc152825500be1b2437f81ff03fa06640518167057a05dc732818d05f20c4215ec2bd1c7d06662be84171e59028e6eb857d1e5902662338011108e195c1518255014604640cc810300a20fb405e877f28ae1b1c04c8eaf0e5a05ac3568e908e5b1ab47354099817a015431280990d5b195411c857d0c1b27dc292c2f9136502660388f3f1ec63a440c7828902d61d8c735842901323d7a1f6c6551c2a08e42be89f704e70bf4467419982ce1dfc08e8e0c8147119c0088055108e18cc15282a304aa028c6f8862500e202f43bf94571caa059c3638239033238bc40c86ad1ca210a41398e2b032a1d8c14491db1c8509ce31988190d5a3abc8d1926f086e285a0ccc16700e205ac7158eaf1c86063c14487631bce10a4726882d1ca1028e2338653054a0a8c12a80a305d2042c2f9801103e609cc152934e814738343bf816702de05b42d98e891cca0664398401181461ce4131883f0caa195c2f980110e5a014c216838e833b02f440d40118caa1ce477c80a30022119c0ce83ed0c4a389c2148dbf1c450fb6233819d014e0a8c00887390146098c41f825510361dfc1fc816707e2189440c83ed1efa10a47bc43ed88460fec7b1419d81461ce4131883f0caa3be4008869b0c720a941f6819d1c3a451c05c8199033e13ea0cec6251c4e098c70285e710f2389c34d86330c7206640ce819f1bea13ec3578e111c461a8c2748d8287db095405e881b01461ce413186551df201541f68e051c2a189403a80351c4e0a0c03086c70ec6062c9a243ed87f2028c39c8263107e004442382a50546095430e83f10fd20fec77e86251ec6179c141802f00e20154030877f0d8e059c386873b0eba1d8c40c82470c1a3d7c009852507d91fa6017807100aa195c78186251efa0a0c030877f0d8e059c3b18eb9031639340eb84370b651ce60518011054a17cc139807d01551b9e02481028b67195432b88991292174c37342ed809a195432b82ec814716cc13482651d5a01e400886250146119c76582830fd23af421387388fd309a41328ead00f21a6c31c87e88b6709a41328ead00f2004434d8639054a0294053862508ce3b2c2d987390fd34d144268dbf01aa066476084f91d8e3adc9998e5a8e733aec3128ecb0c66187475e83431542165c39c87211b7e183c3568ec70d46476c75b45b380f2013420b92b9013500461518011018602f473c92b71bf10fa6028810285db0d2c4b8401180aa18dc31982a304aa18743128467014616cc73c8e911d4a4adc13180351bf220fc740828300223a74176842d079a) (ReplayFast.packedGroup 6 0x3600e83f0800f3abc12891970a121cc2001c0eb01b2000c3ae8f891fce001c7f784951fe6228c00180071fde12547f9875d1f120f143ae8f891fce00347f181390df61dbc00180071fde126c7fa84951fe63f9c0068fe304f21d747c4848701d602ec02a80d71fbe06442a7815303723fc47f48327065a3fac16693ff0d4214a42739156800f3f9c0068fe304f21d747c4822f0006121c06d86c723c647b4003859b042e004c1cd400781b61b1c7f3800d1fc609e400184870eba3e241dd8ff30b36124c0038ff481b71d747c48fe7001a3f8c11780eb01761fa4033400d800637cc6f8810f001a3fbc24c849f22550036001810f1fce03ac05d875d1f120034363945f0c150036001810f1fce121c07580bb0eba3e248f18fe90f061e6c9528fe11fe208d4a2f81df0b1e49544234007884a478c07580bb0eba3e2402a839f001a035c0f987628007036c003811710f2000c7f7859b02923f9c13c875d1f1208bc0018fef01b6001c08b85df01d602ec3f486bc8007224406d8007022e177c15f80eb01761d747c48df31be2035c06c8fdf027e3f9c16782cd05a60b247f18feb279208bc13c818f0b1e000a165c4ad09663262148c42d07e1091e2f38246850f1014221414988da0522125c1eb0441028e06980a283e706447ef41df9dd63f84367921303be3fac16782271fca035c6e38fde83bf3bac7f080bb000e0b2c11387b71fc904e611781390f65054e0c88ed08297156c2a24149800e4d12075c00710f9036e00f800701720a1c06d8ff102a63fdc29580e71fba06340758149003e001c05c80bb02963f8c0f9802510c62062075c1531fee052c2cc8fe281b7054c7fb8149003e001c05c80bb02963f8c0738fdd03e6108c06d8fef0b3e092a06dc0db0d42054c7fb84230292001c0a58fe303e6009c07583af0b1e0a443078793250222c2075c0db0d42054c7fb8423003e001c05c80bb02963f8c02b80e71fba01cc0f9848709363fd40ca84e907b61c3c29640db800e036c7f580eb02260c92075c5a31fde054c7fb842307b2052400f8007017202ec06d8feb02963f8c0738fdd01d607cc01383af0b1e077c44d8ff48b47054c7fb814b1fc6167c2d1415382a6007c00380b901d603a40138df31be2186c30b858f18b23fbc2d187071fe1168e0a4801f000e02e405d814b1fc6039c7ee81f3083e092e125818d050f035c7ef424b8fd237aa0efc073032a496c3c841538292007c00380b90176036c7f5814b1fc6015c0738fdd00e603ac0f98027004a1aac7fa81950e263fc42108ed125521c648e282531fca218c377858f057e185418e861d064e0a9c14f8fe68293007c0a581491fc5036e2d186f504960a1c0738fdd02963f8c07580e9003e00946f98df103be163c62c8fef029220640c981f301b6009c177886302a6107c27391471fe10526003823104663f9c0a48f8883bf009c125828701ce3f7403981f30326052c7f18057003e001c05c85a725521c5406d802504a63f940ef888906061e1a389d14707e2141c27d45a78b4e3fd421284211fde3fc476983ae8b4f169c7f78713083e3fc2389c6150e0f10d41f845a789360eba2d1c24b03e6052c7f18287003e001c05c871f0e0e009406b934501a63f7c7f38f89065a08bc14f861d0c2a163c8f08818850f007c003931c8497007c003931d1fee052c7f1859901ce3f740c9814b1fc6015c0f9802504a63f940ef82ef050e1e1c1258fe904aa179c0938ff11f1214ac431822b1bc63f82295c027003e001c214842707e23fd47f792cd18dd0a1e03981f301b61c4c92c86f525b2054c213842309ce3fbc8ab8ff0829721cc0a541f3850e009410f828703e63fdc144887083e70a1c00f8025000e02e41298fe505023fac11081f311310db62d185a6850f3f8c003888e83c719fc10e85ac815f08bc9264007800e1d747c44007800e030c0cd8fde801718942234007815e14ac7f182330316001c7f7859b077a37ac14281e2800f002c7f880770a563f8c11981a91fea02bc0c5828725fe4c6402f8fed1fc2001c898858f0f2a45dc13f88a8850f01dc2958fe323ae215c0f1c1a71fd5002e2958fe3046602bc0c588b507620f1c7f68067006a1b2436787050e22002c7fb828704fe09e47f28fe703c63602143c52b1fc6015c0c5920900e606847ee400b84660a1c00541e38746163c1e38fed079a3fcc1d892fd07f210ac956825303c6525c2f0932506d922d61a8852b1fc608cc6f98df11cee1b4c8a5858f11563fb401a83c300c61b1c8f691e11fca455c22c91ac9157101497e40af8a563f8c11980b503523fd421284211fde3fc41a880af07620f0c7f684052172462422140af814e06a47fa84251fde02bc3638066815f47b4057852b1fc622ac2c788b1a3c2085c7f281d904a522ae45581a91fe922ae28c84211fe20d44a1981a11da5229e2d483cd110712541d64139818e03147ef81391f111c36062945e8a571c347c488730a551c36455819b1fbe030c02a81a91fea06847ee81a71fd6229c0c580b500be1b1c36791d70e1a484c439821f03d207640f08fe51fc2371c44187871fce10a412a82ad0c4a3fda455c0b71be637c401980351fc23fb40f08221043e19fc16c8111106d21c64388fea91533f9c9698fe48a57229c0f4821f0a563fbc7f281a7034206a408681291fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8ca174b51816e52525a2c02f20890e9633e83a4966b12248a94b1f82d24a3a57ac2e1270505fe2f9817e839b14140e6471f82f21c7a579c1a123812bb606b846d1d4d29f6322863d0b5a1a44349842d269648040044a418b9a29024c2c45f181125ae0628984856f0adc9b349078ba24b7245ccceb1a02147c67c48b1878e1102044d1370dda022242dc04f230120ce05f88b881d709a407547c384b6519a3d8c1a3269d1c4e31f864d0c8a1c4a3d1c10101f248da3bbc34923f11c9e81f896b0dc11c9626c8e5c84ff09fc95d468d8a3e46ba2bbc4db1cea45022a9c5f317cd14ce62b855284ff09fc2998af3172914ce3938b610d1a2e5c2998b790a3e09fc5c987a30aed1a363468b950cde39ec2718b350a6609fc39283b1087d1c963468b950ca61a4457a89070a2a1c92393c85b0d1b2bcc13fca7d04fe21640e38d1c84ff347413f8b610a6629f42f98b7910661a345b686930a121a7c31987270a32147c5cb903d1e724794a0347278a6629f42f993e3172a1e0c5a8827f0e4e2d82346c27f16c21a342998b790a361ddc2a8477b8d222f9a3bbc27f16c214cc5bc83050d1a29f43bd87770f62358c9468b97062e2bb40e391b922321f0a13fc27f11622cd2583c51d235d09fe2998b79052a2e5413f84b316e526de2f982a3115205fa13fc295172a14cc53e8b791066347421d8879172e09fc32d8b450a3a2db422c8199017122c642d85dd136d216e3fe8b948f870b9c5ca47558ce2463c3cd905e8e4b44fc53e427f8a322e5c32d827e8d1b14cc5bc84ad09562e542bbd3bb166909fe13f8577172a14cc5c18b788aef1c9459a857727762c7a2bbc725166a15dc5c9827f064e1a343e287550f851a365cb853316f24da49468b8b254e0b9434647c38a66121c2a18b790f86216c5a847c3960e4172392c577172614cc13f8b79172e12ac2eb8b950f461c942438b970a6622c45bc47a38a662de417387a30f8a4da47b08b8a8f4714cc5bc84ab0f4515de299827f16f22e5c2bb87c3172a2e0e2568baa960f114c90d47c38a662de434493bf22d20b9c57684a3163e4dac392d3350f8915de299827f16f218fc2bb8b51094a2edc5ca867117161c9459a839522ce0d741b191c317051c969df8aed172e14cc5bc93bb163e4dac4db87c304261c948fa8b06976f14cc393cb79094a2eaa2bbc6410a662e5c5bc8727166a12ac5db890722822c1c5ca8577060a0c241868b1f0ec22bb25dbcbb7172a3b0c9324bb78a662de45d5d16323f91c9e29984870a86141432084d91cfe1c9c1b783f1175313fc0d2854884ff2d8413f9173172a2ea42998b79096e2cd42598b5122e62e544db8bab0b8e2e2a5d5d173172a47442e98b8297532ea458f8b970f7a0c245834ba984fe14cc5bc8b9714fa2d1661891de84ff2d845a28b8317522e5413f8ba9172a19f45d58bb58ae2185c2d54bab97260e8c9504ba997262e5c5d48b8b25361f143aa8f110a662de42518550975319cc5d4849122d12ea62b8861724cd2d165c985cf136d14ce4db8b45172a2ea45c593f3166a14cc2ed8b92975314cc5c985c3136d2476a27891d08fd236e46d8e4a973715c472b4a358a1e28d25a2c53315e52bd617b8b0695e72e4c2ec89b68a672bcc2998b9495e7138457945339a3a14cc3418437166a055457a45338a6610dc59a903f0b8a2e2a57ac5d117052a7e285901e8a9713542b3453395ea2e542188437168a2cd42998b5106be152c29c8537172e47745b0454b906637ea299c65708622a7c2a5853303564d2c0048e968a97195c54f8b9b0aae45347c6854a9737156c2288e0f1a392dce5a884c51a392bd62ad8af38daa2e2c21b8b350b9226da54fc5f314fb4af453e420d80a60832545ca8b1b4a181c6d54a8b8bfe180c6d14a4f9b5236bc2fe8dac949b14f40cc4a1b81d20aea50cc51108f9280e2b2879c92fb378c75c49718ae24caa4b4c31f21c525261798a9e916b06a42a448b196c22c7c5838309251922a6103820b0be64b82444d17305d11dd63558889035606143ba88a900f64fac170832491531aac30b48a385e6279244dc2f313bd2266a098b9891232e6c1798c76911f30a41798b368eeb1aac3ba48898a12143c92842b98c9a0ae415b8f73238521e681188738a8202e20b1c379290105760ae8163034a13e23f9c7f31032286a438c08104b63592431c355074d215e5988847964e0d94594481994321fcc1af8a0c8fe7280c50c476185c221d2053c4b90ebe1d848f186fb072e02b405381b48fd310942a78489072e31ac25c47b7863a1ac23d9c307061a32323cac235198d1e4e11c857d00ca46f41b545278842153c293479187824a249188cee8dd7037437547879b864a923c1c5f31f191d76070815e8e630124987471f81961c56024809a8e270d541d5470f942e174c6894707974a2ed237ac6b51b2914ae2958c7e8ddf1bbc2db85c114191bbe50785cd14991b9629981988d7b384c2c4460b8fe63efc11c90808bbf41fc1198fac8b4f138c33a868a8b4731545b9459f8746463a296c5f904e914ae1788c1e8a53355428f8d7489330a8c19c439f8c2e464a1cdc3e12742416a13fcb8b0b7e2e4a10bc27f10c507ce06c844683bf174c517415381ea1aea0a4c2f5160104e6326863f05bd03ae066804b013a449493140db83461b92009c40b1ce2) (ReplayFast.packedGroup 6 0x13ac2ca86270a121a4442e8daa8c4f13ac2f686270b2a1e9c43546278c4e1b962f684ea8c4f36ec2ca844f0c4e116433c853b10f64cbc0cc903d25fa072c830812b27d5189e275873d089e16546dd84eb0c4e33d42728509070e17cc8a68f5b05e6215a313c5091e4e1b948a68627087a408c94c491b8cf61ac418d8dfa8dcb3c9c31c86e51bf521ae39e84ea8b2b16549de8a508b2b13ac435859509d60bc49e9487f8bf24532435c2f11911165664184eb9b5a308c6cd8c2a889f1bc422785950f4e17b4227859509d61e9e348902f002235b48f28f768f1702d41568af48b2b1654378c73d0de11db617989a68e7b0bd41798a6e8de32a3417f8af68b2b2944329844f0d2240bc2ca85ed85e64bda2cac6910ca640bc275c91b06022bda227c44f277a31ec6d2844f279613ac63f8ddf258913ae60f8ddf184d113e5938b29070e1e9c43585ed0b2a18449a5844f23be2ada227c6e1063240fc28c8611226613ac672887f19d22f041f0856d056a1984568844f19ba21e415382f5156a17cc067817f23ca09c2275d03f0a32184422686f11a3e0f84275876b23be1cf464546f1889a0d9481f85190c2244cc2e991df239228441f0856d09d643343b48241150e0ad4330876c8b2b17b42ca8cff0b7233f22cac5ed0b2a33a42dc8ce28b2b113432e8d1f1a3215b437885fb0b2a44cc8ef8bc915820ad49368f148de315b41f0904127f614643c5900117920ad4335876c8cbb174c2dc8a0e8bdb33ec6708d0d0bda342c3088aba8bdb0f842268d110ade197459685fb22662f1415a86f10e7a17b41208aa2965b0f8482085e90a321e2c800876d056a2f1255dc2f51547477c55d486b8f4e31fc3d38b29165a31f42268c1b207e14641788c8710d60f84275876b21861cf42f98f151545322e78a8ac098370bc464585b919092cb664187a79652308c60d8c1f18560d942268c2707c216e46128611207e1e9c28c92c722d613aa594cb271b5e2cb45288dc31bae377c5948dae9bbf0f841b2844d2362128c96387530e9a1cf43b293fb239613aa6ebcdaf1b8f0bcc13f4dc3966236be6118c290b9e274a6d6d3bd1b75201e01293cc8f4f306c40384a90f4e3072594c2f3165136ae17a82f1154531ee63d8c1898ff0bc463f4da598fa306a55bc2f5156d349e6938c2298f70bc463d4c7d85e231f2641c2f119052c9e60c82f3164d368e6118b3185e62cc266dcce919b634426cdc5d313a514c629885669b270d0c1b34d8d813626da6c3c5170d3d20562828e5e902320440b788149b0717dc5f34d75883e49726b8d0b50b36440a6b6c0970a59357e2fb941c9aab08cc84f49038bf640d2317c0510c5d2396472890314f1353e6a78d551b36175468c4d558b9216f46884d4f942a294c2dd8a5a8c87193432186490c9e44ac2d84d2785ea2aea691c5f52405347628984849a1f18fc32084d71c5133ae32b941b08ee216a566c57503c2161a562cac5159a12a45634977808601b24b2cceb1e55257e4b2895f0a4225da5a1c857169a0d7c5a14ceba00e05bc0b48ff894a333ac9fc923d1a1e17745284ceb99d6348ca368a6499d744b491e85cf1429238618088e098d3095c80942d9871a0e242fa905e83ff0b640878ceb03fd262e4c5896d0a42258214bc5c718d10a36146829715bd196e32f865a9a27445c2414a63861a304a448ca4f1a26298c44886072585298e2ec86030bfa298a689cc691a0317644404c6998d20bcc5c64cd9a33a336267cc4690fd133660f08cd9044133de5db8480982b0bbc60a436b88d200f41b54ceb8d26194422fc46108be00aa66cc1e1008a082c2b8943e998f12a42598a2e994f29944ce829313fd188631085fb23624ca425193b0873f0e7c0044ca18ade17f48204c998d622e5c2b34c8d85ca19d47a548f98096082a414c8f905f220a2640c2f705e6242a63bcd351b2635c42528d5098df0e547ce400184f20314000942c9223031411d91b31b65027e04f891112612dfe5bf852116b531b628e851b19ed317e88c911b2591315662a88d50b72234262ac5bd0ba6260a624d08d045a428a55cc4b509662ae2621c30105fe49f261dc0032096096c8264a8b83024584579407580ea09dc9214a4f9516293a618c0c3017a403a4a1c5f712860e0c7b94c09812e17e49c945b590c616d23a4c4ab089e146c3a44c058072489c9274bff8fde30b25fccbf9166617744da48c99296171c4644bf98b8e349a5fac8bd04e9250e4a1858497e7009c00e810297bb2f742e985dd19052f769af89f69287384c101858c922f0e0c9dc409f813e244648b891112852f568ad83e892230c34488489f817a227a49ac4511d25245e1848307122d20a618089348a6714cc414428598be0bc465f4281850a0a0484b43ed85d2502a161c2c307d918ee321863b17a924b68f882f3060224b2074c0e908c52f56324864f235905760ae84fe8cb7198432d8bdc97872f6c3368bfe977f146c1cd4bbb8d6a361a5dbc0f701fe00aa419c18d10652e5e06b8ea6972b129c99a4b93831a2f0a3c8c0350f212e2e33293368ab3195c2ac4b8380ea522a5bcc0c528d52dce0e98f30930b192c4c247fb883e3e4a389c6370e25002e06c800a8b4f0b942d3439f8d220e7a38bc5a90c29034606887168aaf155c3fd46ad84aa1ab20ead1e903a92db605e945696c3)) (q (ReplayFast.packedGroup 6 0x3434945818911b9343622280d71dbe4b3c76f916d088933ee0ff85710cfe417c2c2852f06fe37fc8c741ff887e17d482f8571271a014c10281158c2e078a044c089086e022415385ef08da07fc2858c03133604541c18c2ba22e2edc841499b80320e145fa8da4822b022434182a702aa07fc08a899b11920c0ca26899297eb300c32a846d0b0a192c322863f13c9045621e85ef180611b433f935b275615c402980b9022a505a0ffc08919ee1a0c1538155086207fc2f78c2b1cdd28165fa858c8e073bb467d8a0509521c0a615c46d185633da61bc2e11a2107fe15385ef07064d6c2b881ff04a630dc153935b06921894924499b8bba17144cd830311a133ee2ee85c5095e28ca67bc98d0bba1bc207cc0f928fd32960d58546993711b47b98e130b0930e61bd9380969f27d417c89b0962b0dec26c81d095fb2d3c25984a91ac2171c51741398aea088409c49198d0a1ebc3a7915d12322c541788afc986f22f41384b4f94422a9c2e382f3169d2b4656683c7231d2a9e61b84ad18712936a2a8b1485970b2c65284a919352556083891681132b4404448eba5f625523dec5ef07a23dfa3b9d1830d8a1ebc7318d3083ff17bc8e188eb0b0d02260ff80890d06293415346a786022342239d31b04e10f9655389ea87bf17bc32a8d8681430c1419886a6811334340ff8683054e05542f782e11a22043c04480a103a20d741ef8e69177e1bc21efc683054e055468680890bde041c0508da505c207442c0865508ee046c08c833b00ba23020e8cc0308da1614325857519ed028608385ef069a0b8468881d1234225f405088eb23850286170865508da191431f917d0141074617085ef0b1a2fac5ea8047014304fc0e8844081130a9c2f782e11a22043c686868302aa19542728465020e04a408f81251af236949e287bd08e61604050833b05ba230464183dd07e60f941ef8543227206343b98088977f17742e28d0b14ae28cc51e8bbf14391ef634182a70bde07fc1708d11021e13940838da5278a047c2518cfb02aa161440a863f0aea0b7c1828dad0f661ef26d6c5dd0b8a36ae4f082f711a13696236858d0b0e0e147094d678c9a359a6cdc65508da384c41b91c285bf088416f4d8988da16341b98e249acf4f142c34d1f8a36363a68cc46d2619344e9e08a329a2346e42368b9709313436236810b261929360aa86e50bba171452688d09a1717742e28a4899f75004a2341ff8d060a9c2f7935b2756043c67d80530ae219fc23681ff18064de410e8687820e00aa0ffc0530ae219fc32a846d26a60e242728cf50692463c66c868703fd33ee153935b06e6043c33f857126f24eac341838119ea139466c868708264e3a543c67b06362a1a676c2f105f22c0a560c2f926b128361b79424926b140c34f42739582283413985c7126933a64fc82f91369315662a860d0b8e0a1262ac5b90ba62202560c6830b72174c62a8a4d85fa27e2506ccbf0b8e27da4efc0190139241e4838a46931f28c42e38d6690ab1a0c2dc8854920f171c6c44157837a14240ab8f848ec31164526465d8052094218ac9070cba241c5608a0c854f277c3b083150b960b8423682a68ec3277c17085cb09321d84472c98f11c90a9e153916d0171263e2e9898d931a0bcc17f898e99cb508c6bc9402931b268c17a898c99c727a417989bc9917265c4d7472d8e5a174c6454ce1816a152266ecfc70472422a645c8d7060226f2643c31b284d320e32b869308a6194263fc24503a931f6236843b23e531ee32b9117283d31860d5942698b3399c3e04b3981822ce20efc1df1442174c511d3ed1a85288651084ad144530ae085933a984734c47ca49df93be172c568c43b08da2b4260dc6ad1589077e99284a90966077a600d11d179d2ffe2f982749673246459c4bcb937a0be45004bc99402174c6624b39934a174c58d402d967200b25e0c67f26f20b1c22a83491d252eb62d7912f0b59281e13788f904e1281650384a91409277e5ee82f113bd1c3e38785dd1759277e17c89de97630bf417c86e50bba230a5d6c5d114a920ae2e985dd10552ce6a3d847e966317742e884b514492bde34e862893cb216c24149df95ee174458148d391a60bdc4f245cb93be1a0c2ce85d30b96228a596c2e109be17b2594c21d058d277e4ef8c611709277e2ec868313be0bcc2ce4abf862e2afa593c2f913ed2c3e17e830116352bd633f86170b592b4608580b8926b0bf44bc445b88b64f9246dc76d1a7112fe25f89348fdf14749d1476d8fde2cc42e9876c8fdf366c61147b3917214742908cec8e7b025c28a81848bdb073c79288db146916562ca8bb10b2a1ecc600459597fe0c1c3f78bca87170e2c68944eb8a8a1eda227c4eb0e7a1654275844f0d22154c2f64ac18b8e342a499cac105fe2ce23e9c7d312652afe33d82e11d452aee22893e4956f06ac2a24ab58a2639a423f84571a8d1e661a3879895470bcc4e94a8d8ffe408a543c5390d6129be8a186b092974c242a0919691ef14e45d648df827e06ec08b487b98b20ea22dac64b0c9e16d243ac1a3273521ae17f8abe90af215c180830314dd215e47b82ff11bd20062f990c28f4f13848d846e58fa624cc1808b0e889f113c372462796660c044a5444f8d221654313844f0a12217427587a705ea200417381c710ea0c649f547a7889e) (q (ReplayFast.packedGroup 6 0xb7e2e882de854f14d4085878303a217442ee82a7148e1c3c51d8661096e1fba29ac5dd1319042e08593990a6a1b7c1798c288a6b17742eb88a2890750841c4410b8906042c341846d2192055429a85dd0dc914d65d889a50a4b0c0446344af8f360c5a241ccf702164d6c341846d219205542f782a3117a07c41384317a8b616ba08ac1d51bb5042e3418a51022a042c23690c30be21a6422783170ba2177404482a7144a198481f86770c222eb428c869114621fcc895949311290c5e2e884af096a34ca16fc5dd0a4a2f7208ac10b089e17442eb8115096a12dc6a585351a8507462368800822b1a0c528810b089e1744044846d2186184481f85350be2362c28c81150cc217442ee93a3148d04565e88bef17d22f349d38be082171c3c0858b310ed9042e08a868314a20744050810b17b90a9e04489c70bba2f12050c5f308da344415180a1067a070491441d18ba21db209cc2f305fe2a5a08ac139022a174c6934115822a269a09cc5dd0ba2266417f89b2821720ac29241078ae211b4601858526f20874418408982720a9c083837b09b202240e885f708da2afc9c088dc820f0b7c09c82a70bde2c542368089027221ac15385ef1806120c33d869102160e0c1019435020e366a085c2a7011219ec09c84830bde378c9e288c108da4324087810b062e02645fc410b8cf61ac4085854491831414641858117e9120e09c810f054e120c1bd8c7b142617bc0838da48e4b0dcc9c6413988da022455f81390e4a230417889a30bb22c22460c9a50bb22c82392c2f9283116d6025804f03110b7e9cc808908da2afc17c82de87cb15c48c7834926f10b7e2da85d713d504e6044846d0272321c33d846d29321ac209cc2df02720a9c2c080890bde19ec34886550e4a0d341f288c10d610f96236808910d6022433d8139054e195434882df00a624243928ba726a608142f7835d07ca18ec2368703930202e21f2c46d01120a9c864810f0a7e2efc6dd413981120a9c23690c907ca321c8e18575044204e40938d1687cb022416f846d054e4324087870312121c942f7834d11ce0c6c05c843d01120b7c23682a72192043c381890917f21c942f7834d11ce0c6c05c81f10d0613941f28de313034cec4aac0cf04e10f96087846d01120a9c86491c30e2615cc34886550cf645f41f248e7821e11b404482a72192470c38985730d22195433d8bf90272041c8be812b07cb335c1f24725811211b4392867b11ce1ac2484c46d157d239e0d48d1885bf11b415393a90f6a15d4698846d01120a9c8648bf9011211b416f886b950e37ea16fc2a70112043c16f846d21924ea438187b50ae617bc34184e510d62fac844804711ce0b343ce813e91cf11b404482a72192043c33d86b10a320f942ee85c51a162eac519486b854e041c435472586364c321f2c2f907c90b7e23690c90f6a15d4326867b062e0b8416f445d88a219542368571056e117439248d3a72e3582440c8c30bb22422435c5f51b111c96392883186ea33ea392c571275e1614a4889e48dbf176455145b593d617744fe448585fe239a241c46d0b12163432585730aea1a745db848285b72c646bc429794f60bd458241ff85fe0bcc54c40ff85fe2a72044c089054e07fc14b810f01fe284ca4e837b09a220c422a811b206503fe1538089052e07fc08780fe822b0bfc4c940ff89aa15c4285846d05b61214392837b106203fc08a9116890b17dc2b8850b18f62f042c1928b09090b6e8e78c030dbd0a5e0ff8089052e0b6c2e385d9171a284c1808981165a4f5a16dc2970bba17640ff8089054e11b416d85f70b6a2cdc53f84df11024e722dac2a705b617dc14b85dd0bb207fc044846d10d6137c44080890bb22aba16dc2a720be16d414b82a70ae216141ae85d90112043c2ee8ce719e64774692429781120b6c6b0829701120b6c50981ff165a234a440c69d05c2074c73942db854e343416d468793560bcc4eb42db85b60a9c7bf80890cfe2ed22dac46d054e15c44aa8f7f00a619fc568820485b702249cc82db05c2220216dc2a705b617dc044939903fe22040e98a59067d0b6e04482db05c2361a16dc5b5054e15c42c280530cfe2bd41c1868707120d248c78089273207fc44081d305b60cea343c46d00a61a1c1534af58ae21614029867f23422bd22dac2a70cfe02242da93af176b0f1c5da45b58b6a0b840448d8791024e622dac2a7011216d42b893af08da0454698c1071ee516d6153905f0d2a15c40ff80890caa4e642da888185f222022dac1d30676185c33f810f11820b6c2da488193d6175c4fe429785f234c20ffc08903fe0a5c4404d61936a16fc4dc4d319a6227f269ac5f7122d0ab605a82ac9a6316fc4fc4881811207fc66385bf1101345e326863f0ae6043c9f890329a1b17dc4c64cc7914626e2469c8d30b7e36aa52cc0d905590a5e2ec82969427296434192411426171c68b4a598bba175c2e28a58991334d42ec8a21998e288263dc5710cfe11b42c393af0d2a0e141ba937b18f5279632a846d0b0a1a5434e89e493d727ac2ec8c8899f715c41c28c7a8dbf0e9c36f4af5840a2b34087937883ff0a9c2b8808903fe17dc57a852f0dbd2bd62b8916f040617dc2c2838308da10fc343c3730d0d07fe1538571011207fc9568cfb0d3a111430b80d7019e2bd492483c70b12) (ReplayFast.packedGroup 6 0x7a4022940b00010706044809903a20c7c05085f30216473c33d868305d2434c216843b0b1e18741d8908b046e434c12a847304ea07a46c2800180024282060c1c110b102863b680a10132042c236843b0732042c050809908da03044a1802707e2022434182e906da077c08580890d060ba40ff8099271e18941c1843b0be6186c43e825304e211848e1919d07a250aa230c63f0352069c35841df813203041c18089021602842368943004e0fc421b868305d20db411181df2676118423392b70d01119e1d893a9233a44c41e8882321de43d487d90a90f324242230c10915f90db60ff83830caa10dc2f983b10112163c2b8935b275614bc8ce83d10c863514328867d08c218941b6940b144243bc87a8fc921ae35d48544461811212ba060c10b0876028404c846d01820e660e38273a3e62162060c0c118a9077e04c85f30c510306341808905d2042c21b80990142074406080110c4a29f44c885090596077c139879b243a1dca165c67d074621aa139d34b013207442c7868301120ba4085861d076219ec18f87730596438484583cd07a20f5421190df21ba33741a3857d073103060858099018217ec0e884370be609cc16581df0cfa0e8c22f8579276d117e1298a06859719ec6004273821610ec23680b9086e09cc08681de84e71a0c04482e9013217cc13781e92086042c0e8858f04aa18741d8867b063e1dcc86990a107aa00060008fc6818310dc2f980890182077c1d18766818318742f9843701121a0c17482730182074412a867b063e1dcc8698fc721ca0f4413e891121b909ce12a808904de07a490e85af20860e8ca2d83cf1442119a0add2e91639055e17982f9181d03061e78cd90b5d0286085843b0216028443e80c1086e042c230809881831d8404c80a10216030404c85f308da430c13940c18be611b4861870f204610dc42c81df02ae06b42aa40a18ec2026408580a10e5a0304085843715fa49dc044865b0216026421b86850f5a358c34182e9063e11b44a18027075e0e0c11180190596447435494790bf61464294845f02b62bdc216920482b711b44a180190706117c013933b085a056c1f885008597022410d85c7137d030608584370142042c04c80890e5a1d849ad835d1002030416548018cb6246449b472d88da250c00c83830be60a8c216809b162102860508b3888cf43ec86b90e91f9209f448840a1821602643b0843703be0284396446188da250c780842d004e0fc423085168437086c23347ef87061ebe10f85348ee7022433d89688ecf4c042d7857903d2281a3b0c10d10f91c9e3b385448e1f21544c7446188c214fc0ad85008dc3402c7fd900920b11b163b0853b0f6d1ab69928a2281f317bc236851323fe0dec4cd864b01f2384a294c5290a3a4a0a2e9c44d1e39167e97e938907ad07fe322805d233a470a04cc099131a171c0ff4157a6fe241a0a8c4c501fa136490d845711bd026604c810b23a2174a04cc10b086e0544044872702a2042c04c87ef0bde4d6c9d5837f040a2b3429a8c1a8133054408580890fde17bc9ad93ab06fe0814566870f0bf6026440086ad179e317c53641518eda167c085808908da1b8441585d30bde4d6c9d5887d06ba0dfc0ab8205159a14d418b85fb02a22b1417a82ff15f22a9c5808aff04fe380c58641518cb61a143d787ad0e9e358c0a88b57258e45746ae41518ee61b14611844d089605446a946e188da1b8418c942690d7189499c85aa8ba726342e9813982722c0c17a8a78905702d40e5832522c920065348b9f05ea2a123f9c0990d5a2a9453647ef81321ab44c685d314f11db6216810a8e1f17bc2b8852f0b5d19ee04482c30e1e174c5e4867b060e273a387c089137e174c161467b93d2174c63245d786060bdc53545c589b239fa2cfc10b08da23948e890c926b64eac1ae837f040a078429a859f0b8a2a0c53891dd14e51716470830111de4774471459f85fe0c0c47e890d23ba23ea29ac67d0b3d0a9e85c92288217042c509810b17f20a9c08586830a6a144c38745358a6a042c5fc810b14260a9c33d86830eda49a40aa42a78216284c2e2810b0bae1fbc5fc82a71dd91fbe08586830a1e1c3e14b8314854f042c341876d052e142435392ab0b8e042c1538a11141215bc70f46a785e6309229ac10b0a6911ce239826e8baf171408585d68b8b042c509810b0d061714353850f052e1db22e2ccf702161c3c776810b0d061db432a81550d223c0481785090b8a17746858a57143a4e9c51e476d82160c52387c10b0d4f2fe433dc10b0bba171435342979e0205520ffc1ff052d175e5fc853586022322153c0891386171c5e3410b854e36ec08587ef0a26175c153846d0eda14d42fb867a8a6b042c3f785130bae0a9c32b846d0eda15c429a85f70706266c8b78c03229a1c3c015939918220bcc6108c2718523064616862d183d1fbe1538bbc8197032c138470f85464794381c9550881175e15386f085bf17e462740ff81fe0b7a29ac57126ed0a9e15385d70bba228c9cc42df94fe0bd458442a7821611b429a85f3054e142c16f867b8706300c4cd8c2a85bf14d4153867b05bd1b7e1dc8fce8cf7042c28585f30cae11b43c1869f087a4d1c0048939153d0a9e29a82a70706042c2b88e7d08da17cc601802b275647942f9846d020a1c0a2e8c6571575)))) (q (q (ReplayFast.packedGroup 6 0x136407e8ab482af055c0ad4935a5962d1235dc13b026e1aea498c5152456061407a930891ef00a493c4503839e3c9451a850311ed24b64968935232d2436498890c83a7074c42c47d98a3e25720a4c7d90291190e243864292eb343c8c649698d221a4c2a1842b269646540044107a39e041a07cc50f01f125962fb8a048b232ff42c8445d8cfa1172430c86118f51a36332868c8a5f0f0c29740eb9ad203aa462c1850312038498441df83be3d120ffc1ff06022312498c30105e624c24adc2f3185d243648682f71619256658282f71209255617f899486af4f741ab49538036088a278c4c909e125163878dce90a71a4c4298453283d24ee3488d828e030b8438049378a264d5a49ac9df1c590cc6004833100b924b60e7850f1f09249e1798a928293052453b453f8a7e02e2489c91315c9247e2fb905e92270c04489490f86020bcc48748c585e62312123cc43048d1df63be889e92331bd42ca8395043506960d280b8922f097c81345df8bbe08e41168fbc851b0a3465341ed83da0882475c5cf1311184630888ea92134c4c79e490787522062473c8d5143e020c4ce428d851a334c14688e686e70dcca4048fb98b631042528c4691e7287c2e78d2c91df28ac6a685cf1aa10b2e02582ca91d719dc81a93ad156e1aba473c28f156123964f38c750b9e318a470cac9159e129456a48dfa60a353246cca21149628dc2528a2a902304ec09e881091a725d44ad84a512c1232628a8c08813b351c04e912091871fb466d48c1959234a4041895a9173036c2a041998a7e066204ec04d013922a623f8e590c824fa2451d0fd077243fa44ac3b521b9224e4498fcd077a43f2449c3c3076a3f3a440c1a924a521f61da9100813b351c04e80b5232d1f9e88183bd1fa51c1e2cc8597215d1bd63f38707061a2e9460345298a521bd2438cd9d04dd1fb6438887d1a990c263f68bb306120c2c5d1487d86be0d8c695487186c20d8c69445e7a20a432c2f3910690d71a4c49a485595be0c0c4c445298a5235fc28d8d6e8deb14a46c746b58d6a1bd45dd851b1ae50f760c6820f07b921167c583bb1f3920ae06c88b0845708ac7c5481999ae21147ea481190221f5a22dcf6b08b600aa3b6c33f172e0ce2370c5ef0aea162a115c96504561b8219dc76d0675202640485990b3643ca404d0a50b2e42b2402c05107190a7e13c829e90031b4c12247c39492289c6898a5c8f6741ec80c825d212d1eb620383f0853f0314117829f262e017a38ec0c504f20a6438e91d7250246423ccc7b3117231b46844795806200bc001476da4961db20dcc0c303711e4e1c0843e8ee7287c1f08a428edb4a4c6924767a1e6166c85647618a421aa219dcd151a410c9619f833b055a0c92080c38502022052396d237283d14c61788ae08a07140c2984725a3363eca362c6790d891c3e2fb88088e17250c14b46c192a625641ca8944842f085c5a484ad16951a1e02782088d0b145421682968d030be4461467b85f22412330c5710ab1197e17e82f911e1196e04580b88a4f02f42934315862a353a321c65f1785175e05e87c28b970b5c71241e38af2078a2e3c027182116fe34b8b1685af15cc39240e985ae03a22aad2450032200c34b86930082010c6a3453980aa4822297c0330f25001e0d180068a4f00ec5224501832a4f62268c0330f2912ce1fc8818895f0a2c43844a98322149a22fc0c7112506de06381b687fb2014821431781ae02aa00ac0770029098ea1c943d157212dc56341d191d612cc2568952821717cca314095803a0254028939281ff01441c740f9837e060a000c00101f2234c17991550b7e340207cc0010112042c07f845f0fde48e423685f70ae2245c131831719124ab47bf837118220d741fe80f903a22d4c1798c3e87fb0224085845f01fe1fbc23685f70ae2245c1318317255a3dfc1b88c1106ba48e42ec83fd0d0d0c5e07a831687fb12a417989e313ba27544ec83fd13b512a64d6827f136226a44d783fd87c20ff207fc001131a176407f41d18d820742235d0231999119e560935d26b111861b6938088bf00042e5443988724bc4590443985e2419a1cccced181a0bcc58d436d81fa46745b943178a1e07244928182859709a448f42638596000444082f704c617644d142cb86020bcc13185d91189098e000892c848f175c46c82f511e5085e25984a916b507fe46182f71345077e18082f3124d076628584d108da19dc64c8539223d07466ac846a838310e48f98a5e81f3197c3308bd881834acc180930a8143037c09f4099961e4cb449d4001814202642f980c10ef6000404c80f90c36477a07cc0010216028406080f918a903060008099021611b421d81c123be186c81180c110f9070608580a1013217cc58a8b388003042c04c80a10002144c0e08647243507062f98c328003042c21d842d014202642f991cf00020a8c22f801b1b190006085842d014202642f991cf03a2163c12a861d07620224341846d05d219ec18f80010c4a0b2c99d90e50316076485085af03820f3c97e908b1f8e438495b82630466108c81290c5017a085a0ecc1e9043e431401481d907e2438421182468383439430e831721424374116857d0e150006044809903a20c7c05085f30216473c33d868305d210b421d858f0762070498d90d30be6095430e84731152) (ReplayFast.packedGroup 6 0x35c83680d9213202d420f92a528b2117c24384890b1e428485588a50d5610f42a4415fa14e052c36686fd0d9249ac0698fb301ae41b4067901901b2426405a823b0366153421e883301e606e4447906302ce0a4c0af8da11966516c85141b3a152021485680d7036642a48368a0b0936153c85541b3875a260c2d2868b141612b450a414b81ae41b404290ad029602ec06c9099019e40640d790490d9a1bf405a81e70366059c0b582499d0e418a0f3c0d92132035c197906c835f1b2493582611069052e0c8818f2156428424986fe810b034c7d980cf203200bc05d81e7010a3dbc0308085214a109c0d790ab01b2426413e80d31f660154067901900e2035c83680bb0d8e0e5c3b1818d20c5021604290a9035e42ac2ad81e72146036484c827d01a63ecc02a80cf203200bc06b906d016a12441e68921074e052c3698ce10b1e0d0427390a70d42108c1fd878d07ce418c3a08249072e1c8436d889f0c1e0a3c6d041af81ae41b40c880cf2032034c7d9842901b242640f390a300aa217c8eb8db2810b079c85180d9213209f40698fb300aa033c80c802f00e2035c83680bb078233bc3638085215610a40c88762810b02ec06c80d3019e406406b906d03ce428c7d9802f078233bc0d786c924d642641cb906302d6175c0428497a12e095470343978d9249ac36381e72146036484c80d31f6601540679019005e01c406b906d01760e5c22f90a101ce48941fd90a709ea2bca1cbc4270846429440d90a68453506c42d41af8d9e484c364926b23ae426413e8fb300aa08a483d88870072050c12f904907f6059c0b58299214e418c0d780e110be20b421490aa83cf036484c827d01a63ecc02a80cf203200bc03880d720da02ec76a8ed70ea24294213853921520eec67786c70d921b3c8f1845f0ec649ac90990a103220634855906303ce41ec0a1825f035e08a414c41e781a6035c09f80e70166079c243849d092e0e5c1a0885a83cf039c06980d7016a02cc92980e905ba20dc1a781e7229233ac27988068a731d44852842701b2426413e80d31f66033c80c802f00e202ec400823b0a71200606b906d019e0634831811f151635e23a8d45b092a516c1e38c7301a63ecc06b906d2152121c06c909904fa0154067901900e202ec855854f0852064442193df02ce05ac273816120c51a1630a860a8b97129c8c345bf889213fc47a43dd93fa06ee32285f70b0a0de420b81bb0f9a093c13841bb880a061e63f800882b30f741f940f58bee195404b80f5205e19142df858482a7145442e868481eb0b5c0e4815301ea172a0a9c5150bee195403f899520622f4c4c840f585ae1d444f581bb02a6025c28a865501ea061c0ac8321119244a400493708ea30b5c0e485150d0a40c404b85cb01ea061c0ac88c906f24a52183c001199e2fec1838c7082a7054c03f80b31e4a3d046ab8379088d054e0e381528e6f2cec34f46dd8ea23f5a2dac1cf0a1e05fc2da89b68867122421946b7992a2d1a2d6c51f1f422e2a219c3b3166a1cdc38484bc874b384c9c642ef89ce150a15ac4e90a010ace4cb8a8084230844a3b42458b6a0812108c21128ea4d94540424185660ad44d0421194a651d456c4029a2224012007c01d00464bac00780290012469c8f94029803a009c01483d9152a1b741da8600801f00749758029001e223c322863d0d22087c75586b70b5a492a007c01d25d6017400e92eb0052087c1fb800f13a60844534400f803a4bac014821f07ee1a4c322863d0d220e949588253048a003c1ce843322ae1b742ca82ef0b62166c1518c3d04822af21d2c01d25d61a4c3488695004e008c01484cb04a608c421989c31422285c5048241061a264c1ce8271234e4c2449c91c70a450846322863d042208c41d285b11002132a534cba113a6084c6124a5f8caa1a449b84a5b8ae219c43cd93788fb73dfc3ed875494370b9c688498396560bcc60e48d389b61b520e8c1d111a525360f28a1a918f1a044634915922a08ec1188fb6922b3f14119909c91db23b411d8233213523b67e182311f6907d60fa8a5b142a23546378a3683eb08ac48a88ed121625844a6898303ea0e54109907c86b30fc41a583592385295e8e1857307e1115e02c8077083e490a04ec5131cd24fbc68e84570139292e3d1947e944328841da83c31f49291671d840294670c7c00449fd8caa27f2513c0fd290909b660b826d2269288e24d8924880f101ca0249bf937e46a2510d075077a3e8a50ec691063e00241ec839d12321b72509c625290d283685982331fa1281673a848093fb17d48914335a14a10948554007800e06020a9c2d702a6172a089c5730225032e19a80ca8fb314743ec45cb870600ac10185ca8227044c015458b8bee15d4100858a8197032c23949eb8ca61a4481749e98a161354615911706ea11f24f2c56f2081278e4f1857526ed278e16b8bb71a45154628f85508e271c4c9fe85848aa3154462b929a93bf2e543e248eb91d623524eeca670b7a36a24cbcac901e223b20fbcc8b132e07dc53a49db86c62cf24ecc4a70cd124be6408b0b060224ba17ac94915020bd4585494985fe25224ebcc59171519a622586691ea92756369922f0839273e66982f91731266e5be8f0916a9265603e807904e1263e069832a9303005c011838d1c2d257650693a482b7)) (q (ReplayFast.packedGroup 6 0x3b5476b80c3036a1bec37e91d7010e41eca34870d0776426485487bf18cd021e3d584171daa3b5c39c826704da426484b8335170500ee098906301ca41b408d8fb30076428c02880270a1e01d476a8ed7010e42a423c83d118ce10541c3816ba71e110a043c07b017a059c2a68075010e052c85283bb16da1b24366926b0dfa06d4944818f215642843d8894702bf425c2eb90988297143c1e3945b1eba1ddc14b8442810f00bc05e8ed51dae0fe420a8087226a1b6485586fd251104c60728081004e143c96840e58392009a01dc03b017a02fc0728fb281f7098c37d403b883600ec1b480eda0c6009c2a683c116da1b3437e883303cd00ee06f8167034205cc83680ed214a0ecc01d83fb214e046c7d98791215613d48cb403b807604b41b440ed82e641b403d80df0076059c013854d1daa3b5c09883f9010e1b6437e81b50322063c85590a10936288c07482dd01f64f241aa80ed0e5904c60b9906d00f600ec0b380270a9a01d409880870db21bf40da8191031e42ac49c90a082630fec97e90a6804f3b5476b816b080e009a096cb6d017a28fa013c16b004e06cc130815f029641b40b9817b026204b403a84450d1e42a476b8ed513220f5ca05915911b2126c745414b82d601d422283972032009c0b381b3214609841d88291214a0d0c21190a9026a3ecc5b6877f0d8e09548f18aa1215a18940a59098884706cc851826102d6009c1cb82910946046c1eb42ad89ce4d2a148c1ad02ce0f341e7915921523ecc2848791215642fc0c24217842e266a013c16b00ea009c2058714804f009c1b4419d8b1e1852013c261203206cc8518423004e0ab413083b1036605ac0af8075033a10b452b9260804f0984013805b02d6208c14882610762057c03a819d888a0fe40ce825512f9108e02d815f08463ae441144238366428c130815f1d720ab61d8901916da1b24935807520f615f421183f9085a067401c82550f664264156934e88471114000861d0bc905ae0b5841b823e42a20b5c16b20320e5e024841b0ff20282104c0df0dcd05ae236811b036609847d990a3214e0d141d88527017a0fec0ce91bf04aa15ec2be907b009e0464104906d212e05ac12d906321320cbe0d0934480cb3ecc0328b6d2816208c931901883674e2403a846d0366068405c41b3a14e057c130811920da0f1c85283d31f660f4485483b120c60cbc45e9019036605ac243848903a242ac2d38880865f01d4130846d023241b41e390a5214e0f4c7d983d121520ec40b3832f21560d9e0d480b8865f12241b3928885331c5480c4263a3ae4bfa130c11f04c2428c854832f1f660f04131839711b5098e854815f072e37dc0af8261072e0cbc85190a91f660f0401a82f905fe0c04131877f0bee40642c6826925b6426484b80c504ee0184367921328160a621cbc4231e0e0e5a211d0ab1e0e1a0c854826121460464836854f08661b541d690a4872f44f445a426184c2105420980a086cf47dc952433b86762a42197c07512ed079e08c906c82bf01d40af844103ce428c19790a7068a057c2328075076203f438a901900760fec1b387290da22db41b4c11b1f650cbe0af83f1065e42a409a8fb308ca079c851815f00ea11041e690a5068614bc83d804f088a295c44e432f82be079c2518e7f2695079e0af8075116211e423d81e708890b6663584ba83cf3b5476b81e70c461a7a130c0750881079e34785af101206be000888482bf3b5c0af8261214a079c0d7429384be1df20d7ced51dae428c50c8e7f0c82193c228886311163ecc23686410d16114414981af20d90a4e03a82591d4e42ac358828f80021ad2130c15f2152119408c906d04c2428c50c8e7f07660d0c22887e9215606a42a24261823241b40af90a908ca105c1bb840507024064853834702363ecc1dd8229089e1fa424388b5215508a61dd81b283cf105462741b380de2db20afc3f908f2428c09a8fb308ca04c483683c302bd06be1d883f908ca00d467786c90e0a0d9c1a292f9214d057e061815f006a018436487051b260d9c85283411535057e01a83b1079a018485286c90e0a364a0a5c25b04be057a072c12d20d9038e5c9906281433b5476b869e810b05ac273875d20c501d606c80cf01a6426480c8fb300ea08ec44f4075810a42b40698fb301ae41b4067901901b242640598ed51dae01d41d883c5215206bc82480e3014211e4898834928b601442d285a105b2123c11440e39f660ef485240a18786428a03ac085215a033c06b906d00ea06440c7818d2156428483187751af101d6364926b01a63ecc06b906d019e406406c909900ea41240b78887106a175c24b907a80eb052c364926b01a63ecc067901901b2426407181b307f2167c06c80d32816036484c80cf2032034c7d986c924d6038c0d980e50296475c02a80d720da02ec05081e7212e01d42eb833502ce05ac416906283cf0fe49a593890fbe39fc85184b30bee4eca0d9c19d0072095412d815fa0f6381c84b40e58296034c06c80e50da63c1ca058001142903961a8842f07e1038e364926b01a63ecc067901901b2426485381b3214a038c1e3940b21460fec6d083690072095412d857b20f61a1c84b40e3a14e06cc8528085215a3b5476b815f004e038c072887a8367052c85486c723c6021485680d31f660154067901900e2) (q (ReplayFast.packedGroup 6 0x4d1207dc00d214e0214210802720924d1400581a10a9a418c0b482b481cb01d413d82772142425c03e91f2810f021c8ce8fb3078a0ef485490a5014f1254a2d4087810e418c03d81a100ea02e2043c0872152021400690a7004e41242748b93014d021e04380850322009c824854f01ca00c4677923101e5021e013904902ce05bc04340e38de64b6206fc0550782030c8da80ec81ab1e1422f87188143466c80c4085a15601d402cc46d06cd01065d48542801b01640509019010a41b4013904902de0104851803d001a052c1fc81291f663dbc09640c980aa029e0948fb28143028405340ab9b0a48b406440a7810a41b400680751daa052c1a883cd22b2038c5c7408580fe019603a80aa80b301c4006404182be003601380d5203201640208065001a428c20683cb02e50036042816700ca0d44006906301be42ac0ca80272092037406a901921521f8c3748215029e139c20583ee810b035480c8059008201d490b406581aa406402c804100ea485c06f90ab2152429402c80272092003483180dd02ce0194098405981be42ac006906301aa406485483d900ea3b5476b8fb300b20314061909920da102c42690a50776029c0b3817d010a264451440a78912009c82488bd0002428c23482d916690286208840f0141003606a901900ea102c05381670019029e03a80d52032102c053800d801a026a053c0d5203203ec855840b215205d483683f10a9e009c824834106960d4485190a508d20ecc24480a681f7102c41f40d581aa41b407d90ab01bf06a408140d5a15201fc013904902423ecc05e818d214a0eec5b6817120c605b437580d501be428a0b8c1211f6642a40c690a507762db436687090d921c1436391e307b205ec8558027209213d489482592146121c234834302e249520c6c3d9024205ec8558fb32152063483184f50abe453a0c6c0bd004e41240b686eb1156428a0b8c36b0b7212ea07dc3d902f6009c8248037215201d476a80bf032205bc2a788e9036a0fe407d86fb214648fc59a90a5079e05c20bdcfb3017a01620b8c35122b2110c071c44123aa21aa038c3cd092a1b4a02cc059214d017e013904903360684071906c80b3009c8248fb3006201d402c805f08820ec403086c723c64e2403890a880bf3b5476b840680b342a401390491f6600c402c83f90816101480c90a3078205c40964059a152009c8248fb30062016402f86c723c64e24038c18d214501667d9802700ea064c8948e6902f60a1ca058823078e0b2c852901900e201648314193a152009c824803121460f0403086c723c6063659a92fd214905ee1a5843723aa1f1c1c38581104501be037806082e70d2c907915882d70484836415f87a222ac202814b140641b206ac027209205b406e86c70d920854935814f004e41240b68075032642847c380d502bd052e038814a829b059c6bc414ba14a06b4013904920c603740b4818d02963ecc01880c3029a1bec37c91d723d601840a780df1edd05360d690a502963ecc0618027209200c4831818d02d2128c1ec8075036a153422083b107a201845c990a30d8e4e148f18103125606a419a414ba0c6009c03a83d5250a1104855856100b240640208183013504c607d90a2820701d491140fb8696011c1e9921081bf139c89440c7818e1ae2038c0750342488a02cc027209200dc038842500b2153406e819502da0214854856520da02fc41988cb10861be412a91eb029e0534273823f07de197484b4085804e412406e84250912140427391292146019659a87330fc500ee24481292151009e04290a501f6428c08f803b004e3b5476b810301be142c25f847d0c82193c44588631f660ec401a806481bf037c07d90a3023e42a408d8fb3078204c2081c085214a03ec851811f2152009c2a686cd0e12052c0b583a7090e046c7d983c1020505ae04290a501f6047c01d802706a63a4c5f9414b80ea00ec013842b0e2a406436686fd0a9a046483688331af2418a098c03b16da1b9c80c40ed806a33ba042c027010a03ec08f8e7f08ca428c85483b30076153403a811902c241b4831811b1f6600d406180610d921b3438286fd1b2620cc1fc8298810b00ec0428209203102160428027085603ec04084310a1a047c85490a30766046c0768fb3214e107405e841f0bea3644227858f0675021608f90a901f6428c1d9803b00ea1c5480c8131214e0fec08d8fb30a4e2db411486c709121cec08c90ab0ff641b40d48084826301d401d8715203203b608f90a901f6428c1d9803b02363ecc5b686c723c62cd4855928701d9040e00084bc81f703ec23d803b01be0fa207dc11f215200ec013854d01f6429445e90190206429c098811b1f662db411486cd09121bf4855855f035241b44198248826303ec852811f21520eec072410381f6429408f90a9233a3ecc1dd919d1f6600ec45e901901f642940288b6d0d9a1bf4384813108ca037c0814131823e42a401d80270a9a12e424480df023242ac4169063106641b207dc0df023e00ec013945b078e3d741f4847701f610c4a468a5081f70f1c02880751dae05ac3bb4087917a406201dc087214600ec80c817920da05dc831818d004e059c2a6811b1f66030c07d81b4810f00ec80c817920da05dc831818d0092059c0138075082e052c04380e5a33a3eca043d0a50a9a) (ReplayFast.packedGroup 6 0x10dc2f7804709aa02ac05485870b0a027c1c48017004646e48d04023814a0b840074017808e132421b85ef015216142c380c9019a481c1f2843109aa027c1c483491cda0d342708045002e008c06e86051006148c1fb80010b3635f206ec6550ca20b1417440cd808e10dc00b86b109c205546e740c98bde02a4218804709aa10dc73680c900124e3c2b08046819317bc0548431008e135421b834d0992011432a805d01d21942011c023086e005c32a815512361a44a1040b385622762054c0470c8a02962f79218808f17bc023809f0c7e45a42f78047013e005c21b801d0ae20ea495780ab0ace006c285850f008a10c4052800127520d7445e9089027e058405982e902c20b3c16680a9260e262c06440b382fe0b8411081f4814b011c00b80ab0ace143c1018246813f45d42c34047886210dc2f780170156159c285850f0d2e10f4022865517d602cc2c280470bde02cc2c28431002e02ac2b3850b086e0e241a4915b26a610f4287809b1ef6011426391b10daa1a3c860822105ce2f540b084630c36094c06e80cd013e02943f385e7216216644bf40dd8b2a20f43e9404787124d4c1028bd5027e011c17482d305920d3a066c8451de902ce0558437008a005c2b3850f0a1610c42f78beb087a15cc2ba85710752160440c82050dca011e7a08272808b10dc00b8431015617bc32a80450b0e4ea4322864d0c7e011c5d3850b0a95011621b8045087a01b200bc0171bf61954218934b03560024066401788624d2c2f78655002e01e4059843700da061c89a40cd8bde44d2064c951130e25841cd896c817f06ec90640ab95da19542f7886b0862158c39b40a9845602847ce40a5878a1b7a050c885146e0e5450a40878f86283a042c65512e101f64ef936a80eb2bbc10989b880d7084c00540699efe417c3aa805310d101961e4875480c323ac4bd405f80024b92013c0010519005600a80270f6a4eac02f806103da208a030c06500c2017c14a8001004e4eac44287b50c8a192c00a865505a201a445d861b0c0e182a034c0270f6a4ea41bf807480cb009c9d4837f00c2000414a87b5117e01d2030c05f004e1ed42ba93a92756005411087d522620f446c092af199a11b44a3405f804e1ed49d4837f00020a543fb8074804f000414a82f5052a058c000846d002a0e0c8cc916f0bee0d741bf8f730ad215c44428221004e020402f826f10e203342e380610d0a17ec527846b055d01865308a65143e1dcc2fe83910bd1017e040823d04ca1f545308a65143e29142f540278bee0e0c121401588da049c02f8069002a01d42c3401580d2017c00a81090d79005614a800100fa14d444280150bee01941e580270c26043c33c806b2052018203ec05f00d20f4c2c493af0aea044c111406580be4ea43da837f00ca01d60848e1280bf017c084804500ca384c1e991c280bf0f4c02f406f910a0714a3c4061855600041748885051a00542cd90d480bf01ac0848cd90a6a011403283a500c2017c3094065821e0232030c10919b214d402282951c260e9469a85850d3a01ac22291a107e20f3c0358cd9021e018400082e900762212030ccb309e214dc496824680bf0704222403d8302091a01dc015004f16643b3400b88da002c032906c802b002c0b5400d8002294a005c0850322003485380272092021c851803d0016005401d83b107aa0f347d990a5018601848eb84568077002c04390a3001a429c0428421032201dc01d901900be01bc7d9805504c6490a037c03b0141017e06187248077005400580872146003485380850842064403b8027209202fc1fd80c901c5005600690a7010e428c0428027209242a4234801520c600ec273805f0342039c0b08d1d077e0214854854f0a3206b466f94830acd017e00690a700ee021c85180850842064400580df1f66009c8248469068a0ec41e787e9214900ee00690a700ee021c85180850842064400590a901be3ecc013904908d2153c037875f00760ec402f84b8807742a40139049001a429c04280872146005483180770842064400580df1f660d1403a8ed51dae01f4254877126a20f9c1fc83fb007501f60d08519001a3b5476b84870912249485283a7075a0d4c5c882db162501be00690a700ee021c85180850842064400580df1f660d1403a8ed51dae1cec3b783e709520fe41fd805f0077110422180ab2031005606e816909d21f8c3768b1e8017021403a800b090e00547d9805f007640e4852403b8076021202fc3cf07aa429424490a8802b021402f83b101ca005484c846d2689017e04390a30786021c00584872146021403a805f214a0e9c01180150171017e052800d214e10841c98d910b1e039484c8d811011005600690a703424c7c02f400b814a009c8248087214600f400690a700163ecc00a807d015242947b7806e815312541e1898280fb06b4013813e802b009c8248087214600f400690a7010a10841d880610d8e1b348f18709125642941e690a90a9e3a6a005c00d214e021c8518345010a009c824800b07620f3c1ea90a519f242a2005c0e52132009c824800b01ba418c03d832e8017039484c86cb20f602a40528087214602140c8800d214e009c824807500fa425c140828303ba4284856801523e6002c37e807b00f215347fd81b480fb039484c807d01f642b414490a1034e))))) (q (q (q (ReplayFast.packedGroup 6 0x142128421009201c4095825521aa029c7038013122e423a053d0d504aa431c801825704c2423a024c05b025643b405383cd114e439ca058290800b001402d8421084a095414480ad21ea3dd486d816f03de40b403c80cf009247cc82a9105029a41dc09690d104ae42540258c1710160d6a0a6c4210d86495c0a69068809309540f7902d1eea001402487f9189907be12a825f04b6425470390d082df05bc7ed412d833651f2056c0ad1e3e08ec79a82550026388412f828d1c0e3b12056c42508420a2428c812d0b5202b2096d2fd00fe50cc73b849f085a10bc30991f30d6102b697e840904aa004c1258005015a1694096864f03de0a6a096d2fd0b4216941fc915704aa004c002865109ee26141d891c91566048c08e87951dea0c4409690108537203480a424b800a0a642d482bd1d7e127c12542998476355214bc429084a1464210800505320a5c14d835125fa1eb4a02429b88521094879812b22190a6645b812b21f10a5e7c180711ee10a461e180fa84c3012c130428d8102096c146811d18750a36091803720e10a2612a910b21b20a24815825f04b6424c70390ce8513095400941fd8c3a163c00085e282df0b3c0fe4037832205bc3d2803705f60c42143c67d231d0a0e17988fa8503350412342738cde0bd2136c50705d509962cd90f084c7514c71640e7812e1e22041cb471216020c5404073800201cc0734261881639c2084c5430f923c42073c73f10260bc4407407783560592039c07316c6098a039c26101ce098c039882505e62142039d38709b6138c17387fd00e60bcc084407380e61da43ad8821102e01dc40e410980e61da43ad884b109e212403bc51b0b963d84417407380e601dc6f791151119039e456810901cd0986130826390720bcc43242618ca609842008d410f9509861ff86531a821f3a12cc1bd0f01092666c800a848b141c43f423d898608f2120d2e104e908fe26284c1000208fc9c3892e847f13146e7423d898a08ce000892e8457256c59f42298a76339210ad48f241a08041298f3c84131a441ef420585f232120fac5710c2107b607a8dce83cf0dfc1b894350caa0e8c2b8816d08b506f60de833c83bb4b3c19f41c19c7e390434f41b597b6190c6b941b383c223e20d6d0b704663f620bec48712be147c0be404d870e0e34026852c80eb01d45c641a385e631120d0c3f70aaa4baa0cac4ab0d19064e18082f31251063617982f9180d05f628d896e82f71b144a541758956154209bc4a513ad03762528e3680fb4efc66384db00fa05d42f784870946019409b84e301f603742c2864b0ad205ec3f089b5135626f40be835f231626a428d930d033226ba0bdc5ef0b0a15a42438065094650340c682f902f5063615885ef0b0a15a432582f90fca28044f789f906be1d244f689f303324c320bec9b51356276412089a282f726944f789c1089605ec8ae40dd86ba121c03284a301ba26944f789f9138227ec225915d0ade05ee3a186f681bb037417c89aa81bb0d7407d844b22ba1d343ab82f9134226d43368395091901962f7935b00ca037209bc4e3198e01f40ba8bcb090e331c2f7871301f608948e9813b027a04dc0bd88c703620c044d2417b9442331c45e817b072a36aa0bdd06f1f4a403c23687951862227c50986cf20e6484c14f8279053501f603e84870f7a4efc06e407da77e136c2f7817500fa199428f84a31c621d3c0bd817d089645741ae85850ad218fc3d0927b056203ec8c589c882fb271418589ee82f7199428f86a90f8a05f45ca817a82fb0be44f7407d9342269426d89ab00fa05ee27180fa82eb138c1718487094603ec06e81750a3e19940bd89b5072a0b9c26d8689135618fc9e3916682f705d407d84a305ce136c3448d110c7e38c48e1874f06ba457c4aa4175a77a17bc4de82e709b61a24688863d0c7e470c3da809f23420c041c4936d11ad05ce28a81832456466c72284cf1249041e22e8106825b00bc09640c7831e031a0b8c35f278103b61e080ec82db15e4594416b912e278a0b1c001173102fe31a88030d2a1a5ca28824504d24b040d18693257e082c05f8b3a82c304dc40841078cfe041a0afc65710a5053e117871c8297143c1b68a2682930b9c27085ec828f1a4c0078ada81f72a8c4d3406994b60b5c8d085f7180601a206ec5ef01f64d6c06e837500d104c630d8af6824317dc906855704e1044e2b7866880330064151885910162c42088c2530191042617980aa8207040c073d2e701ce2dec50d814881cf09fc07392e705c6040e0008b7c81cf26c407385d916f9039e0a480e716ea17dc0818109136204443388f7f00d201948b441098292039c5ba89b10bee04247bf81118b862dda084c0e716ea26c41bc85db165d040e0a480e716ea17dc0818b410376313a081c0e716ea04241ae8f19020504260a480e716ea17dc7bf8ecd16ed040e0a485f71f1a2d9c5ad932107361d145bf87650e5e24ec2778901028e02aa07dd3ab05ae296a074c9430222509a073c5cf1361039632a91b681c719d48c640ab800202ac62d40df8c3a10fa055c0a90155037652d905e819b144405f40c985461c0a055cb0105f2302a054c2e708de1a22052c62514b1011e0f4879b04dd005e32a85ef10d6005a022c25308e5008e4c3896d07c2254200bc047002e18f405240178862) (ReplayFast.packedGroup 6 0x4db41f4806501d600f40ae80590756089400b800b0b6601bc1328485120901f63838d7080df05f44af87d912c50196004803d0bde18a49df91730c36016603286d4809f00748d08c0305ae2faa00fc7f30013005c32a8019003e01bc322863f0ae24834817868900120b9493d90b90f6e0c7403e8130803f01bc07a85f7013e50ec32a93bf00b2007c348866f2786120a00fd3bf01ea00641ac8a33271e021402780930136007ca13409b8bee027c1c18c9a812702dc0828942809f1b540274085a77e45cc2718065009f50ec8ce8019063e013c0984059a6fa450200ac01900bd00261c180190bee19540508059002a02dc0d580850a7a4a7c0049173021e00040e282e9043e002c0498571013e116a049c61b110a1664872408580b2006400b85f70a8602149f18dce810b005c02c8543002a02dc049806f8032373a00ac01700b2152402c80a1002e00542a3869301090056066809b22de15cc02c83830032043c000831f002a088417483a900dd026e04d80cd89263c4204dc10f0032026a02cc1a91e02016403c94270aad01662fb81f104e20a9402c40b59ab602e2059d3890081028631d80a10bee19342c38649129a06a415c933b0241028600c8383002e007c05b82bb021e25142a2409ba4be0ba4000800b110a026c6818213193d026e57882131375011623982530036026c12040199a220b9c02291df0032028415185f70caa05544b28267049e1a7c059841326b6186a059c5f7003202ca022c0190bee0a8c13880170caa03240dd87b880333d044a1843b070610b48f980450bee195400c8736808b0a8c2fb86550d261c3c13680b508760e0c02240b58bee1954349826d0167005c06491df28864eac30d80a19e82005c32a80a1048a02cc42c80e5054d02ce06d80a19e821a442fb80b3047a21e421d80b502a60284a0340b59e8202cc43c80b5047a005c32a9085261a145a059c1130546005c32a90850bee1a445f381ef019a02cc0bd8201022105ee0bf88bd0519044e08980170caa421415185f70a2e104c20c858b1621044e1518f4104b23d0418c94270d22054c05080170bee032206dcf410632509c32a90850f061c3c12280a101670a8c4848b608143094c8f293530dc1024e349850902a6171c385408783462d7a03ec5ef057a013e0278595043617244df404f809e089400b839d00fa03ec449862505520d743f3855322e61c1c043407d844a005c8b9807d0a12150c50685290b921e6203ec39d271d013e00b83a905ae1c6a025cacf02262b7201ec7f3277a013c01e83d1007a012c16487dd05ba0b2c00b8247131a0004442807d035a165c2cd90bd1f76189414c407d842e0004141404f809e0004499404fa77a0b242f7804b07621c4c01e82cb05b6091c00b83b109ca33d41ae804f000228dc0508885139a28ac4dd90b70b2602ca027c0010b922212025c03d0bde359c12380170d22195433c834f0ffe21e405a843b261a3dec067915b211208a403e8092807b091c2f780170caa1634787803d0096013c05c84351ef608a4049c5172299013e05a91f30a81012e01e85ef0b1a3c3c2c28de31c26012c32a864b0c7e013c16d88b9017201f40bd87b71b7e060203ecd4103964f6a01ec5ef0b1a3c3c2c28de31c26192c01e842d086a01f405c88570332024a03ec03d0bde16348d0842d05920ebc16e8017048e206412e84e4807b0b242f7858d2342161431f83af1e1e378c709804b0caa192c02782dd0596091c00b8281007a0ec440c84e521721c6c3ce91d305ce28849ed818f055601f448a83950d82092c4b9897f274e253a01ec5ef0b0a18fc1238281002e00f416d86550b1a192c0278f0f1bc6384c0258209033e036c275419f8d6229bc393403d8de217bc2c685850c7e3c3c6f18e1300961954325804f0876509c81e81a5033e00f2140c5ef0caa0a0203ec0170c3a01f446642ab802e18740b0807d2621063e0c7816113e206c4517418f91c60bfc47e40c7831e09ec06386fd05550b762f7919d0b0a18fc34886550b1a1614325947085b70b4c17187f285b30c6c0d4930685a7000417a42d1855218a2165c5ef159a0884164c55d21910af636587cd0b19013e02782bc858b115418942478bde1dec12342bd8d224dd20f6c1ed0fe50ad6951915c83cf12dca2040d583ce3dfa039c07301a90abe039830e855701cc1ed429f80e61d8a14dc07324290a5e03991ba8027004c79a42918d564612146c58b04a5021622c80848513298c66a4261908e0d844ed415d8ca617bc3448d111a82190431f87b52386027c8d08de30712141c9c4815c83eb07d412ed3bd0fe507d635081f504ba17cc86180a70baa16ec51e425d8af613f212dc1a70a81092e5b5830112cd07d652080a681d3134c9c340a7814e05bc035c5a3000201ac22793c3053901ae125852b20ae1fcc00b81f501d208949e1888514860ba40358be483e317bc0f8424b849603949dd8ad284974ef467f41ef887610b40728a8d0a2e0cf48ff863f14dd03962f7843b01ca3d041c190230032250a0b7cb6f05e631420a6d2e325bd02b65f08d7700d628ea053c0010b46029c62982f3015904b617f8926815b029c5b885d9135d029e9e18cf0814b0514724407180e2097412f8ef280e33ab412d8eb080933594257825d210d004e0a28e3e800b095417d8297014a)) (q (ReplayFast.packedGroup 6 0x26a058c699002209d432a865701620ec4329803301b61b24935809b1c32097c0a1816707d200041598e4881371954329811312d5021600180110caa194c78b8eb1047200cc0898dca8073020c090800302120f1c1d8846d00221954329865707f210ac20b92cd00c2062c01c8f171d6208e401987871b96121c63b85b7016500e6030823b00723af46fe841f005e0abc4b5878704fa09ec2c784891d963adc4528ec6807300cc06d86c924d600e470c896b0b1e165c30a8e268107048408483b10006004404183f9080a105c7608f1b01363872041c121000604241e383b1017611b40088083019e255c17681671d823c6c01980db0d9a1bf422280b90a9a06fc0c580f31d31020e32a865701620484001810907620044329869904ea03fc1f48001020a3ac47048e3d1182020c04282b2820b000c0008699002209d432a8653020a08446fe41058476000432988e681ff0184008816701fe3b0478d8e1d046e3174965814281ff1a6c32a86570696041407f814e8243000c34d86550cae04846f0834b05da101408280ff0262053e31792f50311048609080111b9a000c6e08237021202ec1e3846d0d36053c06789570f56111405c816704aa15340df8dbd0ace06dc0d58dd4829f048408483c71bba000c6e080111b9a0ec432a86531b6204c40b381430dae48fc0899458826337040088dcd1b62097c34c82750caa195c058865307d200041598db4824304241e38ddd068e000c6e080111b9a0ec41fc84171b6200e436b923f154251640ce8dec817719543298a510006004434c83cd024204c405d410f9b8215f46ec40bb879a0484126814f0c2e043c1e6846d0006004432a86330ca600043588b970fe6084419390231d62370475e8e791d5a3b1c05d80cf04ee015411d8191084a0a5c038c01100e238246fe82571c09053e1e686550c6e18cc329814e821f0f3432a86370c66194c087814f8b5651ba087c3cd024211b400180110d32043c6df833d0fe604c696a826e8243195431b86330ca6027a087c55b099a0a42075c0d71f0d036e11a924c817b04746e8404f80b2195c0278840815f004406280611e2e1c7c24481451c79026e11a89350071018600880c5017a382201fc0db1bb200fc6e0400380a6043c04d8305000604241d880eb0022195431b86330ca651bc2ce85b1079a02bc17492d700020c0403040af8ca61954a37858f0cae022447780af1bb211a46f2410f800603bc008869b0caa194c32b869903c2081c0d9859d140e07a404488ef01e21644030409b8006042407586550ca6026ca37812b0762163c057409b824604ac236869b0ca6195c6de8dd51bca0b340d38145090e24949e88db9223e05a40e840038caa194ca37810901d6026c1d0810f023a163c0088db51c7a391c71a87d71b661b1c36491ed24d6478471c8e07002238f412a826700061df46d083f907e23932087c0110caa16a4a448e55040e36d471e8e4704fa187c12a89108137043c04482e10135044e2c7946e8223281c103410f8c6e18cc3cd85b0815f00c432a9261040e00440918111057e0b3c0878edd015e3c4a088c2550022194c34c82e902220c9c2438047028a3ba40a78f1e821f00c400882bf059e043c77480af1e3d043e234810e8223004432982e908c60cf2087c65705c22bea084c6550ca62942082c6550cae0d2c202838e80a7014c00886550cae1a6410388f71b6e0e3c20b824081d7195477c80eb1ba102be1178279043202ba075c0111e1a08ec07586530caa167432980fb8002327a075c0110ed9016e02d80cc81cb0f0c7ad40db806a00cc75d40cd819a482c6ee40cd876a0ef46ec40b78002230a059c6ad11bd028632a86530cae085c46c879703f21ab46b5409f8b6251ba037c00100dd026e32986550b3a273c17c93e11985004600086530136004417a40618caa194c030409b8ca61954037c06f0b39024e63c8c750bfe31c2042c1fb116501be17988e480cb1954329946e80a301443d4405980ca01645b18dba80cb01649df805900ca4a746dd40699466003c99f406580de2f1c034808500de346c333862700b24e1c251806f1a0a346c03286531a822d6467e8305160d021603787d080d301bc03487d1010a45c402c408580b2113c004866f00ca02147bf87550e961c5c1f2408580de2ccc102806980de021403486a7166501a602c844f00ca01a482f40858ffa0162037c08500de223a042c05901f600242de8da280df170c07d406581f61a7434a806f111e173c0328da280df016434e869510ba1bc2032d20d0de101660008d38809f12d40f3404d800216dc4424015800219bc026805902c609cc0278015170d013e337804f137501663378677110a01342e189ba809b013433794110cde19dc2e18884809b01343378898809b0134337801512910136026866f24650136026866f009f19dc2de8884809b19bca0840499aca01246349020807b4d54026401f802a4d32004d3bf003e4eec00f829500b2002401e85ef00c9007e004803d003e005c2f78109009e190431f86730b0a02cc2a485072171013e027801f001200f42f791690fb6019630d82d0809f0b9c00f8009007a005c2f786890c8218fc33991450b0a057428280b2803f007c9c3812505c645cc4928ec300124eec17386890c7e1ed46f185ef0b0a18f404f804f0712) (q (ReplayFast.packedGroup 6 0x2942002c6550ca6195c21b843100b20e1c01a8f2c8007000c017803280070084006800300661a6c31c842d000a13fc266859e800b000c0198437000a0fac0018033087600342368872801b00840018033006e18dc319800d0b620ec4002851900221a6c32986570c7210ec21b842d16a200e401f86a100021abc01e88850b7e17ec05c84ff1b7e0b64035833d00960c1c4f286b6809700e43198653006e18dc00685b1000222147a1859b1db100fe0018033086e22d4002403d800a000c019843716a210b421d853f269500e60028003006610dc5a88c6080430014001803300f610ec0d2400d8cae000c0198437085a001400886550ca61a640068039000200845a890c30446089c442801b03c209bc738807115122b245618ad91502238415883650095008601c800d000600cc21b80050c6e096c29d861104460084a1340398066000c21b843b000a1a6c0d48164801b000c00886990c524b5434d8005000600cc21b843b0072004432a86530d320034137846d011236fc0d2821103ba39e472d8eb11d5a3adc1968c1480731aac03b4037800a126c0d4803300061a6c31c843b086e02d2019c03300b20f140198003006e10c403180bd1b6900de02c86550ca6195c1c38dd9006b00043f640338066379401b8059019a195432b8033007200d46a480111b9a08dc6e040398caa195c20b8386806b195c32a838707f200cc6a48db100223734001861d0d32370413a8c0504f209dc6e2824d1b9100ce00886550cae00cc01a80371e3e3d6c1c3882706920fe4710935504760a4c7624037800a156c329865709221392019c03300b2195432b838700b500ce02c805b07f2004432a865700623c5c20b8e1900661df412a825f041a3af2019c0111e2e08d40298ebc80630ef402c40058006195431986530cae18e401c800500b200cc01884a123de0e1c2188cf5077a3da2018c033000a016401c80030caa195c0188431070e00da018c033000a016401c8031006f0f140724031807e00cc01880050072004434d86550cae1a641c38417069226044029355007a08ec028804f1c42393c01b83171d39014676280631c6500fe019800500b200e400883c51e3d00d61e18058806704ac0194031800a00e40088f2300b2195432b83bd078608ec7b68f5f104e0d241c38e2326aa0fe40304005806604ac00186390c6600142508031086e00e41eb80110ca6195c02988d9014208ec7584031805e00141d8803900aa00447c08f1f1e923da4062827b032e109414f87f4805f31f40014005800600441e3843b006600e430e802f000a3c8c7af8f4d047636cc36792130f0a048c750402f859a02348f940058006187401c8033087610dc017800502463a32002c0030c3a00e4019843b086e004401783b1032e00fc01a80311e3e031411d827b285a001415740318072000c00883b1006600c40918e84806300d40cb80c5047609ec6d982af0d9e108438881fd024600c474c8145090e50ca01fc3c702463a42017c3c707620044061802f1e2611b411d91f300ce3cfca2286ce805f00440178f1f047611b46d991f30d9e51147a4402f8022195c2a780ed0f22510408186cd01e21bf4017811d1c7a0cb4721846d23e500ce01c80030c3a00447868f3700660194744803f087610dc0288f350a9e01cc1e38f2d01da11b411d86cf23e6484c3c28f2880e73cd479b86330c723cbc2508489115d014621d80111e1a015430e83cd1e5e11b411d842523e601cc794403f8072000c32a865700b201440428431070e00fa042c0590caa194c32b84e5092a04343f58f2f076e3cb4986838680a3016403280390caa195c79a83c107763cb47978051027d019600180390066049479a806501070f1402c40658336035c34d843703ae04645fe80b880673cdc008869b0ca61a6431c8339067e035c0328437085a03ac01981c7024a004c0658d79090e2a3427d828e80cb004419f869b0d323d64019812503823cd4031c6530cae33d4243814480c30a4c763403f87863cb201ccdd11bd21a6c32986570256048c08e8de51b7a159c6da854f028a5104243848908d233d46ee83c71bb100ce008811d02320cfa018c11d024638ba017c1910371003600886550d32078408840038022000c05d8109005e0f5c0068dcd1bca370408782370061003605d8109005e0f5c0018011001a3c7c7588f13047215f4018c6550ca6195ca378a53144a0e8c436400d8176042401783d7000600fc1d886550ca6195c062823b00c61b1c8f6800d006251bc2c783a311b210ac0008a5311de287c1b28ebb03b63b72018c1090762000c017803f018a08ec03186cf0e2202ec032858f26de331c30f8ecb1ec615f400085e0801b000c05d8ec5005e3d6c2be823b0caa194c006402f817600bc9c48f75021202ec0178de500223c7c0018ec500660f1c04d8f68805f04241e3846d002204840418039005e02140618e851b7e02bc791402f800600bc08483c70176255c0b380cf0072020c09083b108da00c401980db01361b3437e8061014a02c47b692891d2a07243cb40b1834a03e4222406182ce033c0bc8e9509a24a247a189391ed900c60628167019e01541e383b108da3af420f809b006238cc0bc8e7916f2031c3668eb70dfa24e49448ec6805f00e40418121000604241e38061010a02c475e8dfd005e) (ReplayFast.packedGroup 6 0xf54021c46f22d100769df919d0012034c05c806d0656466c8b9801d0086449c5ff862501a2042c50280c8821716bc18f813d0216202410d40c981a216bc8b9831f0192016445183bf10f9042e02c813d112a437a064c0590dea24641849109058502e6023866f22d2011c337812b0d11022e819808a816f02f405b927301d9021629d800480af02f417980e6808f017c022c2d3000f17cc003800d054610c421e8044800f02e415180190be608cc033804f038e4b5c0648441019e3ce412092611ba6001a007cc370f06021408580970172074c007800505460c9c2f9861d04aa47a4023919b228e017426583f70c120ccc13c805707c6487c0ac829a810b04bc3c1808501720a8c0988005234a329422082df100647a48e3919b0a4504c605c85f30d220b7c064844123ca033c0bf412f89322164097813b02620b7c32388a08263216405c879c814b029417b80da81733d04151843b017204c48f981bc826317cc21d82a3085a0112096c2f30161000600088f28247000491a4121800250c2049c0010125007e000801e823b000465d411b800206d208cc0011131044e00089dc82230004475410f8002273a014c0010051043600088e48213000447d41058002215207fc001190103e6000936281ef00044a040f3800220ea076c001188d03ae0008b6481cf00045a340e58002235206fc001131103760008b2281b7000458540d780022bc2066c00116a9032e0008a66818f000456f40c5800231e2061c0011ae502fe0008d94817b000461a40bb800231d205bc001175d02d60008866816700045ce40b18002279a057c001146d02b60008a80814f00044ce40a58002242a050c0011375027e00089fe8007000c1f8409b8b76016204bc0011b8e31c204ac453000902360c989588117241c02c4089902a001201aca4b00690216033855280f713e40024077a4760012039c2f9197d008e1fb800b00b217742e488850ae211b41c0838500e6005c3da85ef218601c40aa82870b5e4e2c01183bd0c4a2452011c0590bba172444285af00163edc7dc83b921724c4c2a486251f7605840e6802280e70e141c083f700b217742e4888508da01cc21f850b09aa22a47dd83b91f6e516ca2e89e901ee17440f287d480e70e0402c83c5087e1354a2e829880e317bc039807105d101ce1ba857100321ed42f7880d0cc20e9a038c571020e21a4163406b86be0162033c00d0d221a4c34b800500d6019c6b681c70e020cf419f899f194a4d2c0c181330a45019e03581c700e2025c03381c70d2e083c92340718d2e1a541219451030901ae34b81c700d6071c34b86930d2200340b383270e020cf43cd88c5194a025c133934b00e20fcc0ac84cb07ee1acc304921f2522015c768832880e3071c34b833d0d221c0419f8133151d01ae13480bf0309019e349934b066100360a4814b00d601c400680b700e201ac0a5800d070e05240338a5080e301ac00c80f50e1e098c045844280d70524287843709be2cb42818a35000201ac2fb920d0e1e4a7c1c18969073e1ebc527406b829210dc037406780aa16d48cd860080cb129c02c40638be2004a012c025071501869c388dc8007000c1ab405b8006476202ac0032459014e001887e80a3000c42d404f800640ba025c003281100fe00182b6807b000c0f5403580061942019c03306ee4dcc01984d7270e40343238c4f0bf22372019c001279e24ba017d39113a9004e001869e8023141c002400d8006143c0e785f901ce40bc04b873d10d60254a28820b048500160a6803f00664e1c2518005001a3b0c3fe8b59288234bc18280110d1a07d42d1400d8026012c01987fd145a00bc01a803f07f2037c01f802f006a016400681711471003601985a302de07d40064013807e00bc0198005007a00d402c8bdf0ffa071c1738bd7067e4ed40b8828b0ea61d3c2d186bf0ef207d43108012809700bc01a805906be11941fc8033000a00f40e382e7067e012c1c3804f05463d841038225015a07dc846404f807e00bc1fc8035087d012e019803d006a01640048f61044a002c10985db1af500fe0198149000900be01a8033000a00f401f822b005e297c025402f805e00cc002803d006a07d4025c1c705ce2d640b98931064a05dc39e403f806a00cc0049387000a00f40e382e723723d841128207015a07dc01f817326da04d41fa403f825a2cfa01ac033052a00cc9dd8033007e25d41d880a7006a328c57d804b195212942d68033001200d465883b1014e17fc657404b806a00cc01f8005264e18f46af8aa8807f00cc9dd803f006a00cc27186d513e616f4656403f806a00cc9dd8caa807b4efc019403981ba4c0a01bc5c100b100d617882f915fd00ce000829c805f312c1798b6880430d8c02c401397c200245f14011a776016476194410ffa0b9c7618d3b1a5e00247b08d3f1a7a4ef40ba85a2801b002451d4005800a0bcc47f400592460c0457f40038006049c0018005001a0f540088f0d0006194c32b8f3500262364050823104923ad2009c003090e046c009400d80b2000c0068f2f07720082006c0590006003479683bf004304a479a400d8006195432b8630800b001400186550c6e18cc329800d079e027c001800d08da0f4c79683d51e6a00447868cd91d6a447c11b857d03861954329865710dd003632980050caa)))) (q (q (ReplayFast.packedGroup 6 0x8ca015cde3173500a61b28122804f46841b94023820213b2009c0d50025007e03c865a803701ac5658e0b2641003e1698005801a08ca000c00111a6006a000c00f00020df41c28a508003003c002838106f6514c236919d0046110c0009345019e07540a34001801e00141bd8001003e142c90687ab126e0304052810480470e041bd801b088603640678115020e11742c18860803f006c002857106ea0dec000800f08da007c1748c2b0cfe078ca1a821d26f23aac330401f800a0dec007838128ba46741ba800108da13546158383004e435c0418fc0800b048c000800501de173c00f80a7060600a4072401f82460014077801b0002076400f800d0076173c07d401f80360004091800501de0764007801f00750016011800f000200140078001018e0c0c06f802988c21fca011c00f14a100160b1810f0602003406f4001801e04bc528800f047e046400783d1078e00cc771837d003611b40008475222e05b448e4001801e04bc09185cf015e003c09783c706de0df41e8801b08da0d7400080a301a611fc9c48017000a01040708677246e00ac01e85b08003048c0198ee32442025c01980010ada4c841f0839b0c561d1428d872f017e240c2f4401f8602044200bc0d300f5003e00b8029017200ec00780f6802f006c00b83d106fa0f1c8ce846d12ba05b400f82e902a1007e00387ab02b5005e00b81230216047400b81230216001c0214017803647440248017003e001c060401f813e0be400f4017802e006c8e8838121724eac1c2919d0172013403e8023046201cc415940b099601c2039c5af0c4a01ca03ec01b08da07843cd88310642376a039c571058e0fb2026c01b23a2012445e8017070242e42f793ab0ae24674003880d1bc64e240c381070ab2045a00dc01b035e006402680b90196044c090837b0245013600d8073025e51ba00cc01b035e01cc03e804d062a048409780e30032027a071c315009206bc09080c1814e0c0c072404d80360dec091804d008d02b608085ac80fb006c35082f900760bec056401b80fa006c1e880e301820bf42bb86810b7a19ea060d387231a18f40748b1d0182154c9ae40e9a70e16f407480f9270e149207cd387134903a68c6863d0aa61fca071c07d00360f449c380090aee026200dc07d01c601cc78c80b9003603a407c809b1492021c52e81010a3e3b0c4fc85330aee234207ccf19001202e45238a3114aa040407c8ec313ed03e678c8a310a3e14cc2bb88ce81d33c6400482bf0242042c7618a1d197e0bf417d89790aa62b5a03ec0e900e604bc03e8037198e042c6cc407d80e604bc07182bf01d244c41e9803307a23b8c8d893870c320c8c07c8d991982367c185807c81f34e1c8d882bf1dc60c8c15f8cc7252e08942de88ed1b4e0c2c66440e380e603e40718c8d024e04be1bd879281c703e4004812f05c6038c04d81210c1904be004812f270e135c095412f81f200242bb865f138216f45dc40f981d203e45fb800902560f449c38577018103e61718ce900e603a480d84d705c6042c07c8009050903e621f83811b3103a607c938701d2173c2db8ce881d303e4074837b025e170c9c3860c825f4e1c14240e98c3a01cc07440f98c3a01cc26b80e9814a10fc1c086ee80e703e41bd807301d204bc5c085c3136504be2e785b7136903a621b8b85198e16f45c64073886e51bc074812f27aa03a403985c3164d04be09782f90b6e173c07489f8825f03a417c8cc90b7a331a093c1270b8616f45f84127998e16dc4e340f981f203a42bb8126825704ac04d8121138d04ae4e4810b17d9049e09380c1006f00dc0908cc6824f005c093809b0131049e142810b19d103e60d78315006e048400b8cc6818703e405f851b0185000e33b8691000601ea02cc3b700b104862e480588217175402c41018956016207ac4b100b103be2e6805881bb139c1f740db89ce465a002c4ff00090356284800481a7141400240d188b20012051c693000902861ba82c4808f011c08c406d8b8a001201dc03b008e058a01dc61d00761672025c4a50b5900ee03680b30076011c119805f02c6012c040c0a3035d012e006810301b615c404080cd08a6131408080eb26c2012c1ba830d02be035a040c16301ce003434985f701e6119405087470e9e034406480591bee0d7c2018471010203bc0e3916081a3119407582170569028623280a1020603cc3bc80a5019203ac10b9330819317dc06a87ee814b176c02c40a38b860282025c1951872016201dc047000a17dc05981630076040c119805f00ce012a036c3dd00da058c0598103007600140dd8e1a80db001c06e82f101b5012605c815480870484053403b812e18b4073865901ea029200dc0c901a2006c23380d1277e00ec11286250bf6034c8b980090172010c25183d5027a138402c832b208616ec0248a550b5a291a024c5c90b7628c201dc0d1277e012401d806c80fb089403e406d824e1a3a01dc0a301a60f5409e806d12a600ea068c6d5027a3d82024c01b0192119a00dc0c9277e467406980b9270e0f5409e84cf00b201b4195919b09c23d8400d80a30446002c0248809010e0344624822d076a423a068c9e114ba29244e4830d032901262518009017217ec312825107fa012406885bb133103460438a5d0b5a2922064c01d1a2204f49c3401d803a) (q (ReplayFast.packedGroup 6 0x112400b8023089600660158080802f163c0458005003211f200ac597002616f417f856b05620afc30386030cc61a84351809d01860054011808b000a016c02c40158056020422587a10eb2122c252843700bd004e30182f9016a00241798044800f1aec003400f815a001a006d275000d002e01f8046800f02dc003803b001a004c0038027044a04a405d811f005e220c00480150016007403d80d500b6081c411400b802a00340098007004e08940058925024a047c0948095005e002405c82ef006e060403d9051001e005a01bc8231a6e502a00ac1ff000e009c00680b9012a2494092811f0252004c4418f050302033c22091f3082e0102006c0070076004c0688095019a003401b88770029010605e804081a3004c11240cd8252001a050c0a105fa016c06a88fc8197035402d40c9809e02c200bc913121e040c5758ae711e2018c57485b70362005c8bf890c80f7002c095821312b20be403d404180823f1a03dc02301e2020a035c0b919c501a6011802100d601ea024c2f30091000e3d38002803f007c03440c7803e07b2062d3f70005002600480028187007c14440c1803e055a05fc81f000502f600f89be8177007c50e40b79d1e000a05ac01f073102ce00f84388163007c3f940af8eaa000a056c01f111102ae00f82c28153131c00140a7a7e6000a052d27b0005028600f939e813f11bc001409d803e1b8a04cc6d50005025e26e8002812b13840014093a2d2000a048c6730005023e33880028117135c0014089803e325a043c01f1381021600f8cb68107007c49e4081803e293203fc01f191d01f600f8c9280f7007c6484079803e32d203bc01f163901d600f89a480e7007c58d4071803e2c92037c01f197101b600f893e80cf007c6644063803e2b8a030c01f1771017e00f89f480bb007c5554059803e2ab202bc01f1989014e00f8cd080a3007c665404d803e32f2024c01f173d011e00f89d0808b007c6094043803e303a01fc01f05e6269201ed49b000500ee2718002806b007ca074033a786000a018c01f031900be26d8002805b45cc001402b852a000a014d3bf0005009e2678002804b007c6e7402395f6007e0548002803b3e6c018904e803709845a140178172089403a800a8023028c0088062802b00dc5c680a51369004e7b08002801f084c021400d83e6502a002c00322d21904006800100090036001851300c10016001847d0d3a3a4c50c848122764e1c3988005001a4a5c1208dd304e9003600180050e62034c34e803d270e02e400e86d505de1cac04588f7001a003c02185de801f000c9c385bd0131003600193870daa33a400180b9270e49dc0019387169e20a4352905c800f1a3c0014005800625d4004843e8007017c00680050036000a002c2d3000a003401e8015004a00540098015000e003401e80170186003c08d82f30206035c08087f0802b001c006803d008a0052003c00d0066005c0078045000e00f404b82d3007648e4091856d05e6024c05b4017801a005c04a921b0465005e169800d008a00f401d82f3002b02ac07680c5012602b2007c00f002a17dc1694015808a01ba007c00d000e011400782e1002a028c04a803f01a619fc01e843f1dce3b8c991801700ee038403f92231d0e3274016910f1dbe1e8c19b83cd006a0b54163401585c2003c006803d01860bbc02b809707c20ab487b400f800e0114006803d0a2200cc683800f173600bc4c780151b2e094c0478446802b0114170805d001a0e040198007173619fc01e802b004e1e2c2a48015018643c487580591f95005604a80510111003e0068033008a2942003c01f05a6001c0068015001e008c0198619007a3b9c448804700520fc400b404780920054169800d000e003c011803301420ab40234049801a005416985f71806003401e83ae808f00541698007001e008c006837b00d900a6006803d05de030c04b803b01ba444c17983e10179008e011843e802f025400b402382d6003200ac015003f000c006801b8a22014c169401585a600ec02381230b9e04b2006c2d3001a00ec00180530a2a08ca006c233001a1a44001804f05a50036179801500be0b4c00680470c3a02ac062810901da024c2d64015825a011c00a85cf0245005602382f305a6017c05a812d00ce170c03881ae80270bcc0594003809203fc169809700e6000c243802301721a4402680e7019a3c249ca80130bee1672001c04705a60124012804905e6025c00d80230466033407980e70102017c00a86b106321eec2fd86910542007c0018029042a048a014c3650051000e80080d101aa000a014c3e1264238ec9fd401b8046033407980e70d221464042844d012e174c00d8ca10ed606bc39a80c900524c82011c049007a008c012c2f301d5008e03c8023012a486c039854d017210fa011c0790a2603f402f81c703061e7c49b877b00e61a44011920d012209ac96b88750f1e036c90d80248047144c07e81c70306050404e84d9004501e607f804880e7017c169804d000a040a026c2f300930b4c02f8005009206bc05c80bb0b8602c2024c049017202ec05a80b1009a1a44038c0c90149012604b80bd046602e434880490219013605c810c809303b4055920d1b0603540849394805f00bc21f4043810e148468f401b87c2006a020d0dd00b2437a01ec4c51e32) (ReplayFast.packedGroup 5 0xbfc02e400d801200141808082801300a401980150012003c2c780610426004c348800d0156089476d4013802a0074019800f0026005c00f8009000201e42c780610426006c01184a50031007e02a8024803b004c00b8009002a003c01980610426163c012801b007602e401b84370056015c112807905de147485d401b8002008c01280b9006e015c11281a100aa013c03c806901ea00fa00bc033001e077a00ac2f9000900260078005004a002444d4013801e00cc09c400f8002008c002800f00520072007c0130b7a003a009c5bd002a15ac00280250056004c2258030802700ac009866b05621e8400b87c1010210dc5c5805e802b001400a802d0061005600282b10029005e00993e727e9003e0358024800b00940028017015226b400f81ff000200144d5800f001226cc010806522ba1d346b180b919c6199401b801b0ec1007e002898c802f00144c68005004a07fc00080051356003c08180f50172338c00489b3004200fc01b400f800a009405c8ce3007a26d400984370002001401280b919c600ac4d689ab0096040a002c017001e0014019803d17010016012800f002e00245c08099011e02e45c48029017e007c0028102801f00bc0078103002e048401984371709003e0208120800b000400b802501722e245a68027001e2d7417d8f45026e29e400380048083010400b8033004a02e40158b8916ba004c2d64041808200042518017004a024c00480910c7a2d345ae84a5020601540ef4041802e01040198a78802f005c085404185f6009a01fc51d22f5009e01380038172000a01bc0a30195009e0198073006e01dc014807100c600040478099018a02942518027008900de03985bd00e900ce0048024805f1874012c0b1016600d42e180c1004a00cc063802e806700d405985cf016900be00082030bee00a47bf80af069200f41c44025816600d42e780b1006a02d448f85c30181006e671941500e90016000801a800700cc01286910192000c21f4001805e00140498641000211f200fc0370d4200fc0478099018a029400f800f094600bc020804506160be4081868d1692008436e80a0808b02040118021089645743a1874f008a042c03a40458dee15b4718806e808300fc06280990946003c350803700820204055868d00f1010604c84a306160be4081868d16b900fe00980c0806f00742988062803b0be402440138052007400986070012272c2de8bee803b00a4009860320ca004c00e8029010d00760908017813e0292009c0130c0e09fa009c013042600d2009c2f900250056010856b00ca19a2009c0130136004c2b582b10cc6005416087230f42))) (q (ReplayFast.packedGroup 2 0x4005802b010202d40068003004600240588037001e004c03e808500720142009c001005602040118099094645743a6874f0eca004c03f804d25e601ba009ce31222a02241f08052801f000400580b5004600241b2803d00f900360048005014e025c03380930c7a0032005c0b50216002a006c00d00aa) (q (ReplayFast.packedGroup 1 0x23c01280930946001c01e8021060201b42bf8010800f02c4004808f0006001c0494009801200141798042800700bc0128003001600f4004808c8007) (ReplayFast.packedGroup 0 0x19800505f200040028023016a000c01a81f90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35847 : (runProg 6 (evenMask 217) (s35847,get4 s35847 0) p35847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h75 h76 h84 h87 h90 h93 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4208,Z6923,(R u1 Z3 1)⟩,⟨Z897,(R Z5126 u84 84),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5509 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z6050,Z2828,Z2828⟩⟩,⟨⟨Z247,Z4488,Z7500,Z247⟩,⟨(R u7 Z1143 7),(R Z5206 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z5591,Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z6302,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,(R Z4945 u90 90),Z7778,Z484⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2347,Z5686,Z2347,Z2347⟩,⟨Z3498,Z6468,Z3498,Z3498⟩⟩,⟨⟨(R Z699 u94 94),Z5048,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R Z5403 u90 90),Z1755,Z1755⟩,⟨Z2596,(R Z5832 u117 117),Z2596,Z2596⟩,⟨Z3782,Z6690,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4279 u90 90),(R Z6982 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5148 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5525 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6086,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z298,(R Z4636 u117 117),(R Z7588 u28 28),Z298⟩,⟨Z1222,(R Z5234 u93 93),Z1222,Z1222⟩,⟨Z2236,Z5616,Z2236,Z2236⟩,⟨Z3211,Z6338,Z3211,Z3211⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4970 u93 93),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5349 u90 90),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2413,(R Z5704 u117 117),Z2413,Z2413⟩,⟨Z3550,Z6520,Z3550,Z3550⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5073 u84 84) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1794,(R Z5419 u93 93),Z1794,Z1794⟩,⟨Z2651,(R Z5863 u117 117),Z2651,Z2651⟩,⟨Z3835,Z6782,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4344,Z7073,(R u65 Z62 65)⟩,⟨Z1032,(R Z5169 u84 84),Z1032,Z1032⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5549 u93 93),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z6132 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4904 u84 84),(R Z7633 u28 28),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5256,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,Z5640,Z2270,Z2270⟩,⟨Z3337,Z6378,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨Z1659,(R Z5366 u90 90),Z1659,Z1659⟩,⟨Z2446,Z5766,Z2446,Z2446⟩,⟨Z3668,Z6572,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z790 76),(R Z5089 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1833,Z5444,Z1833,Z1833⟩,⟨(R u52 Z2672 52),Z5974,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3882,(R Z6829 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4408 u93 93) u117 117),Z7303,(R Z163 u12 12)⟩,⟨(R u30 Z1090 30),(R (R Z5188 u84 84) u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z5574 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6248,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4927,(R Z7735 u28 28),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R (R Z5313 u90 90) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),Z5666,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3385,Z6422,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),Z5027,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1724,(R (R Z5386 u90 90) u117 117),Z1724,Z1724⟩,⟨(R u104 Z2491 104),Z5797,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3727,Z6620,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5110 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R u52 Z2690 52),Z6006,(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨(R (R Z4128 u84 84) u90 90),Z6887,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),Z6933,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5130 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1953 104),(R Z5513 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2839,Z6058,Z2839,Z2839⟩⟩,⟨⟨Z270,Z4543,Z7518,Z270⟩,⟨(R u7 Z1149 7),Z5220,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z5595,Z2194,Z2194⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6310 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R Z4949 u90 90),Z7799,(R u76 (R u75 Z523 75) 76)⟩,⟨Z1557,(R (R Z5337 u90 90) u93 93),Z1557,Z1557⟩,⟨(R u126 Z2384 126),Z5692,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z6484,Z3505,Z3505⟩⟩,⟨⟨(R Z704 u94 94),Z5054,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1760,(R Z5407 u90 90),Z1760,Z1760⟩,⟨(R Z2610 u116 116),Z5838,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3803,Z6713,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4287 u90 90),(R Z6997 u28 28),(R u65 Z33 65)⟩,⟨Z971,(R Z5154 u84 84),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5529 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6100,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4656,(R Z7593 u28 28),(R u7 Z312 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5239,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2245,Z5625,Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),Z6350,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4974 u93 93),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u30 Z1608 30),(R Z5353 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2424,Z5715,Z2424,Z2424⟩,⟨Z3610,(R Z6534 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5077 u84 84) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5425 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2658,Z5868,Z2658,Z2658⟩,⟨Z3841,Z6795,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4375 u93 93),(R Z7097 u28 28),(R u65 Z66 65)⟩,⟨Z1047,(R Z5173 u84 84),Z1047,Z1047⟩,⟨Z2083,(R Z5558 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6142,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4909 u84 84),(R Z7648 u28 28),(R u71 Z361 71)⟩,⟨(R u75 Z1370 75),Z5275,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u76 Z2275 76),Z5644,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3352,Z6392,Z3352,Z3352⟩⟩,⟨⟨Z615,Z4996,Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z5373 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u103 103),Z5774,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3675,Z6586,Z3675,Z3675⟩⟩,⟨⟨(R u76 Z797 76),(R Z5097 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1846,Z5452,Z1846,Z1846⟩,⟨(R u52 Z2676 52),Z5982,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z4056,(R Z6844 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4420 u93 93),Z7384,(R u76 Z182 76)⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨Z2151,(R Z5578 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z6260,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4933 u117 117),(R Z7744 u28 28),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z5670,Z2310,Z2310⟩,⟨Z3412,Z6434,Z3412,Z3412⟩⟩,⟨⟨Z653,(R Z5032 u117 117),Z653,Z653⟩,⟨Z1735,(R Z5391 u90 90),Z1735,Z1735⟩,⟨Z2507,Z5804,Z2507,Z2507⟩,⟨Z3737,Z6638,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5114 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5488,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z6018,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4147 u84 84),(R Z6891 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4260 u90 90) u93 93),Z6942,(R u1 Z16 1)⟩,⟨Z917,(R (R Z5134 u84 84) u117 117),Z917,Z917⟩,⟨Z1960,(R (R Z5517 u93 93) u117 117),Z1960,Z1960⟩,⟨Z2856,Z6066,Z2856,Z2856⟩⟩,⟨⟨Z290,Z4564,(R Z7527 u28 28),Z290⟩,⟨Z1196,(R Z5226 u93 93),Z1196,Z1196⟩,⟨Z2220,Z5602,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6318,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u75 Z531 75),Z4953,Z7839,(R u75 Z531 75)⟩,⟨Z1577,(R Z5341 u90 90),Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z5696,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z6500,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5060 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,(R Z5411 u90 90),Z1764,Z1764⟩,⟨(R u52 Z2616 52),(R Z5847 u117 117),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3818,Z6720,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4299 u90 90) u117 117),Z7055,(R u1 Z37 1)⟩,⟨(R u52 Z977 52),(R Z5159 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u104 Z2070 104),(R Z5537 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6112,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4684,Z7601,(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z5245,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z5629,Z2253,Z2253⟩,⟨(R Z3260 u128 128),Z6358,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4978 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1637,(R Z5357 u90 90),Z1637,Z1637⟩,⟨Z2430,Z5754,Z2430,Z2430⟩,⟨Z3642,(R Z6544 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z774,(R (R Z5081 u84 84) u90 90),Z774,Z774⟩,⟨Z1818,Z5431,Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z5954,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,Z6807,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4391 u93 93),(R Z7134 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5180 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R Z5563 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z6158,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4916 u84 84),Z7674,(R u71 Z366 71)⟩,⟨Z1376,Z5287,Z1376,Z1376⟩,⟨Z2279,(R Z5649 u117 117),Z2279,Z2279⟩,⟨Z3359,Z6404,Z3359,Z3359⟩⟩,⟨⟨Z623,Z5010,Z623,Z623⟩,⟨(R u65 Z1698 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5786,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3710,Z6600,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5102 u84 84) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 Z1855 104),Z5467,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u52 Z2680 52),(R Z5990 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨(R Z4068 u93 93),Z6853,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4436,Z7430,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5198 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5582 u93 93) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6272,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R Z4937 u90 90),(R Z7751 u28 28),Z459⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5675,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z6448,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z669 30),Z5036,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1741,(R Z5395 u90 90),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z5814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3752,Z6650,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z856 65),(R Z5118 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5496,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 Z2812 126),Z6030,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4168 u84 84),Z6895,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4271 u90 90),(R Z6961 u28 28),(R u65 Z21 65)⟩,⟨Z942,(R Z5138 u84 84),Z942,Z942⟩,⟨(R u104 Z1965 104),(R Z5521 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6074,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z294,Z4584,(R Z7578 u28 28),Z294⟩,⟨Z1203,(R Z5230 u93 93),Z1203,Z1203⟩,⟨(R u75 Z2230 75),Z5608,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u126 Z3204 126),Z6326,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4966 u93 93),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1589,(R Z5345 u90 90),Z1589,Z1589⟩,⟨Z2401,Z5700,Z2401,Z2401⟩,⟨Z3545,Z6508,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R Z5067 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5415 u90 90),Z1788,Z1788⟩,⟨(R u52 Z2620 52),Z5854,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3825,Z6737,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u90 90),Z7064,(R u1 Z41 1)⟩,⟨(R u52 Z986 52),(R Z5165 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z2074 104),(R Z5544 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2952 121),Z6122,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R Z4712 u117 117),Z7619,(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103)⟩,⟨(R u121 Z1277 121),Z5251,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u12 12),(R Z5634 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3322,Z6368,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z589 76),Z4983,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5361 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2437,Z5761,Z2437,Z2437⟩,⟨Z3649,(R Z6560 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5085 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1826 52),Z5437,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2668 52),Z5966,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3868,Z6812,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4403 u93 93),Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5184 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2121 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z6236,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4921 u90 90),Z7714,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u75 Z1381 75),Z5301,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u76 Z2283 76),(R Z5659 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3376,Z6414,Z3376,Z3376⟩⟩,⟨⟨Z632,Z5016,Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5382 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,Z5793,Z2484,Z2484⟩,⟨Z3718,Z6608,Z3718,Z3718⟩⟩,⟨⟨Z811,(R (R Z5106 u84 84) u93 93),Z811,Z811⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨(R u52 Z2684 52),Z5998,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨(R Z4121 u84 84),Z6865,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4460,Z7490,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5202 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5586 u93 93),Z2177,Z2177⟩,⟨(R u121 Z3056 121),Z6294,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z473,(R Z4941 u90 90),(R Z7758 u28 28),Z473⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2342,Z5680,Z2342,Z2342⟩,⟨Z3470,(R Z6456 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨Z1750,(R (R Z5399 u90 90) u117 117),Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R Z5828 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,Z6662,Z3759,Z3759⟩⟩,⟨⟨Z879,(R Z5122 u84 84),Z879,Z879⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6042,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4191 u90 90),Z6918,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,Z6925,(R u1 Z4 1)⟩,⟨Z909,(R Z5127 u84 84),Z909,Z909⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5510 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2830,Z6052,Z2830,Z2830⟩⟩,⟨⟨Z267,Z4504,(R Z7502 u28 28),Z267⟩,⟨(R u7 Z1145 7),(R Z5207 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z5592,Z2187,Z2187⟩,⟨Z3071,Z6304,Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),(R Z4946 u90 90),Z7781,(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2377 126),Z5687,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z6470,Z3500,Z3500⟩⟩,⟨⟨(R Z701 u94 94),Z5049,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1757,(R (R Z5404 u90 90) u117 117),Z1757,Z1757⟩,⟨Z2605,(R Z5834 u117 117),Z2605,Z2605⟩,⟨Z3799,Z6698,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4280 u90 90),Z6988,(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5150 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R Z5526 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2907 104),Z6090,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z304 7),Z4640,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨Z1223,Z5235,Z1223,Z1223⟩,⟨Z2242,Z5617,Z2242,Z2242⟩,⟨Z3231,Z6340,Z3231,Z3231⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4971 u93 93),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R Z1604 u87 87),(R Z5350 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2415,Z5705,Z2415,Z2415⟩,⟨Z3574,Z6522,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1799,(R Z5421 u93 93),Z1799,Z1799⟩,⟨Z2652,(R Z5864 u117 117),Z2652,Z2652⟩,⟨Z3837,Z6785,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4369 u93 93),Z7075,(R u65 Z63 65)⟩,⟨Z1034,(R Z5170 u84 84),Z1034,Z1034⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5550 u93 93),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z2957 121),Z6134,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4905 u84 84) u90 90),Z7639,(R u7 Z339 7)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5266,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2271,Z5641,Z2271,Z2271⟩,⟨Z3339,Z6380,Z3339,Z3339⟩⟩,⟨⟨Z603,Z4990,Z603,Z603⟩,⟨(R u1 Z1663 1),(R Z5367 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u103 103),Z5768,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3670,Z6574,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z791 76),(R Z5090 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 Z1834 52),Z5447,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2673 52),Z5976,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3883,Z6830,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z164,(R Z4412 u93 93),(R Z7322 u28 28),Z164⟩,⟨Z1103,(R (R Z5189 u84 84) u117 117),Z1103,Z1103⟩,⟨Z2131,(R Z5575 u93 93),Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z6252,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4928,(R Z7737 u28 28),(R u65 Z421 65)⟩,⟨Z1427,(R Z5314 u90 90),Z1427,Z1427⟩,⟨(R u76 Z2288 76),Z5667,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3386,Z6424,Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),Z5028,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,(R Z5387 u90 90),Z1726,Z1726⟩,⟨(R u104 Z2495 104),Z5799,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3729,Z6626,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5485,Z1885,Z1885⟩,⟨(R u52 Z2691 52),Z6008,(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨(R (R Z4136 u84 84) u93 93),Z6888,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4243,(R Z6936 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5131 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),(R Z5514 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2848,Z6060,Z2848,Z2848⟩⟩,⟨⟨Z287,Z4544,(R Z7522 u28 28),Z287⟩,⟨Z1182,(R Z5222 u93 93),Z1182,Z1182⟩,⟨Z2210,Z5596,Z2210,Z2210⟩,⟨(R Z3120 u128 128),(R Z6312 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R Z4950 u90 90),Z7819,(R u76 (R u75 Z525 75) 76)⟩,⟨Z1560,(R (R Z5338 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2386 126),Z5693,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z6492,Z3506,Z3506⟩⟩,⟨⟨Z705,Z5056,Z705,Z705⟩,⟨Z1761,(R (R Z5408 u90 90) u117 117),Z1761,Z1761⟩,⟨Z2611,Z5840,Z2611,Z2611⟩,⟨Z3805,Z6715,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4288 u90 90),Z7018,(R (R u65 Z34 65) u67 67)⟩,⟨Z973,(R Z5155 u84 84),Z973,Z973⟩,⟨(R u104 Z2067 104),(R Z5530 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2939 57),Z6106,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4664,(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5242,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2247,Z5626,Z2247,Z2247⟩,⟨Z3257,Z6352,Z3257,Z3257⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R (R Z4975 u93 93) u117 117),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R u30 Z1609 30),(R Z5354 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2425,Z5741,Z2425,Z2425⟩,⟨Z3613,(R Z6536 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5078 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u67 67),(R Z5426 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2660 u116 116),(R Z5869 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,(R Z6796 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4383 u93 93),Z7114,(R u65 Z67 65)⟩,⟨Z1049,(R Z5176 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5560 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6144,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4913 u84 84),Z7656,(R u71 Z362 71)⟩,⟨Z1372,Z5277,Z1372,Z1372⟩,⟨Z2276,Z5646,Z2276,Z2276⟩,⟨Z3353,Z6398,Z3353,Z3353⟩⟩,⟨⟨Z618,Z4997,Z618,Z618⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u103 103),Z5776,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3677,Z6588,Z3677,Z3677⟩⟩,⟨⟨Z798,(R (R Z5098 u84 84) u117 117),Z798,Z798⟩,⟨Z1848,Z5453,Z1848,Z1848⟩,⟨(R u52 Z2677 52),Z5984,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨(R Z4059 u90 90),(R Z6845 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4424,Z7412,(R u76 Z185 76)⟩,⟨Z1118,(R (R Z5194 u90 90) u93 93),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5579 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6262,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4934,(R Z7745 u28 28),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u30 Z1450 30),(R Z5322 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5672,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z6436,Z3413,Z3413⟩⟩,⟨⟨Z654,Z5033,Z654,Z654⟩,⟨Z1736,(R Z5392 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z5805,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,Z6640,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R Z5115 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5492,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z6020,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4152 u84 84),Z6892,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u90 90),(R Z6949 u28 28),(R u1 Z17 1)⟩,⟨Z926,(R Z5135 u84 84),Z926,Z926⟩,⟨(R u104 Z1961 104),(R Z5518 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6068,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨Z291,Z4568,Z7548,Z291⟩,⟨Z1197,(R Z5227 u93 93),Z1197,Z1197⟩,⟨(R u75 Z2222 75),Z5603,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6320,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u75 Z535 75),Z4956,Z7841,(R u75 Z535 75)⟩,⟨Z1578,(R Z5342 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z5697,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z6502,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z5061 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z5412 u90 90) u117 117),Z1765,Z1765⟩,⟨(R u52 Z2617 52),Z5850,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3821,Z6732,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4300 u90 90) u117 117),(R Z7058 u28 28),(R u1 Z38 1)⟩,⟨(R u52 Z980 52),(R Z5160 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 Z2071 104),(R (R Z5538 u93 93) u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4688,Z7602,(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5246,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z5631,Z2254,Z2254⟩,⟨Z3318,Z6360,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),Z4979,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1638,(R Z5358 u90 90),Z1638,Z1638⟩,⟨Z2431,Z5755,Z2431,Z2431⟩,⟨Z3644,(R Z6548 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5082 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z5433,Z1820,Z1820⟩,⟨(R Z2664 u116 116),Z5956,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,(R Z6808 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u93 93),Z7148,(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5181 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5564 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6160,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4918 u84 84),(R Z7688 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u75 Z1377 75),Z5290,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2280,Z5650,Z2280,Z2280⟩,⟨Z3372,Z6408,Z3372,Z3372⟩⟩,⟨⟨Z625,Z5012,Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5379 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3712,Z6602,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5103 u84 84) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1857 104),Z5471,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2681 52),(R Z5992 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z4072,Z6855,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4440,Z7437,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5199 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R (R Z5583 u93 93) u117 117),Z2164,Z2164⟩,⟨(R u121 Z3047 121),Z6280,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4938 u90 90) u93 93),(R Z7753 u28 28),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2334,Z5677,Z2334,Z2334⟩,⟨Z3445,Z6450,Z3445,Z3445⟩⟩,⟨⟨Z679,Z5037,Z679,Z679⟩,⟨Z1744,(R Z5396 u90 90),Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z5816,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,Z6652,Z3754,Z3754⟩⟩,⟨⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨(R (R Z1921 u103 103) u117 117),Z5497,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 Z2813 126),Z6032,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4172 u84 84),Z6897,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4272 u90 90),(R Z6972 u28 28),(R u65 Z22 65)⟩,⟨Z943,(R Z5142 u84 84),Z943,Z943⟩,⟨(R u104 Z1966 104),(R Z5522 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6076,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z295,Z4596,Z7579,Z295⟩,⟨Z1205,(R (R Z5231 u93 93) u117 117),Z1205,Z1205⟩,⟨(R u75 Z2233 75),Z5610,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u126 Z3205 126),Z6328,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4967 u93 93),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1598,(R Z5346 u90 90),Z1598,Z1598⟩,⟨Z2402,Z5701,Z2402,Z2402⟩,⟨Z3546,Z6510,Z3546,Z3546⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5068 u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1789,(R Z5416 u90 90),Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z5855,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3829,(R Z6738 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u90 90),Z7068,(R u1 Z42 1)⟩,⟨(R u52 Z989 52),(R Z5166 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z2075 104),(R Z5546 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2953 121),Z6124,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z7627,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5252,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2266 u12 12),Z5636,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3323,Z6370,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z591 76),Z4985,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5362 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2439,Z5762,Z2439,Z2439⟩,⟨Z3661,(R Z6566 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5086 u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u52 Z2669 52),Z5968,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3875,Z6814,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4404 u93 93),(R Z7297 u28 28),Z141⟩,⟨Z1079,(R Z5185 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5570 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z6238,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4923 u93 93),Z7719,Z387⟩,⟨(R u75 Z1384 75),Z5305,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u76 Z2284 76),Z5661,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3380,Z6416,Z3380,Z3380⟩⟩,⟨⟨Z638,Z5019,Z638,Z638⟩,⟨Z1706,(R Z5383 u90 90),Z1706,Z1706⟩,⟨(R u104 Z2485 104),Z5794,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3719,Z6614,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5107 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,Z5479,Z1873,Z1873⟩,⟨(R u52 Z2685 52),Z6000,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨(R Z4123 u84 84),Z6870,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5203 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z5587,Z2180,Z2180⟩,⟨(R u121 Z3057 121),Z6296,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4942 u90 90),(R Z7765 u28 28),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5330 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2344,Z5681,Z2344,Z2344⟩,⟨Z3471,Z6460,Z3471,Z3471⟩⟩,⟨⟨Z691,Z5045,Z691,Z691⟩,⟨Z1752,(R Z5400 u90 90),Z1752,Z1752⟩,⟨Z2560,Z5829,Z2560,Z2560⟩,⟨Z3760,Z6664,Z3760,Z3760⟩⟩,⟨⟨Z882,(R (R Z5123 u84 84) u117 117),Z882,Z882⟩,⟨Z1931,(R Z5504 u117 117),Z1931,Z1931⟩,⟨Z2825,Z6044,Z2825,Z2825⟩,⟨(R Z4192 u90 90),Z6919,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,Z6928,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5128 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),(R Z5511 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2833,Z6054,Z2833,Z2833⟩⟩,⟨⟨Z268,Z4508,Z7508,Z268⟩,⟨(R u7 Z1146 7),Z5209,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z5593,Z2188,Z2188⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6306,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z520 75) 76),(R Z4947 u90 90),Z7783,(R u76 (R u75 Z520 75) 76)⟩,⟨Z1553,(R (R Z5335 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z5688,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z6472,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u94 94),Z5050,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,(R Z5405 u90 90),Z1758,Z1758⟩,⟨(R Z2607 u116 116),Z5836,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3800,Z6700,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),(R Z6992 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5151 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1995 7),(R Z5527 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2914 104),Z6092,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z305 7),Z4648,(R Z7590 u28 28),(R u7 Z305 7)⟩,⟨Z1224,Z5236,Z1224,Z1224⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z6346,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4972 u93 93),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5351 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2417,Z5706,Z2417,Z2417⟩,⟨Z3575,Z6524,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5075 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,(R Z5422 u93 93),Z1805,Z1805⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3839,Z6786,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4371 u93 93),Z7078,(R u65 Z64 65)⟩,⟨Z1044,(R Z5171 u84 84),Z1044,Z1044⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5554 u93 93),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2958 121),Z6136,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4907 u84 84) u93 93),(R Z7643 u28 28),(R u7 Z340 7)⟩,⟨Z1368,Z5268,Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z5642,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3341,Z6386,Z3341,Z3341⟩⟩,⟨⟨Z606,Z4992,Z606,Z606⟩,⟨(R u1 Z1666 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u103 103),Z5771,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3671,Z6576,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z795 76),(R Z5092 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u52 Z1838 52),Z5448,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2674 52),Z5978,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3885,Z6832,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4415 u93 93),(R Z7353 u28 28),(R Z165 u12 12)⟩,⟨Z1105,(R Z5190 u84 84),Z1105,Z1105⟩,⟨Z2136,(R Z5576 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z6254 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4931,(R Z7740 u28 28),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),(R Z5317 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2289,(R Z5668 u117 117),Z2289,Z2289⟩,⟨Z3388,Z6426,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z5029,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1729,(R Z5388 u90 90),Z1729,Z1729⟩,⟨(R u104 Z2498 104),Z5800,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3733,Z6628,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5112 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5486,Z1888,Z1888⟩,⟨(R u52 Z2692 52),Z6014,(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨(R Z4140 u84 84),Z6889,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,Z6937,(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R Z5132 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,(R Z5515 u93 93),Z1957,Z1957⟩,⟨Z2849,(R Z6062 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z288,Z4555,(R Z7523 u28 28),Z288⟩,⟨Z1193,(R Z5223 u93 93),Z1193,Z1193⟩,⟨(R Z2213 u11 11),Z5597,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3121 u116 116),Z6314,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),(R Z4951 u90 90),Z7829,(R u76 (R u75 Z526 75) 76)⟩,⟨Z1566,(R (R Z5339 u90 90) u93 93),Z1566,Z1566⟩,⟨(R u126 Z2388 126),(R Z5694 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z6494 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5057 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R Z5409 u90 90),Z1762,Z1762⟩,⟨(R Z2612 u116 116),Z5841,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3806,Z6716,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R Z4291 u90 90),Z7023,Z35⟩,⟨(R u52 Z974 52),(R Z5157 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 Z2068 104),(R Z5531 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2940 57),Z6108,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5243 u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2248,Z5627,Z2248,Z2248⟩,⟨(R Z3258 u128 128),Z6354,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4976 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,(R Z5355 u90 90),Z1614,Z1614⟩,⟨Z2427,Z5750,Z2427,Z2427⟩,⟨Z3633,(R Z6538 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z758,(R (R Z5079 u84 84) u90 90),Z758,Z758⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5427 u93 93) u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2661 u116 116),(R Z5871 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,Z6803,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),Z7124,(R u65 Z68 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5178 u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5561 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6146,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4914 u84 84),Z7661,(R u71 Z363 71)⟩,⟨(R u75 Z1373 75),Z5278,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u76 Z2277 76),(R Z5647 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3355,Z6400,Z3355,Z3355⟩⟩,⟨⟨Z620,Z5000,Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3707,Z6590,Z3707,Z3707⟩⟩,⟨⟨Z799,(R Z5100 u84 84),Z799,Z799⟩,⟨(R u104 Z1849 104),Z5458,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u52 Z2678 52),Z5986,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨(R Z4060 u90 90),Z6848,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4428,(R Z7413 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1121,(R Z5195 u90 90),Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5580 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6264,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4935,(R Z7748 u28 28),(R u65 Z431 65)⟩,⟨(R u30 Z1455 30),(R (R Z5323 u90 90) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5673,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z6440,Z3415,Z3415⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1738,(R (R Z5393 u90 90) u117 117),Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z5809,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z6642,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),(R Z5116 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5494,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z6026,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4156 u84 84),Z6893,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u90 90),Z6955,(R u1 Z18 1)⟩,⟨Z938,(R Z5136 u84 84),Z938,Z938⟩,⟨(R u104 Z1962 104),(R Z5519 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6070,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z292,Z4572,Z7553,Z292⟩,⟨Z1199,(R Z5228 u93 93),Z1199,Z1199⟩,⟨(R u75 Z2224 75),Z5606,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u126 Z3197 126),Z6322,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u75 Z538 75),Z4964,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1585,(R Z5343 u90 90),Z1585,Z1585⟩,⟨(R u126 Z2394 126),(R Z5698 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z6504,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5063 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R (R Z5413 u90 90) u117 117),Z1773,Z1773⟩,⟨(R u52 Z2618 52),Z5852,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3823,Z6733,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4303 u90 90),Z7059,(R u1 Z39 1)⟩,⟨Z982,(R Z5162 u84 84),Z982,Z982⟩,⟨(R u104 Z2072 104),(R Z5540 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2950 121),Z6118,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4700,Z7604,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z5632,Z2256,Z2256⟩,⟨Z3319,(R Z6362 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),Z4980,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1640,(R (R Z5359 u90 90) u117 117),Z1640,Z1640⟩,⟨Z2433,Z5758,Z2433,Z2433⟩,⟨Z3645,(R Z6554 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5083 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1821 52),Z5434,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2665,Z5958,Z2665,Z2665⟩,⟨Z3863,Z6809,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4396 u93 93),Z7159,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5182 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5565 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6166,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4919 u84 84),(R Z7690 u28 28),(R u71 Z368 71)⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨(R u76 Z2281 76),Z5651,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3373,(R Z6410 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z626,Z5014,Z626,Z626⟩,⟨(R u65 Z1701 65),(R Z5380 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5791,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3713,Z6604,Z3713,Z3713⟩⟩,⟨⟨Z804,(R (R Z5104 u84 84) u93 93),Z804,Z804⟩,⟨(R u104 Z1862 104),Z5472,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2682 52),Z5994,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z4092,Z6856,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4444,Z7461,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5200 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2167,(R Z5584 u93 93),Z2167,Z2167⟩,⟨(R u121 Z3048 121),Z6284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4939 u90 90),(R Z7755 u28 28),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5327 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z5678,Z2336,Z2336⟩,⟨Z3446,Z6452,Z3446,Z3446⟩⟩,⟨⟨Z680,Z5040,Z680,Z680⟩,⟨Z1746,(R Z5397 u90 90),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z5818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,Z6658,Z3756,Z3756⟩⟩,⟨⟨Z875,(R Z5120 u84 84),Z875,Z875⟩,⟨(R Z1922 u117 117),Z5498,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2815 126),Z6038,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4180 u84 84),Z6898,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4275 u90 90),Z6976,(R u65 Z23 65)⟩,⟨Z958,(R Z5143 u84 84),Z958,Z958⟩,⟨Z1975,(R Z5523 u93 93),Z1975,Z1975⟩,⟨Z2878,Z6078,Z2878,Z2878⟩⟩,⟨⟨Z296,Z4632,Z7581,Z296⟩,⟨Z1206,(R Z5232 u93 93),Z1206,Z1206⟩,⟨(R u75 Z2234 75),(R Z5613 u117 117),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u126 Z3207 126),Z6334,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4968 u93 93),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5347 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2404,(R Z5702 u117 117),Z2404,Z2404⟩,⟨Z3547,Z6512,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),(R Z5071 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R Z5417 u90 90),Z1790,Z1790⟩,⟨Z2625,Z5860,Z2625,Z2625⟩,⟨Z3830,Z6764,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4316 u93 93),Z7069,(R u1 Z44 1)⟩,⟨Z1023,(R Z5167 u84 84),Z1023,Z1023⟩,⟨(R u104 Z2076 104),(R (R Z5547 u93 93) u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2954 121),Z6126,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4724,Z7629,(R u7 Z335 7)⟩,⟨(R u30 Z1305 30),Z5253,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2267 u12 12),Z5637,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3326,Z6374,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z592 76),Z4986,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5363 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2440,Z5763,Z2440,Z2440⟩,⟨Z3663,(R Z6568 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z787,(R (R Z5087 u84 84) u90 90),Z787,Z787⟩,⟨(R u52 Z1828 52),(R Z5439 u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2670 52),Z5970,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3880,Z6815,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4405 u93 93) u117 117),Z7298,Z157⟩,⟨Z1082,(R Z5186 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5571 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6240,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4924,(R Z7733 u28 28),(R u1 Z392 1)⟩,⟨(R u75 Z1386 75),(R Z5308 u117 117),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2285,Z5663,Z2285,Z2285⟩,⟨Z3382,Z6418,Z3382,Z3382⟩⟩,⟨⟨(R Z646 u93 93),Z5021,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z5384 u90 90),Z1712,Z1712⟩,⟨Z2487,Z5795,Z2487,Z2487⟩,⟨Z3722,Z6616,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5108 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z5480,Z1874,Z1874⟩,⟨(R u52 Z2686 52),Z6002,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4124 u84 84),Z6885,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4467,Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,Z5588,Z2183,Z2183⟩,⟨(R u121 Z3058 121),Z6298,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4943 u90 90),Z7769,(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2345,Z5682,Z2345,Z2345⟩,⟨Z3472,Z6462,Z3472,Z3472⟩⟩,⟨⟨Z693,Z5046,Z693,Z693⟩,⟨Z1753,(R Z5401 u90 90),Z1753,Z1753⟩,⟨(R u52 Z2576 52),Z5830,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3762,Z6670,Z3762,Z3762⟩⟩,⟨⟨Z885,(R Z5124 u84 84),Z885,Z885⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5505 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2826,Z6046,Z2826,Z2826⟩,⟨(R Z4199 u93 93),Z6920,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4231,Z6932,(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5129 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1952 104),(R Z5512 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2836,Z6056,Z2836,Z2836⟩⟩,⟨⟨Z269,Z4531,(R Z7512 u28 28),Z269⟩,⟨(R u7 Z1148 7),Z5210,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5594 u117 117),Z2189,Z2189⟩,⟨(R (R Z3118 u116 116) u128 128),Z6308,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R (R Z4948 u90 90) u117 117),Z7793,(R u76 (R u75 Z522 75) 76)⟩,⟨Z1554,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5691,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,Z6480,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R Z5052 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1759,(R Z5406 u90 90),Z1759,Z1759⟩,⟨(R Z2608 u116 116),Z5837,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3801,Z6708,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u90 90),(R Z6994 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5152 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2920 104),Z6098,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z306 7),Z4652,(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨Z1228,Z5237,Z1228,Z1228⟩,⟨Z2244,Z5624,Z2244,Z2244⟩,⟨(R (R Z3233 u61 61) u64 64),Z6348,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4973 u93 93),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1606,(R Z5352 u90 90),Z1606,Z1606⟩,⟨Z2423,Z5707,Z2423,Z2423⟩,⟨Z3579,Z6532,Z3579,Z3579⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5076 u84 84) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5423 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2657,Z5867,Z2657,Z2657⟩,⟨Z3840,Z6793,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4372 u93 93),Z7096,(R u65 Z65 65)⟩,⟨Z1046,(R Z5172 u84 84),Z1046,Z1046⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z5557 u93 93),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u121 Z2959 121),Z6138,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4908 u84 84),(R Z7645 u28 28),(R u7 Z342 7)⟩,⟨Z1369,Z5270,Z1369,Z1369⟩,⟨Z2274,(R Z5643 u117 117),Z2274,Z2274⟩,⟨Z3351,Z6390,Z3351,Z3351⟩⟩,⟨⟨Z609,Z4994,Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u103 103),Z5772,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3672,Z6580,Z3672,Z3672⟩⟩,⟨⟨(R u76 Z796 76),(R Z5096 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 Z1845 104),Z5449,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u52 Z2675 52),Z5980,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨(R Z4052 u84 84),(R Z6839 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4416 u93 93),(R Z7358 u28 28),(R Z166 u12 12)⟩,⟨Z1108,(R Z5192 u84 84),Z1108,Z1108⟩,⟨Z2140,(R (R Z5577 u93 93) u117 117),Z2140,Z2140⟩,⟨(R u57 Z3031 57),(R Z6256 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4932,(R Z7742 u28 28),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u76 Z1439 76),(R Z5318 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z5669,Z2295,Z2295⟩,⟨Z3390,Z6428,Z3390,Z3390⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨Z1734,(R Z5390 u90 90),Z1734,Z1734⟩,⟨(R Z2503 u128 128),Z5802,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3735,Z6632,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5113 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5487,Z1893,Z1893⟩,⟨Z2735,Z6016,Z2735,Z2735⟩,⟨(R Z4144 u84 84),Z6890,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4259 u90 90) u93 93),Z6939,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5133 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,(R Z5516 u93 93),Z1959,Z1959⟩,⟨Z2850,(R Z6064 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z289,Z4556,(R Z7524 u28 28),Z289⟩,⟨Z1195,(R Z5225 u93 93),Z1195,Z1195⟩,⟨Z2217,Z5601,Z2217,Z2217⟩,⟨(R (R Z3123 u116 116) u128 128),Z6316,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z4952 u93 93),Z7837,(R u76 (R u75 Z529 75) 76)⟩,⟨Z1574,(R Z5340 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z5695,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z6496 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5059 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,(R Z5410 u90 90),Z1763,Z1763⟩,⟨Z2613,Z5846,Z2613,Z2613⟩,⟨Z3808,Z6718,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4295 u90 90),Z7054,(R u1 Z36 1)⟩,⟨Z976,(R Z5158 u84 84),Z976,Z976⟩,⟨(R u104 Z2069 104),(R Z5534 u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2945 57),Z6110,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4676,Z7598,(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5244,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2250,(R Z5628 u117 117),Z2250,Z2250⟩,⟨(R Z3259 u128 128),Z6356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4977 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u30 Z1620 30),(R Z5356 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2428,Z5753,Z2428,Z2428⟩,⟨Z3641,(R Z6542 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z761,(R (R Z5080 u84 84) u90 90),Z761,Z761⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5429 u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2662 u116 116),Z5872,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,Z6805,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4387 u93 93),(R Z7130 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5562 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4915 u84 84),Z7669,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u75 Z1375 75),Z5283,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u76 Z2278 76),(R Z5648 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3357,Z6402,Z3357,Z3357⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z5781,Z2461,Z2461⟩,⟨Z3708,Z6592,Z3708,Z3708⟩⟩,⟨⟨Z800,(R Z5101 u84 84),Z800,Z800⟩,⟨(R u104 Z1851 104),Z5466,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2679 52),Z5988,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨(R Z4067 u93 93),Z6849,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z194,Z4432,Z7416,Z194⟩,⟨(R Z1124 u94 94),(R Z5196 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5581 u93 93) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6268,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,Z4936,(R Z7750 u28 28),Z440⟩,⟨Z1461,(R Z5324 u90 90),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z5674,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z6446,Z3441,Z3441⟩⟩,⟨⟨Z663,Z5035,Z663,Z663⟩,⟨Z1740,(R Z5394 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z5810,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3750,Z6644,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z854 65),(R Z5117 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u103 103),(R Z5495 u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 Z2809 126),Z6028,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4160 u84 84),Z6894,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4267 u90 90),Z6960,(R u65 Z20 65)⟩,⟨Z940,(R Z5137 u84 84),Z940,Z940⟩,⟨(R u104 Z1963 104),(R Z5520 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6072,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z293,Z4580,(R Z7568 u28 28),Z293⟩,⟨Z1200,(R Z5229 u93 93),Z1200,Z1200⟩,⟨(R u75 Z2228 75),Z5607,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u126 Z3198 126),Z6324,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4965,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1586,(R Z5344 u90 90),Z1586,Z1586⟩,⟨Z2396,Z5699,Z2396,Z2396⟩,⟨Z3525,Z6506,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R Z5065 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R (R Z5414 u90 90) u117 117),Z1787,Z1787⟩,⟨(R u52 Z2619 52),(R Z5853 u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3824,Z6735,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4304 u90 90),Z7061,(R u1 Z40 1)⟩,⟨(R u52 Z983 52),(R Z5163 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u104 Z2073 104),(R Z5542 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2951 121),Z6120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4707,Z7614,(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5250,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z5633,Z2259,Z2259⟩,⟨Z3321,Z6366,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),Z4981,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1653 u94 94),(R Z5360 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2434,Z5759,Z2434,Z2434⟩,⟨Z3647,(R Z6558 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z782,(R (R (R Z5084 u84 84) u90 90) u117 117),Z782,Z782⟩,⟨Z1822,Z5435,Z1822,Z1822⟩,⟨(R u52 Z2667 52),Z5960,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3866,Z6811,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u93 93),Z7293,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5183 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5567 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6168,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4920 u84 84),(R Z7693 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u75 Z1379 75),Z5298,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2282,Z5652,Z2282,Z2282⟩,⟨Z3375,(R Z6412 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z629,Z5015,Z629,Z629⟩,⟨(R u65 Z1703 65),(R Z5381 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2482 104),(R Z5792 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3716,Z6606,Z3716,Z3716⟩⟩,⟨⟨Z808,(R (R Z5105 u84 84) u93 93),Z808,Z808⟩,⟨(R Z1868 u116 116),Z5473,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2683 52),Z5996,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z4112,Z6859,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,Z7475,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5201 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5585 u93 93),Z2171,Z2171⟩,⟨(R u121 Z3055 121),Z6292,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4940 u90 90),(R Z7756 u28 28),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5328 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,Z5679,Z2339,Z2339⟩,⟨Z3469,(R Z6454 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z683,Z5041,Z683,Z683⟩,⟨Z1749,(R Z5398 u90 90),Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z5823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,Z6660,Z3758,Z3758⟩⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨(R (R Z1923 u103 103) u117 117),Z5500,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 Z2816 126),Z6040,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4184 u84 84),Z6900,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u90 90),Z6978,(R u65 Z28 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5146 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R Z5524 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2885 52),Z6080,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z297,(R Z4633 u117 117),Z7584,Z297⟩,⟨Z1207,(R Z5233 u93 93),Z1207,Z1207⟩,⟨(R u75 Z2235 75),Z5615,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6336,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4969 u93 93),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5348 u90 90) u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2407,(R Z5703 u117 117),Z2407,Z2407⟩,⟨Z3548,Z6518,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z740 71),(R Z5072 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5418 u93 93),Z1791,Z1791⟩,⟨Z2632,Z5861,Z2632,Z2632⟩,⟨Z3833,Z6780,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R Z7072 u28 28),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5168 u84 84) u117 117),Z1025,Z1025⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5548 u93 93),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z2955 121),(R Z6130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4732,Z7631,(R u7 Z336 7)⟩,⟨Z1341,Z5255,Z1341,Z1341⟩,⟨Z2269,Z5638,Z2269,Z2269⟩,⟨Z3335,Z6376,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z598 76),(R Z4987 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5365 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2443,Z5765,Z2443,Z2443⟩,⟨Z3665,Z6570,Z3665,Z3665⟩⟩,⟨⟨Z788,(R (R Z5088 u84 84) u93 93),Z788,Z788⟩,⟨(R u52 Z1832 52),Z5441,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2671 52),Z5972,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3881,Z6817,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4407 u93 93) u117 117),Z7300,(R Z162 u12 12)⟩,⟨Z1088,(R (R Z5187 u84 84) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5572 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4925,(R Z7734 u28 28),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1389,Z5310,Z1389,Z1389⟩,⟨(R u76 Z2286 76),Z5665,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3384,Z6420,Z3384,Z3384⟩⟩,⟨⟨Z647,Z5022,Z647,Z647⟩,⟨Z1723,(R Z5385 u90 90),Z1723,Z1723⟩,⟨(R u104 Z2489 104),Z5796,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3725,Z6618,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5109 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z5481,Z1876,Z1876⟩,⟨(R u52 Z2689 52),Z6004,(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨(R (R Z4127 u84 84) u90 90),Z6886,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4476,Z7498,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5205 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z5590,Z2185,Z2185⟩,⟨(R u121 Z3059 121),Z6300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4944 u90 90),Z7772,(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5332 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2346,Z5685,Z2346,Z2346⟩,⟨Z3489,Z6464,Z3489,Z3489⟩⟩,⟨⟨Z696,(R Z5047 u117 117),Z696,Z696⟩,⟨Z1754,(R Z5402 u90 90),Z1754,Z1754⟩,⟨(R (R Z2585 u54 54) u58 58),Z5831,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,Z6672,Z3763,Z3763⟩⟩,⟨⟨Z887,(R Z5125 u84 84),Z887,Z887⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5508,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2827,Z6048,Z2827,Z2827⟩,⟨(R Z4200 u93 93),(R Z6922 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35847 ok35847)
