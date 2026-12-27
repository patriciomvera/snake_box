import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s39442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 855785095410728998) (lf 57349)) (node (lf 8191210140627843104918) (lf 8855211860285916020764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358554259588) (lf 1117021358502264884) (lf 125358554259588) (lf 125358554259588)) (node (lf 58830516477995) (lf 7453232278088559411208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 3416479) (lf 7969930293024530235454) (lf 352267)) (node (lf 1333088032240467976) (lf 9371999917527620468764) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966989007) (lf 1117012562409111628) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 7674539165976971395084) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1080989262411497512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470487) (lf 9150621008329054142554) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640414) (lf 891813891221798932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 972865490509791368) (lf 126450683002891) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 434221) (lf 8486529189186280128556) (lf 434221) (lf 434221)) (node (lf 6376005665) (lf 1103503966308384816) (lf 6376005665) (lf 6376005665)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3408225) (lf 8781623047872106397734) (lf 1597573)) (node (lf 11208532131) (lf 819740899860201500) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 8412670160794827784246) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 936849886690279432) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 85765396856843) (lf 7969930297422576746566) (lf 702640716170477700)) (node (lf 26941055131685) (lf 100059182432296) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 1026937269984608340) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 7674593209172499939340) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 119852807651339) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 94563771777068) (lf 12282388643) (lf 12282388643)) (node (lf 991321) (lf 9150639029324633423974) (lf 991321) (lf 991321)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 1144034160575987723) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 100061329932340) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 5903588682303826657288) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 7674728328156437577760) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 7305793455477668479024) (lf 1409392645)) (node (lf 55528894308389) (lf 1144000075715411996) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 9371927874227233570870) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 7969885227341442498568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 3489988619) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1080963973643681832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 8855491114249139077204) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 8191246158425383026700) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 100064618528822) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091763) (lf 9150404810258172526636) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 1103489669972656136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7305793441184017317910) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 1144040757645852683) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 139646433067060) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 8781316786604770230280) (lf 15906676901) (lf 15906676901)) (node (lf 3309885) (lf 7305703376888051138596) (lf 3309885) (lf 3309885)))) (node (node (node (lf 73735) (lf 3539313) (lf 936857586492899398) (lf 73735)) (node (lf 56628540153895) (lf 8486484144393913319452) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 981901273039798348) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 7010429357724455305228) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 128651921014824) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1053968763756265558) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7674566191972782178324) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458903) (lf 131948912148491) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 1103490770423824406) (lf 6376054863) (lf 6376054863)) (node (lf 3227927) (lf 828753601236353050) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 981870486713860124) (lf 2080595991) (lf 2080595991)) (node (lf 5704818755) (lf 1026940568519524404) (lf 5704818755) (lf 5704818755)) (node (lf 16577781927) (lf 6493974564656153624584) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 8191237164420267802660) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286727) (lf 3359063) (lf 936849888703545382) (lf 286727)) (node (lf 1297054836638056464) (lf 85767007666204) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5839118407) (lf 1144050653250650164) (lf 5839118407) (lf 5839118407)) (node (lf 1630361895557480490) (lf 7231889363602151653384) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 3441023) (lf 7674737355146901635140) (lf 1400971)) (node (lf 10994466657705893576714) (lf 94561490010152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 1080989262411497548) (lf 16040714443) (lf 16040714443)) (node (lf 16175194321) (lf 7231844329804901122060) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1080990361923141672) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 9371999951612480929882) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 1071957876316946452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878685320413320) (lf 131950455947350) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 8634112148975479734316) (lf 1564735) (lf 1564735)) (node (lf 193520355377184) (lf 134704671424600) (lf 193520355377184) (lf 193520355377184)) (node (lf 3211559) (lf 7305676353091263610912) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3514795) (lf 936849888971980842) (lf 1204363)) (node (lf 11476983971) (lf 8633895967397272535068) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 9150539923744552026166) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 7231979435594699227144) (lf 16175177901) (lf 16175177901))) (node (node (lf 139275) (lf 1026906483658555399) (lf 8191291228506517274698) (lf 139275)) (node (lf 26941055082509) (lf 119852807651368) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965201) (lf 8412697198885266473044) (lf 7583965201) (lf 7583965201)) (node (lf 2007251) (lf 7305703363693911605260) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 126450682724363) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 1053936877918650412) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 9372063008604333998182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1080989262411497483) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 1053942375476805684) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 7969930276531855818784) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 7969885249331675054128) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 8634031075386093895708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129207314768067) (lf 9371972910223507357750) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332567638062) (lf 8191291192222633558024) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433739) (lf 5100601351) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 119852807847976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 9372026969911710318676) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 8781587004781436207116) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 1053942375476805643) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 981879282807177260) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 1103500665089097736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7969885235038023893014) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 1117021359777448042) (lf 121506840682637) (lf 121506840682637)) (node (lf 97322144410151951708749891) (lf 1035944469373550644) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65428391780423) (lf 6493929528659879837704) (lf 65428391780423) (lf 65428391780423)) (node (lf 3326271) (lf 855785095276511268) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1122439) (lf 3473779) (lf 936859785516154954) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 9371927859933582409756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1117009263874179148) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 131950724382760) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 126450683002920) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1117021358502264918) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924214) (lf 828752501322055700) (lf 25233924214) (lf 25233924214))) (node (node (lf 14564139159) (lf 116554004594699) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 1026915279752052780) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 1103500666699710496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 936849887898239002) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1080949679992406044) (lf 6375596055) (lf 6375596055)) (node (lf 6778626117) (lf 1117012562409111604) (lf 6778626117) (lf 6778626117)) (node (lf 16175128805) (lf 7674566185375712411656) (lf 16175128805) (lf 16175128805)) (node (lf 3162443) (lf 8191246171619522560036) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 7305793449980110340134) (lf 286739)) (node (lf 1319069) (lf 1026906483658752028) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 1026920777310109750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 828759097586614280) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 7969930296323065118788) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 94563771711528) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 1117019159478976588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177905) (lf 6272631652368769122316) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570224147) (lf 1144008871808172043) (lf 5570224147) (lf 5570224147)) (node (lf 16174686353) (lf 1117021358502264872) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 9150621013826612281444) (lf 5973401685) (lf 5973401685)) (node (lf 140204243140798) (lf 7674737328758622568468) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10404368998033136959498) (lf 1026940568519524359) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1432213954964602910) (lf 8855491092258906521644) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 7181475939) (lf 1103503967650562116) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 891813892027105312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3457381) (lf 8191291210914331230250) (lf 1597587)) (node (lf 15235113123) (lf 954848888547278876) (lf 15235113123) (lf 15235113123)) (node (lf 1477229060987322376) (lf 1035927976699150390) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 69826572574827) (lf 7305793433487435923464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385035) (lf 1053928081825431563) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 131948911951912) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422773392) (lf 9371927890719907987540) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023603) (lf 936849886958714892) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 131948911951883) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 9372063014101892137072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1144039658134208523) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 116553870311476) (lf 12819243169) (lf 12819243169)) (node (lf 195719848542276) (lf 6051198663690790535176) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 891817192172601406) (lf 13221568645)) (node (lf 125355869642914) (lf 981870486714236956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173196812426) (lf 9371981917422762115126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735787) (lf 5534689831825006821388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695879) (lf 9060401192) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 136347495530536) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 1053962166686400598) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 6493947549655459119124) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 1144014369366392843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1080958476085723180) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853205) (lf 1103472078054785036) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 1144050653250650123) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 1144030862041055284) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7674521149379438624776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178821) (lf 936849888569327652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3408249) (lf 999917876880851032) (lf 1122313)) (node (lf 1035927981061849222) (lf 9150611967044938924060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 126450683002956) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7305586270103599759372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 94561490010123) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 139646433148968) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1144050653250650198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16711884985) (lf 6494001592850987663380) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416360585) (lf 1035944469373550603) (lf 12416360585) (lf 12416360585)) (node (lf 12819259547) (lf 1116987273641639980) (lf 12819259547) (lf 12819259547)) (node (lf 139652943790286) (lf 1103500666968145956) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293467) (lf 8191327230915257237530) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 6715389547731715719196) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115943859833552900) (lf 1080989262411497524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355549855972) (lf 7231862342004387381256) (lf 136355549855972) (lf 136355549855972)) (node (lf 3342667) (lf 8191327236412815376420) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7969885243834116915238) (lf 1106053)) (node (lf 2617548835) (lf 1116978477548339228) (lf 2617548835) (lf 2617548835)) (node (lf 5436399685) (lf 1116992771199696950) (lf 5436399685) (lf 5436399685)) (node (lf 1071986469458690218) (lf 7674638242969750470664) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95117487743109) (lf 85764591550475) (lf 8781623064364780814404) (lf 95117487743109)) (node (lf 15772016811) (lf 1053936877918584872) (lf 15772016811) (lf 15772016811)) (node (lf 7583965263) (lf 1117024657037197388) (lf 7583965263) (lf 7583965263)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 116553870114827) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 1144050653250650152) (lf 3557187619) (lf 3557187619)) (node (lf 8120901719) (lf 9150666049822886068324) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 8191327227616722354196) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564831) (lf 9372026947921477763116) (lf 1564831) (lf 1564831)) (node (lf 7181459523) (lf 1103500669920936016) (lf 7181459523) (lf 7181459523)) (node (lf 3162411) (lf 7674701306558673305632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3408231) (lf 936849889374634032) (lf 872488965)) (node (lf 55528088969251) (lf 1035913683047907356) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979623499) (lf 1144014369366655030) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574799) (lf 8191237149027105013768) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647215) (lf 1116978478823964700) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 954863182198259752) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 8634112170965712289876) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 7305793435686459179020) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408787) (lf 136348770959412) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 8412535047308448284716) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 1103472077786349576) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 891813891356016662) (lf 3293449) (lf 3293449))) (node (node (lf 10477894764999764770828) (lf 1080990361923141643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12752191648) (lf 126450682921012) (lf 12752191648) (lf 12752191648)) (node (lf 195719848296484) (lf 7231790284410349322248) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359031) (lf 7674593222366639472676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 936856486981271620) (lf 11074183301)) (node (lf 125355869642884) (lf 1080949679992782876) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 9150666024534118629430) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058063) (lf 6124985642184786214924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 1035953265466703958) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 6051252713483388846100) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 125351037075467) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8043735273822407524396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1103500665357533196) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7674566195271317061658) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 128649974693940) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 7305604282303086018568) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 7305766427282834440228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 7674728344649111994430) (lf 79174032212100)) (node (lf 22542605918217) (lf 9150620974244193681436) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 1026940568519524428) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 6272586616372495335436) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 954857684640038919) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 1117012562409111592) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 9150612001129799385178) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 7969741118750436147220) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 1117009263874179083) (lf 14563942537) (lf 14563942537)) (node (lf 12752142490) (lf 8634058105779951190060) (lf 12752142490) (lf 12752142490)) (node (lf 139652943691934) (lf 1103500667102363686) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211553) (lf 7231862355198526914592) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 8043555121041219354652) (lf 14966579355) (lf 14966579355)) (node (lf 116561454579844) (lf 1080990361923141684) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644964580) (lf 7969732104954111623176) (lf 16644964580) (lf 16644964580)) (node (lf 3457357) (lf 7305703377987562766374) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 882806693175001126) (lf 90117)) (node (lf 1318945) (lf 9150359765465805717532) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1144042956669141044) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 7674593206973476683784) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 3359103) (lf 8191291221909447508030) (lf 614411)) (node (lf 1333091880732491784) (lf 9150666010240467468316) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 1144034160575987788) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 8781343810401557757964) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 1117018059967332392) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 9371981937213971415130) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 936849887495585812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 972878685320429716) (lf 126453166162006) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 434205) (lf 8634103141776224976940) (lf 434205) (lf 434205)) (node (lf 5973352481) (lf 134703329247300) (lf 5973352481) (lf 5973352481)) (node (lf 3227941) (lf 828753601639006240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3440993) (lf 7305703380186586021930) (lf 1204359)) (node (lf 11476967587) (lf 8043600157037493141532) (lf 11476967587) (lf 11476967587)) (node (lf 5973270537) (lf 8486457137089800208438) (lf 5973270537) (lf 5973270537)) (node (lf 15906726117) (lf 972878683709308936) (lf 15906726117) (lf 15906726117))) (node (node (lf 774698310208405636) (lf 85767007469579) (lf 8191291226307494019142) (lf 774698310208405636)) (node (lf 26941055131661) (lf 5100699688) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448785) (lf 1035944469373567060) (lf 5436448785) (lf 5436448785)) (node (lf 1666396739890462770) (lf 7305676342096147333132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 119856096297012) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 981879282806980652) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 9371999958209550696550) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 1035953267681312868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 981884780365135924) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 828739306377019400) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 7674737335355692335136) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 55528894341157) (lf 954848888681562140) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 8486529194683838267446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324271) (lf 8191246156226359771144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 9328558120) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 1144014369366392872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 9150639019429028773972) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 7969903243938975268876) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 981884780365135879) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 9371765739143089799212) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1103490769484300296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7674728322658879438870) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 1080992560946429963) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 116554004594740) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 5903633718300100444168) (lf 15369543845) (lf 15369543845)) (node (lf 3244351) (lf 7453277329477995986980) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3359091) (lf 972886383511928902) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8634058096983858167836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 1035944469373550668) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 7231790286609372577804) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957261) (lf 128649974317067) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1144030862041055272) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 1080990361923141718) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723958) (lf 7969714097152671875092) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14563942551) (lf 136348502523980) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651826838) (lf 9150539918246993887276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1103475377529241626) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 1026906483658653724) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 1035947767908483124) (lf 46734412128323) (lf 46734412128323)) (node (lf 15503777959) (lf 828750301493461000) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 8781532974780047196196) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 972878685722574886) (lf 155659)) (node (lf 10805829789) (lf 954848888547082268) (lf 10805829789) (lf 10805829789)) (node (lf 6912925767) (lf 954863182198439990) (lf 6912925767) (lf 6912925767)) (node (lf 13355938164155175485482) (lf 7305676339897124077576) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 3473791) (lf 7969885260326791331908) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 819749693805658152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1117018059967332428) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 7305631306099873546252) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 1117019159478976552) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773386943) (lf 7305793440084505690132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 136348502523990) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8855473077860397006892) (lf 69823216672815) (lf 69823216672815)) (node (lf 193519952724000) (lf 1103490773510832196) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227943) (lf 828759099197227040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3375461) (lf 7453367404769078444074) (lf 1335435)) (node (lf 12013854883) (lf 8855256896282189807644) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 9371900852629469298742) (lf 5973352457) (lf 5973352457)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 1026906483658555403) (lf 8191327260602071187536) (lf 253969)) (node (lf 3020201997) (lf 125351036878888) (lf 3020201997) (lf 3020201997)) (node (lf 16107839694) (lf 8634058127770183745620) (lf 16107839694) (lf 16107839694)) (node (lf 2007219) (lf 882806691430170636) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 128651921014836) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 1080958476085526572) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 9150666053121420951658) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 1117018060974129252) (lf 2214830107) (lf 2214830107)) (node (lf 17114325151) (lf 1080963973643681844) (lf 17114325151) (lf 17114325151)) (node (lf 15772442819) (lf 5534689829625983565832) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 8781587015776552484896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 7969930285327948841008) (lf 9463472261)) (node (lf 125905692565667) (lf 8855392004271011168284) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 8634112154473037873206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361578709332299202606) (lf 8781587002582412951560) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 9060319272) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 125351037075496) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9372062998708729348180) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8191327223218675843084) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 1080963975187660854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 1026915279751970860) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253801626) (lf 1103512759717183496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 8191246163922941165590) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 1144042956669141003) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 1053958868151468084) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 828744803935240200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 882806693040783396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3506547) (lf 972891881070067792) (lf 1237127)) (node (lf 127005875298467) (lf 8486529180390187106332) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1144030862041055308) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 7969660049559096819724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 136348502523944) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 128649974693928) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1144042956669141078) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 7231862348601457147924) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805747849) (lf 981901273039798283) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 1035922479141011500) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 134702523777060) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195163) (lf 999900282681540634) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 6778691653) (lf 1144034160575987764) (lf 6778691653) (lf 6778691653)) (node (lf 16711999717) (lf 7969714090555602108424) (lf 16711999717) (lf 16711999717)) (node (lf 3195211) (lf 8781541981979301953572) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 7674728331454972461094) (lf 548883)) (node (lf 10805813393) (lf 1035913683047710748) (lf 10805813393) (lf 10805813393)) (node (lf 126457193447558) (lf 1035927976699068470) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411765419) (lf 7231916385199915925512) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 100064618266635) (lf 8191291225207982391364) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 981879282806915112) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1080992560946430028) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 828752500785184780) (lf 16174948529) (lf 16174948529))) (node (node (lf 3422773267) (lf 100059182432267) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 1144042956669141032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 9371981942711529554020) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203706269886) (lf 7969885233938512265236) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671595675) (lf 1026940568519524363) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719070564040734) (lf 9150638997438796218412) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806339) (lf 1103496271203270726) (lf 6778806339) (lf 6778806339)) (node (lf 3408169) (lf 936849888300892192) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3506533) (lf 8781650071668893925418) (lf 1597603)) (node (lf 8338730055520019054755) (lf 85767678951452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658411016) (lf 1053942375477067830) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 62129856929871) (lf 7453367386077380771848) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385031) (lf 1080949679992307723) (lf 385031) (lf 385031)) (node (lf 130304007577771) (lf 136347495333928) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955422773392) (lf 8486529211176512684116) (lf 131955422773392) (lf 131955422773392)) (node (lf 1859795) (lf 999900281742016524) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 136347495333895) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680279) (lf 7822239236948668891180) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558295504352788506) (lf 1103463281693196296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529))) (node (node (lf 2214830101) (lf 1144039659006836836) (lf 2214830101) (lf 2214830101)) (node (lf 12416589985) (lf 5771984948) (lf 12416589985) (lf 12416589985)) (node (lf 195719848542244) (lf 6124985639985762959368) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473717) (lf 7231871364596804927524) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 972881985465417790) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1026906483659030556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 8855491097756464660534) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 5682263784414951669772) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433759) (lf 119855827861544) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 139646433067048) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1080983764853276758) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 5771984907) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1116987273641558060) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 134702523580428) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 1144050654123114616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 119852807929908) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 7969669054559328321544) (lf 16040911075) (lf 16040911075)) (node (lf 3260741) (lf 972878685588357156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2751537157) (lf 3424633) (lf 1071975470918910040) (lf 2751537157)) (node (lf 1035927981531652230) (lf 9371972895929856196636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 131948912230476) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 7674521151578461880332) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1026940568519524392) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 8486529214475047567450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 828753600833699860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 1053958868151468043) (lf 14563844233) (lf 14563844233)) (node (lf 12819194011) (lf 1144008871808516140) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 134702523793446) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326235) (lf 6125057710773940551712) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 774704902915325980) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108011748) (lf 7305649318299359805448) (lf 16108011748) (lf 16108011748)) (node (lf 3375437) (lf 8781623046772594769956) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7969930279830390702118) (lf 1138821)) (node (lf 2885984291) (lf 1144000075715215388) (lf 2885984291) (lf 2885984291)) (node (lf 5973270597) (lf 1144014369366573110) (lf 5973270597) (lf 5973270597)) (node (lf 1071986469458493610) (lf 7969786148149640167432) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 774704900767711239) (lf 7674755370644922777670) (lf 95118293082253)) (node (lf 15771984035) (lf 1080958476085461032) (lf 15771984035) (lf 15771984035)) (node (lf 663629) (lf 1144046255204073548) (lf 663629) (lf 663629)) (node (lf 974899) (lf 8191093036038052151308) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 5771788299) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 819749693805723692) (lf 3557187603) (lf 3557187603)) (node (lf 729173) (lf 9372026978707803340900) (lf 729173) (lf 729173)) (node (lf 3227907) (lf 828747003898052630) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 1080983764853276683) (lf 14698127515) (lf 14698127515)) (node (lf 2089151) (lf 9372062976718496792620) (lf 2089151) (lf 2089151)) (node (lf 7181459491) (lf 1103512765488545886) (lf 7181459491) (lf 7181459491)) (node (lf 3195179) (lf 7969849211738563002400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1071957878195994672) (lf 1409359877)) (node (lf 55528894275619) (lf 1053928081825824796) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829174300739) (lf 8412697182392592056374) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826572574767) (lf 8781532959386884407304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 1144000075715018763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 100061329932328) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 8855473099850629562452) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 7674728317161321299980) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 139646432870407) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439131) (lf 1103473177297993736) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 936849887629803542) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752126112) (lf 128649974612020) (lf 12752126112) (lf 12752126112)) (node (lf 15369789637) (lf 7305577260705321746440) (lf 15369789637) (lf 15369789637)) (node (lf 3408183) (lf 7969741127546529169444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 972885284000301124) (lf 13221666949)) (node (lf 1368103) (lf 1116978477548617756) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9372026953419035902006) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735759) (lf 6272559594774731063308) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 126452897726504) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1080989262411497558) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 6125039689778361270292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764245) (lf 126450682920971) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 8412670155297269645356) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087639) (lf 134702523645972) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 8191075029336124031002) (lf 3293461) (lf 3293461))) (node (node (lf 2214846487) (lf 85767007567900) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 131948912230452) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 7674539163777948139528) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 7969849213937586257956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3539321) (lf 7969876249829001691198) (lf 1138699)) (node (lf 26940786663433) (lf 9371981903129110954012) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1035947767908483148) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7231817308207136849932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 954857684640038923) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 1144034160575987752) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775720983) (lf 9371972930014716657754) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376496348) (lf 8781397857995132813332) (lf 16376496348) (lf 16376496348))) (node (node (lf 14564139169) (lf 1144030862041055243) (lf 14564139169) (lf 14564139169)) (node (lf 12752076954) (lf 8855419034664868462636) (lf 12752076954) (lf 12752076954)) (node (lf 1144036915530023070) (lf 1103503965637296166) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244321) (lf 7305649331493499338784) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 12819095703) (lf 12819095703)) (node (lf 125357547602052) (lf 1117019159478976564) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 828753600028393480) (lf 1925227) (lf 1925227)) (node (lf 3490125) (lf 7453277330577507614758) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 891813892429758502) (lf 155653)) (node (lf 2214846493) (lf 9371720694350722990108) (lf 2214846493) (lf 2214846493)) (node (lf 5839052867) (lf 1117024657037197364) (lf 5839052867) (lf 5839052867)) (node (lf 1630363545429098538) (lf 7969741112153366380552) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155211) (lf 3383707) (lf 8781587032269226901566) (lf 1155211)) (node (lf 1400875) (lf 9372026939125384740892) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1035953265466703948) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 6051252709085342334988) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7674638256168252833928) (lf 1035922479140667403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1144039658134208552) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 8855491117547673960538) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 972878684514615316) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 972878684649324680) (lf 128649974693895) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 368669) (lf 9150611975841031946284) (lf 368669) (lf 368669)) (node (lf 193520355442768) (lf 134703463465030) (lf 193520355442768) (lf 193520355442768)) (node (lf 3309861) (lf 7305658338692754096160) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3473761) (lf 882806693443436586) (lf 1335431)) (node (lf 12013838499) (lf 8412535038512355262492) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 8634031089679745056822) (lf 5973352517) (lf 5973352517)) (node (lf 15906726061) (lf 999900281473581064) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907479523466) (lf 954848888546885643) (lf 8191327255104513048646) (lf 774704907479523466)) (node (lf 3020251173) (lf 116553870114856) (lf 3020251173) (lf 3020251173)) (node (lf 925777) (lf 1080980466318360660) (lf 925777) (lf 925777)) (node (lf 2023669) (lf 7453250294686092181516) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 125351036878855) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1026915279751774252) (lf 1466531) (lf 1466531)) (node (lf 16644776148) (lf 9150666050922397696102) (lf 16644776148) (lf 16644776148)) (node (lf 3326211) (lf 828752501456273430) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1035953265466703883) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 1026920777309929524) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 7231754255613330292744) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7969885240535582031904) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 7969876242132420296752) (lf 2483200005)) (node (lf 55528894275589) (lf 8412670146501176623132) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 8634103147273783115830) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438291535) (lf 8781541966586139164680) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 100059182333959) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 116553870311464) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 9371999948313946046548) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7969930265536739541004) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1035927979182309430) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 954857684640301100) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1103492968507588616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 8191237156723686408214) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 1117021358502264839) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 981901273039798324) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 6051207670890045292552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277119) (lf 7674638258362913259556) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3391859) (lf 999907981276201030) (lf 319495)) (node (lf 88859811084653856798556166) (lf 8855419025868775440412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920055308) (lf 1053958868151468108) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485263) (lf 7305577262904345001996) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731785) (lf 128652189450280) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 119852807929896) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1117019159478976598) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 6125057704176870785044) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 136347495530507) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 9371900847131911159852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604047) (lf 1103492969715548186) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 7674611231267590848538) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1035913683047612444) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 1053962166686400564) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 7674737337554715590692) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 999900283486847014) (lf 286731)) (node (lf 1319071) (lf 85767678754844) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768159698950) (lf 100061330112566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245347) (lf 7453250292487068925960) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1155085) (lf 3506559) (lf 8191246189211708604484) (lf 1155085)) (node (lf 10994736874783047434250) (lf 94563100622888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 1144039658134208588) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 7674566187574735667212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 1116987273641295883) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 1144040757645852712) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 9372026973210245202010) (lf 1777753) (lf 1777753)) (node (lf 140204243271902) (lf 7674728321559367811092) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10404098780955983101962) (lf 136347495612427) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216672799) (lf 9150620983040286703660) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 1103496271069052996) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7305703374689027883040) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3391845) (lf 7674737340853250474026) (lf 1597579)) (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658427460) (lf 981884780365398070) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1026906486276390940) (lf 8781623070961850581072) (lf 385041)) (node (lf 11068262641749675245580) (lf 126450682724392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027440272) (lf 8855419056655101018196) (lf 14027440272) (lf 14027440272)) (node (lf 2023651) (lf 891813890684928012) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 128649974415371) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 1116987273641361452) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275530) (lf 9372026982006338224234) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308721) (lf 1116992771199516724) (lf 12819308721) (lf 12819308721)) (node (lf 15772442787) (lf 5682263782215928414216) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8191327234213792120864) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 8781587024572645507120) (lf 10000343173)) (node (lf 125905692565637) (lf 9150539909450900865052) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576127045770) (lf 8855473083357955145782) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361574202983892762670) (lf 8191327221019652587528) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 5100601355) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 128649974612008) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 1026940568519524438) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800663) (lf 6051225691885624573972) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777031044682629126) (lf 1080963975456096310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 1035922479140929580) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 1103463281961631756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 7969930271034297679894) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 1117024657037197323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1080980466318344244) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 7231799291609604079624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3252619) (lf 999913478834339920) (lf 1368199)) (node (lf 819750800901554310) (lf 8634103132980131954716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 119852807929932) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 8191020978444014092300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5436088337) (lf 139646432772103) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 131948912230440) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1117024657037197398) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233924184) (lf 7674584206371291693076) (lf 25233924184) (lf 25233924184))) (node (node (lf 12416458901) (lf 1026937269984591883) (lf 12416458901) (lf 12416458901)) (node (lf 2039993) (lf 1053936877918928940) (lf 2039993) (lf 2039993)) (node (lf 140202699612367) (lf 1103489671851704356) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 1144000075715117084) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1035953265466703924) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 8191075019440519381000) (lf 16712081639) (lf 16712081639)) (node (lf 3244363) (lf 7969930278730879074340) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 7969876236634862157862) (lf 548899)) (node (lf 1319057) (lf 1053928081825628188) (lf 1319057) (lf 1319057)) (node (lf 126457663250566) (lf 1053942375476985910) (lf 126457663250566) (lf 126457663250566)) (node (lf 129207851638955) (lf 7305703361494888349704) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 9060319243) (lf 8781587035567761784900) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1026915279751708712) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465229) (lf 1117021358502264908) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919390896) (lf 7453223273088327909388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 5100699655) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 729175) (lf 9150639028225121796196) (lf 729175) (lf 729175)) (node (lf 1148553160883421374) (lf 7969930269934786052116) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407194837147) (lf 1026940571136852058) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564855) (lf 9371999926323713490988) (lf 1564855) (lf 1564855)) (node (lf 6778806307) (lf 1103500669249847366) (lf 6778806307) (lf 6778806307)) (node (lf 3457321) (lf 999900283084193824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 882806693846089776) (lf 7158066364012550996100)) (node (lf 1351717) (lf 981870486714155036) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1080963973643943990) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 7674728314962298044424) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385055) (lf 1116978478555529244) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 139646432870440) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107839632) (lf 9150611997831264501844) (lf 16107839632) (lf 16107839632)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645083369476) (lf 136348502523956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 819749695953223724) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 1103464381204840456) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 7674638250666331865110) (lf 3227913) (lf 3227913))) (node (node (lf 2214830093) (lf 1053968763756265483) (lf 2214830093) (lf 2214830093)) (node (lf 104465954111648) (lf 119852807847988) (lf 104465954111648) (lf 104465954111648)) (node (lf 1603336999258325028) (lf 6493920521460625080328) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 891820490707484740) (lf 11074117765)) (node (lf 125355399856260) (lf 1035913683047989276) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 9150639002936354357302) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 5903624713299868942348) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695903) (lf 125351036780551) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 116554004594728) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1117012562409111638) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7305604288900155785236) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282224791) (lf 119852807847947) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 1144008871808434220) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 1103490769752735756) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 7231844337501482516506) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 774704900767809564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 125351037157428) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 8191029983444245594120) (lf 15504007367) (lf 15504007367)) (node (lf 3293509) (lf 999900283352629284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 1071978769453793374) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 8634112140179386712092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 136347495612492) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 6051225687487578062860) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 94563100622855) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1035947767908483112) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8634103167064992415834) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 7231871355800711905300) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 1080980466318344203) (lf 14564139157) (lf 14564139157)) (node (lf 12013887643) (lf 8412697176895033917484) (lf 12013887643) (lf 12013887643)) (node (lf 139652943790238) (lf 1103490771497566246) (lf 139652943790238) (lf 139652943790238)) (node (lf 3391773) (lf 6493992592248802672672) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1144039658134208564) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882660) (lf 7453223270889304653832) (lf 16644882660) (lf 16644882660)) (node (lf 3391821) (lf 828755801064947750) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 8781587019075087368230) (lf 1204357)) (node (lf 3422855203) (lf 819740899189112860) (lf 3422855203) (lf 3422855203)) (node (lf 4765294601) (lf 954863182332723254) (lf 4765294601) (lf 4765294601)) (node (lf 1062978719843958954) (lf 882806691161735176) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 774704900767711243) (lf 7969903275824812474438) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1116987273641295912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965261) (lf 1144050653250650188) (lf 7583965261) (lf 7583965261)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 9328836660) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 94563100688428) (lf 3691405347) (lf 3691405347)) (node (lf 8120901717) (lf 9372063007504822370404) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 7305631311597431685142) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 1117012562409111563) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 100060658843700) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 8191210140623480274976) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 7305766433879904206896) (lf 2483101701)) (node (lf 29140078370853) (lf 1080949679992700956) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 8855419040162426601526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 7453376393276635529224) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 94560953106443) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1026920777309929512) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 9150621005030519259220) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 7674737324360576057356) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 139646432870411) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 1103478674856214536) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 972878684648833046) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1117019159478976523) (lf 88521223397517) (lf 88521223397517)) (node (lf 12349472928) (lf 131948912148532) (lf 12349472928) (lf 12349472928)) (node (lf 15369789605) (lf 7674512142180183867400) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 999906881764573252) (lf 13221798021)) (node (lf 30239321546787) (lf 1144000075715493916) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920104516) (lf 9372062982216054931510) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735727) (lf 6493920523659648335884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 126453166161960) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1053958868151468072) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 1117018059967332438) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 7231844334202947633172) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563860629) (lf 128649974611979) (lf 14563860629) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 8486457131592242069548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087631) (lf 1103500665894404116) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 828752501724708890) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 954848888546983964) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 136347495612468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 6051252706886319079432) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 3187075) (lf 7674737351848366751806) (lf 106507)) (node (lf 26940786647049) (lf 8855491083462813499420) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 1053962166686400588) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 7305604284502109274124) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940553) (lf 94563771711499) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 1035953265466703912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 8634112174264247173210) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7969786154746709934100) (lf 2089087) (lf 2089087))) (node (node (lf 14564139145) (lf 119852807929867) (lf 14564139145) (lf 14564139145)) (node (lf 11946770586) (lf 9150566939844758159404) (lf 11946770586) (lf 11946770586)) (node (lf 6376071249) (lf 1103489672657010736) (lf 6376071249) (lf 6376071249)) (node (lf 3277089) (lf 7674584212968361459744) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 8486276978811053899804) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 1144040757645852724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076801099) (lf 7231871349203642138632) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375445) (lf 7674638259462424887334) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 909828290939273254) (lf 286725)) (node (lf 2214830097) (lf 819740897712701468) (lf 2214830097) (lf 2214830097)) (node (lf 6912794691) (lf 1144046255204073524) (lf 6912794691) (lf 6912794691)) (node (lf 1630363545428901930) (lf 828755799051681800) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 3408255) (lf 8191327250706466537534) (lf 1269899)) (node (lf 58826892337187) (lf 9372062967922403770396) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972619) (lf 1053967664244621388) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107185) (lf 6125039685380314759180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 1053936877918584839) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1053968763756265512) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 9150639022727563657306) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884026638398) (lf 999900282278887444) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 972878685320429704) (lf 128649974693899) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 173726327210012) (lf 9371972904725949218860) (lf 173726327210012) (lf 173726327210012)) (node (lf 193520355442720) (lf 134704134553680) (lf 193520355442720) (lf 193520355442720)) (node (lf 3162407) (lf 7674593220167616217120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3490145) (lf 891813892698193962) (lf 1597575)) (node (lf 15235063971) (lf 8486322014807327686684) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 8855392018564662329398) (lf 5436383241) (lf 5436383241)) (node (lf 16175177957) (lf 1071957875511640072) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907278172292) (lf 85767678558219) (lf 8781623065464292442182) (lf 774704907278172292)) (node (lf 3020251149) (lf 5771788328) (lf 3020251149) (lf 3020251149)) (node (lf 663569) (lf 1117009263874195540) (lf 663569) (lf 663569)) (node (lf 2007267) (lf 828759097855049740) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 125351036878859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1035922479140732972) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9372026979807314968678) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1053967664244621323) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325175) (lf 1035927976698888244) (lf 17114325175) (lf 17114325175)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 8191246169420499304480) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 7674737344151785357360) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 8486457122796149047324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 9150611981338590085174) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 7969930263337716285448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 100059182333963) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 5771984936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 8191291194421656813580) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1053942375476805639) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 94563771973676) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 1103496267042521096) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7674737329858134196246) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682645) (lf 1117021358502264843) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570617411) (lf 1026937269984591924) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 7969786163542802956324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 3424627) (lf 1071965575314260038) (lf 581639)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1080980466318344268) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 7453151215494289850380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 131950455947304) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 125351037157416) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 1144040757645852758) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 6493992585651732906004) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860617) (lf 116557292945492) (lf 14563860617) (lf 14563860617)) (node (lf 1515703) (lf 981879282807259180) (lf 1515703) (lf 1515703)) (node (lf 8523603999) (lf 134702523744288) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 891813891624452122) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 1053928081825529884) (lf 4228112407) (lf 4228112407)) (node (lf 5704884293) (lf 1080983764853276724) (lf 5704884293) (lf 5704884293)) (node (lf 9076870067985174806694) (lf 7305631303900850290696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490121) (lf 7969885242734605287460) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 1071957877524906022) (lf 548875)) (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 113263053914246) (lf 981884780365316150) (lf 113263053914246) (lf 113263053914246)) (node (lf 130307900137643) (lf 7674611221371986198536) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217805837) (lf 85770966892555) (lf 7674755369545411149892) (lf 42334217805837)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 1053968763756265548) (lf 16040845519) (lf 16040845519)) (node (lf 16175177937) (lf 6125057699778824273932) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1080992560946429992) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401685) (lf 9372063002007264231514) (lf 5973401685) (lf 5973401685)) (node (lf 140204243271870) (lf 7969876226739257507860) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590831888008332066826) (lf 139646433148939) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179319744348190) (lf 9371981911925203976236) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6913040483) (lf 1103500669115629636) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 882806692772347936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7674755355251759988778) (lf 1335443)) (node (lf 12013887651) (lf 9371765730346996776988) (lf 12013887651) (lf 12013887651)) (node (lf 1477224662940811272) (lf 1026920777310191670) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 62129856929895) (lf 7969849198544423469064) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 1035913683047514123) (lf 8781650092559614853200) (lf 647185)) (node (lf 97318390292645) (lf 128649974415400) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422773392) (lf 9150566961834990714964) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 128652189450292) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 1144008871808237612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 9372063010803357253738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 1946378253) (lf 1144039658134208519) (lf 1946378253) (lf 1946378253)) (node (lf 12819308705) (lf 1144014369366392884) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 8781623044573571514400) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8191327243009885143088) (lf 11074084997)) (node (lf 94569074278532) (lf 9371900838335818137628) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173398212746) (lf 9150620988537844842550) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090855) (lf 8781623031379431981064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433735) (lf 116557292929064) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 131948912148520) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1035947767908483158) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 6125012668180596998164) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044239291965446) (lf 1144014369366392839) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 1053936877918847020) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 1103466580496564236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8781587010278994346006) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084564) (lf 1117024658312331376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 1117009263874179124) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 7305586267904576503816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457347) (lf 909828290805055524) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1071971072872398928) (lf 1630343)) (node (lf 1035923583015338118) (lf 8855464061865049227292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 125351037157452) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 8781316788803793485836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436219409) (lf 139646432772107) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 136347495612456) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1144046255204073558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 7969732111551181389844) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563942549) (lf 1035944471588290644) (lf 14563942549) (lf 14563942549)) (node (lf 12819259563) (lf 1080958476085805100) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612319) (lf 1103496268921569316) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 8191291202118238208026) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 774704901304713244) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 1053967664244621364) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712081637) (lf 828752500516749320) (lf 16712081637) (lf 16712081637)) (node (lf 3293515) (lf 8191291207615796346916) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1080949679992504348) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1080963973643862070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690250) (lf 7453277314084833198088) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017453136196747268) (lf 126452897726475) (lf 8191327254005001420868) (lf 81000834017453136196747268)) (node (lf 15772000427) (lf 1035922479140667432) (lf 15772000427) (lf 15772000427)) (node (lf 663631) (lf 1144042956669141068) (lf 663631) (lf 663631)) (node (lf 974947) (lf 7674584201973245181964) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 5100699659) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1144046255204073512) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 9371999957110039068772) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 8191291198819703324692) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 1035947767908483083) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 9150666019036560490540) (lf 1564847) (lf 1564847)) (node (lf 7181492323) (lf 1103503967784779846) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 7305766425083811184672) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3359079) (lf 891813893100847152) (lf 1089541)) (node (lf 29139809902627) (lf 1026906483658948636) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829040083011) (lf 1116992771199778870) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647199) (lf 1116978477548142603) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 100060658843688) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 9371972926716181774420) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7674701295563557027852) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 136347495333899) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 8043600165833586163756) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1103469878763061256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 882806692101259286) (lf 3260681) (lf 3260681))) (node (node (lf 1946329101) (lf 1080990363466727526) (lf 1946329101) (lf 1946329101)) (node (lf 12752191664) (lf 125351037075508) (lf 12752191664) (lf 12752191664)) (node (lf 1603336999258325028) (lf 828743704423596040) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 7453232293481722200100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 909834889216999492) (lf 13221601413)) (node (lf 1026915284114751620) (lf 1053928081825906716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 9371999931821271629878) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735783) (lf 6051198665889813790732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695919) (lf 125353386082344) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 981901273039798312) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 1144034160575987798) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 7674539170375017906196) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615985488019) (lf 119856096297036) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 954857684774584364) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510666338460) (lf 1103492968776024076) (lf 121510666338460) (lf 121510666338460)) (node (lf 3227925) (lf 7305631313796454940698) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 85765396955164) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 126450683002932) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 5903651732698609958920) (lf 15504007335) (lf 15504007335)) (node (lf 3211591) (lf 1071957877390688292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 7305793463174249873470) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 8855473069064303984668) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 139646433149004) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 6125012663782550487052) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940557) (lf 94563100622859) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688745) (lf 1080983764853276712) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 8855464095949909688410) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 7674593213570546450452) (lf 2007261) (lf 2007261))) (node (node (lf 12416458889) (lf 1117009264881107028) (lf 12416458889) (lf 12416458889)) (node (lf 12752142506) (lf 8486484153190006341676) (lf 12752142506) (lf 12752142506)) (node (lf 1144036915530023070) (lf 1103496269055787046) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 828752502127362080) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 774704903586414620) (lf 12819095707) (lf 12819095707)) (node (lf 125358554259650) (lf 1053968763756265524) (lf 125358554259650) (lf 125358554259650)) (node (lf 16644964582) (lf 7674584199774221926408) (lf 16644964582) (lf 16644964582)) (node (lf 3440973) (lf 828759099599880230) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 8191327237512327004198) (lf 1335429)) (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 8043735279319965663286) (lf 5973352519) (lf 5973352519)) (node (lf 1071985919098699946) (lf 891813890416492552) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6346382602072256233604) (lf 85765396856839) (lf 8191264204709729747014) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1144008871808172072) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 981901273039814740) (lf 5436448785) (lf 5436448785)) (node (lf 811059) (lf 7305658327697637818380) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 119852807651335) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 954857684640104492) (lf 1499315) (lf 1499315)) (node (lf 8120901717) (lf 8855491124144743727206) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 8191075027137100775446) (lf 3285391) (lf 3285391))) (node (node (lf 14698143899) (lf 1144034160575987719) (lf 14698143899) (lf 14698143899)) (node (lf 17114325175) (lf 954863182198259764) (lf 17114325175) (lf 17114325175)) (node (lf 15772459235) (lf 5682227753418909384712) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7305793446681575456800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 7969849220534656024624) (lf 4630585349)) (node (lf 55528357437477) (lf 1116978477548535836) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 9150566945342316298294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 7674737322161552801800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 3489988615) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 1035927976698888232) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 9371981933915436531796) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 7969885229540465754124) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 100060658843655) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 8855256905078282829868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 134702523547656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 1117019160754192486) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 136347495530548) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 7969660047360073564168) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 7231916400593078714404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1071964475802632260) (lf 1105927)) (node (lf 30239724216359) (lf 8412697168098940895260) (lf 30239724216359) (lf 30239724216359)) (node (lf 12248998395249496195084) (lf 116554004594764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485287) (lf 828743704692031500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731789) (lf 128649974317063) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1080980466318344232) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 1144039658134208598) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783927) (lf 7305631310497920057364) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805764233) (lf 131950455947340) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 8634031084182186917932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604059) (lf 1103489670912180246) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 7969732114849716273178) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 85767678656540) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 139646433148980) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 6125039683181291503624) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3219847) (lf 7969885257028256448574) (lf 221195)) (node (lf 1333091880732508196) (lf 9150638988642703196188) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027448519) (lf 1080983764853276748) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 7453178237092054122508) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879587985) (lf 94567328825388) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1053967664244621352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 8855473103149164445786) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 882806691967041556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302433935496) (lf 126452897726550) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104465551409306) (lf 9371927868729675431980) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376071201) (lf 1103500667773452336) (lf 6376071201) (lf 6376071201)) (node (lf 3293473) (lf 7969732118148251156512) (lf 3293473) (lf 3293473))) (node (node (lf 14966841503) (lf 8633850931400998748188) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1080992560946430004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 7969786164642314584102) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p39442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c876522f809e436a916c0fd231d42de03690b6a4570bcc8d852298ef608223ccc7990515489e8d48076a44b0a7c127522380fe042c0d3818ca44316ac01a51a581ce46923d4c2d101d60bf23cdc7a90f3547260f18065066e472220bc06f082d487e31282c4a43b194438947c790361f1a3c5c78b10da1f0a90dc56316cd1fc63e587f08ed321f43b452198212052a90bc03107fd485604381f92409484e3458312a4230904864520f85e247fe03691fea41b07bc06c520b80660ffa904c2ed0ced1d3624585e681771d3405d4079804a007c03c5207820611fc06c52058206480e24080d8a403466c04a4759909e1d628ffc5dd04dd47f63178b16a3f702048d351f98ed61f5a8f1c06d23c547de4328838a3bb0f148ee4cd19a12158c66847ad8f5a02ea8b5c2d522d547d608191f0a3e71f5c3f5c87f0fd547c604482e101b1113e045844e861f0c3c06c5189817646240a644538116114a8f7cb09161e18f458b51ed80da0b8c06c51eb83c601fc8f5478f866e1e3a8f5c10f23d30cdc8d351e7807202528f2c7350f39478e2f184148ea31d4405d51e180c205328efc5e904a947762ff84428e8f1d1c05d51db8d2612ca12cc25904c9219644088650d4547660308279007a01da8ebc7350f554646072827b059e1e3a8bcc1d723ad1e3e030919110361e3c1318011000e45e28c8c0610e721d948c847ad8f5a099a8ebc6ff07251f1642787c4a3ab1a4c18951d38ec21db28c0c0170176460438c479f90361e7a8e8c22305891f7e3e587dea337466c05d51cf80aa0ad48e6c223049d1d263a480baa35346a410451cb84421dba8e4c10f0295471e25f855b0a5d45860369160a38b12ec26b428981020a228e1c06101ca076c104814b0ec21dea3a1c79f10361d0a8e0c6c30abe1efa8d0c08501ea0ae48d051bf8422073a8dec2e304d91e5642e8794a377056c1dc472b8e5620128b0c2e322c146e625a8586a36f221c409c881102546d625a86ea90e721d4439474f8e9e02ea87cc80f105222323ffc8810ffd1e663cc90f905f946ce36685630e09220e4428883229146c624180d8a32f123c2bb478d81e2465a322c0650e9a1e3405d864504d146be43e8798a35b087c2e58268a35721b43c551a98ef61cd64368734a34b019413d91a4a34f018c05d918902a1469601d80768e7b21fc39e5167a2ce0bfa8d1d0c1105545ce35191731055468602a809ea33f21fc3cd47ad8f5a1e2a8cac065232946760ec81a90176024c8cdc74710fa1cea8ccc0e105520bfa8cbc0850096027a393c7df01761c9c3a8474b8e9602ea3ecc86d0fb1465610f8264a3270f14282840ca32301dc002814aa31f013c86c4301860202ea3d4c87f0f514636045847d01b1462e8c480ba8e3f1c7c05d476190da1d828c4c7610f5b21b43a5471f8e3e1d32180c74f06021c8e39187aca30f18f4593475d90fa1d728bac063007a03948b2c07701764594398476f85de01b41a3826c8ec7213c3b7471f8e3e1d8c0a54787a2ea1e1a8c2c1e10295460e43e87868ed721fc3b5518190fe1d228bfc0eb22fb082405d91650eed45ee3b1884f0f1945e60a5807722ef1d748bac87d0e611d5643f8754a2e7221443151718e461e3a8b7c60322db221c420c881108109663c780bb0e461d3a128c251003e09628b5c21f04c545a617e916781761e9c8b2c87d0e8d458e03682ef22c30884136515f80da0bbc110826e90b7222c33f87298e52216a8aec6c3228a1c0a8adc0210066093a8acc05121a1455e07d8312a1871b0c86151558d861ba2397c8830e5e21bc37451538cae1c3a3dfc521094a4432396c72d0f7d4546115822d0d71453e26c914d900a1bac395c72b10f145168a28882a2971b1437351498d861c128a3c8710f6322043d851458e5e21bc37551438da245062058508a27f1b6c35d83690de544f636186eaa27743bc01a51399002136289bc22300aa094a89ac6cf0e091ee644287b8a26716143ff88811041083e1079131827e073a897c4bf0a5d44b61c189faa25712ec26c51298a2a102c853512793f60e0c5925125862e448e130833a90cf219c351480190ea2002890c6d70e1d447e3fe8811910a204288ec811110a21ba88dc6a3102a21d443351198a121ff4404c8851011445e1bc837b064a0a7288ac31106120362889c23105da0a72888c2e90539443e380867d1106221442a510d8dce442e2c284b590e621d441144ab8956031425a51098a22441e25c84d6a20b007401883f8a2070894111837ca2030de41be90ff8112088c175829ca1fb0e6c1bc50d587a6435287dc08b090a0f4c22950f990fa1e9a87bc7db21eb213c3b14411882243ce2ea85df0d7143c606580d1006943be11282270d7143b60378485081d43ae36b8570a1d3123c06c50e782361332872c48121c707cc2b950e18d761b5c37950df890212ca86ec5f90be61b6437950db80d203ec03c50d980d201e286bc2e70ce9435604584850895433e04583cd219d434e23f857580de0f2c20845718aea03542b850d180d203f403c50cf88fa112a866c47f081d432e21c8606a1931ba42d990c790e220b6440882ca18b10e429950c38dd21c0c43790c1910a220a85fc125034542f629086eca1771b2437550b9898a131c01a50b784520ba413a50b58ab612fc29650b38a2a126c858c40b0859) (ReplayFast.packedGroup 6 0x13c2982c8470ff64b7a981c39b0e254bc603f80830aaa154c4cb92c912e14b8618683baa59b0a5c30c49b99372211c3fd808300fa4bf44ad49b9937226d4966808301024bc24dcc9b925c20e6c37d86ab12520e044829301852e0dda97ec49b08c126e6966839b0e1e19444dc92fd25ff4bdc45752fd80fe020c2aa855312e2265c4ad92c925f74bcc97cc7f9102d4bde1c18928a5d30c3434a52e1a5c226e431492e8a5eb0bb4976c22305394b8696692e125d94bce041807d25bd4bb6041808125da269431189b525e3181c977c62d259d4bb697589b50c4a4ba2975c08301024b2a970c08300fa211c3fd92e0a5d32414973c38112514b961cd87110e1e0ddc176848f0ce14b8e37392d790e6210a966d2d713021b5c4de85170d82020c03e86eb10e21fd442092cd13724b864ad92df8942118296ec70906f14b5e4c086d7137a145c36086a50d6201fc96b899725b7471c96cd2d110294b5e4c090fd0df6066c2a888af12e212e437588710ffe136496ac12d12514b4e10183b8a5a321cc37552cf87361c3a966c0830102189c31089a5136a4b2e2c88608a59312ec29947dd80ca1f743ec9171258f1d2c0068264a58b020c23a8746a587021407980d8a583007412752bf8796103a8fbd1f70b9d1f0610487c101214af607b92bb80ae028295cc05904a9480e0f9810124054ade031850510ce43dc0a852b58eba1cea959c1b101214ac6168838ea55f169430b52ad85a21d3c955c7c7071d4aa6070845900860252953c0e108b2010c4405045a08a41242149040a08b10742119044a54b012c05052a38a8242fa950c0fb253f014486c529d83ba489a94dc1e7066e052a94cc3cb24cd49b6311926ca4430c4c06b84aea13f16b4910509ba13e11b423b909aa13f42a4235909ea52f1bf42bd52958d7e1bea949c5550df50f561eb83d50d714a460e480a0a51f0f441fc528d88fe105a945c83b102a14b2944c65b0e194a1e2e1805d220609523c3c21923b21e1c131521385ce484a906c06b24194a1606b84aca507078c0c65281863e0df293fc76b0ef2082293ec39901b149ee17281ff240943a60ff90e8a4f319d433992778b4a187293ac65301b149ce31282c6a4e304540ac522b83f601ac91547c18e7a1de21adc35b06aa1ae21e4c3c90f8143a617990e8a4df122c20a526d8b3e1872935c7570e7d49a6310861ca4cf122c207526588b6024a931c03900ed49860a6917b04d1497e0a690f50e39496e92c925aa4bb11fc256525b81e612ba92cc68f0df5495e07b81cb014149561e583f8a4a700cc1fd523b843e0b3491d52518d761bea927c14d0eba1d4a926c04b01e24362925c50502a149261798674a48f13540995245a206093a921c14d23a6063a920c7590e3948fe14f80a2a47b12342ba523ba34a1cc48d7828ca473189416152378b860ff290cc80f0d45481e408852ca4031cec3b4818ca3d70f2c1fe479981020a8410d8798a3cf072437d43d187a20f3c35c42bf80aa0afc05151e180ee45dc8c251dd904e16128d6c55503a1467608084aca32712ec8c8c3e709ad45d637885f6910b1e248cf828c86bb0d7435883628f330b343cc488180fa480212cc06504b11eb603287ac8c8b0b74322487f81be4672208c06f082121f60ed917490eb0b44181486d81064772435c2db23d521a603391ac90cf11cc8c9486383b6486242ec06f240d214e0ed91e090a3076c8c8484f80fa479a425c059049d01de0308076831b01fc0c6426380ca098a04ac07d0129025e03e809685170204145418f80fe063a0c8c07f0321024603e8090887f020c21f440d80ce1032134c06504d10996032826484cf0194133415180c605420a6c0630299053e031814e8297018c0a5443d810610f2220c0830881024e03e8092908b128422e428d81020a32221c083088520ee43a8866905f21d441d480d90ea20323f1c8750fc51ef643a87bc905321d441747f591021fd23d0c8810f411dd644087748e3721b438d478390da1e0a3abc86d0ead1d1e43e87468e2f21f438b47e990fa212a3e6c87d0fd11ede3e687b68f4b1f343d247978f9a1e5a413c829104d20664148818901f20a44074805905220123fdc8290ff51f9e41487e6879321741e4483f90ba211241ec85d10791fe642e87f88fcb21743f2483190ba20c2392c8850e4920de442883e903b221441b47cb8f96214a40dc7cb10390e1e40d83868f9f206c428478590361e123bec84f0ef91c6643f87188f0321fc3c046a390d61a8a3e0c8690d451c9643186a287931f3c1e443878f820e1a00bc725002d1c8639080168e3b1c7400b471b8e36005a38cc719002d1c5e38b8016a44f03940309226a46b078c16b838ea46701840ec80e704f600ec0d39226a2d701948b55185821e018c8c2420f8aaa083a911c1d92445478e23f91e2a37b01b48de51138112444a888c0892221433603790cca463040486f444b8116112a053c085014d028e04280a284db01b4136444d81161132228c08b08a109d6036827484e301b4138426f80da09ba139c06d04e50a76044829c89e31afc278415980d60562050c0850141027e042809e814b021405245c58d7a171227bc6bf09ed13ce35f84f289df1afc27744f58d7e13d2379c6bb0de542fe04390be8347021c0d1441380de104a20ac06f0829103e037840ea1db)) (q (ReplayFast.packedGroup 6 0x432e8659437907e205aa1ac367077150ce438882d0b6150c632b88078dba1c322dbc3eb09ba200c40388310f6e16dca17c69f065d50b61f5942b8b2216c2a14c6df073e1c42a13c3e90b61451ea1388310b661a5c34f86e9228e0cbaa13c7b310ee0cbc34d86e8a84b07c49b5534b8abe4d2c34e86990c0645b4380534b8abe4d2ca0b54238a3650861f5931c89a71a7426985b6a83f1be4a0ec1d1039e014c051541b8b1e16c422e94198ff620ca994d3290c05505e2af852ca82b18bc2cb8602a42f007490b541380ae029a93bc08b011249daa08c2f50cfd503e82f8e27083a419aa06cdfb20061074802540b9fea401c2ff900ea81320a442c54078f620cbaa02c5230de5500e2ac8588a803032c064808b01121ab436c86d727d1454e36e9152a7ff08fc2dc53fd8da609848fb53fb893a19f29fcc08b010e154c2a553f78d1212ca9fac49b07ce424a9f9d0c10e054fc62ac862d0e254fbe1f693ed8d46201426b53eb887242d29f4c61d0c3e188433a53e78c5a1c0a768ced104ee3b329f2c62d0e1d4f8e042801b011200ac12a82c6a783021404482c5058218ac9e053e18d9243229e2c08501120c349e253df8df20b129eec6c90dd14f6e32593d98f9e1d3a9ebced90352395a9eac23f27a716442d953d1887214b29e6c08b010e15449e653cf887218229e6c4c30a994f2e37c81d0a793006c015824e8ba7174c35c53c78e5219f29e2c62905894f0e1db816107754f0600d802b04a921ee364887a8e5b1cb419e487b867a1bac396c72d10f54efe91783bca77b21e485d53bb8abe14ba9dcc21107713a060d881a71d014ede41d8888a76b0bd434053b3819202f418953b185d208a41375177a2ee052a9d7c2e327494eb602b80a2a7572b641f48ac4845f08bc11886b8a7531ae4118837ca74f0204166874ea74b088413753a38af2030425851f388e20f1420691f308854e8603282190e2d4e7e23a83c50b9610329cec10f23114e6e04184730e8d4e662bf85831c914e5e029939581ea0ac405153938bf60a729c8c6cb0e054e3e07f938d83e603629c5d05b084e41aa9c4c48d08294e1e170829d0626188430b53858d2611fc2574883910621ba9c1c4bb0a5d4e0686386e8a6ff16442db537da5ae18129bdc67f26f31ca443b5377a36e14ba9bac44b0c3d4dce08080f31cd13bee16782d31df54dc601c845701251d0e10f80910e860a229b7c1e1021e06329b6c0e908d24622146c21f0bfe0a32923c047248d4dae04482eb01b14da6177826ca6cf04240878e52a6cb028c31484b0a6c71c64399518980c646228e9c1e1031a474c0a651e5a3ca0a229b0c2a326bf087c144535d80ba170c12a535b80ba00d29acc5a726af1b8435c5355818a030c38586728f370b3417e879b05114d4e166821b05420a2a9a8c1f5023a056222fc48508bd462e0ed918b029d4d3e302934d87120a141bb534b9032223440b883f0c62180c9a4c6970e014d1e07a80a2838f0ee40e386faa68b0e5418f8376a68718dc9a0c4a5221d4cfe1c492d2a67b1284887533b8c6e443a99cc9c10a1e158c99a83890ffe0ee441082030b0d4cde2c785b2a66b12e428784d8a667173c998c81d1055270625c89c0a65f143c996c56323664c9e2c392e7904e22324e0c50f236613644dec801111126e63188702932f0e248d94971898613ba4adc6210df524161b686f288bf0f4c20b41b99372270403f808300fa06e422f89710aa2256c9938996837306e44de86bb25ce241437d862b0c5217ca995c62b0df54ca62d892f19052210a200c6250df50fde1fb802108014b5602b88af879a0fe222fc08300fa146c99492f1115e256c24d83e708be1fdc40092d509b94ca6041807d102e1fe44ad849b07ce117a993c49b261a205c3fc8460a64b157c2c353238aa2130c278532190e244f298ec7ff105a16c434e84d6a63712e43ff84d6a5ef130c27a51b58d7a1bea0dcd2f710e2204c3fa81b9236a25c498d83e712b54c6e4ad92f710e21fd4041807d08c546d64dc89c100fe020c03e91b5261a265c2a884f507be256c24d845ea6131fd441052ff907e182297bc9b922aa270289cc29706f926d63188606934b167c30b47758d561bea0dcc1b9010601f43ba88710fea11844ad4775937227043ba89710a3a44f24c0c7ff0ac624a641085848eeb04fc97f41b98372145c4c041b9a27225c409489b913821b0c44b807b00fe020c373887110de21e43d888131082430441391b5037214c4382858725ee265c1c48203115e154409d81431252066c0e8854d06f60de418a86b5064a0cbc01a8381046a11241e68905136a0adc97585c5134906e689c8971102646d43ba81291372270403f807d0ab2157c2c08997037215449848548a61b157c29851b580fe020c25b84c3261944e64dc89c10d8614748da81290a3a44e44cb931b263a4bfa98fc8790dd544e603f8083259212ec89c8814a63b154c2c082030a3a26e44e086c30336074402986eb025226e44e086c3112e01ec041808110e221bc3ff88412182136438284b70d3a0e242a6837902320c9401a84490c1226d298dc51d0b0e26e44e0856313014c6643886eaa62f154c98ac19b0a914c4e2d185a100694c462618546861f020c0408606860f0c1c187530f8d4a1bea986c533132d4c2e32e80d8a613066c4575307827e) (q (ReplayFast.packedGroup 6 0x1bc03690a1203212cc3498ef720913da6290851513153bb625380d1017e01bc77684ad1e213bde13d8f669ddb129c20e842313463c347b48ef728da3bb277bc06d1dee09e415d8f669ed301b477b82bb0b863bb413c8f6791d63b0688586ec909f129c06880bf109e12b4781484f9d8205bc25380d1017e213c256906a909f01bc25380d1017e108c4274ec180d601a40c382bb0a4a13ac03784a71346235a6d0c027003248da4afc3631ed1213e2569060894f0aec03780691b42257c70f842b1296418c2538f0109d61492253c95f00de36840348e1f129601ac79c806d200a126c25384a50252042476087310e661ce43ae873d0e464a6c828884f1d5a3d9c1d8817e9ecf01bc0369005017e006481b9471059e48fc17f484f80d201bc70f803b0126213c0d881ad1f223d9c1b983b1204e0a8c81b4ec180d201bc70f806d200a47647e68e3d8b8651b24afcda100de01ac4af948f1e95257e15d84a50936368471e948d291614947608db909ce257a914c0bf00320282760c2bb094e126c6d08e3d29161494267817b017e01bc00c803b0212523c7d381db24d63b0491481a5014148a601d81330eae48a2935c1b124d5523e71e82bb094a126c6d0948d2916149406880cd0ae6130c2a884f512bf009c00c895f07f53d5ea478f57035a3a2aa47c1b1034e39f2a45c427085601bca45548d9c7a10ac0ba849b1b4201bc213948ba11601bc0369019004e00641fd85c31fce09e446554898eba052a4afc6bd0df6189c4af54878b7e1beaa42c02700320fe2a41c8910e8d490e36187009c8b0cdc16d918a9c7b126c15d8e3d0a42258a71ec4a509363684034806f1c8622540368dff00d6373c24b84a701a2033402f80271c8205d40bd8dbb1bce04240ed92430ae615e429386fd29061c7c3a48751066a0cdc3f587cb1c561c2c72286490c9617ec2cb9219098210f42268e3ca90701b403780691bfe0b7416d8e450e1638aa921c06900de01ac6e781db021201b46ff80d1019a462416e82d505b639147058e2b0e1615dc293837324863762393c72708194e7627085249b431064210841f0576034406680691b4238dc70e8e39273a15cca3fc4c30aa205d427a547d81a2009ca3f539d80d21064210841f0a4a38da94ac3c50879368601380191b420fe26ebc1e127393686a40841f01a2033435f8da128fa15cc6d6c5510df53686a4084e72529367e6cf8daf1b3a06a46d64d9f9b3e36840d68dd69b3f06c40d38d9ea903009c00c85bf07f549ae049926b026551fe310844c936f252c70f42bb86da26dc29182baa8cf163c2d848e7861a0ef215dd47f29020aec03788e708424192473c0d1019a01bc01380190af2519c47383fd1295520615d806f00da1084802547f85760344066806d00d2009c00c947f1bf6389470e857907fa519c473547f857601bc03484191c3d36e60378db920eb10842138f0a9b7301bc03489899b7610646dc4941931217b44a0494b8842109c82a48e79296239a4dbd075136d239e2f784a511cd26de4db82bb28fb01bc0348e4d084242924dbc9b70a2a234283ac36d20e926de89f947d057601bc03480270032252c20f842b084a0fec718494b8bd617bc252894b04c226daa3ed47b057525fe18b897e9e4313f47904ff980de01b40348dff1f6b3ed413e8ff8a8f701bc0368069083e10ac6ff4ffd80da01a47018fb904fa3ff2a3cc27704f2386a4bfc58f266e1b4c8b942bb86da0aec83a806b00de01b483890651e7e403427e86f30db21b6c4a0c97f12820984468507581a2033437986d70af1268e068896f817e12b215dc6f105760344066806d0af2403415d896f019a03442bc86f100de41b49fb90650b9641d24b7c6f10576034406685230af2034405f8027003241b425985ed0bde25bc4d183fd07d64172a3bc70528eb477444654738aa651be0cd81cea8d715541fc546987360eea814c5530df53da603680691bf63fdc13e8fb086c709ec13c8fbc85771b5c29186f128d2034406685730d7602fc0378027003251bc1b184b320c20aec7b483fd28d6102c4684f6980d2388403788d7a0c2233e20e9058857701a4710806f20c201ac79d80cf017e017c013801904f609e481c8fd106260abc15c829f057640a475886fb05aa00e406e85350a6e0fe48348f6920b211c422c81e111010d8ea3786d70bda17bc467946d004e00641fe806911ae0d8c4b789a307d6387413c8fca86c7009c00c83fd04c20d8a46bc06f00d2387c13c8fcc86c7172c037806d00d601a4a07840b0e160d8c4a048cf804e00641fe806f11a2233c46d88d708160fac82a547180de01a470f827b206d51be06880bf00de01b40348027003240148048dfb096617bc1fe841d200551b600c802504a9508ea118928a4331b4490c9142a8d717ac46d54698e1a41b49fbc0d1017e4fdaa33c06d00d60e7c1ae54658a7a112aa31c01f04d94ac60ee92b0a8c30b3c12c545f863e0de2a2ec21928b70b7413254598042009c0168033217213caa2bd0f1082d51562468416a8a7178c9d25451818a030c3858676a89f0f34225544d821606b40c7544b8dbe1c3aa24c2d301c21d2aa23d15104d951162948190a88707840878150a883018c0f4874ea87f150c86a543d85aa09a2921c1e1021e069c921543b8f96191a9ecd3d90c8d50e61fa80590b89) (ReplayFast.packedGroup 6 0x1bc7a3806d202e039401d8019004a0ce48ec8fe5049e0a7c15c82af1d7a1d0c816433983b60424072803b00be1cc4399875d0e8e1d544298133099e158415d8524866b268c15f84f901ca02fc037806d00d600640d281b1034e0cd480b8f471d7a3db40ed809f053e0ce48d082b11fca40b48ec821905aa479219cc06b00de3d1c0369017208e408c8d2827b0f1e1cc483e91af06e64d7c816433589f206c40d2806f017e01ac00c8335014239c219ac1a509f206c403780bf00da006419a80a11d3d0cd60ed84f90212069415f84271ff210ac0d880e5007601bc02f92291d5a3ae46aa8ebf0de2493c7608ea92046469413d88510f1e1cc43998339066a3ad43ae837310a63a8c040923b1b4e1d1c260843b0b320f22927c027003240f627383f8a04701bc16782db05aa40f41b990229ff3069403780bf003202847ab4f698a12203c98f4e0b89f204a4035806902fd379e3b0810910c6097438d4dd9a94e01bc7fc8dab84f23f0215fc06900de13e470f8dab057e379c4d1896f1c7d259e0d889669b9702fc00c82b5013d369e040821f0e31259e06f8092857f01bc03482bf02f6390215fc06900de009c00c82bf099e13541fc8e30857f01a4037806b0a1a04a4066802312ce372c6d382bf1bb2068c0de8180857f01a4037812912ce372c6d380bf00320284034806f00d6373c08481e1029a1d7c3aa8dcb1b4e143409481a5026601146f98181017e0afc034806f1a86479a6e5c06900de01ac6e781091b9637640f0924f1b81372e020806900de01ac6e7810900da37fc06680230346069409987530eae1d7439f929b029a38ac05581db06e602446f38e0b05460ecc70a49678a1a4c8c4b34dc1808206b40994dbb8eae1db26dcc04101be49aa6d5c0d1017e12b46d54daf8d6613d26d5c06900de38fc70f85151c8205ec6f3896f8b02129a427c6e71ed210c227cc06f00d2213c27c896f1b72372c6d581751b7536ae035806902f605d46d58daf0a0a37026e5c0d1017e36e4259896f2966213c037806d00d601a402f80191a7e36dc70f8dfb1b96387423b81e90a0a0f049fb8693281e38442e5840d0fbe530c6d1925724b136e64b794b300de01a46dc8e1f1c3a10647104db9a96625bca4f8db8a99701bc0348de59bca37a420c8de6a993106470154c79b5210646d254c59c26106470c54c380fa0b3c0708750a98301ac0348dcd296f10646e84db980d236e46de4f0ba6f219f24b7c0d112de3c2c21394b709f201bc83081751e2152fe19b88509e1752dca5984f900de41540ba8f0aa97b21dc37654b789f252cc20e8421297a05d4210841d2966213c06880bf00de01b403588d71e6e400c25794b70d2640d2a5ec9a31e1952ce27c93998032009c1fd85bf07f2139c9cc549f82ea13e2a46cf6908594e66a4d86fa9e273c4c70f842920a93c4e211841b1c393bb620590189bd71b1c375472b8e56135a27cc9a31e26213c03794a31dda05b427c93991bd652fc8504deb80de01ac28d8429085642247a384ed09f6259a27cc16d00d237ac28d8423083e13e420d896709da38d26f5c06d00d600946f5841d0842424480d8f4d291a14147f6827911a13c4e427949f1346528c7768f13296605b46f554b3a97a01a420f816d296552f603780691c7e15f47204f13a94601bc03594bd28f653042158f47208e13ec78954c180de42840b694bf8b023e92a5ec06d00d6108c210901b1e9a52dc82554bb81ce09ec167874723121cc40028076a9731cc403b54b78a0a3c4e13d88d09283034405f84b30cf214844c5836b12813bb60378eed296e3c4c2158f10a96f108c2108f149ddb01bc0348eed1b7552ce2bf8de8a93f527ca5694a380de528ca598423296b108483554b3a0c652be2159060a93f034405f806f295e526ca4f91db2962108420e8423212152c66c984271b1552bea5786fa9bd701a46f585811c8d52be1b68934a733156403780691bce4e6472054ad81a202fc8ed54ab843e0962a54c2d523291e1e13c8786a94f0bd413d8ff8a94b220c8aa54a380de01a470f8e23083e3882a50c6290df5527e03780691a92350c20d8d40a8c309dca30549d8cbe1c3aa4dc02700321afc35e83fca933066ca2f54979f2610847c84fa19f3e10847d05495866e41f2a3dc06f00da4064a3d9016a9273f9c2158fe4a9231b9c77dc72510dd3bb66df841f1b79213e06880bf00d2129c4278eed095a36f26e0c06b00d236ac0ed80d1017e12cc0368db300de36ec02f869327ee36d46e08efb01d611e42e5948f081a003c0099188a91f1f6c3ec90f50e96002c0a6548b8f661e541404eed909e268c7764f698fce21e2776c4a7057601a47768f691c8d3bb603484a702ea3882760c9350df525de2fc85f70b3a171249ac0cf017e1a442fc862b0625213e4278eed02ea24d243fc07f10fd24d6253893508463b044bb546d8fd61e2291bc2db0f1d25de49a8423083a3bb425382bb01a202fc036802512ee12cc80d9091291a3fb413c88ea92ef24d4211841d1dda129c15d806d004a51b44dd8977291648dca46c5c32571522e84893f7213151b603680250bd24ae491bc8eb1def3bdc13c827d20361a4c7ff4ef79f763fb413d86931f8d25de21180d1017e01b42e584ad203524d677682bb1dee148428d8977027e24d41c188b49def129c15d80d1017e)))) (q (q (ReplayFast.packedGroup 6 0x106471d4599813e101c27c82bf057652b421d86f102f6532c03482f500be172c44b88db1376129c4b78e34894f0b742e5847902120f040238de7109a192c8aa88770f2a0a0c10c871d21ea0bfc94d94a4887701b403494c91bf9033e06780bf0625101e4d1809f0842107427c803b05760afc0bd806d0876166425380e5080e1e1480986f10fd201dc7608e3d1ff91fa6210841d00da218c809478581ca1074210843b00be214c3c286f10fd2218c76090428fd347643f448638076042444a485383b6039408491a504f60b3c39887350eba460c429840b08124b1a3c2c1db01ca1074210843b0212017c3788e3d1d82410c8d2827b059e1cc439a88910e961d742048852880f107421084070f0a38f475d47858842107403687851c7a404a3c2c1b100fa039401d805f003200943c2807710c61d7c39e92250121218e0ed80e500760424431885304be097420284092301101e084840701ca108406880cd00da3a8474b827923b21cc43ae918305fe214c94d8ec708163adc2bc945d0e163b22203c6f101ca1074210843b007604240d88407111e01dc39987550266133c292488f9d823ff2203c6f101ca1074210843b0076042402f84070f0a46943f4cec11f891e160d881db01ca46a2395c77d0411101e03e8406894f1074210803b021201bc036805f1f423e1c2538e8d00fa037471e8f7d080f086420391d9080a4d8a253c4a71c7a3df2253c06d1f0e00ec13c8219094d101e10c827900fa03748ec87310eba460c9d0814d080e02d41324599813e0afc15d841d02f601bc01380190b3240f47d045998576493c2cc45bb8dda12ec395459985760afc37885990aaa14922ccc2bb057e027c20e84210de201b480981db01ca143427c80bf00be00640508ebb00fa06c445a86ed10f2209c2c284770a0a3914a5d9079075a410a21dd49b1b190f2626686b88577027c15f85990576141421d42bb813e16641e4842309f2108415f812900d601a415d8181134601b480d83b3209609ec475459989f20f2404f8421084604a403580690dda060443c82030ac3209c2c543c9813e0f2427e8521057e10ee1b6898a879313e4094806b00d2060415f809f134613e408480691c8e11ac03680691c0a017c1d983af1c3638bc16780ef066e079c38f836711250afe03482bf1346528c710809f0832387469f83c8857f0afc07280e701ba027c210841d087640e481a8ea70ac23e2a21dc0d1017e476c037809f08420afc06e8eb101ca10eca4b44a7817e009c00c83fb0146223c2d7829f0eb61e14123443b817e006410880a0857f027c210806f00da0afc21d88d72012476471e8fd0887713e415f809f083a034405f806d0876400c8d291db206910ee27c803b057e01dca568e3d12bd0afe15f89a32732528a1e4c02700320cd61fc83fb09ce521a17fc1e90a0a053215fc09f083a01b4801842120b21ce439187310fd2460c06880cf017e01bc034802509664fdc33c8693281e40d423c85cb05a609ec17f91950c8e0a7c9c99024813f0afc19a806f09f201ac79c89a320c203a4036900500be0f2483281e908da027c81b843b059e4694a418730813f0cd415f84f900d601bc79c8109013e268c83080e9079241940f4846d076201ac0378f3900da401402f835d20a20b6c19b88930e3d0f2619a806f134641842ac84a6866b027c15f80d1017e01bc1d983c9066a412421584ad208d0cd61e48335013e13e415f803b0b3204242dd856128f6469444ac7330eaa223e05f8027003202841fc84c1834a1302428d0cf0e874c8c1fc45bb876600ec03785bb28f609ec8d287330f0238f4a4987431d7a10ac75f47438432009c00c82a9048e16bc1fd45bb8252034405f806f004e0064a4084af07f20fec34485ef2646170c2dd90cf1bb2185c46888cb11d6234c4708519087242722ccc0e7007601bc036806b1e623d2413d842b1e8e01dc39c87230ac239c4035806f00da3cc416780d1017e009c00c84af07f619e42e182ff05523ca22b0d49b01a202fc00c929124b50f260bd809e86730aa40484335813e0afc03789a302f60cd4215842921110cd684584272141027e27c806f066a3e4404f8f8d00de01ac78e810900da3e141d68f9703ce0b6c19b929b25561d9204fc4f900de01ac19a8f1d021201b47c282bf234a0b3c39891af0eba4a6c7cb8339013e3a2c7ab837326c23e2204fc4f9057e0cd40378339034a01b47c291a50e721c8c167827b01ce02fc00c809f053e0bf219cc06f00d63c74084806d1f0a469439887330eaa1cf4073803b00be04cc26794851f3e0f9c1f080931b4e3a2c7c491cf1ef622549d0433593460cd41e482bf09f201bc036806b12de405c7a390470212469413d82cf0e621d7442985152142224419c44c1899e04ca21dc06f00da51c480243c99c160eb44d183c9057e10ec213856109f210ac2cc8109066a13022b0c06f00da009c00c947b1aea1584808459980de01ac01380191ac23d047a485618de251ac76044c181ca00ec03781db2386082491383370ef609e483b87571fb204cc2678da088770cd44d182bf09f201bc036806b20c2405c7a38109075a52548e143c9866a268c15f84f9025201bc035806903020f244b78f471eda4dbc0ed80e524fd0f2615f84f912de223c037806d202e0f2416d82d520fa0dcc81643c980d6) (q (ReplayFast.packedGroup 6 0x1be403f808300fa18ac31489a925d6211c3fd881908c614c41ef83ed133625d4458c4c30c1f04fc27a4607938618a448441bb8f46233437c807f0106020430381bb0ab2183c47985311332376c3fc8825070222c4484819b0942162410181d1056e026c04e8f631eca121c9b248fd89421612479d2fb1199183e0dd87a30c4a156430386f900fe020c1c088b11bb61fcc3fc90c1102220942988901033623f447d84c30a9a183c9a2837b11e60e241cd9135122123f646684a10b0a143c47e4ddba5e623326e1c083130e42d44cc41bb8f46181c46692f30fee1fcc43988012182204473881bb1b8639cc71e839b0e220e046ed4e738df2066c2a4854b0d6e43f41bc837d0712183c4c391b31395370e37c807f010618946e1897307da4b244cc819b0a92261c25b850f09ad06ee30388cd25e61fe473887fb10be20943f9881109421be403f80830376234c71e862513964c344cc4e3d870201fc0418911261a24020ddc6f9073638f438882030d5e1ac42c590fd0a1a06ec2784e718c0e22c2725c6b106ed38f61cd8713077618b49da48b187060e0445886251139386e1c18e1a9c770e0c4584e1b87022272707cdc31206188c4844dc38c5618944d34607919a181c1c08e0f0c56370c041808125d626d44d84dc39b862332707c08300fa02044888e0ba60a26d26edc6c10dae1ba44864dd99086372e43986e88c0f2334041807d0102181c982860891a7066c4694607810602042cb81b90dba0e6c387862d0c0e370e42387fb25e523c6110826c919b233431588f0919b23344ac49318702242a478c38111ed23361c088f70c4a25749758591108620a442488cc90c30c7c1af4849848216ca3d1c86112621e8c478808300fa18ac312884891e323c417c88c092274b6485a4861810601f43108627109324b448b89270f4b4bac42387fb07d2118a3d1c07d01021e8c49886290c42189c478892d124e4bac42487a5055a08fc46047a39182218449686250c46376c4788927122e1e8c11f882907d216e2430c91310921e946e188610371370e489884110ae18bc33f48619226210c414886111e218ac49389171b571644a13486190c224dc460807d01020ab411f8dc2922721846e5893690c323046ec8dab0c5a218448986c90dd221c43d08ddb125a18c4317893d0372379e36e92ce9bb701f40408de69b57020c03e80811b5619fc30388f110ae24b43d086231bb521866ec808300fa02046e8893d136a24b4312862311e2249c48b823f055a1e944308e0989421a126f3c6250c4623c46edc927047e0ab26ecc84310e6376437486c912253766421884110e6215c8aa867f127a374e3168dd1873e512a6e5c083282a4bac0dc8dc38bd6249a6d5c62b0c5218944938931125a4bac42088570cfd36a611f93369b4f0b8c1394da5805e007412a4da1868609c26bac22104e1358635084d69abf1a149bc86ec9aab03dc05247a985421ea24ddc48905da184c33849ab891e07fc38585769347087ca1e498b80b205124b7c3ed26fd258e1c183851659257e36886c70d9a34a24a0d3370b661644647493586fa0abc88048eb84320b6c13148e181e24a9246dc9f313f60fb44fa48d7855e170c111825291a7130c2a448d181c611bc44048cb8b5200d23e0c6c30f8122d61e590cc912f0f0c22a843c912b176ca2a48938c2611323dec22922211e067da827b1b551a7e24385430aed19be337869f13de09044fd469f847a08fc508466f93aa278c12189d68cdb19b406b866e89f30a5c16143358c6e1c0c44487bd105e0cec34f85ce857f163c99b86372665091e171826e817f1b142c794330dd1027e77d86e880bf172ca2d401981a202fc035809f057e017c00c8247084610842568f4c848f01ac034806d1ba6371c20f8dd10a2a250200cc06b00d2017c15f809f048e00640bd8dc28033034405f80270032107444a84ad066a224a123c05f057e027c27c8897083a22540728421007601ac06880bf00da009c00c84ad11263ccc1fc83fb0de2139c2d785c31d823cac79a827904324764399873d0f020ce4123923f1ce5225e034805f00d6268c4b78dd0867306c419c489580d6526c6af489380d6530420e84211e85224620c8e48911f06f405048638ac221e23e0d1450e010aee10c946080bf0aec9cc805e894f149c2b9443b8a86068a203c1db01d64622067c24f0b89017e4d1809f080e10ec03480cf298a0b3c15d82bf02f6532c07581db09f2042402f88631c6a0f04023888f0f82129c1048da70e3206940d88e0f0432531c6e58df6911f01a4040807f1c1e376c1b983ba894f1d7c253874890c7101c15d82bf02f625bca6548538eca1f1c95847e985121e7c9d347c18ef61ddc3b08747094f10240a640cf880e0aec15f817b013e13e403494ad2996076c3788935094e033c4bb829f0572531c02087858362166606f87c0894f027c034840709f20afc15d94ad0d161e1423c843b02f6532c0ed81090032129c71a80ed0b32020403e8e09272a36922ccc2dd00d2017c38f8337075a38a2253c09f00d2101c27c82bf057652b4345878508f210ec2e586790de205eca6582f5021210641e085990bd21fa4253850505fe43dc20644a7813e106415d850d094e3d9a3f4c0690032020403e8e0f272a36a2253c4f9013e101c02f84a713560fa44b147859c96) (ReplayFast.packedGroup 6 0x1c4429e92658d6243f27b1c285086a50cc7b18bcb17a24b2c41f888b24ca2f3c928853d254a4e8c31e85ed17914e8e5cf86cf0e02158c5e15265886a0a149328bca9ec73e14a1e8bbb07da3d8c2878bd89ec72eec6018a15061a10d49d188211ec60eec10185870ac62f627b1c3891ec54e8e3fa87ff274550f61868285086a4b2c421884710521feca1e944587da25bc2318235011a0b22a1ec435050a4b2c41f888b178250f45df94450bda2ee2a22c63d0d961c042b18bb2a87b10d4932d265259550ce21a8bb7178e2fd4a198bf3287a17b45f6543d97de0a1431e860b0d9620fc44587010ac62f52a19cbf517de0a1421a86c30a3e3b261f38ec8a837143c66c540f8a1e3372a02c49b08b94fde1f69106a76b28245088fc387da3f0a9d1c4dd036e118a9d0c31f26b14e661e9848508994e4e35b8378a7172ab455a8aaf0c7a4e427c2c55303363e12725ce4b0e214e1688d91289c770df41bb81f7034524b671d892ca6df01fc03e81b92762172c73b5365811642e427784f1079a04ec01a53638ad214b29b0c56319994d7e421882928554d2e252858aa667204c494531f90e22104305531584220eea987c317065d034601380d0a60b12ec982502b97e640ac60453058dd621c43ff881309b24b24094818b03a54bfe34b86e681a30344229409f8b2e1b1404f4f358b2e1b2c79a52fba2e616d2978c80510654b8e36e85e6a3ab2f148ea8bcaa5b33d2444452c790e644f295bc361256707d408e81a2a5631a8426c49bb873626ea955c38314954a961ca945ea5471224339529b870629fa948c8710dd147568ea8bd0a4d726d4932c6c31bb1496e5f48e91181140ae8159128a4af21c4376524f8712062c1bc523f870629ea91dc8412453215c33e5225894a19f28f2c6cb0c6e1c028eace911799474e1c18a72a387164442451a984824cda8d2d3370cfe09dc2e743a5874a0d828d0c36d041a0ee28cac55f0ac6327a8c5c383149d4576318863d17f144a625d9416a05b12eca0b86c32059447e26b85090832161288ec6d72511444625d91112591444e5f28c01180612ec28e94172223447c26b4fc38b223f0c2d850f78c7a430a75eccbd1d7a329a84ecd0f1a5233c4205855b214941461bc83892949412e31e87c0a09318f48ae503d8abe341a81cd38b1c45207e408881ea05f008412a502da23a1ba2815c59125fe205a811c4890d293ff636e85f09ff3147426e4fc586160b22431c6c310c61b9a7e1d2f10c113cd679a860a9107220c3754fb588161732305c5970c7a182a7cfc6310f813e5e41d88430c113e3611185c49f1744f437386c717bd3e2609693349f0f0fac8844f858a921aa437d4f7d8c6245727b6d14523653d9e60191b317b13d9641f888b0e053d8e50a8bcb18062f644e081b3265d3d3612685c49e9321cc8aa4f39950604b46634f359076210a799c63727213cc60f680d89e574c3c3884f2980c6462a78ec38314b53c66361863d0b2e4b8c3054f1587062922764d3190ffe210426b869d0c1126ee38987110dba26ea760c6d70e213afe34a82ed0bd219da75ec63d22513aee7718f150b023c6275cc2ed0ce53ade2f385f09d6b1b0c3648bae9d5314742878bdc9d4f44f485d8bae91271224449433981d60ce2751c07d28913a7e1f4941a9d2f12049d14e9583d24ada27cc62509f137060858dc09d2318c49a54e8b83ca5112739c0e324c9386e08193849c2f07cc2bc4e0d821e474a6fac10323a9368602092b2934b0b5c144487581d621d2436c47110d921a616c886890cf019c433499b8aa639ca469c55111a5259e1158da091af017446b489788d2225a34fc1f90d3d10ee0fc843a926301044b3490386da5012466c623134922f60fc92a29167014c92b47a58c22444a3d1c6290c42181c3d180c5014a028c738802108a11e8e31486210c0e113c2268e710042029a303cddb1202028a0ddc7a30376181c31086251261181e0dd87a30c0e22cc498807d0106233431587a4916722cc481807d010618a431387a3117a094474a48bd8c4e18a445e49038f4606ec70b89031261242e227844d09860f3427a49038c4e1e8c0dd899b1c2e22cc37c807d010237d4481807f00fa1ef470680d70912121414e8033046211440cd85491cee3a0c73e86af12153836227844d07b24c526fac7a30376385c70d490384a222f47484901803e0084479c29d01ae1132459c7a30376266c459890301ee03cc07880f50186181c6fa8e0d0df239cc1c088f312020eec1cd855f1221383604180812826029c00f829d20563834213902e9207181c6fa89310146014c05293ad0df201fc04186270702240c73992eb1202211c40c8533259212dc27a88fa9ce7066c2a548b38f4606ec4cd8e73018a113c22680211166376c73880a6916718a404d8383116539ce70b80a50146007c0108451089a035c14e8e718df238f60cd85490d6e0df245ec8bd048208f44814e178c0e37d6466808300fa18ac31487a58f4a26a2303c3810c0d376e06180c5053a00cc226499b83761e8c2ac88f29333123c46cc2ed01b122f646c8243117925d64ba8df504f63f0a4bac27704f2385a485c5cb0bce06e2479c3830702181c47988b30c522272479c8cd0df201fc041807d11e6242c313890325d6211c3fd881908c614c41ef83ed120222c447d48f3919a))) (q (ReplayFast.packedGroup 6 0xe6c725422f846218a4738822f258e18a48b7422f854e0e0415382310c5239c475f912d2652528c50282310c521bd4a3e86f9149e08bc4f886cf062e1644269882b0e4a12e44fb44d3846218a4313932089a30fb42c8832d09a625bc2689172a9470e0c1535329846218a47389329054d44b611886291ce20a9c313912c9d7f189c31484351d7e528c1c189fd294e2812a60c31f268a0e5436d83690f7a0d7aa59c241153d528e3149329870627ca75fc6270c5244b2153c2310c5239c4313843526525124a5183ed108e4b2c15382a51d7d211e1f68846a95b007c8de54a7a8b6210c4149320a9470e145044901870a281a117c6e101164a949a28545120208bc9d08034a6534ca4118549f8ac61c02738c6f913ea39c2a4dc385142551261c28a10a653189c3148435164a2c74597859107da4ca41f685ed28922cb2994c6290c4e2c942c88f2b2651525e0cf83ab0a921abc3885495903a21baa49c58f0d8a4322a42c5970c7a3ed288fc827101e201436684b90ac6447aa41c5450d7152065c9947b87023002a38c7bd10c1461e2f68afca093302431e8bfa9e57461c59749fb8dae1c32118cf2b046114e6418942a88c7118ca0c942a846308c471e853913f64124a30c8f314154ed65af8381179541264fd853920914c7e249862d0d29477e02a80a6a0930e0c98f49fb846238f429c9049276a477c29c82311c7a41249da89fb0bd217bca30946b8702280aa30c6bd0df614f41bd8389070243de50290f713f927ee29c82311c7a41249da946b276a0e044f989fb14062814928853d268a51841bd89f1110e0e2436787030c7a17b44fe546b870238f44f989fb140a1b0ca3088710dd6144c4fb5461905a4c829dac08b086a286c4f78a15276a1af4067844d01ae17a4509863d28b620fc44593910712445c29e86faa76b10d450a8a0914220fb42c893b5146716c41538a329c7b154c71e50498a7241248b7c383204541261c182310a7245bc82485ef12c541261c28b2f236a14f41bd85e90a3a0e248248b26819f00cc01080cea8b7165c31e8602a2df08c429c843528b6518429e837b06fa0e2418f94330b220e144b18b2f16361b3c8b7863d0bda2c9aa30d45b0a7249444b1545b8a7250cc2c88fc307da0e1459794498a3a3bd28b7d16f0e05511641485b0a8670e145924fc3870a2c724fac607033608440e842318a723f0ca1989f5046150f61c08b5e93eb3e14479c38113e908c629c88f304620a1421a8bb117962f1c2c892cb108620a4a135433870614e47e1931f870a2c7a7e1c53911e608c414284351f863e149638f85263e46a49658843070220a44f993218cde25ba98fca0913de28441f692cb108f210c42388290ff625bc1558462a58f28548efc38113fd46a61c089fa9f8714e44798231050a10d41c18fc320470e145944fc3870a2c947e18b1c91e700bc01888f2846324041188033019f0f6c1e680ce84631134878823104463d8e1fc85c49e93015405045399e5614e279ac2f5058514e67c28539061a32e416182c5089a015401980a1018603dc97491df0ced3c6696388889e2b0fb477ac5b1218e44f275fc96f146750642314863a63a4c8229ccf2b14661af47c285ef10c61bec29c8ebf1e2a2f2a75fc5ef1d7e2f3c764c38314993afe2f486bd050a10d41868cb9089a3afc1ed84ad02020eec1b786b90d821ba443888410c12165c6b0cbc913cf0e0c523486394661af47c28ec91ac2218c64a8a7f025a1bec2f4853d1a420c349528cb918aa42dc226803100420f34588814504c20f9c77a486394663b246b086bd1f0a1bec2f4853d07062a0453a86c30a3a0c3495288631452080c18b913d13ce0eec437826107121ee419d4d618d7a30046018bbb0a3a1b0c37d85e90a7a2fdc18692a510c62ea4101913d155e0eec438886f04c20f9c1c487ff0f72358419d486399723afc24988629d9328cc35e8f85086a3b2437d85391e320e0c2f4830d1972113475f83db092612b408083bb07120dbc35c86c11e6a21c444386e9150e3d2453c4f19850a10d42f48383147e290478c8a389d9328cc35e84351d920c3437d8cb90a72113475f83db092617a4256810107760e241b786b90d823cd443888870dd230245fd8f498c7a1c0a79ac7f507ce117278cc51d1e313b265198285086a2f045df86c30a3a17a4373931f177132e623e9022949f132c0d0854894670a147c284351e563d8c7648a33149e17b479a8c651d3e32e279ad2cb0706210c52389dd105246a2527cf8514663b247958f631e2a3cac1428f85086a4b2c1c18843149e3d245264a339d923cac7b1830d050a3e1421a943324a214f495285ed146650f41c18a751d3f126c74f4a33a5960e0c421884710521feca228a41143a28e418b8f35097228caa19cec91e563d8c18682851f0a10d4a19943d07da512453f8a810d86516c37588710ffe137419684d2a8b7144c52b44d38dd621c441687ff09a6135aa24cf2b07063d8aa1ec383147550ce96583831086211c41487fb288a21cc51f915514814e8e1b383b69d933cac7b18f851d920e0c5364ec99e563d8c7c28ec907062912764cf2b1ec60a147c284351d92494429e92a50bda0e0c5398a2514d60c5c79a84b914a53b267958f63050a3e1421a93a3070629c453986c31d92144c52953a3870628da795c39b1e56) (q (ReplayFast.packedGroup 6 0x68a8d4c6b506ed134e11786bf0aa2234c37d862909a646a4a19c963143146a6269822f0aa21afc37d862911a633f61c1946a89a708bc26185510a92067c35f86fb09a6189c31488d3235233f44f78a1b142210d4a8494f699fb46a411784c30aa215240cf86bf0df6134c67e8385045e1afc2a886fb0c52189ca198591163a533ca7b55098a1a533267ec62919f9539e11f8ab4a35308bc35f85510df6189c31488d30706539c36191a90b220e0490889d4aa0f0e044fe54e7898615442a4819f0d7e1bec269862911a6539aa82d0c70dcd540e9088a8aaa032d0c3649211153d53fe1f49380a9ef154426184ef26460f3402d83faa9e31afc3148daca5231544261924f80ba016427a4c1f8abe2054444930d0463493c8a440cf8c4e033a117c231183e4ed41178e9f889e122423e92e8983f307c118822f086a113c88e85ed0bde4a4422784890bda11f497485ef223a10d4a7894f728b6210c4148e9ea9ef0e045ae54f38c7a516c8b69390a9e30e045b254dd8d760c7c36d86b8a5232f445e38bb11792516c1f4935e983f08bc8968c1e9f1b3e3414e512d8c4e44b274fc38116b6470c5474c1f9d3e08c411790fb086a113c22880d708fa1224019802107b60f34974829d29ba307c9748fe187022d8a60fc43508fa12249a294dd018a4ba40518257183e1b2423e848925d24d1406b84351fc2461c358837d03164a4440994ed0a660e0425f8b56a9db0e045ac4fe1a5d253b260fcc211856302c60f8b330486157c7f78fe108b63a6aa76c38116ca37645ae54dd978a2f3c5e886c312262f0a974c62925d137663618dd928b5442e885913ca9a30c9c1bb5381a70250aa489c5171225533e28683e91de95316a2d916d29bd08c674f8230a7eb0fac29c538583460df2963c4b919a93a7e117839b0e2612242274d17870646a2643c39b0e26392c244865d258e114a642c1c5058d27fe1c189fc8c170e04268c38313fd08c664386290c4e10d426885ed046253cc3058c8507023a7c5c44c8587022d3a305c381170508c61178c8708a2113c24484d10bda18a406b8033053a189c1e6847d086a345c1188c850b2253049fa8381298a12ec3058b3b062e1b3c9c254c59d3e2dda9fac38129e1321664294ed0c1645be1c08b80a2272ed474f8be29a2f17b43148627086a345ca714f158422075268bc5ed086a530c3d1c381265113461178c870c4e18a421a84d129f253eca7b8bef22260fb45dd44d1886a08bc64386290f46189c2278451079a0084019825701ae0a7437c8d171e2a45bc9a294dd299e0e0428e86c316922cdc1f683170dd6134443887ff1ff14c16358918784da179a8b7d4d129b53c568b78f15177e2cb45f4902b0abe0fb41528fe0a2df53145f94d17886a45bc22780d708a200cc14e8d17268a529ca6394e70a3a0e045a186c9260945be6048bc117ea2cbc5f583ed0a3a12ec26b884710064b2c41882a512dd345e1c18cfd870a2cba643d16f0bde08bc8c3916f21f610d42278451018a11f401083cd0bda436468b8cfd190e0fac2af9093211a108471c4c87990e157c9fa54fd8936424aa79cbef17763a7c5fb4cfd99ea31f474f8cfc9a2f345c64b8e9f1a4545be8c3822f22de53ca7c6c5a31f1953ce21a94f929f653dca7994fb96f20e045f254f998060e045ca54f7a05a53d61c08b92a9e740b460053218a360fac26b5187a64208bc8b785ef086a113c22880d708fa12240198021079a17b4a608257053a09bc11891870b220e0499494f107da16c441987fb280953c65a4860b16994ca65c78e9f16a9461ea788c8529da182c8c38b81047a126c2af8fee8c1712ec2cb863d0d96516c3058843110e20ec9948702a9e332345828d13189253be1f3849b04c2404aa76d4d719e5321663c8c850abe1b2c305888729bd08c6a7194eb046220aca164231902220dc11854eb976e2f845f6855f093618f485754e397ea2f0474f8bfca25b44b4a7154e988fa113aa73c3811409539602e83fca64308bc990916f29c7033c2284e71870227e2305c5970976204c4208865259239c430554e1911a537e31e86cb0e01535e31e83e709364252a51d2d10fee1172990c22f086a45bca51932129ae536ca6ed4dd0976537c1c08ebea9bf164440b8819107e4b2c1c08285268a2d0418b86cf0d4553761c08b7ca9b70e045c254d7886a535ca6854d9862e5242a6bc51d0d8653563758871105a50b2a69c3ed2639534681694cb87022dd2990d4a3086a532c5f98be92056164425d91290abe0a1440a8819268a22345d691350d9e0e24990883aa99f12ec2c886c32252157c40a8817103220ec41f888d062a4b2c9a69148a99b164489e8871105a21042d982a52595532e21a94c51e2b16448168f14a99308fc8644f15976a147478a54c5a05a2f82a51d4a3294e5314a63c3811735531625d94c307022d5428e9496a9870e045c354a787022dfaa51cbf517d6302425d851d1782525e1f685398a72200c26b547d9972113a994c38926430c541bb52c780660a728b7c22f225b113c23e848925d139c61428e709d7f44a45be4e718316376e18a837c8463516c8948be2845f376c11886291ce208bc75f862911e53afe1c18ddb846218a4738822f149f2c7c1c28a0a845f08c411786f9292e134e1cd947d0c52022c3898e4b091219746ed80d8854f) (ReplayFast.packedGroup 6 0x1484aa5554faa6e0ddaaa6c3811f39552e28a8ca6a90f1b0c36486c518a1083e2aa9487041d5526601855f17c954b6290851517b94cce5f4851717a522c636b839b2a4244842478573018e54b2307d1c70ab64cca107c55511621554107860eaa7b14b4a94c18b2a79083ea94820eaa8f165c3178604aa8b1b243638ba0aa531abc1cd95292a4114c62c2881f0a6154765f2855b17b1083e2aa820f09865472a8fc4870af1496e31886cf221d3e7e7cf951f175d083e4ff820e9f173d9c5f5855b17bd3d9e2b1855f17a53c2e24e8f0a841f04fc10744d38222073c0e9801f0426028a107c55509ea1adc25b84f70a1a526c269820f031608440ea925b1f163d9c1c483770776550e170954181ea0c4a7b3c86f218221c44098f672a822f4c8d98beaaa83471c8628bb2a4b730146008be9177e10e492d44d389a61554a43c6bd290d54fe1bc837b011254daa9ec55924c954ee043808906f554e624790e2a10f03d49d65081818a15ca7cecb7d238e2dc27cccf992106160c7ce4f998afe15f47cc4f9b9f3642042c09086aa6f0c941938034a6db020c9b644d38aaa22c4269552b86f60de4044952aaa6b035c0628312a4cb4994a90553387360ee2107c13f0aaa074c088820f003e028aa98c4392a2154be170829caa5b07e4a38552b8d620e6c88b837b2a470bb438744d38aaa134c3074365863e0e9c36f879d06c9134ea9184d3073654a635b86af06f207e4a93c5732a4b123c38755238aaa548c30747a586ee1e9435c552389a61abca90c39b0e21547e36487be89a7134c26185552a3b066c2a688d3090e4f34a388578aa2718c42509512aa370f3422655198c62490aa8bc381172d134e2b884d2a94f10e474844d389a6529ca8b83810a2a2dcaa8bc381172a2d5421c849b2a2d27fe2aa89feaa2f2dcca88c55b266642d2a7ecf0b227953de21c950ea69f1efc5a851c18b2e18f49a7939089a7134c2aa91c107022de45be94c129ee2cdc5b38b7b0d9e2d242b1933d8c624cf28e0c4d32382157ca4d838129fa54443188e9108722d4ca608b4716621b3425f83170e02221c4328597169a1b6448155158c6219f2a7ec38117222e4ca608b3d0d9e2d3c25085eb29f9134e8e0949b09a60e045bc8b7b169218c42508b670ac6145ca89d4752485134e361855f09a61efc1c0951196a210e45a8855f0956543e24d90a8aa1b084c1dd550ba68a1b843de94ea9e2b04fc78a550187022deaa7ed33b171153de3139250a9d70e541b388609b97372c42c54e3a6f64552a6ec6370cf9526e2aa91b58c4e46d28e0c08b2382121c34f857728e3034c0ff9116a8b712947859154a6c7157c74894c517154ca678586eaa383234ca4d511da1de093a889c4bf26c527fe29189fea1f704a4851c203039d3a7e2a989f51c793a6e9a2839528e1321e28489bb901a2052269c38109a50a9e4dd82a6955f1b0c3648c568c170b4c8b444d3972247045ca422f89a6113c244847d25d2182c06884d308a2033c5f78033089e008412b80c501462ca45f28bbb079a0f641178c871806157c55786f909ea0e1409f8a14955f1afc37d8555142a2abc047823f1d35182e30584d31d3d408e84990a3083a3922305c0d109a608bca4d860a93ff04fc27b47a38c161e8a269c22f0aa2234c06886bf0df618a426987a3a0462852269c6bf0aa21bec31488d30c150346068822f21f6113c22883d907b60f342f694dd09a6155423e84890bde447421a87a32652444c23e848925d20e0421a945b13fd4ca6a71838125d24ca23d1c7a329d64d84a6293a1870629aa3d1ccdf29c614549d044d3a1f608bc068844f08a20f641e684ef08fa17bc35f86fb0c5214341ed85ed29ba447421a84d30f46538c889d1130abe5314a7b8bb88f471e8ca2d94c30abe0e045a694f787d253f2a61c38116ed516ea62855f0ac645be1c08b6689a7134c9d09361298a45ba9d0ccfb19be344c624855b097e165c18b9218a6c3157c9b050fb845e03442f7852329ed134e5fa8bed17aa158ca6240d189a6113c068848926050346269845107b60f64019844f0912035c06890fb045e1afc21a945b17d230242af94c517f617a49d0918717e62eb43588bdd216a205c40c883f111a4b2c9a69134a8b7134c227848908fa4ba4269822f28b6526e22883d9079a3762a2dc0d119f929e6121824115390a261c18a7881a3134c22784892606134c22883cd07b203441178dd9089e035c2288033091211f4974829d268a0f6c01880d521f6022c21a81a3222e0a241c490f729e64d96a4d8b26a1ef2cbc1c28a1a9bb31554307479d8f7a0dda144c1110d62179c8c387bd05de0dea088c37d06f20bac14e40d189a608bc227847d09124ba464384510066113c06b847d09124ba414e9345079a0f6c1ec83bf004244b406890fb0d7e10d487b855526ca13d437d850d025206ec974945b0b224ba41c094c30d863764375921110e221bc43987b110821ee496586030c86540418b8865065e08ec12282890f3a46aca54833f00c6044438d550196762cdc8c386b1183d530e9749500a8b7530c36186eb070221c44398b751082307ca2d86b1230e2e0287bc44f08fa122497484510066035c14e83db0062035487d808b0346445c952837d07121ac48c3847d09124ba41c0838321ed542624d8584a99f090c549546b81aa))))) (q (q (q (ReplayFast.packedGroup 6 0xe047b3541f96fe0e045f549f591621aec0cd855328e21bec35b837d06f20e64a0f89f4ab4b2f645e590fba65e43ec4e05349a6921812ad1c6990a5d56862af856319a5567e36686cf185d486e2af921aab3b1b343678ba0ab3704fc29184f09ecb3d94accc5910c09565e3178bfca7534ea408849f58aa6066c4fa854aa8e3154c0cd93170a9a51c4a8f55958a360fac8e25593a8121a12a11c4a5284556462cb86d30c5e563e13085ceab1b44842478ec0937726ec2855437890e15ca9c1d4370c050aae1f5851b16462ed424d8585104220b43fa896f05561192647cc8f2705562e21c845c916354ac0cd88b0ab130f5420b558587da47147cfd2f10b713a7e0628578841f083cabd8e9f1f3e154c928819b28e2507e2bc80c50422507aabdc19b2a55555e5cd89c116e1544e2528d5ea9af1b1c96d53fd81aa12b2107c20f11623e7a9bcc0d705da4d029a1c193091e15ca9a0c5730e254cee9b1858489630354258525ba6f21a127fcc487089d083e1078ff8a3ab0be433f515d87be25da899c2f91abd413631894e2969b16142528c98925332f42f48cc6841f2d3410785eb0bde5304255892917622f145e5843923a924a64949549177642b45f249298cda24a45da8beb16462f9c5f18aa91746126c8ae82f904c241346d3901c925344cc4948bc0a26745742af892917722ef436593409303146c4c091089253146c49450ad87ce126c28d9095a2664712647c815100247125c8c56323c92d367cf94c1041e17bc2f584ab215a154c0cd92512a5616fc3368e9f0ab22d341c08b91191e128492d933b171e0f9c3179094a67718c41f39094a4b72d9492d8b32991f2e645b094d717152e4624d8b9517222cf499d8b88969b323c1c08b3116a22d345aa862f0da64d02647cc97191e324c60a86cf268542b62f784ab0bd65304107838127fa22c48565363904e217a856c66d2a26555c25093632af22dfc318851b215a1bc4837536396b24d8c5b2555797322dec9b1c43926c5544e24d8b9516f22e4459e8b890abe4cee367933aa7fb2d145a78b3116a22d245468b4d09760c5c2cb862f27f95386aba940780ae074a99ec81929c14516a038886903b207442a4f9f9ff2066ca958ff903365614a898f9f180a2efc2508c01165a302474f86310ab24a945d6958711161ca434082f915653e7e7fc819b2a56083c7fc819b2b0a544c74f8559254a4cf428e91451f3e4a945dd8aaf2b1145160cd95570aa6301c361914517fe4524a6f9243071255ec5fc533d8ab22ec45e58bd1267a2f32a89c20f1ff256140cd92a52a563a7c2ac951307022d8c5c98b5317362e5c5a084a12b0e223441385850a1e2dc2ac3c6310d9e1c02abdc37b06f218b43de86b70d62179c9cc854caa27083c7fc819b2a563a7c2ac92a52b0a0e04ac3851d2b1655eca8986c90dd621bc43c90c1104e54642c284a116a9544e5989513168555ee59f8b510d9255eaac5caaf17222d3cac4c4a12219561e2ac8b5f16ca2d145b0933d8d864cf2397c6c30e5e5462a95c39b2a5556162a991b4ab07121c226558187ce442274fc19b0aa63a7c2a5557f8ab21612ab6c62d0e19490618e92410261528e2cc8464a86b088ca974ddb850a376a9f8c39528694ef618b833ca29b042c0c64ff99ff2083caaa914d177e2f3c5f48c01097655fa8a6cff9041e55ccaaa94a3229a2ed45d183e7217621c43ff910917a545369f884bb07ce45348e28439100a4ef45d4492989760f9c24d914d238a10e43ff954912514fc625d8bbb173a1b24ac08bc107361bac43b87292ada2ef425287bf27e219f2ab6c39b1776189c8da91531772027c18a837906ee06fcab682e1077554a629695290a655606364855f0f7e2ef42f4904b1771528e7fc820f2aaa2ec45e2849b179610e4a888bc2a5a342ec5cf4ff9aae6069496894a307023fe45be8b9316a655e625d84390a3645361f3849b2af13fe61c0851d229a2d2459b86c907ce126c375887110f21fd43ff882708ca3fe42c2858b00824d3e0ef8598a29b14741c084bb269e4534ac0553d887254f4862558189762cf4abfc3e7093610e4abcc4d708ba53b63fc8802a69f2cc45a783170d920e6c375887110ca165c5a686dd22a654842ac934ea29b0f9c364914ca947083c1c08b5f16b22d145b184390a42126ca888b56a5a3083c0d294ed07024b445be8b9316a655e45cd52d1870214749688b3716922dfc36483e709361bac43888790fea1ffc41384651ff216142c580410ace1662968c51d07024b44abf8b43172a1b241f3849b0872528aabfc51d2afb1b0c2af957aa5a312ec28e838116622d545a783170d9240b42af92d10dd6222443887010bfa21928a6d14d238906360c687630e3953b6a76838116ca2d145b186c30abe1484abdc49b221955e621c83e7093644a497cd2f908b955de21c9128aae70d9cab95575839e074c07980a2aae70e549dc557189764312ab7c4a12a2955b67c6829d2ad7007c01983f8aad34d143de86df29d5559e1f39110a6af1af42ce9356aacb10e4816556389764eea9bed37d0dd1558636486c51845557e7f08bceaabb0be4a71478b8f160e3aaadc32506ed0cd63678334aab30c5c364833aaaaf1ad42d18110aaab148428d8bceaaa746cc89a8c369d7b14946658ebd198551c60639470aaa315c4838554b8a36) (ReplayFast.packedGroup 6 0x16441c08b59166e2d9c25c831c85573e2c5f282ab178941265c98ebf03360de41be904925a20e045ab52d1802e51c41c484b707024b445b68f199e3246ca968c19b254a1b0c2c8831d2a0541260cd8285048a4124754c5171d522f0a824c3890aa61b0cad286eb10e221bc42090c12596452421a85590a953ace28b851d193d2d5e28b851d16ad2e4e9d48527048a3accab49345254a1ef40c594eb0dc251ec2af904917262064aa64b93911a0e045c994df171941262af8c0117ba2fec99e91c69d674ea412292d12092062c7598bdd2236471c1c4881706ee20fc142943ca093157c1bc837d07120a14aa9888711122104a1e838117262d045b88591097e4122a1ecc010b2250f2968d3a9048a52cc0c594c703163ace9688527097e3acaa63cc0117ba30242c891c70736205c1bb883f050a50f6a1e8608a96743f4a3dd4c718114ea6269824511a6431e8638b7c91a7066c1bc86bf0986234ca38870927514f8628b94d6a6bf1b1c3648c2c9d7f134c00b8ebf29f214749af94b307c94d7e28e838129ce0f92997cb2f063a2d0a851c381047e55149f54a9f956a0e0454f4ebf802e27065b2884787022f42269d35f048a532c00b84d317362cb45c98591108e1adc18f8b4128e22df425d9049102a3afc21c8b52908f09145c98b9b108e2df425d855f1382062cab18815102e206441f888d23822e34824950b1681412618b86cf10752706952837916820e2418b86cf276e44d2423c2450336154c1bc83891736555c5b8812921464cba269d4cb002e134c18f83150d6e09149f08381048a30045d685910d9e211c5f484bb0abe20ec40a943d0a59211e1228c010b22066c2a9854d086a211c5df44d3a996091400b84d328f609149f0859113824d143de8381254a062c9a2828517d2558c40b883f0c0a4124815c6e129d5270612293e1070209141078bad17d227040c5916d07120ddc142902b287b10e45df49c18abe0de41c49135110e1ffcaca44d3a7c20e040cd83790712154c269812913822f729f0c381181145b62af9563236e44d25bac6312b0e45b43024017a7c2005c107952b0316066ca1e95690a3a533c5ba8b390d924b6c5b454cf8a3a533c61d94d7185d533e364896f25b652f61c08bd4a87b083c00b93f396b60e045e353e1802e4d7e122820f24832e141c08bf2a2df10e442250c787022fa2647c831297928cea698870908f0fb44238a330c11247e2c893e08fd34d7cacc43e5a18e1bb21b2c2cd0fd10436077867b05a6459a00bd5692a56066c1b28c8f0a3a005c08683e507022db21f2c59122de12ec18e838116690c7636494d8821b1474a95819b03161b1c96d94fb09721b1c2c894d907022cda00bc51d2ad254ac0cd818b0736551400b8bd917a6164425d931910262104432852f062a15641bb8713050a18b430240178a3a4b6c5f28ba30b2212e428e839b123e248485d88710ffe2104432933509ae0c5418e810d07da0f941f78377002e0a143f886050c1211d421e4c8f86ca55a4a95819b031609140d28c8f24824b461c08b70a48312e4759ceb30b2253d2759c3811f3a3acc5a04c8f97ba2fa449b893318022eb475484b90ab6471c2c886d5191e26ec40a83e507de0524400883b24824cd21b2d5692a56066c0c594cb06ca4fcca1e859107022d6459984bf238e3ace759881486cb2f145e184bf0ab61b1c28b91c7137620540a3887306ca4b42a65c2452abd53061c08bce9df73bec85d5423847e4faa9f9c38116ad4fae37390c7a18e4f4a489c43912254dfea8680d8a64f0a1430449bb937614ba903d207105549c69f988548f3b0c7c3ce8860a2371b3425f856926ee1c127cac241299d3d9e2aa95b29d670c5c36a883a9713062c0e749f58a36508a458c7e710650916a6088b1041e0914152959f13ea4d844b7836d04220ee41c48705110e204c5c4838117062da485a843916952e265ea8bef216a10e45db496fa9962f82152cb8707022fd2122d4c11162083c4fa85711ece25bc2af824506da08441dc83892a02221c3ff88131d660e045a78b6d167a1b3425f831710ca163c5c486d912061bcc5af850d05493ace5ec8bbb2b7615545e5850f054b0fb48e24245a98225bc2af81a506da08441dc83bd07320a941c0911b048209141968f951e0e04f49388f3f03b6489c2cc8e251d6603ec051511b86da157cad542a586da08441dc83890abe5304ace8705110e204c42095b9054a2c849f58b1c854b08fc1528aa308724b2a4ffd3270e0925bea7c859112de0e045b98b55168612fc21c83170daa446c85a496f8b222f7c5978bc1087242d440a8817105220fc30482a526fe25bc1ef89ff17a156ee5ec91c7031644c4ad255b986da08441dc83890abe5304ace95b50e0956de31887012b6b468c9e955b392061abcacd55ab84a23f52ad3d4b30702539aa59d4b3165d54068d9913518653d9e45889f52982507c7b394fb0b22569ca8095ab0aaa56cc1c08b67166e1b3418b85ed16ee537c4438865096e566aad9cb230bda2f8ca6f8887105a56c66d48aa8ab57507c7b3836d04220ee41c495ab110e20b43ff95af07022d245ac8a93048225baad7cbd3178a2ed4ad6c50f27ed56ae8d991351859569ead383892b530db49dc55a7a83e18c47b3870711161ca4ad35501aa022f9aad3c36d042250441de4f67a436)) (q (ReplayFast.packedGroup 6 0x4cbe3658c4ea5b72fa42b48bdca5b33fdc1b18e10a5071b8c35c527d838a1bea08dcc3f183242b461441198232046c35c52298c4a4942489c6c3122546fe0e8816f03a5428e8518beaa2fb006401a51458aa6151a87dc525030143e62af90bb995e32047b6c49b1ed9428e5e08bd11f1642b2825c09b03a13ed626585489f3b126c5de4f6d87ce146c8484f43a28a1c0a7a0d2d924853bee8d787769deb418c82d841d1c45009e3128ebf052e167c312861d0c3212246e6808b0896009c754837b0326036432a8663060a0b140e292510bed3afe35e90289d671b942fb4ea9872e49f2753c19306f5373604d830b0589334e31286bd2525329e318910e97cb3d0c6e684211e8103467fc80d097531b0c3648c5a972b066c2a64b838d9633925bec3cb08252de621c8c7496ef12ec25c8cd295eb471457a4b5f8c624dec89e4b3d8c5e3ed2598c82d245128ce1c08bc093772e5c1c08c0492271b343678c36920f0e0454d48d38d9a15a425f93770e01134e062857a87570eac0c9837887df0fa49ff431d89724fba107c4bb097e329a0c6c3a92a460dda089c55509e1005e1078113002e2e0c1c08bee802f083c00b86b1062a1adc0c681132096234c8df855507de25bc152831d0d864d8437584bf10e221bc409884110ca430426990b491a7044c10780170d6e412c0c686b1237e0a949b0824512de0c549f9831d09721b0c375902d10e221bc42088652182134e30085fd2691005e107801711a6063408984d30a2e0c72269c96f063a1b1c4dd855b097e3afc152431da97a2da200bc113041e0c740c68017048a0a949b0896f09a61b0c5e38bd509723afa269c6c307021bac5ad8b69097208c218ec20f0226063412280170336154c1bc8389054a1b0c18e83811eda2da218ecbc721f62f52122c51d0a2e32820c6c20f02260914920411382261adc0c68555063a0fbe2869306863b044c489818d07de134c519831f034a0c74557838116f22e544848907167a157c375886f10f2430441392432292161c2c2838b071a03b4237917c94671adc485c19b0aaa153498b84871215134e1f78913048a53d21f7c18d1226044c1228c0107de2f9418f8ba90d9215545ec813f04223acc0e743ef8226244c18e8c03048a30040c685550d6e066c2a68435227a21c43fa8bbb07d2501218ec1130d6255ec8df418d9226134c0c6851d27690636089831f09a6244c00b8aaf034a28cc598838116f22e54484890716be2cf425d855f063a1bac2c9859510e221bc3ff88132182471426c956322920fbc095818c9663044c48984d3002e28cc35b93170ab2066c2a9854d063e2abc1c08b950dd621bc43c90c1104e45242c3838904060dec30381d0831b078c0c64a338226244c5e584d3002e0c7c5dd8a331d4d244e5be8113063e1ac418a86b7209646fc489838116ee14842c88ea90d86484477a8b35097e2cc441d8439102a42d277ac31d097e2a42754cb73097e4cba5bbcb7716fd244e08986b720962df42c8831f062a0914aa2891316462c8458d952d097e3bea489c1130d6e412c35891bf1d520c7c5be95450b220c541228ef52a5a508c48985552a8a42ec5ef4ef5aa8a4ccca118aa89d53044c35b904b16fa0c7c18a82451d5255147ce95450b223bd425d94909f3b16445e28bd309721a8c40295ae921704fc4854b7d89a615542c88113063e0c5435b8245209643e45a08b7116fa1b5425f883b102a428c7ce50f9848a044c18a831f0b22134c35b904b070243e28dfc39b2a5654849a1870ea1f315545d68bdd0daa2fa485dc4bf107620548e390a3831604fc8df504b833654aca38490b8aaa242a465c5a711952e4e0cd837896db15a411843878ab21c4a155d0f90a15044e5c9852102260aac5c9838716da0e042af86c30dd608c434e921115312db61c3811305562e4c1c08b9513762db21c3c11305562e4c1c385910d8648441088381152212fc18e93f115153afe11886ea870f3afc2aa811305562e4c09f8211039e07540c58381070e2e269f08b72870f08441cd83bb06ee0b849ca801f0539044e08982452a59044e1558b9302260e1a3cec4bb046321c44378813218208c429743878a4e06945ec951d1376300c108913d070e21c45e588130aaa04fc5c491c6870f12fc89e887110f21ffc409931d104e13648e383ef0b0e042c0988dbb2445044e1558b930f3a2c842c881a50ab612fc36389bb165e1b9c438886f070e204c43290c10ee2471c0899283229126ee36390ba8f3b0aac5c9904b0f3a1b0ca1189138d86244a3cec555042204fc0e7818b0a4e428c1ca934506ce55a43ce87bd1f162f7c360835d097e051c4dd50a3aa8a428c489caa312262a9a968d3e117bd42ee75990fca0972e4c75f86c32092535455250498b22532277acbc312262ec2759c18b25b5220e3618882991f062c9f04b67991e16ca155cb93048a0aac4698b671d662ddea7d86c316ed3ace1228b930556234c5b38eb31a12335c2c886c724222bea759c24517260aac4698b672ad24d7ca7d8b778b2248441c08a9296cf4ccc5b38f8b17d62f942c88b23176a533489e8ef510f211548ee4b6797ca2c8c1cd956906ee2e8c14290bb10e220b442095990c5a1c3c36e95b117c50aae5c980171d7e41241558b67268a1ef4a7586e129f63acc1c0921b20962dda5b3d4fb1d66) (q (ReplayFast.packedGroup 6 0xc2c18280d8a1370e6c1dd830b2a55426641685b8a12f1b74335870ea10f496c374507f820246c2827c28f06f5408638782ed031a0dec09181a29fdf196c9854fc5876e3ed6173938e9f5f0e8c1d080d89f5b157c89a4fab855e0eb41bd4fa7a68a0e5415783ba9f37026c7e24f99818603143394f718d3e0c4a7afc087011615327a1c6af0d62049a787c0f101453bf60e6935102fd3be63b587329ddf11f42564ecb8a424cf275ec55f27e515fe2d1857e9d7700d40cb953e9ce738bc20e907e8463157c1184ded954a0f9c5514dbf87e6131427a4c418c9e186260fc6ff1f912de6043808906f915fe313857e9337266c83d47c981161f224e0c1ff06f126f624085789337425c37f9098833306647da47798af2152a34fc2e105ce1862324c0c127f9046e31386bd2526046a021c0431ce5046e31386bd0df6084408d457d862e3d0a195c02f2581046e2be832b0c4e046c18688e7058a0eec8e58373039a05c409481752a960e541c4857d004e154c11a869f0c9217a4a4386e710e21ffc89186a109b22f4418b8c2a8d3f0e541cc83890aa6009c2be82350d3e0e242f485c30ef226ac34490f91c9a425c21390aa8ef30c34974899b0ef215da4cdd4cb1336157c726901f04f6413a4cdcd071a0230fc31e82612041257e66a8b7919d11de623f895f1d7a4b1c26c89bd29b11a7e361913d10e221bc3ff90c10e0617a44cd91230d420c5c26c8c230c7a309208dd54b002e167c2a9857d0656069477791cd0446017402c85e9039a4ec40c5837306ea0ee41dd836706221a4c3459387086a1a7c08d94c9290e1b9c4388813283e4b244e0411b86ce307c620855f261a14c408d881910262234410927d0b0e0e3407682090ef21cf42928ebb1d96425c22d89309883340457c8caf190253bc61f4c1fa27a21cc60f852518820e045e28f6d176931065ac8f6d169115f631386bd0afa1bea3e4c3cd006915f6108857c8e4b11442d083cd0b8915f6313832b170615f41dc83bd0622154c31380170b3e3bbc2e2829b06e61a2c9c381cd019e016c7b146498e4a332a2bfc01f00663d8a2bec6270bd20cac5c18553002e3bbc9d8859f0b8a0f7c2fd8679034a0d9c6df83bb25421a4c34588cd086a435406783f9089600dc02d8467090e07340c585250302051c32493332aaa3e642be8521267a52441c6857f1f4e108c6f6457f8b063fbc724823d244d15f62bf86ff0afa3eaa324cefd0f92521c373887110de1ffc3dc92d918823e6c18b9343067e07ac3248ff31c9e3be47d74efd9f363bf47268ff11f5a407c13c929c9dfb159c37f8ff31c9e3ebc8108ef984f2489a3e4cccb2222343a324c2df072219243e587c89def04240a64dbf802e154c77786270b3e17142f4832b0d7a0dcc1b781cd00b636fc7b14eef8b3e189c30c861d0ca6033c2254b83861a0b22195c6270d7a1bec0e4832b11ce0ef48438b828657189ca7385e90d7a1bec0e292a5039253ac2aa832b0b3e171402b92d507f218741e7836f2505310662091c518553b8e239909a8657189c35e86fb038a4a940e494e729d60eb42f48555002e0274161836f06560fe46dfc6e307a11cb607282088e4b34bc64e95791a1d0cae35e86270df607240e294e729d6005c04d85e9039615542a9924d010a17142c685a10a4a005c95283ad072e09cc1c481a50302051caa584131dde3d7c974849306564274a4386e710de21e43dc882721461614a7a8ee28657552c392895f1d7a532ca6c92c71dee4b6c4438865065636fa392c1a5294a521c4cd913d232a21bc771832b0e5a1c9425d84b918593b8e7878ef91dc63bf46df804903be09dc9134f5f8ae2552c0a383890c5a48aca7c909d21763aec2af904f1c9a3dc47d69233203d3bbe7af8eeea9f315c486194870dce21bc3dc8ebb21463d7ca7ac32b0e4a0cf461c84bf18813d7e6fc8fc71f763dfc9198f5ea9d7189c1bc83bb0d6a0c3407a93ad0b89539e31386bd0df6071495281c90396155492691cf06fa0dec1cc90fb064e0562a65cae129962c42813c5ff051540961ec844a9c0f4094703841d204d536638291b30abe3352a64cccb193a559c687538b89364cbe1f38464a4fb1c1489a932ea2471bb4a43887110de1ec486087b9065e4e2c4cd8baf22462ff24cdd0c3294a1564117899b29912e0e31386bd002e167c2e28055049e49f488144d38182134a4afc95f170552cea8f854ca08f0bcc33b4dd78a0a375a821c0f52965386670c9043083a411aa6ac55329a9535e82990710dfe41caa6ac4cb03325354ac1854ca58f083c96354d58aa645142a4844d033243c2a67c20f258e32baa66c1950a9142762b8909ca9972be4abc8ad0a99355242af863d17c51cb6361872d2279531e24d8ad0a97b1b84a3d86b8a977076c8c452d997a247145f54363a5b237bc1b18fb0a9674ed434a547b864251eaa48c51b16c54ed606180c50ced2dce5bf855b16e54b669da92d8a8f70c8c01a5471890212b2a1ec0652975501624d858aa7e7158c66a53efa0163f4c13c8e22a6874ccc9a153b584fa09dc6fd53a98a3614545e153778aaa42e401a813b09e14b6e5df8bcf17d24b6c85653338a424cca9a4c17303994d0e9a186ed1a1e332c8568c9ca68721c443c87ff104e4d0c8e2950918d54d0ea848c8286bf1adc1af533d8a3630a2999c51b1995) (ReplayFast.packedGroup 6 0x17ec1b78110ac9b07ac0f18e6d0a86394a3c7c78f1ca1592e13e8e56ac93397c0b281691b3a108c7355647ac8607649a88e52ac8b0f4401a564382c23952b20c1651cbd58fe2e583c108f210322e9c5d90ba558f63158976ac7703647f7928909021a5271bd63b1c6e1084848563b883210747234d519ade35b422d8d50a99b154ca665639809a4362b0bc1090e3d3666b0b8d989b070fdc6c1563788f61d1a6c9cd932c6b10741fb8d8cac67016c0a255f180ae57c2b18c37d03ee0dda2bbc5770ef20362900c10f24014fa629a95c6a7c718a49f14fab810e3eaa9ebc4a10b1546b6042808723594e0e9e2808916f254ec00b839b0d6a1eac9f4479b81de1e6a93cc439270614b23bcc0cb018e022c0438778a4ef4f041274f578c4a49da7a8c08f08c93b6693c861a9d9b4f5c7664e859d0a3d440d68ed89d0f06b47434ed59eae3b52940c089010e4a029f4c0cb0192022c04493e8a3f3219c8fc8e8aa917522c197453f8b3a14fab17c62924a158b6363962baa0a50aab14d6290526553ab14c035034254fab13c59f00620a5c193923324da0df424481a108955896044808b24d93d3631583f51e99588e14b84f92c430b1c07a80a0ac3f1af4995561d86ea1ae2b0ad615179d586e2528bdaac33058c1b0561788423652b0ac3ed177d584e1c18a42ac231af435d85f8ac1f29cc12089ecac1b0eec1b982c49b17108c6c5560b8d7a1afc1fb5609848227aab03c465283216e2b02c6bb0d7e552ab01c1b10cdd580635e8251009e095411186f521b6493416255ff8d2617e2afec19b254957ee9748016a41701749058254a6ff42749bf55f9852e4d128b9d1730b6157de1678264abeb04b45df55f383ce3bdaaf8c6bd0d7e47aa6a0c3f71a811e2e16d83370f16099aadad5b5137157be312958f8b4a1862ac6c6d32b1d4df62cb862f26f93f160f981ed24c93b061cd958d1d823f1489055ed86ea22f43d24fc59f8a54caa8ec62f2a3a505279ac2851e694a4e35f92928a7f56ac2f343d987b214fc22955eb87360eda8a8d31d26310d4e35c85e722a20d4aaf4c5fb087211448474fe585260df26fbcdf708463f92929c01f24a50d4e177835304d93ed62478fb4ab27564c2dc486387ce218a4e0c1f913813c7e0f081d903ca3c7a6f4c0e701d603bc6f455c1ab7609f4ae0544baa020e7ca2583b52bcf08547f755e58d7e36b2921c55f2485578e363855b22190aae25c86cd2366158c28782aa9e1f012c7875207897616441f685b10872481aa16d42d0a3e5412af0d107223312e488c53d1897e4f42aefc6310c09520ea41837c9883189414b837b06ee1ad4091843b0c391eae2d28c4085fb46ac3d582fcabbb155427a55db8c9e4abaaecc08905da41fa73bc1b1034e39da1afc6af06bd575e0ee80ed0ea1568e3368671091e1c427d7c47f08293d562af90c11022568c3804e899f5e1c4273dce7b035a069c7444e7b9cf606c47aa4ed59daa399276dcedb1cb15756866802121b1574e76981a91db93b5676f81a91da93b6e76781a91db55746731841b1cc9573e5818ab304862a72ae6c23d047e2fca59cd5cd174a08f459c55cd848208fc58d511d809e4472addc03d2b75572e139826f069e4542048c03901215726087814cab8f121ca2755c5845247faae1c527034557068eb82fcab7f1b942fc55bd866e053aaddc27d00ed56e608184ae8963030425855b382420562a8dc47d2a3556be00e95aeab63020403f8e788f37086c150879a8f33397472b87991cb556be01883fa821b11bc154810cab5708a4174826c802b003c00a8258ab4b0f34ac1559f88f611bc2c2546f8c4651baacec47b0c99566e0318065067d55ee31482c28c7318e42b28700aad30bc413955678a92153424383cd1d5254faaafc2f50d0955762ad85869e33145c78c55578d6615242a683db2b05554e19d833f03ce05329dbd3b70e0955362a99250aa93121c225552d893a0fa4a91c67d281216c2a8ec4550cf946961c491a4aa0732e43298616aa0308341ce83b4a9f720f444554f9a91a1b9a799cf3323464cda915c36704220ed22e6c6310d86165c8aa90c31e825574438887703d6210441e87290b9a019c91552c181de11b48b4523b8b2220c441f92c10b65180e91d86028f9301743e454ed8a1e2114a769106a9eb01aca9f811d0069136e41687ff0b720cb426d54ef8bc615d2a75c967082e5624019834f04e1539e0f484fb1ded536604482e901b1532e08581d9031d532608e843aa49707a4925548f8c263ae2a37c59f0c31507e3288618a7fb1ffc3f05053a0160cdc82953f38b4a48ca9a1c553042251ba99ec19b27254b7635886af03364b7498b530b886a185a983c555260d4b6e1c48882a5b31f141c852d5897214223cec55f0f39372e6e5867ea59b4014282900ca58f4cc42e852c1ab3208d414282c2a55b1944466529d85ea13e28d2c2f5076d22262c788871112222c416882f0e5246926d7c62b1b5e171292dd233052e46a2915c6370d8a50542cb860529ba538c23985cf043e48aa919c625259948ae0778364857f1b2c15f433980820ce2771c5591dc531063108c40972b154c5ca51cb8aaa566a6d0c0df1b4106662a9819892e315444b8517985be45e2722c0651c891c7e031871ea247077495650f980c6523a85dc1db1ded428e027913aa13b)))) (q (q (ReplayFast.packedGroup 6 0x7dc73084fb1c8905360128d9d03ae053427dc4fb2c9d03360be8e6a804b004c72c806503ae009473081f103ee07fc72a8e531cda039403f80cd1cca07ec72f83ad116a397473182cf04f60d5e01f916483f711ec23981579cde055c73340cd804a39840fb8e5300fe07c472a80e503fe39b40fd8e5126ce004c72c81d701a611dc28282ff287a375c87a8e5d05aa1cdc72d91d9019a395a012c0d5018200941ab415787a62252012c0251ca207bc72a80e503ea394c03f81fd1cda004c72c80d5018209ec25980131cb20b6c03281d70cf21a2443a8e6f2c6e1e9a012c0131cb20cdc06a80c102ae009472a94bf06af476c72e41578026396419b82db03ae0354069876521ea1f1c8b8815704f209ec72b8e5d1cbe37d434983b3055e395472d839301ca020410f89a30dfa19142e390d71cdd055e0098e59066e075c069923711d645ac0738e571cb63974066c2af1be9031e07580e700f33954b2c8d9c804b07bc0f6965b1ca1004e01280131b3a598403c4013818e00940f78e5501ca01840fe8e6d03f6398400981d70182034c03b87310e721cd48d78723019a09b4ad582170442396c72b87a905ae269472e847b08da0a7c1898e6f0d1a39a2066d6610049031e01280d3019a031c6a6803d007e395c731822104de09b4370835702ae4d6a012d19f004921f6b2e8e6086ff178c13740259ca2009472a81f11cc207cc73681ed1ca6034c1bf826d2cee0cc473791850eca1f1c8bc437f9caa07c40f6822b04520dfa012cd9d0026039443e8e6f2cee08841148e571cb600f403b87310e721d7439180251cc21ea4939402583ae07dc0129367029921f66ce94eb10fa00f4b518e5690fb004c43e80e503ae597c03b800b22ed597e030801303ae039443e91e122ca394c16f81f71cc1467e116807981a609b40608078802708b4069826d003e030486c8012845b0d9c72f414f88f239ba009c0d31b3a004c9d282731cae59bc1168e508027367403081d70182034c2e385dd0bc617847378e6508f2004c72881fb03ea07f40f78e611ca639b472a82df0dfe01fc072841d0e921d3c731919f0f9e192c33c814f04da56ac10b8e5b134a0a7c17c83131cb9053e06680c71a9a09acb37835702ae4d6c72b40138bba39bc2f18e6508f23674b2f80131cda07fc0f9814eacbf034c13682211cae08b66ce8e5f04fa39741d983ad029f08b472a40139cca141473785c703ae0cc40a787670fbe103403a800f00261c7c16f82d92cbe3982b3bc0d323fd49ce9398e5ca9d711e423a967690fb0cc4ad58e5b05b20204069826d0442395c00f8273018243646ce887d08f259ea116cd9d01a63534a75833104da09cc00f8033045a08ac2f185e10d72399420e8e63084639ac27083f8a9d736740728e6101aa3534b518e5704fa397472f92731cde5a9c73285e329d549ce06a80c101a61a2c2ee92130ce24ec493956a783ae0b7c23c8f290a0a39b40fc8e5326ce01fc38f4f29a1f23ca404096a5801e396c20685c727615a8e6ce80d30442514c732841d26ba398ab50d5bb1cad5a7ead580811cb55a761578312ad370cc4136568f84b252e63a38007297159ee2f18e64804b17741108e57006600ac01294551cca1414736848f21d21c2c0ff968f1c2e59ec082569985b239bc1668e5d0bba5a3ab4bc1fb02b1597eb2f8e5aad2b0b4416f8e5d1cde040c24191ecad2356ac72d520d81fe48329d3c5c72d2239a41748e5b05c639741788e6f00c60b2c06b80c3274e1f3cb4a864b0cf212bab4ac0d701a61bf437f85791cd95a461748e5b01020b8c72e82f11cde018c16580d701a603bc237867b0ea21d243e5876b0c8e192c2ff86fd0dfe399c736857b0a4e150c7299367032149860f38063066e49843a591a723560044134526180160034930544384d245eca21568f81b603ec6ce80ff1caa5a3c72c80c32d2a3994b48826ead2b03ec6ce81032d27108473456918066031420b568f83b609e491b8e5f2d1b0eb4730568b8a0a599ab3cc1ff2cf156f68ac8e6301fa43648c7968b1cae399413b963f1cbe39743ed83ad21ea56f4730568b809e395c13b8e5d01f60084b439689a19a39a2b43d29f1cc65a1672f817d084a39aab41c01b017a4362b40c06901f60362b3fc4271cc559ce0ee82d10e8d0b5e04082d70e9559c6b38967d2ce6058472f567d82d2397ab38c1672ce147d616782d51cba47d472d567b890659e63858578ace3057cb3c96711cd159e623584692cef3994b3ad0ed1ccd59ce2338d4d03120d441a296711cd211ac2378e651cde176cac456719cd63534b208d9d03120d441a284231cca0f54866566f84f2397c1a68e58a6b70f449ad566d9cbe0d3472855c585960b3416782d31cb63964ae28e6eacd7059c73542a18542396ab34c3ad1cbd599e0ac8e50accb0ecc72f56638842107c6ce81791cd559861a68e5ea95b52b486c43d9890e0f62b2fd5ab2cbb0d1c72f565ba30a394aa55c0812955591672d870986e6394a035c05d1a9a075c0ef81dd03b607647368e611ca2394c240806b010e04742bc857326a21c242a0835521de59123d6c2670f5a460c00194b8acb305dc72f565784ee09ec72b8d9d2cab594c9168e68aca710846ce8e5f02fa594620f8e6aac9f39ac0be8e5ea2cf0b3c03282590e9e459c10b821f0f9e0a7c72d864706e6) (q (ReplayFast.packedGroup 6 0x3640818e6908d6397c722871e8f13017c73781211cca120c3b8d6531cd11ce6a9b837c86470aec06381fb1cb237d40908e650162394401180290026119c23580d91cd203f49b98d9d297e395215dc0c700be39bc0fd8e59016239440f081211cca041c018801301ae0bcc1768e611cb60cdc3b88df5032211dc23885271cda399c22986670af5017e0fd8e59016239440f0807f0242399405685cb08f2017c39c8e5d018e0aec1918d9d066e45dc730473980be035c0908e6503f639640588e5103c2041c00982e105ca396c730821f066e1ce44348e6d0f121dac253819080bf048473281fb1cb2172c0588e51020e008c014801300be036c03c80d91cd2120423e8e6d23f2399a02fc1211cca11e40fd8e59016239440f0807f00c602b43a791711e863974b2b82bb00be52e46ce4f43816239440fd8e5906463a5672f8e45866e5a32191c1211c8a3992123c1211cca02c47288107004600a400980db00f20364734848108fa39b474a8e6683f700bc0fd8323018e091c72e4323831607ec191802f10fa37d2745c4810ae50c8e0908e65016239440118029005e004c233847908ee11ac7378e6d1cd20bc483f920504ea036419180fd024e3674265834709a507ee01781fb05de1046b2e826c83f702c40c58f43005e104403c80c71cd239748de81fb06460d846ce83b301ca3952208c5c70bae177420881211cca39bc722c4791beb02c4728807f03c2193608380ad0e3d10460908e651cde11e40588e5103c201fc03180ad020e00c401780130662225c72e80c704da56ac3a4874f01ae396c3b587cf0322149c9ba84531cce17fc745864d252e39b2090c0b11ca200c46a6812103d207847368e5309161042090c0b11ca237d48b58e591cbe0cdc73081210e130eb472e41218062225405680c7024239142e390271b3a09eca558e5b016239446fa83371cc239bc8bc916700fe1c228bcce6f006219ecb44517785ca0bac72e8e5b018e09eca55516b8bc63912813c031003a4364062840e816702cc730412188ce048277cc0b11ca2008c014801324f6040c73091ed066e3962722c031082537d6090848b1cda02c4728846703d211fc7348079020e02b42428e6701061c7a4d2c42b1cd524d621394ef1cc523ae8bd89a28823048c0928410912f0b8c017969a90fb0cc413847718ee21f1c19b92348577031c2e582bb2caa395a090c031081d02c605880d70062103c3b940b18242047c0188d4d016259242088e6490eb5a4c6ce40b1816221d46ce80e701ca3974b328e5490eb01e473496591caa03ac08ec1fb1cb902ceb348e5c816302cc73080b11cbe0d24b2340b18162121423e8e651cd2108420f966b1b3902c608e8e5300fe02b423380b11cb2019405d8763020e399c7458e6d09161dceb248e64860f008c014801301b601e406c84831cd102ce08e8389023e0de2058d661005e09b2056c0ad059600bc13680ad016239bc16f887c816302b4165802f23fd02b605682cb020e00c400e8023005200bc0098e5905ba0b6c16782d51cde398472e8e5b01620364b408d9d2a6e0dcc72980b3053a24d41838e5726aa19c473687730996114c73391d91df23a2a3b9cd4d0ba502ce72c82db1cc202c416e8e6f016659e473640b39cb20b5472d82dd1cde184c73385fb05b639841b98e530172041c01885291d161dcc3f88443078a225473240b19cb20b7473784891cce123473283c5091e39b401188751cd20b5472d82cf1cba0b6c73080b9016602c40838031003a00a4a9b83731ca614a4745876d0ee61fc422188970bf6398c49a8e5704321c6c01e92a11b3921d616e8e6f0026120c8fa486b83d6591c1a48e608f5300cc209473985ba14142e594428e6b11bc23c84751cd23994733808b10b90d1e37e8e5503b60cc406d80bd1cba0bc40098071020a397c1a38e612d2a0e4c3e185dd0e6a1cde9d296a08017079c39a806300f20b5c72d873100161d1c16d8e590bba4ec2346c4211cc917966a684271cc60f442108e650bc6104a0a5c1e700c601e40018005007a052c72b8761275e108473285e51cde191623782df0e9513ee73081e71ca20774b21422d86e6396a0fdc103002601a4b4181fb1cde436401092a11cc648b472b822d1cb2086427d90cd1cc913eeb2c8e5503e239b40ef84fb2c82394428295bc89f7106c02f8e6b0f22059c3ef8e510a0a58fa116c103045a52b20fdc2e7236107de16c902683e3593c8ac95d124ce008486883cb1cc65a147344025a2e2268a009c0131b3a009473480c12d0d004e0128e690026399406a8157884e4afc731414d88d2055a03cc0e901da01e2009c0251cd2004c2108d9c8027004c7288167004a59447344013804a39a42108d9d2c9e0094734846b0026396427e814d1caa59640f681f11b3a394c73080e910d5053601285831cd100960128d9d2cb239540098e5903ee397416780eb029907de34984b0829b004c72c868d1cda07ec27d807f0016394c0fa81f71ca239840a683370c891a3634681fd1ca11a360fc8e5303fe39840098e59066e4724322d17b0c8907ee23b81fb1cc9191673080131cb200946ce922d1cae0864475826904ee171c72e8693234217da27dc0251b3a004c72c806503ae02ec87a96411ca213ec73681ff03f239848e48e5289f700946ce96591caa004c72c814d26ce) (ReplayFast.packedGroup 6 0x76c73290d10a0a007c02890f91cc658fc1e08e59081a171c43e8f2885af594c73242bb8f520dfa150c48b1269091e6d381031cd208b672f834f068617920fdce5103ce1e3a091c59f0b8904860a880fd1b3a02b472e84830d12397c0c881fb1cb209ec16780c70242171c2ed8e65024639ac37885f9083a398c2e18e57043209948c187312b75048e0a880fd024504860a880fd1b3a120c3448e5f024217dc3788e6a83f7030c2ee82730cea0d341a38e50832304040a8c689024b120c25941239b3a120c090c4290846398c73285db0ae902c600c95d8815f0f2c44a40ad8d12120cadc40ab82f6397a054c2e30821017e31282c8804b077c9cd40158032008c009801505ce4812011c00f0056006c016808b1cce11c473285db28ad005672a8d9d1cba0054233801301b2008c72c8025068e119c0098578804b367400a80af017223c472b85dd2b8242dc1504023802652fc730870b08ce15e200ac2f105e63964a5f8e60801f00c40908e6500be394c007846708ee11c40918e6c801f017c72980b11ca202b408380230052004c0078e6d0322009400a8e6f03f6123c06c80a91cd24dcc90a8e55080e3972054c0ab01523952091ce670a86112a054c025002a39bc0fd800f1cda02a40c880b11ca202b408394ba802b003c73680250152064402f8e53024239940588e51015a041c01180290026005472e92151cd2048c72a81db08423674b4084871cce020c8c44123804a003c736802300be394c00a8e5d242a39a4055c1212cc6399200ac1211cca048c72c85cb001e39b401280a9032202c472880ad004600a4b2b801503b63954b2c920310e900960c881231cb2048473280b11ca202b40928025045a39bc2e592611cc20b941758e5d1cb6595cb2994a91cd21e443ef939f2c7e399c8678e62804b035c0c881231cb2003c73681211cca02c47288107015601e40638e691cba3be417382e102a239bc72d87650b960092116c191024639640588e51015a041c17982ed1cc2396c0f3833723f504960c881231cb2003c736805f1ca602c472880ad020e150c7338083024a08b473782f31cc2079c8f4422d824a017c729800f1cda150c73385270322048c72c81211cca02c472880ad0b9649848f98e610bfe0bac72d412581ae06440078e6d0162394408380ab00f2031c7348e5d1df20b9c17081511cde396c3af87eb024906460918e59001e39b40908e650026064403c80c7015239a472e80d71df20b9c17085731cde396c2e589a328da04920c8c1211cca02c4728800f1cda008c014819103b6079c72a8e612cb2367411692032d2508b606b83a11c2d06460588e510246396472f81911cc2048473284fd1cd6102c116870904f60c8a116c1231cb2017c72980ad295608b20c8c0b11ca2048c72c80ad020e0cdc0c88e6f03f61c7a0c8c1910162394405681070e3e048473281231cb2172c316800f1cda017c7298031004600a40098081010606e472d8e67090e150c22980d909a618549714191824639640078e6d00be394c0908e650062004c06b81910102020c72d8e6705da150c2298e6f0af618542e592e303710646058864d1ca1048e0078e6d02460ba472d82f11cde020405682e31cba031c0588e5100c60bbc73081e70ea21fc409280d7002615ca092c05f1ca6048473285270a8621b4733412380be394c0928031003a008c014802f1a9a09b413785d7297902a601180290026036c03c80d9090239a2007c02f0152396400782ef2d3602a472c800f05de02c472881e902423994282805f1ca602b40838123234e02041164123805e048a007c0a91cb200bc7308191001e031c72e82e30247091c2e3826e801f398415d81211cca041c0588e510322492c3b387df0ec202a472c81e90a0a017c729812300c602b401791a705ae003c72d840d05d2171c0fd82751cde0d8436f86ff131d0aee0908e65020e02c4728819124961d9c3ef8761015239640f4850500c602b415d91a705ae5a9215dc05f1ca604946a680c71cba0b8cae585c7048d06460548e59112e39740638331016239440f4802f04e24e9c13640a9824239941838e6f0b9602c4728850500be394c0568191010202a472d926106e639820c8c2bb1cba048473283071cde172c0c881211cca02c4728810705c20b9472d8e61066e23ac9254191816239440c88e95048d0c1e15d8e5d016239440f481211cca1414056810705ce0c1c8c481fb80be394c01881fa857702c472881e90242399428280ad020e031c15d8d9d2cb239548c480810e72396a3c4c5cb2cae005239cc05f1ca6048473280b11ca2041c1b98e61066e214c92542bb818e02c472881e902423994282805f1ca602b4018827b002a172c737819103f702040418e5b1cce122430981a108a506460588e51015a07a40908e650a0a041c8c440158fba0054206405f824239940588e51015a01fc4348e5d018e017c73684771bad017e0fd8e610052008c3c4805f1cde062c0908e6500620074385819108e211ac7338e690d12523c39c419180be39bc0fd8e610e1600a44348e5d0576008c00980c70f1203640588e5103c201fc03180ad020e1d243b581910a4e134a191c17d1b3907ee4348e5d03f639640588e51066e0c8a434c05f1cde07ec72c80b11ca2078403f81211cca02b408380230052004c17383070f12))) (q (ReplayFast.packedGroup 6 0x4092035c33100d6008c06d80cd1b3a01847349373020639548918e5c80d703341168d9c805b0cc40078e511cc2079c01180db018a03346ce8061246e1e1c13d8e571cba040c7348011805a1d2c38f91ab0022109c1348e630842171c2ba8e64805b008c0818e69019a367404084111cb5003e3b9967d001e004c0ac96710662008c06d80c5019a36746a6802d1cd24dcc0818e55031239741a6834906a20d1472c8e612b1209ec16781dd0b8e1eb2016c0cd134a3672011c06b1cca00b4011848b03ee39b2011c0231cd201ac73280cd02ae3672016c0231cd203346ce967f00d639941e5806b1cca103c0668d9d00c201e4063802d1cb20b3c0358e65090a399c13d848b1cda4e6c3d380231cd21234737867b0605008e090806b1cca008c2e38fae804702ac7338e6f00d6399423f801300de008c05b936b1cb617fc0168e59043e01e416780cd1b3a09ec44294a8804702ac733808303e201e40168e59059e031c0558e67010603346ce8061004601ac732827b0b8e434c1ab8e6283e3008c03c802d1cb20b3c0668d9d04f6031c030968e816f398423f801303d607747368e5524de48c48a98578815701ac036d0ed1cc9008e0358e65004639bc23a9674804702ac7368079005a396416780c7019a367413d806d03f639840358e6500de008c87440ab80f200b472c82cf018e03346ce827b00da07ec730806b1cca01bc009846d08f611cc7348e6f1cce0bcc8c6406d801e004c055406b801e004c03580b700da02aeb38815880d7003c009806b0662599c12c80cd1b3a108c73581db01563952035c02d1cb2594c73481f1019a367403c827b059e099c3c887cb04b2031c0908e6f083a398c2118e6b0f0e395c0358e5502c639440f48e6d090248c470b86790dfa192a12cc02d1cb2594c73481f100f20b3c0668d9d04f6031c007801300da056419887ac83e3172c08e406daca639a4036811d824239ba036c06d0b8e03346ce8079005a396472896531cd20b3c13d80c7002611e43c480192956141472d8e6d0902437c2bc936b22a501b603c802d1cb20b3c0668d9d04f6031c030837f1cde172c23c81b92d1d00b60668d9d00da39a4346806d1cd200b406b80cd126a3672036c06d23c63992036c02d05d2396c04082ef1cc20bc473782cb00f2031c0668d9d00c211e4036811d1cce546c1e690cf0bf651bc1fd964d00ba1d3c72b879f26a5047601682e91cb60bc473785ff00da01e406382f503e204743cc41f1819a367413e8e57023b08849ae406d819a367420e8e62805b01b403c80cd1b3a004c6a681f11cd24634733802d1cca047413e8e571cbe4e944788343069e175c35c8423083a39ac73186f1273900b60f88e6900da004c23f80d9005a178c946411d83e239a40368013086a0474736848129b2036472d81211cde17fc86f81210d1e186c472411d83e239a403c80cd1b3a108c0908e6b1cde0c1c16983c508e2020c06380cd1b3a018400780130e961f6412c8867023a103212cc2d3018e03346ce8061258a1cc42e3873683ef114c72f41f183e20b5a03cce5d068e01e472c82e303e3178c15d4079878239a472e834700de004c0fb807908de11a47378e6705ce022c06c407983ee397c72e834700de004c03c8e6f05ce03641d6953a80f339740f882591cb60b541e08e6900f203346ce8061096602043a591ab13460cc40fb834700de003c009828d1cce022c06c82e51cc20cdcb33428d84b2396c16a83c11cd201e40668d9d00c212cc040874f0f3e0a32259ce5f1cba0eb427d41f784b2396c10f82d5019a367472f83c11cd201e472e834703e2018406b8467091612142468e6d1cce39bc0fb845390d607a472841f78bfe02043a8874f0f961e7c32381f70cf20a7c1894259819a367412c82791cae0f0473484111cb909661e08e6900f239741a3806f03e2004c72f84b323e2114c233848b090a123472b8e6d1cce39bc10c808328ba0b748b8857b04b112ce72f83c11cd201e472e834700de07c40668d9d00c2004c72d808105aa52a48d591710ae612cc06c846709161d3c736857b90d6510472844b39cb6022c46e84b31ccd15ce72d808100f203346ce806105ce0b947378e6109f61912259c5d50bb6187c73785ff11c9114e1e08e691cba03346ce841191ae59fa1e0ce5d1c360d1e1a391db0ee239921c9c2e12d390d1e1a38e6486ff03346ce81212d250d1e1a3830d2ca612ac734434781ae0c4c0668d9d0d265a4a191c7cf0c950c1e0ef81e91caa058c72841f183e239642e383230d161a4c1848e6f1cd20b742e58e6500f2004c39a80cd1b3a0184183845f0916399c73680832cd2398437f81eb25b202ea191c1f11cb2171c1919213062639bc06b85cb1cca15d473183471c3639a21a3c0cd084e3672191c1f11cb20c141918e69019a367434685c70be617dc0f88e59064639a4009845f060e122c1a3848d1cdd0d1e7368e6708d2020c03c80cd1b3a018431682dd119a27ecb348e610dfe07ac3a787c7072609848fe8b12860f01bc18380d88647171c00981211cde172c732847f10ba0c1e016841683e3171c17193af276207c4734869306260b1c31585f283e3171c16b82e305750476b36968a819b397c08e8e692cb239542c180cc823b04740f880fd2ba907c6ae280c7024239bcb208e512cb239540f88e6d08f6) (q (ReplayFast.packedGroup 6 0x24bc38485590ac6300c932871303da579a384c5750ee201b4970820317b214542c3882310e637ac384477197b214542ba83890736300c2b191b3111a209c44185871802080c1b688e68e7315b49444737842a4b8239ac55f28ed1c261b68c008e0f471c0d5955c8bcb1294383888d17222fdc2f285eb0a462fbc4fa8bca8e0f14548ee4699823617d2174c521227a21e441388830f820b7c88582e90b0e50ecaeb426b8e524892119c26b04651a5e365863711124792339c48f0ce51a3631b90c28d0f557c1de464d872a0ee230ac51f2325179636c89048baf163cac645cf8d260ef22c1c3ed27ee4bc42d8457b8a3e218a01ec03d214115d65948385002e28522b9c12d09b915862b08d250c7a34aa2b0c6310c6e348217ecd291a6218bc69742a984ee0aa407082fc89f7165c31e85ce896718c4598942a892f187430b82ed0ce911a6938867c88a70cac4c5441184e60bbc1bb43c1853608ca1d2c58f02090dfe1cd82bb857654821abc6c9210d048e311812286a318b433d94030e290d3e42c882f2b190d362c6869727ce18621a4c51727d50d1e28b8dea868b427c934434390b61c1a183c4b90d8e453a179c1db244d0bc634386fa85d3148424b856522150b5e2ee956885770ee41db8fb50e1d0a8615082bb15950b561ea840e85770f9c9d542a187d64eaa146d587234650aa134c6312b31099e1b393b884cb1b74388426388fa112a0e9c05900aa074a12cc06104f60b3c8b24247852e589c0138e3a845b482482383768453045c0d1422183da068a0d7c1af04420e0c5ef41af835e08a42918c9c84570f542094229845206bc2a8850d0a46126ca988d0e845306bc2918d2e835f06bc2a88d09192e1434675849b2bc506be11081af045610e411441af844206bc115c383178106be0d782298aa20e0c5f541af8a1a126c1148461035e1a643738879036a15820d7c1b5035e162c40f90c484531fdc3f987f910e6204441286e70b1606ac34c90c484432a04520855114d210e4286849b2a22297210fc4a5093631fa0fdc19b28e64e5c0e841f7aa0a16e20f8c1f103ee378413c8f8083ef09f413b8dde83e33dd46ee827b1ee5055e3128297058d053e41687b1285e16ca0a6c6510e1d052e0aa831f0749048632793f2823b195493a410587da16c2066c6c30d8e335a063c49d278d02e61ca922a816f2e5c2508b52816b022c243938c8167156c67740ab8ac6333a054d5a11a1901e60fc943680db0c341db406b9c9a393c37f8e2e807b38dc2138e40806f163ca91402d88724be49e840238c5e19f200ac62b0b89004e25f8b6c80231434983400f8c4a57bc161862d2821003698b8b951382547a005c1ff0af1001e31282970c390016336867509121872001c0070662003472c800f1ca2000c011800522c2395cb4c9690800b033400280030016008a003c0cd000a000c01180070017397408282d30239001e0068e590006003c7288023001639840038e5b2d32395c11080a8800f002c730800d1cb2001c0078e51019a367401180db04520dcc72991e1006e00f472b82af049d002e01181031cd2003472c8007001e39440668d9d000602e405a80db05be052c73780770e62002ca44400d9cbe000c16d8e61059e1c22003c003000e396416782db0165001e0018023017a03346ce8013001a398416896951cba39a4116806a800b000c01180ff2b8a3972001c00f0046036c0668d9d000600140039373002a39640fd8e5f075e3982002c02d1cba03346ce827b000a3962003c003019a00b40118105000e399c008806c800f003c72880cd08ea11cc0034005805a397400180cd1b3a0014b25402d8006004473280230186004c0818735029a39a200ac0111cca03346ce846d054239b2008c00f1ca2008c066846b08f211dc7349373000f39bc00a8e6c800b088401180c304de514c2ee814f1cc9000e00180071cb20014006d65d0046030c0668d9d04e6458c72b827d1cba040c2f1868d1cd100160088003000e396403c800f1ca2008c06d80cd1b3a01848b28005007a1c7c72b83310019001e0018079000e0046011800f1ca2076c72a937303d239b40668d9d084e398cb3192991cc9001e0088e5d005a003c728802301b603140668d9d00c21d2c8b2943d2356001c132840b0b8e10547324011805a000c03c800f1ca2008c07f8e5503b6040c73480db018a03346ce806122ca00fc008402d804603346ce827b1cba040c0168e6880f3020403f9644805b008c06280cd1b3a109c008ce6308424afc7324003801e394401180db018a03346ce80611cc2079c0018e5d020639a40168e59066e1e1c0088e56805b000c72e802d00d703346ce8023048e040c73491bd045617842f24003805a03346ce800304fa09ec0558e5704423962001c02301b603346ce800f1ca239840f38003246e3962001c02d019a3674001803d1cae00361108023018609b2001c00f1ca239840f380cd1b3a018401180db22ca00b4730800f1ca2008c06180810006003472d806b1cae088c05580790e62460c05b88f11cb102de19b82628157008c06180cd1b3a09ec1368e5880f3008c06d80cd00ee3672035c02d001e394473080cd1b3a09f40358e59066e231a035d69f005b39840168e5900d601fc72980831cce020472d8023018a35349d88e5f0bae1b841a186b90a8a) (ReplayFast.packedGroup 6 0x37d613095589bb3376476641ad9bea06b40d48ee09beb000c0d38e8c9bc3021c7984ddf978e0f9c5db4dd99d0a06c40d38e749baf01f40418e7e8e2b1b1c38a4dc1810201f40418ea489eb42e427a4d9d9a3a346468a8e9119f135363178b1299b7268c27943498d8e0d22666c6b9006b132c26480349913147456f4c73828e076c78f81e91eb5300e027825489cb13948734c01931658cc2e244318b1e200c41887e5107a16d421882790ba12ffe362937c97ef001c244923297df015412a4bd989f2055c09180f525752f2e31285ad052a18625ddc297243d049e0d084cb024d23fe04282c111fd2666044899897230e6c1bb4b83a2964b5caa34b6d847e09045974b4d826e0732598d0ed0bcd2ca63878fb50e210bf62b082fc958f0a5ca374a158a2244249fe842c938b163ca1349a581c246224c7c2d32b3e45a24c3c51d2255261607c918e92c7167400a480f87be0052405c5972b191e66244844a828b00c40108144851b0a342ba461f80ba170c8f54601a20a58ca2ffc0dd24c51426860939085d304246dc411f823e5a5a037c32500dd07de25f85690a1101be876840f018a032c20988950a46143435a86b7080601bc4d185ff134a0ba430b887d0c4a187c46686f9142a0dd427a91bf063e0f7c0fb8601097e257c2ad8509101a208c4b18585093628fa300cb71070a296a0fbc6010e2a2ca40fb8cda8e2b1b243618c3883ef2ca40fb8b6f04862f6a300c4bf0d8e156c5948509101620344098823238e5574a8481ab14790ba62ff852300de103c06589a3134a203c38a84bf0d8e1434174848b01ae225486686b5062a100c2ad86010f7e14243cc829d101654dc97488651e9a164464448538b2245ca38ac50d05d2103c065850d0d6e100c03788530d921b0c61c81af28f613d41fa83df18ee337c24d871490a7103c2458413112a4334876850d0d6e100c429855f035e13d41ef8b2919de17a4b158cde90a71efca7b8c730bd24ba46378b4728462b1a174c4130b8e214c6758985130e1b0c2af87bf05d1214e2018934901f104c2e3840f08ce14342018853138e33a44e28d2f097e156c36685091016203c4068813111a208c8e391b312564c942c282df03c603b425293d890a743b4866840f0916214c25f84130a1a100c2ad8b310f3214244068823131e17a45a64b318d6e1b340d784f507be00b464e498f8ab612fc18a84030f32142440588650b22322a429c88510a5257e48986d518b9180625f855b0a12202c4098865216a17f43009032926b1b1c25f855b1ed1214e4af8cf118ea3af4a874799897e321c9e84715885a1f843f2882d10ee1e62016c55b093600b22ffc9a521da103c245888500de143429190cd112a032c4d187150826263c429887d0bfe035406b888510fa143449a4a15a75a37640524935864e4ba400b81a325b624d22ffc88501ae341c50a8c81093642a42ff903125d20a7250ad0af09363202429d0ed081e122c44280c5112a43344298a151a0e342c2528631215d2856876840f09162852594c4a529f12856442821f2215214e44286b50d6e133c30b86250c3e1be410f84f51e2e0dbc1ba93ad21063dbc76381e310a5263e66b8d0f0d8e263c3df8d0c931f143435b887d1a1206bc27a83df2c5a17a467d471580de103c06589a321da122c4428413112a148c28686b10806263c38a89b7142a26dc35b8b291662126c6414b318ac6126c6364b2999a2033459880a90a1a2db489e88770fca10b42f48b2896db14340d784f50dce0f7ca464b31894a143437394f910ee0f7c39484f50cfa18c40d74a158d6a1adc30b887d0df202a427a831f07be12949af94f8936f3af4687498f80de103c06589a3112a43b435a898f06de187a4c7c38900de43b4209840f09162214291850d0d6e269466889b7142a13d40d78ebd131e17a47be80a8931f263c594d3610ac60fa46364a1587be0fd44c749b7819654da4c7ccd1131e335c66a8ccd0d8658aa4d2c40f0916104c44a8806934704e40a08034931f158c67d962d1a1d24d6a9d911689f71b2c27d492f8a22447a0d7c555035d24ae366949e8e5b076c39649058c42540a434c02f10d1219e069886691e311c494a422b8d4e08aa475c2b12a85239615a913691b303eca5648d7861a55ea458c1a72995225e310941e911f0d9ca8048898c522e0a442c551262121f631095da90eb01f4ad843a987524082034c069214521b68a4927c90d7189c7b14869803a5352433c3a126f1218e30b861d091a236242ec25104aa088c9ef485b81e64aea429d44d1b76370240fc0f3111d01e62a180788fef016489d47dd83c25722048c2a301211f2e02b83cd07f51eb60f586ff27b500f601e8e370846107c20d8e34807b00f43d68429084a38fa3d6d089085638c201ec03d21151ea64db906084571ab435a822a8f4f0bbc139479f87da14748a84799a5fe509a3c8c8b121651e3e2b194768f1318a494945e58aaa44c22bacbd90f12300c2b185e5180215d45ff86cd0f7d17965ec87891806158c2ba85e517fd1e263c48c01125624bc1b68ec08a831adc35795210a8243f23c4c78917b21b1c28b857517fe2eec25086e710f2209c2c2855926051e265ec86c70a2e15d45ff862d094a4ca23c3c3bb05ea372a3b9c21521351dc61cd91208e1346e46f545758aea1dc49708bd91256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d644659012878f019c1e384ff0e4d12d62909405096a42f2962c38113e136be4168daa803300646d744db8aa6066caab4105820a136a8bfc4a127f64f5c47e86852b3e0b4c0ef917e8033093400c52c38112021416352b78b2e18f4ac652b18dca17d294bc62b2bc94a5601c85989d7f18ac75f5289a5ea1c4a93ec51718bd49ee5e1840b179149d692692a105912e0e1428b82a4e715448da422986fa58c41145271894a44ca934c3831561008e2528022a4c718bc9fd4ec78c6e41ca49ac40b1269181631e8604833b198c53640298052067271ed3f91c79375e28e8ec691ff022447f495f8d8e257a0fbc6cd03ed24d628b89348123037404844e5879e1392434c03110d10d5603f8dd6823f0d5408f42a9859e0aa28b2c06122c93e0629395e89ebf3d7c7c041fb8aa607ea12cc0e704b149862f4963ca403078c90043a981a60ea292bc0eb2ce5492e3129622a46f039cae0478b83ce1e2a913d53b29e948762909490a42b4dbc43a5021aa7640827dad53b1f692cf63688b3ca41336aca168bb09487147428b8a4287ff016c1ff512ba2564c949119562a40b18c4495419581820652901c2e52a8147fe04684649387270c97589a885730ae49a34115830e0454b4b51fd99de12fc68651fb873609928fcc51d184d47d61c189dc91e70e0c47951f1870a2c9a8d5c383235627c28f6c38314552dde5bb84d6a3d32e948f0c383144904560c48115030d477610692e0a27714745e34f538d6e270276dc6292276235a0cec031003a3ed47ad828f033a0362743c22f0a9539de76d8e771d0e3d4a8d4c6c5235102ae2af80aaa3b70e0c1c089d4824f0c9c09351d9a38e47264ea838113ad471e1c191b8a37f275c8dcc385151146c628e8c2a8f5b11ec3d651ab870224028d4c6c70d9230c28d3c30d1209468e89d82c2a33f459c8b5519381e60b123d2c1f90f4946369f08cfaa30b03dc7a45183870627628bbd1c517cd38be7179177070a285a54aca9507022aaa8bdcaab0706278a8bcc3b70772083478f5177870238ba8b8c31f238145ae5938385002e284a8b3c3810706005c4fe5161977a15d421c8be6a2a31bac43887ff0f624ac4197514f9562452e1c189e8a1f3147487c439d8ca6513a0aac367073a05541ae5149ab0608ba89dcf49058944de4c08ae884a74ebc1db420b80660084129415b82b60d720cac20b0aa60654a0e50d1809a4342898cf9515513a7e0608e9ea24727b4880c383156938c688080171c61448635f84c30d71447e35f8ef92025445e17a8beea22b4c6c44350f98a2e2b5281fc2df05a640fa874c57903f215325f7c2c317de0b12873c6c30abe44320ffc1ff01b1438e18f8395256e4a92854c48f204d19ae335866901b104ee09d917c9d4f0e7c8544663870615d2330d3f30cc2198c7548ea701b1437e330866301b12cc659892ae829b0e6c0a695212096438c0fc92e12a5542e625f928a9f7b0e6c36f94291f7a3742736c6510c42053490e86b10d5a39b41bc4fbdabda4d1239cc6df28520d9c39c856f1e3e3ef2859c0f3077539863c486bf0aaa3982384c5170e1142a636f83670575428ead1870ea13f20ac41b9598a13b1b741bf508b8ab20992844c6f90591415ea34839b2a760adc0e88e7f83263e8a109c2130416438c4cc8e7e856f0e6c15e82b728d206f41bd4b2987622ca222dd08908b6115c22a8eaa88b7415c22d8eaea1133ac4834845920b1420e38895390e1d41fe1cd953b06da3b02829c56d0e2524161cd953b07765434482820b25ba3dd43874905873654ec1dd950d04163dd482593410e261ab424089052bf5412e1cd95272a4122f638786b117211e9645e81a3064e1e9227ac0f50149006600c84f4933300644cc4de180323782666c019199900d600c803486ff00641bf4cdb8032336a3fbc0190fed2ca600c8b28934700644d148638032218a760c0191d810aee00c82ba868b00641a240b5803202d2465c0191195047600c811ca06700648c647c980321f22818c0192c75409e00c937ea0430064b145013803252f27f7c019262515de00c85769f7b0064a254e8980323a227dac0192a9d3e8e00c909c9f030064ab34f7580323fba7b9c0191f693aee00c8eba9d5300647544f6f80324dda7b4c01928f53d8e00c95369eb70064a9f4f438032509279ec019271d3cc600c92c29e5b00648744f29803249ea78fc0192229036600c80d89df3006485c4ef1908220e2773ce7524651c262ad8708820b1a740824ee1a9a64c624bfc24112fd3b362ac88069d8f534c92b4e958dba5272746c2972352001a053c0a7282601540914e85a67a2e5273fc19b06f539d600c909e9cdf197c9f94e6d80f2185a71ec0191c7a4c5c14980349cd7197c4034e699e161b9a733c41d20252cf62cb8b3c9ccb23f49fd85592ad9398e28b95e29bc7378c71285811c410cd613083349cc3256c00b4e5f8c4a18626dacef11b6a09e47734e5d883a3e8a72dc39b25c1396629b8e4a9caf155c37d4e558aa24bda729c2791e593946293844a9c9f18ac9494e4d8a2e1c22722d0531e79390636c86f29c7f197c9714e3b84fa381271bc213209538d614d837c9a2f016ca0347758c4a1dd489c4b259a2e51245924e31898642fa717ca0107062caa1bfc39b2a760dfa70bcfbd0de23f1a24cc633093219f227bc55509ed) (ReplayFast.packedGroup 6 0x814103847b0c151c1e33384f5053e1c1c3c6c38313b51c1e36483170dd221bc3dc959b10f2209c43b8729070622644f484a10f7e39a434293d72b3e0b4c07581df22d1199e27a829f0a4222fc46089d715422a8c37686c9093621e488688270ab250141018205040e199c55888d729e24b84554837321ce499455a46678dda21e4413849b1abe263c73444f58a421c1c27a878d1bea189c24d83832bca199a3c6c89b09e91c1e1c084f5913a13d48ec878d13de2c6c58e849b096a1c1c2f48b271b4e09840da86931d411e368ec87070c4e4fe424d83852bca283c7318a0c8e0f1c1c3c6489d8a42293c44e8df5a7d627ca44ec89d149e476431391330dda21bc3dc85e9096a080c1c183bb13e227f41c48df4a2672c7424d84b5040657941dd8b230736439c5974a4f8702293c9fc4fed873639b2527c89d0c4e1bb443c88270936501410183852bca0eec507839b21ce286a44ed1d9113a293c290889b870238bc44d86ec949f14843c6c4ab0dda21dc43c8e2f0e52209c25286851fda44cc2c5827d13de06d4723878d1d8922768ec87071c5e14343768381113721e441388770e520e0c44d889d22fe27ca383c50d0dda21e4413887110261fd471784a50b161614899855913de2c740da8461086a22145908707164523ce4798a4ea7f34fac50453f794120e044f953eb870a0e0c58e5397841a08549cb524ba496015c0ab43c1864a0f02564cac5238a2b220f7c189030a07bc0ac53e7a53e03e40c14845908a4fec9edc43527b54f962ed90d511994f6e31688cc87833d1c1e053d9a6d22d0a9aac0a5276a4d529e3c5c50c4e17da9dcd3b106c54ebe34490cf11994eaea9783ad06ed4e9e634808f16c54e9666e8cf91a2a4f44645539f8d1200f29cec51d16b54e6e7f78ccca72f58943325391a30a4f7a840c0c121014e3e24184810e25414e4f58ad1011e2a7270acf1f05e2414a6ffc7811bfe09dc70a4b318b4a2cc2944d0ff25114e366458cf9087234529bfc59f0c461b7432f8b30855b0be4156509fa13e4f4a333c9f91cc627da332c6670cca03629becda70775399641088571cc90ae602a82b895af2b5456e8ac527a22b5a9bcc62f0872180a963c6d304c24b1c6d450978742425a9bbc9e313ba375c4ed4ef188723bc2343c2030d0d4dd69f293faa6e7390c2fc536f988a30946eb8c14a6d716442cb8afc9de350547789590a6d34f74a4a9590a6cf12e42879496a6c7503c65a535fa6be30dc3688c4ea6bf1b4c36a8ce4a6b705642b7854ea6b333a42878cc2870f080c1d783870b0d4d5627a8d550d294d1e87c8aef0a1e2b8299ec50f18e94c660ac8180a44329342878a5a9c330be46e54dbd9c3236f4910523d894a16149b1868284530a5c114507b8d9a1b2c66c5041a082326273dcce50a1e32f2001ce7b2ba6000a83bc56f2999014e925805302ad3ffe8e28c6687930f441e44fa18896571c98c4f4b823a18623e0c3e707d628da2b2d59f0aca1f027a2d1c5169139768738c609bcb37947d084271cb939ce069829d2c61031e06388028f371e6c33f4e2b88be48f430b427581ae09d26eacf451baa10747a5460d8b5a1832714ce291c5639ca714d0771c52108c83d4e2b8852106c715460d9cea18340448ffea5b7066c2a984c90892153283ec6af0d5a0f7233ac6b725b5184606180c50ce918363368e750c221834064907ca67758841615329a65232d41f383eb19154ca61f483eb18d14c663328712a627158c67453118a3a3322983c55b19f53dae0f48f6a82b7056c1da507d8b563ffc8788674a0eb15c483a5079a966152283ac0a920e141061f68cc69d7b02ac681855b19cd26de75e89b70ab633c2788c55f15ad3b4e2e185f48f574e643d5845e9c5b0b8ca234dd99bb2367a6d9cdb31c5a1074213907c9b6741e4714842120ed06a676a8d9f083a39ec0018db303523b4a786c45f28aa233276fd44f092d3b7683a8f0d083a3c426dec427084241024c4c9891b7936ce76e841d1dbd36c66d882771b654c0e24d84a5159d4bfe2aa83f69cef43342f34dd99bb209e473b52f18c622b4a716ce2b083238b28ebd2f11c45457e876938911993d1ead582d728dd373e8eb8dfa97cb2f947a38dce84a7457c12952f985ca0c4a6e7d4b71b9d3c4e02e83fa9deb3c4c77a4dfd9bfe106c6fe52f78f5651bc2fa4e23a0c652d471151d7a00a10848044005800a1862721d0ed0bb62332448ce391122390a7b8c0ff1ee13ffe30c861b011639d271dd1bd26d20eea6fcce3b28f237e413d8fc69c773ffc71d8fbaa26f37e47f684211fcd40de2e1803c86070b3c1814adb95b644dc58650178852108c82a4e05a02e3812181c0e704f601de18191d700ed384681b9035083a3842733c53b0d71380e7338e02822b0ec408a52f5822a0ee2822d04504f6405e80a841d20310abe157943485ab0f5487882d49c07380c6fe84191bfd399e733842708424042733ce67202d488670984191c293d1e213841d1e8d252e28684290846411413e8fdc919f040c91044698c6211a23d4c7a91296233c71052f1a5e2388420f8e1ea5e3108ca5752e3895600f296dc6b507b927ee937938913f502ce24d8c988153568405980a89297252c20c8e1ca5b34cec34252d7836a11927cfc3eb1f3e3e1a50ac3e714290d3e1a793fa8e4f0f9c2058a1489ff)) (q (ReplayFast.packedGroup 6 0x27c35e86e5097a222408d91e71cb512f619f849f802e027a19fc12307be188c364809f0dca0cfc1029293179a2ec412c86e8867f1b9426795550dca027c26782050c461af409183df0d921b9c43887ff238a40a45f3893504b321dc39488710fea2112102c59f0246188c35e811b205219449d7861725d2033c102409f84b20cfc305809f04b207c6372954a813f027c12c833f0afe127c0f884bd1112238430285e92ac21b9c43787b910ee20f44ee8a49148e4adc2e84605870607c22e8c30d04e237e41b1817b25c20e241cd95590a3f098465f44bd84b20cfc47941f1813e096419f857f154a282c0f888f2893f096419f8123249623ca19fc51f097a127c12c833f013e17a42bf82710ba20c3444488d711c20a141c18a2913b2289c2cb83631bf21b140bd86e725c221c41cd88410c0a28ba2e8c49f067e46aa25ec49f067e027c2f4812307be492c28f84bd10e21b9c36285738706289a25ec7ff0ae64b1224fc51f067e027c5038aa104b215fc27a81f1911223840f8433f8c661b2429086e710e21ffc19f812307be492c26e9107141a4fac0d984b4867f1b2431985210dce21c43ff8c0f0d92096404f85e90afe18cc29086e710e21fd4313833f1112023447081f127162a8a0f8c8d7061a17a413881ab86c637e40ba817b03e24b841b981aa867f46e42ba91f1097a1b24373886f0f7221dc41e88710ffe1fd413085972b1a17443168067093e441c19f8b20897b15d436486e710ee20f41c2916b256e2cba24fc3df0b8a1ab4967433fa20e135c5d9891b0d4212f47a8833f0676554c24f81e70ec21912319c7070246147c319924b23b518ce091924b0c651c1e12c86c9013e17a42bf82710e0e147c373887110f21fd43ff882707061e344ed83e709361374a02950908ca0e04097934e8f1b18cc1868889249a0d8c6fc817b28d118ce1c083830c6627ca383c2590d92027c2bf85e90dca147c373887110ee1fd441e83830e0e0e043c689db13aa0f9c24d91ff11111e36138878d061a2224926889f8a4a37e23c6c7a3256e459a383c38313da2904319c3810c6508161cd8fa0813f081450f8259040a027c2f0d2ab179911de43887ff2b022f6a04fc6c9013e0e0c1028e2f0f1a2ef204fc20508ee29f450b89e90a3a0c5c1c08e2f0bc229dc04f84b914b1178650b8a3d0b3a00541ef8598840b081412c85e10c17263c5cf45e18bc208141c1860b173a147437688710fea128444f45e1840a1b9450e851d09421bb43058d5f10e218ac17a87f50e0d081636482050bc20e0c12c8a31156e51822f0c2050d921ba41c188770e5220f43f28477117e276c51d83810a3a56444f98a390c5616742e284ab07be1efc91288c70ab218b431885e10e1a290245fc2050d921ba41c1831710de1ee4acd8879104e21dc39488bf1132240245fc8bf04092ade3748a4f90e21fd452748bf8702147c319c3e70b31081636486e910ee1ca423b8575156e08149b486331412284c25093fb2ade1474886862d1d9a286a319c4770aea1b243748ab7040a4da43748259070a1b94aaa8b270b3a18cc1ef801507ce3f0a319c879104e21c43ff84dd040f06cc9a542058aea21e441388770e5222fc46089d715460e1428e93fb1c124f5c3198635040e08148b44c0f94120f9c8848a0c964f1ba443887f51772293c5934ab784b21b2437488710fea2ec44798a4f8c56228250fd1ed1755263e1c18a1e920314748bf447788ee09643728ecb0dda21dc3f2890123da11dc12c86e51d961bb443b87e50246492c4c749018956048c1ef8f471542231c5d544778246492c48043c788ee0f1a480ce2f04b21b2437488770fca24044c7c2591e8e048c1ef898f0956231c8ed498f8dca555471784ab118e46fa49acbb1238a2ed2480c51f11e523165918385141d22765518ab10aea498c556460ba35613d64808b1a84b3148427a88c511ae56ac444924d0c160c341b194f10bd209646fc817b0776263c44e8c13181e24d4606489d8706288444e8a22931f0e24376886f0f7217a4aac8261131e27be1c18a38931f1bb443787b90712556413085e910f2209ca84839b1d79231629088c49143127437288a0918b231437688770fca13d431586e512ee0fd499d95ab07be12ac12c860b118e0e0c51e48c7894a10cc6af827d04f63ee2462c6e509ea18ac4bb83df04b2182c14f85998dda21e441388770fca21c43fa84b509365424219846503be01cc1c1859884b313d412c8b9d217a148424d88710fea227ca788ba31cc62e8244fc62b0dca2eac44f8d5e84b3148412c48a1a10e227e17a870684b3182c27a82590bd2222446b830d29e24934ad58df906c605d40bd81f125c20dcc44f8bb9176a24d45d9489f8356283c506889d8936398a0d5c1ab03663b44767489b8d7a048c273895a84b31b243748879104e21dc3948259142e2824450889f22fd096627a862b0dca25dc1fa933b2b560f7c25586c90dd221e441388770fca182c44d8bbd122e12943df94f90b1610cc0ef847700e6357c12c827d1f71226e27a86c90f1b1b94315897707be1ba443887f5096a126c96b4707859202348ae84648ccf0f7c930460b8cce1e3430584f529e21c1c4f0849b1cc6277a383c3830ccd182e27a829f0a424c0c376870710ee21e455b88c713b223145608729104e5014a8493fb0d0a) (q (ReplayFast.packedGroup 6 0xe049ce439d888e22121adc6e5023617da1a5c62d26150d064d18e54867f167c311861d073a51ba190c7811bfe37ca12cd345254a4ec419f42058c6e2a020e3c36700d9027e2aa8f1480230044ab9849f002208142ce809f0616005495d82590c560b1c044859d002a3d340e34259813e18ac102859d00221b8435e86fb0696155a04fc205013e542c008411982323002102c49f0dca0c8424f809f00220964008809f093e08141a09345254a54bc3de802f006605540d195350af2113444243418022027c10283670c4e0e549a292a52bca1ef419fd2b306b9081624f86e5040a0c8618685f684b30e7c36f8dd105ce1a2cad142338dbe428a102c49f013e004437293452a5e55ac2d193c6838f0fcc149911e83130c8411941878af226f42478694813f1484091809f07e6589400883f50b3e188c35e81872026138c37d4187813e1b942fb889b00221b9409185f70b3e061c3118e2b093e4a841b393af1c45061e091809f07e6589400883f51ed2130c9ab85510dca46d42fb409f8246188c00886bd0dca027c102927504b240a4108859f0c461af42928189030e13941ad81c684b300443728205067e188c0919275013e167cb1286bd04b2395c18586010dca149437285f70d3e06240c2820d241a437c223861684b3048c3118340840b00443728259040a17dc3708123220a167c35e84bd063e0f2225ec0110dca096410285f7013e1af4311859f0dc20c7c1ca92a510c21ae42ee85450c2d096625e85e9013e096225ec6230d7a1bec37285f70b3e188c0088557093e1a2c30b853d2549127e008809f07a30e541db433f840a0cfa1a5c31f1cce4a921a0c2c910b60ef219fc59f02461af4444885b00ae239c970886b06820d2c1e842598c46167c12c801085770e7c36f82ba84b30e543268f71076d027e1b38011813e0044727849f013e00440f5c62325250046008809f04b216ec25e81eb1d7e1af431586fb0dca0e6c32282f5060a181438790a30c5a498429083df0dda4dec19f46058dba17da0f5c0110dca3b2c00882590b76027c25e8ebf0c0a18ac0d286ed10e221dc437887910821ca486088270c1618cc82695191efa18c417a82d103d60c3c33e82c3071e03bc23682850f8a26d405d893f0872250a319cc1b12a2253c8bf460b928e25248bf8c148c0b309c6298c1718b6559461e45bb813e1b9430584bd893e096604f802704b10cfe61391f90b7630f212cc33f04b2027c37282051e8e17dc2cf93e51c7d0966008812307be1b9404f82050c0a0964008812307be0cfc372809f040a3d1c30291550dca3b2c2fb84bd27ca0e04383460597560f061c08b3e84b346c460d82590dd9004604f83c10c564a4c04f801107821814319862b0d921af4328878d0df60e6c32282f51b9618b438786ad101e2112322c6450591211637488770e5221c440987ff0d0a372c422862d0c5e1c4c387855921f21b7457a8ad68f1b194400883c10c0a19e4364862b0dca1e344bb484589422b323c6c6790dd221dc39488710fea0f7c3c6808d260619f423292f115991e3633c86e910ee1ca431582c905ea4c0c34246518d92027c00883c10c0a18cc3748871102619448d38adf161e2b3c57b84bb2a79194604f80110c0a18cc372811b15be2c3c58b8acf2aca2bda322c1c928d118ce32283c08c0b027c01383c1813e0f0400b44bdaaaa21c43ff893504b218121e0c33f0d921b9404f82050dd2048c1ef859f2c4a00441e086330a4212f2319c55507ea0fcc7b7917d09d6065ca7044bd90e21ffc56484bd04b2241a25ec25915610cfe04f86bd0c4640a2008c633013e00447278016802318cc25e833f0d92027c372962502463d1c2cf83df07e60fd42fb86510dd20e0400893e519a61c1c28683c11edd1c1e2cf8e3f04b22d245aa8667894a439a008c09f0c66130c00886c90ca21ba443b87e5024612f425583df1e8e231a328c6e5013e12f431985f70b3e3d1c19f865127ca38fc1c08cd30a422d445bd849b21ce2e62328c09f0c66130c00886e5013e12f431985f71e8e0cfc36486e7070221e44138e4f26fe2d445cc95090ac62dba319c5210c66194431586e5097a25da328c7070cce18cc31586c90dce21c43fa84bd0f1a19444508c6526d20e6c3df908b18c519461ef86510d921b9c43887ff220e471463686c90dce21c438386330c561fd425e88a08f1b1c1c32886670c661b2425e86e710e21fd4315878d114231ac2528e5c8f1b0f7c373887110821ffc31584d7238a1a743c68c7d19062d7c79a95de8f1b293c37347078cce18cc19f8651097a1b243738871062e1e341ef80150b1a1ad4356859d10ca4b9436486e710ee20f442284bb19921c1c63348459a1a341495b8cfe8f1b1b24373887110261ffc3c68b77198232b421c90b519491e367ff8c7e8e0f55f465646678c66009c04f46518c66191675f809e8c67127c04f84bd02460f7c311833f0d7a148481486c90dce0e0443887ff0c6609647a28b448c672d848e28b7a897b027c37284bd0c170c342bfc905023512f604f86e5040a005a19fc09f067e155435e932b09790cfe19f85750afe027c36484bd1d7e148437388710ffe182c3728bbd17622ed49b491c50cce2ee2305c09f097a3afc364857f0dce21c43ff87f50c561b944bb83df114218168bb8bcc8ba33d8c7f2457f8c4e) (ReplayFast.packedGroup 6 0x301c1b2934506ce0c7c1ca92a5050a062c5ff8bdf17fa1b1c9f086e127022fac1b083df12e2057472a44639bae2f4444494f1011a2fac21c83e908c515e6afc84f91d6a0bd41868c070942421a1b2ceb529fd06ae4e0857880a72b346eb8adc801f06ac8aa88770e52014c007857506ca2ef42b2c63124490d968aa8daf10e1003e009862500a606ac00792930af508c614b8e8d06f6496c2448e7e80a7004c0d5915510e220b436182310aea014c9044269a4864c7c87342318462004a007d15510de43044388841105a1b0c14f8565001e15d49e980530cde2a8c48a8bbd04721cbc134904d0c720d92337c82d1b5615d2029d15510e220b443b8629061a53c491d862d0d2a124c6d58bb50a42439a007c5650462003cafc8052801f455443b87290d862ef427c829705ea003a029d15510de430443b872909f2492c02982f51caa38245d58be71f5a490c1c4862d24b515968aa8879104e21dc3948871108220b414f866f0f1a15d49e98565038f0e540e3478dabf219be8aa8879104e21dc3948871108220b414f80110dca1e342ba942b27a61e742b2c66f154624545d88bbd047214742b2872f04d241341b2c56705f60d92337d56f0cdd1e7618688d7111256ac4709555113e0a823c6c2310af7455443b87290d8613e414b82f50af613e417a915510ee1ca4704866f9bae2f322bdcbbd001f003c6e5863717710fbe00895be84630c3427c41ab802608c40d540b9861a02e2118c011176e455443b8729072a4d1414b85752ade071c5f841ab80222edc8aa88770e52004c00881ab04620fbc5f8956f09424fec2ba94dd0c5a4fcc5f642318022455443b872904620044555915510de430414f8629061a235c44494f109f256ac4708be128fa15d4921843912ea190c7fd8e01246e3eda0d5c0110026249c492915510f2209c43b8729227606ac0d283ef22fe2fc21f7d15510de43041869315071246cc5ea41ab8022455443b8729035608c65f8956f1c124a742ba41ab80222844555830d11ae2224ad588e10355004e00983ef04620e041c192a5140a062cafe8b8916fd0fbe1188013165e0e149528a1b031657f49688bea854b0e041c18a0480270a9411883ef0af60e04009849f254a57f40c5866e8027004c8ec466f96924f845a3401384820e048aa8871105a053c2dc8383063e04a41ef89f71caa004c4fc457b87de1afc118915510ee1e54438882d0d860a942bd866f0aaa127c551823f27fe4f542ba895b177a0be41418427210d127e8aa8879104e21dc3f288710fea20b424f466fa2aa21c441686c323b20e1411f8da92192284c18f92a50b1a1b84890818b141e4f84506457ba2aa21e441388770fca21c43fa882d163a127e4e287bc87df08c48aa8871054a004424f83ef070222841c0915510e2204c41686c3048248442dc869d0af60fb418f95fd0f3a2d222bdd2a52bfa062c9dd8b5887df127c36183ef0af62a8c3cf8aa48af745544388813105a1b0c11f93ff21921a742bd83ed063e57f43ce8bb48af74a94afe818b27762f1224fd15510e220b433791d887df2c742bd8b1e854b0044152823100220fbc1c08b2522aa0c7cafe896f00262f521f7cb2522aa0c7cafe896f00262da21e4c01116490e3631b93fa84630e341188a9f23b20f241c08aa31cc22ac4553878d0942398c55443c9951a39843c68a9115362a4c28b84a121cd08c6008838d07921afc1188b6d07de226c1c088771d6a2f041c287292092286c29785750aaa256c60343ef96862d5436486e910e20fa484c423180220e341e486bf0d8608c41c090490aea0fbc1c28a090aaa1484938895b17790fbe1e4915510e220b41f7423180220e341e4915510e21b0c24f8b1d0482053c84c9211070604a41ef869d13e63954aee8b490d6e08c23dec5212a12126c1f48dab0abe158c22e91f30859127e008838d0792127c73095be8f1b15542618195033641e224fc52122aa21e441388710fea20b424d940507d216e424f846487932a5415283c90f7a2d2a1e4d15510ee1ca41e48b250a5e0e047308bf087932c942aa813f04222da4a3981cf191e25ba1cfcae31bae2b4a1c6c011071a2a7c8aa8a9510e222841c08aa31bae2a921c6c011071a0a941cf88471bae28ca1cfcb551bae2d921c6c01107924554438839f071a08fc422452f85f238221c6c0110f1a08443c6915510e221e441388130ffe1b0c1c6879f163a23dc47a8241242214740a785930b2a04a4097812b28e61c745a4876322550e360d2915510de43044388813105a1b0c58f8b3311f623e41209211029e16e434e85930b2a04a4023947316b2157c7d6852f071a45323c6d15510e220b4337c6c30f1a23cc337879f27d50e7e45f81a522aa21e441388770e52231c3de839f0702005c5e38925124e45fc5f8887d0c4210d4319902d12dd231e8aa887916b624bc5b448bf8f1a449a450c82d151a2a24547810587da041244dc6e907023ad2422c82d070221142dc48619bde10747e6484587de203e1f58bb08f7b0e045db478da2aa21c44168b2507024ffc1c288f307da2822337c66f11b616e2383c5212a1119461c08a8e8c8b4cfc992463383363e1481485590d564142305ca7307062fd22ddc27305de0eda272c02f0345138e223822e897b3c7c75483b6893f06d433743c98dca00442fa439fa276)))) (q (q (ReplayFast.packedGroup 6 0x345caee479187d21e444e2493f897214449fa4935893a564a326c31f072a5864326492f894a0e1a47dc4ab07ee149447d4925a22a24aa40ec81d0045247e28d86cb122b102c2b195e0903b207459e490589362602480cc9d07da332a47dd3292a964244059c4a5016523e69898d2e91eb147493e44ff863e13fa0c2d3e7030923ce157922a91df065c1be43ab87360eac0c6952121521c3a46dc48b091a1c4a463c8c71ed63c6a463c1e103ca3cfa462c56d0cd2201a44fc7ad0fed21362d785f8846308c45dd435186a236523d6c033205d1e3e6e68ea880a716bc02995be8b27199492d439f90f2209c43b872910e21fd4979917e84bf227c75d4053824216bc02991a71141014e09085af00a61e2445040538cf2048445f830d0f5a003c98a82350712014c1cf878e80a716bc361915521865294438886f08f620b43d887b927a6014c2ba936f062e55649879493219216e4acd833d04be097402381090b26191c42687610e36539c4b98ee112b91eb62d786e5001e1eb42fa48bf8b5e2286128800e913f0a6c7da489d870628ba44dc28f01b10d2e921834b282d226646283831ce22312423c5af2b7d21164c39563034e4c923e0c381140d04862d781208a13158c528434da66e1424415412182421f040078235069a524c4f7838327ee28f4423838327e639bc316945b14810d3609087c1001e08d41a686c9292627bc3d68844869b04843e0834c908f0d343648845801e08d486483830b2228ea1a6c383143904863e08b9d0d92282400782350dd221c4437882d10260e1486093d3163a15d431288450b4a432434e8121052e001c73793f3177a10d45e0862d282e0d34a718bb507120bd42248bbb00aa4082422c7c1001e08d4a498bb88f83003c11a83e90b7220c443b90bc8f5b193c9f982508f3f00842bc479d8ab239aa152c2a521ed1e3e5e88dd717811e361cd8e948b53163c96341898b520622397c6b71c61084e24782128d371be482b466f85be1eb2319c0171c5d15ee1868eda89ef3ef495243878d9a1e3a1a8c41d1b1d003e3728011001e17e2066c6712b46122424786af2289003e008800f019a1b941a88629061a4f147cd931507460e8481886dd0be90d4606680171fda003a066c00f06ae15ec066800f070e0d448c186c9062e1ba443787b92b360e0c4f489db113213dc28b89de86a32ac45508aa309421b241cd90870dd2166417a887710f20eec3948827040622741a893fa870f15ec00780cd073616641c3869b0482524c1c1872f0cde28a45138a1d23861b7441686328cdf0e0c36493dd242221dc2c8872914ea19bc51d472f94fa247c515469b8af6003c066839b0b320e1c2ba869b0e5e2e74aa284a10dd24e04843887110ee21e417a88410e52209c1dd951d27f6080c5d383518dba0d42397c6c926d24e041f48bb923f615643df469b873616642ba8bab177a1b24a7f438780220e1a1f2cfa305850e1e1cd8599070e0e6c1c18a6d146e289453793dd26d221dc1f28a6a8cdf1b749ba463390ae4dd21c3cbf1174a2edc25086c927ba421c43b887905ea1ca441393fb073657ac31683bb17aa145c1c34599852e3104725457b801e03341f7c8d707de222224fd4310be90fbe1cd828f25c23f14798865b07934e3c97440cd801e03341abd2811d4d03361e4800f019a0d5c8ed839b04820e04a4991ab070638bc9ee89f313fa21dc1f2c6dd0e524dd21abd1bf07ca38bc1c282f914120d5c50343e587362c6c5958b1d0d924f74250887710f2421c394882705ea4fecaf583bb0c5a0e1c28b8b20819b0f2400780cd23b60e6c73691530482524c8b340cda37e0e6c73685752a56062c8a991a907ca03348248b2127c22c8a1f2d049163a375c58f435789420d5a066c6bf073654ec0cf85511c2a0edc1dd816d02f64c8a009cea9033e0dea007c00f0022127c1f7857b00260f940668ad3192e09041a48c76819b069473080cd11de23b458b84f70a2e2bc227bc6ed10ee21e4394882722fd033673082410b3216449e98b67219220cc41a850d0d361b1c3fd87b7065e04a427b932307be03348b78cee8b3339841208d2d0942451c094821119d651cc7318d0887cb04fc10885e528e6337c0c5918c80270fbc24f800f00260e7e1cf82410b3231ac64b851d07c9166612085991bae3312009c49f0af60694007801300222c1464689af136232dc28e86ed10e221dc43788790fea1ca43dc88270c6645fc68d46338022323431488891f3602341868629136608440e392e118920e24754955904c2344c32c869509264cba2bdc3ef093e003c2bd801123a609041c18a810b3316442908b668af70e0c4f643ef802613e418683ee810b189427c81571f36021404e82311d522fdc35a8e75032e44e224fc0112b7e15ec009849f1cc218a4319915510e208449708389294a1484a1091948af7127c00980110c5218cc10892e107124d84a52449f893e0fba2bcc00717ee112a24fc013061a4554438882d001e13e42bc8383093e28ec8e189da8af3004c14f800f061a13e42bc94f122aa21e44138011070628dc52f855f0e0d15e68aa8871105a00442bc838326ee09049e985b914760fb4524457980220e0c9bb8a450022147451b87c10b310416416810488c7090484c43658d9230aa007c00f00222fd45e080131bae2f442bc857508c6) (q (ReplayFast.packedGroup 6 0x7640ed900d20023d847979351074e3a7a34cc19b0ee9186eab58a3a8b27092c126939a89632acc1c189ea87a31a7c8d142898d6a39b41b78896800b2fec144800507a20e6c34c43d1971a00149708bfb04220a22014c02901b2068c827400597f6001414442a78c4a0a5c92d8e8d18820a9c244861104b3435c8d1400584220f445c68005060a0eea002c3d11a4a2e3400280d503260de41bd86b109620a5c25286710e1e2e341e8819306f60a5c12c90b706f21adc6278d2905fa407484283371e9e07f498b90af0abe3402002c3d1171a164c30d8d210c4a4c0414b86b50009186e2c9861b1a520f446928e911a022e4c0cd86b714a1164e30d83d104b2313c5fd8317171a26fc81380c50b26348485186b10d824b745c88d0119ca0a1425f8f972a52164440a8d111002393c509461b87a22e3421a8e8d1d0a3484680843919211586367855f194d0f466928b8d04b2313c1c48397073634a436783d11a22186c6908561137209ac445461b8c560a5c50443d1873634a41cb8389171a096462789bf0b5e0f443128297000a1acc35a86a70d5a16b41be818b161618b430d89af010a066c0cb87c9113e3404aee916d19792c2e2c6839b1a52096462786cf07122fec3818887105a212458543d19a4a0e6c6948259189e1b3c1c48bfb1a4226e4443882d07a11e6e4dc888b0e523d94ada879b08d126be1448bfa87a3470c585425986ce09620dfc1bf294109669a28395276226bc9f8811d268a4ec41e882af072a0d74585821102c6057c12c93ef264639ea5c6cbfb07022e325ecd61f0be12e6636986cb18b92e262e183f6970b28b40968c2896ff0e0c5384b7794e20e0c5f947818f0237e25b7c56328ea24aa5b6c5432a912da6728818e943f1d041c08da087fb13841fe4975897e287a29dc5270ae1138e08e8016897b324464c91e519390a664ba8b2c84cf08546f0411d872a099cafc853b016b0d9c27b91b50b3e4d1414c829b063e2de4afc92a5072a0edc1dc831103da06fc08e84bd270e02d4271825894f329e4ae744f7a68a0a64afc8367072a13da24bc3950dc2125c1b3826721c529e65b495cd14f22cb224bd34505320c7c5bc92a5033e125c2238b6d01b113de1db8b6d0625125e5b795fd0d52125cafc83690df6188c27b4b6fa54a067c370831f0b4a2de435c86f5255e437c5b6c21527e1125e24b95f916da57f429dc36909ef09440078b66892f1bdcafc8b6d2bfa13dc952853d0a761be41ca831f0b3e4d5c24b953527452db61ca8267072a0d9c12c4b69960657345c24b6799fa50ca36dd15510e22104409855f08725294a0b930d07121a740c5932706f5193625f856925150da636d83690c9a44fa4fcc02717b11f0622f90a285770da415d4725846a003a22fc0270b310d162f7811a844f188414b830d11ae2eec5f78da50f5a01541139103068a2fdca324451a26e37dc215841f1be5112e07c929e87eb0934810433f867e0d9c5ac85ef02360d74959945e867f2d642f7811b0bd2117c0458627067e0fd42e185bd0e4a456c8ef826308a2552422580c501aa12248c78f4b239a01643d4811b0c4e1a541d989f91b66380c01e81a902d22f9419b87c093f322440d489f88e4b1cdc5ac85ef0236189c896857b061a4b843098cb90877467434a43f58c4e1c940918b590bde046c1e6833f1eb60fd42ab91b4867f17bc08d85e90c4e1af421d87250b3e048ca27833f01aa42fc371961c887716f45b38b690062068c0608f4916da10ec1174b6d8c4e2b1c14b868b05892da62bc845096cf456c195946b08952d96126824b22f9290e521922096c34cf46344b599fda2d625afc62716b617148ac92a10d292d6e916922f0d292d661178ff90a6a46d25aaca3125c12d460798f48969317a422f4b418a4a51fc2b8474b80ce020c238874a8553086415482772bed13fe94084fe95132a249b08cde967f0e6c1188598967b0e0c5164b2ba2721ad40034b278b224314a228814963f0fa49fd94090b712bd65a0838117592b5e929935c869721c4437881321820d2a564c5db27112a269b093068f032a243c08ac904ee37fc27e8dc6959337cc27e8dc48f031e0413e827b1e412a2654484fd1e46394c6e4465f8cbe2cc255bc94b1512106c7094a95a10251c2088ce7303460442549c0c325092a3e77c84f2951337fc7e041ad9b3e06b42108ed495033ab46d1841d1d5529ce03080671c3d29ae7808db7083a3bfa430c8611f9529462a99078949f0e0c284474d891e1d32524c6130ced291e9c68d9c83130a4c0c440199476155409f80188e4f126c39341ad835a3d640d68e811dad22464489022948b0ec451845098abe1422520c62b049a0fd44bb489191221084213908c947718ac2d1824b0b8928ce3598f4d1df128c68c991a2945314544ff4a038ac6280a50fc55b24f127e64fc89f70ad2281250ec6230c2d284e6728cbd2b023242505c017054928262cf800494071b34a6f94fb290927be2b189d58b0a4b9c8f249b394e62fd40968cb6935f46ec1ae4989872a096612c86e121c526060968ae092eb2d8c0968a0292e709047cf495190ae1a1e343858a886310c47c3423fa2623e5411f8b22869b3c4457142db8c7a0d349a6909e857f4cdc31b8f33057e20ac41682db2182215c8f2867d0cfe159c96049439dba26220a1c5550286) (ReplayFast.packedGroup 6 0x3e69268e9c8087016c77981b10085038e245840f004202440719009253203e2098d0e90ae103e6801809121b211ea071c48b0959012e42890090262012c509405180b63bcc08480f88097012c02d8ef300a23a748768851008606c47c180a382f2373a028c057012202849d683cd07f2393c3e5404b80b60c6474e82910096014405181ff2005028e07181a500a20f4c24280a31ec20a2c80681e500b63bcc085900b248e1d4c3b48b6880a3402c802829100b6106c801805102664022148c43506590a2e18c8e9d20160a2c80182911e1e1cc2148c28b20060c6474e900b0522012c39842918516400c243805b1de6028c7b0810b06323a7480580910142069492387530ed211ac7c181c90522113c293818f03c210a4797815f1bf511ae02d8ef32016028c7b0810b248e1d5c3b642919ae61002145c3191d3a02446b993ad27d21004ad240a381464024099900a81c70c6474e843511c20cb2051c3191d3a02446b9847d08de14f405181a50142355401084010899028e237854501220c6474e80a320160a2ca6688e1257a038c6fd428b88de14f402d932301220c6474e847d20163bcc819828b0142355495e8f490042400c007844d09aa48a4526428b88de024418c8e9d0146403423e900b011610d40de81991f06077c235844d065a17ec165804b1e1e45f414f8291042e2f2c7fa828b1df61fc2235c3cd07a611aa237c47d2016513c86a846b8c3e400a051c08b0a8607e45b694e9004216ac05192330cca465a18cd00b063243b402d846f2006014402d8ef3036e010a196d00b200e0c666fd885108564022071c4292005010e18c805b1de6038c0848f2f02163d840218dcf0796104c8159350863326fc02141ff879a1d0c86a4133883e04c6876900481c7038c3a0804281c7010c80480e300b63bcc02081311bf607fc80393710e7e373c3ab83cb0266133c20985250bd60fda0ffc13121da373a098c50d00860f7c804805b1de605e47c181671e5e0cb4802846b0262401c045900901c61604806848700f23d8424d806300b63bcc0208091012621fc90082cb03fe4002098c46b00c6038c020807d08ae0f140498db90e7e1cec3ab87610e361f3409890bb063210fc28185070b364fb2196c04302f23e0c80492990b024032021d00900b63bcc02080912006109c0218dfb0e7e1d5c212900b0e56463c098832d1f611cae02d8ef302121caa3a0d00b2012024421587409617057c7974a1f82f23e0a509c419200526fe048929e89c30f2c29284e100de1ae244fcf2f113e26be048925d28e24b3244fc05b1de604240d8804121761d7c87a8755143e04c2428c47d012212b23b6c05b1de61db491147f185ce03ac7fb4051879a014442840eb81d608223e4c42520151dd620f900a8e8b10ac8054741a53e37ea399d00f05a63fda30fc41b200917fe33c86930d123fdc80782d323310f6624780d88417024492e940c80b70f640b9805b200602442ff820b28190f6602d900320161d04398420ba4ba402202dc09100b6187c80283d90416402a1ecc17307b2149430f83f71b9e17bc25540f18bee17d434980f08417108c105461f87b2016c92a43d987b2402430f873320151d0604896388e670244212842b200637ec02d90d88c3f13ac80183d9201217fe0b9847b884e37ea1ecc09107b2400c92e846f02e65032237d00507f7106c80543d989da35cc1dfd2590955082e86c8dfa821b37ec0308ff700fa02bc30f900f1f620d8c08640f982c63cba078c5c306c502460489009018a03c48058425083e400c95f900481e303e456480f9018a403c07892bf200503c6078900d01224024213847b1bf503c6048900908de03e406d929921da400c8038427010611546fd817901f603c40b38f831fee3a7479783bf05a6018c0ed919a81f3024480480db1b9e401407d80f101f2019c23584191fee3a747c1900300fa082c39e83d9201e0b4c39943d981f63fdc0338091201211ac07c8f8301e23a7403e820b0e76495c80087cd235e1cf402883fb0bfe40341ec900711e2149c4d543d981f63fdc07c8f8301e23a7403e92572002036c6b983d91fea0b34399c74903b61cae0b38f2e8bff0244804847b81f216047c143d98c260dbc1ec85d328a10fee0489009018a115c80383cd112611341fd8ff50bf6170c9a98fb0841701441df8457200e0f3410583f909d63bca1dfc93102e63bca19cc72b0e81082e1fd83390b863ec2048c0910207403c34484aa812303f4105940d08f64034105900302063fdc16980fd1bf6018407b8e9d007204047c180c5018249bc2078e8b21da3a7c2e383bf0a4e401c37e847508b221fc21e8f610fde1fc404887cf0e8a17fc32582f9255111ee0808f8303be03dc74e80fd1bf611ec06d81031fee0b4c105900300c250343ba90cd21da401c953829f22b51cc62148dfa81231ccc39e87310416400c0818ff705a603f46fd806101ee3a7401c807d02023e0c06d87c924ae1d1c80081db1e5e227c22c9007299206940488896913f0254151889786e63fd23e4c47908ea4014a1f9006841703f46fd88b5200a082c34fc4232015082e45a900508f2040c7fb82d301fa37ec03080f71d3a01f40808f8301b61a7c3a4873d0eea01742e183fb04160a7c6d08ef309d62e223bac07d1bf600e41b191648d3f04047c181df03ba))) (q (ReplayFast.packedGroup 6 0x301a0d3d3810ae9064608e8052831f18c4a7e413584c20102086c02b0112006c04582570c4a1872081c69124a103e662d8c510c5e315a022c04523dd03c686c801d009a03a6b4b818281cb0274162406b9c5201ac4cd841d214a1bfc85340e38a424d6206ece2704f640ea057c5530d31028e13986dd288d025e54e809187022aca028c62b058d012e1de92f90771011e3628b98808b18dc3188b0680872b8c28f8c2a80830104023900880830104801804508f501060228dfb008222d4804874500820f2c028840f112a2df40218f8302c60104245900d008a37ec45a900901d2403c23385c700b63bcc01d80610096401c0418f2f03d2025c0488ff70cf60b4c337916520020d8c1b99286812f07a40228dfb01d2403c030804b200e020c7fa940b05b251043a487cf0fd656743238569093a1102048d00f0082122c8068f2f03d201146fd80e90b8e016c779803b00c2010c7c1804b200e020c1d8900105be19bc33c849d2a6a23ac14f88d11d3901460239009008202bc80783cb008a37ec0218f830096401c6b98b7d081e177c2ea848b0856403480584e100a217ac29191eb02c6015c7978e9d03d24db408682df07624002023c0e5008101164df9003008a40243e48043143d01160218f8302f245640218f831616402c8018091231e3ec407c805b1de6042403184d50096401c1e1804700863e0c0418459012e0fc405187210e321c74391875f0eb2539c09a900d04820112051c04b200e0f0c22c805b1de61354023809707e204240218f83047608e409a87530eb61d7439194e70bfe48c4806409780b63bcc084806309aa012c80383c3008e010c7c180830faa1f443e987230eba1c5c3ac94e7026a403411b80458bfe48c2020c0431f0601040b180451bf61a7c802404580863e0c0af8041a00a010c7c18f2f01ba010427e81792015010606e80a300b63bcc79781090096401c80283c508e2019c0218f830106038c3af87eb0e7a23c421f85fb008a40342948f6101e206940de8e9d0082024c07080970e323fdc14f8217050e54bc7fa40f180863e0c0f681e900b63bcc084804b200e11c404181792016106c20f900320124a8495e81ff1fee269474e4045a00a012c80383c508e23cbc05180f1081a038c3af87eb087e165c2fd88f10a4e1d943e3873d0b8e010c7c1809103e601144cc8ff5020604cc800818f1ec253440d1418f8c5a012c803852b246a1b4c19991f68267123c3859046820706940818e0d1ec1040e0d280431f06016c7798087037a3dcc74e8ff7008203840494045a00a012c80383c508e23cbc05180f1081a038c3af87eb087e165c2fd88f10eca1f1c06e805b1de6042403380830122403ca05863f0b9218bc31e918f1f62011438c8217043a040c7b081e10a5621943dd80431f06024409983891e860bac1ca833b09020a741cd92e918b504ce1c8900082070dcc80081e70721038e0259007200a3cbc05183c508e2037402d8ef30212019c041809105fe1f74af9900d1ec240048c78fb1008a038c21f87ed0e36086c44b40e38122021c796804b01c503c602d8ef30212012c80383c508e202443eb87db0fd643d421f82ff0fba57cc8068f612002021c79680e386e6502a06ec0e300b63bcc6fd803b01463cbc084804b200e40141e2847100ce010c7c180831b9e06448078133201a07a417f925f0ebe1d9c10b87eb0fbe10fc20685fb281618fc8c480e701ba3fdc74e82b12a5d038e0518f2f0096401c802847100863e0c282900d03e6373c205923121ca26f433c85270dfa064407888f1201e0c8c3f740a3a00a028c801940d00863e0c0bc83fa81473cbc0519009200a02440718e9d020637eca38900d03d2063c07092a11fed063e0218f83020637ec0bc900b09fa016c77981090096401c23880670106024477b91890ec24a840788ff7095e3a8c241900e8207037402d8ef30212012c8038471010602442559471135e40340f480f12311038e79780a32012010c7c18d73257a07241df40a38096401c80280431f06024422b84551d3a400c02b885b275a207c0d28f61014603a46fd81790ee9028e0f0805b1de6042480280431f06012c80380a30ebe1d843b5874b031e0b2c294900d03e63cc4247900f05a60b647fb82b11fe9028e0f0849300b63bcc80280431f063bdc27e80a32015010e02180e30b024022072c09124b9038e07180e50415038e071924d1d3a059c44f40e38096401c07290030086016c77980912016040c7b0808701c607d420d900508fe2a4c06c41038216069c29492471b7622c2078c6930d121cca072c20300b603948ac817e81cb012c803804308e6077c041805b1de635cc8ac8dfb007603940f28f6103ea22d408190050a4e0f1495981ff22ca1d2c2ad87d9081a171c07884ab24b217bc97f4103a2b237ec0f28f6101ca01840259007008611cc0ef8083116a4014081840b05161d3c2b187cf095619e4344864b201d040e8ac81e51ec20a2c0259007078a45646fd80e500c2010c23981df01061d2c3a487510fb21fac40d840d088615ac31e8102851707d40ffc08701220b2c06c8483201e0b7c16c8897200107966fd80e500b63bcc0f2804b200e010c0ef852924fe22c20f2c05b1de606940d892bd1d39038e02d82030305010e80680e303ca010c07c8dce83cb4034099c09128e1) (q (ReplayFast.packedGroup 6 0x616720814717ae04b40788a54828f0614720913f028e0b5c19983c5025203a21e2ce4102521bcc357913f030a051c16b833309e62df425591d7066f4a8422583bc86670f2c56a42d7830a04a4720913f06660efc020826105ae03a426a81a685af061489f8e41077e010413090e122020b5a199c2d7028e061489f8e41077e0104130838315490b5e720913f077e0ccc0788147030a1bcc09486c1008209844ee89d72646276c2cd80e9034d051e16b812d028e0cce0c290e1055603c44f642d7828e43840c28ab505570984720913f0789051e26781850de61ab4720913f028e0aac55382d70bde2f541f58bd527520984199862d0c7a15d4310861907ee42dc80a42d7830a051c1558aa704c22f6c26786f30d5e390487086bb2c364ea486e89d50ab23e2c16b8b21070a4c5c50642d7a27e12ac30d827120350aae09681470a36061489f82ab01e2277c52982610bde010452c82d71d8d0aae720913f030603c44ef418384c209040208d751fa503c689f82112b524bd41de80fb01e1051e2b1850f0972061437981290d82390489f81470556142c1c4880d10464b4c2c34147828e060c10189ff07120cdc8058da7076d061689f8543030a10c4294852b0ae604b451084d5145515ce2958573086244fc4c745298ae610c40948e41227e308c0968529144d15ce21881290de61abc720913f022615cc37986af025244fc9918113086206142a186c123da166c26a8c0c8b3718dc2508a4f221d10c689f8543030a2eac89f8e41174e13545d041858de604a43608e41227e17bc0c28ba1174e2a845d2840b01d210c45cf41858252166c074c5ef0de61abc27995af227e06140f7815f01d1166e2f7913f0b3630847208c23183a1e44605459b8bde44fc09683f70b36288460682110b9e3db22cdc5ef0a8644fc2cd84851821166e28883eb20b510c628883eb086115163c88c1a8a87438489f8baf113a14ae09485298de61ac489f8211077a060c0749351003a2d349ca837c81d344fc07483b88a3f17e42fa864f25ed02fe1c180be898f516427986b7098e2de45b281110e5e088cb1844fb89f62dcc1c28a5d0a27156c53444fb8a120e1490d44f79b6a36c413e827b1dc9138e06588cb0e9909de13b8df089c3126c4ed44d58a2a070a1e8c59f1cbe282430883d0895f1be4642448fa7a615d2230c50f12490d1e1f4893485773fb400b41c3894a27ba0d3cab12296069c24782ba834f0aec55888e9034e2b0418f86df07020eac54d41a7962a0aec0d38ab106620e0454d8053001e0e6c58093152c3e0c2c1c981c306f50aee58b82bb068e2c5458081a702522ac48aa88710e4a053a1a3c1a7068e04fc56f4347962e069c094836d26722bb215dcab1120e2c5c0d381291562009c58782bb15820c5c3678347046a4c3c3d78811004e2c3c3158acf1d7e4a4c57b957715bd0d1e0138b0f0c562b3c0088b150bd63afc9498b0915ee2b7c2cb855f097610e494542bb959e57f41b48af70db62c520d3c2bb229e069c7b38b14834f0d1c15d914f00a6069c58043478576453c56784af15da135472a95dd15ee1acc262855b0af22c3c9e8881510e60d1c23044d58576453c2578e4f09aa017412a8223268913560078460895f138c8a7449783fa060494f8f5309e50aee55882bb162a2b7c1c189e91912125c56086ed10e2204cafe92a509ee2bdc0c58b0f2ae22b3a24bcadf05762c546448aed0d921bac43887ff2b022b3a247d26913d20e6cad442bb9562452c56f8aed05762c5c2428ace857723a415d8aed15be146c108836d159e4c0c1f3958110061f943fc843300e247fc77e43fd8d924ef21f8d62507e103ae0ee80ea879f0f3c1fe448587ce2412240c6c7285911f608e8e9a88f70404a384477a3524d7a239c0bf180911be9b985f6860f144c183446b8b4a1832230c3691629117e186888911ae49349dc44598b864aec444445784c21102221cd75216e235a220c06d0f4e010220fd591105e21648ea440d8b2254b21fdc13500090fe686593d087e307244fc43d7a3de01146a643cb84c20f1602083bf9b4e16ea0c2c9030a460db40c286af09e50ec631b94e2869712744e283e928321192196c63116dd09965f4832d17b9033613280cd0e250d261208af8865b0cb45df433b8cb63dd42b78e888667175c9989466865b4f442ba43238482561218cd5ab22c60b0a047d3a7011e57d217fc02b003649da175c5c30cea2d9216cd22f206d0a2e145915b25190b2e5c28bac85234e7c0bd87a885174a3486983d70b890a1e2d085c484af307c7ea424387320eea018c01d00620cac435423b800a102c5774239a9be53ec27d423796722a84545824315790876ad38b05170e08f45fa421b94f235aa10bc6fb0d560dda105c6310f3507fe86f93f283eb19244de41e78a8a42fa0f2c39b08bd02fe05f8bcd177a147423b86ec83c34b5ca0241958336065452841c98b3e001c125824d2c4e11248be41bd851e0e5c1bd41b589760d2a05fc0bf001e08d40da8bf10242524c5fc84970aea0d245ed41b5977a148405f81bd0dda21e441387070ab221c43fa84b50936285c0da8461086a22148b0829724d906f671780bf817e2fc40d3c5552526587c3118632817f2f6c5de83e90a2e37ac43c882710ee1f9443887f5105a1b1c5de80bf034e2fe43de87070f3a) (ReplayFast.packedGroup 6 0x2c1211bc5ef02061bcc07886ad0d623904870940104522c920b5c5ef04a2044c89f816b055608da0b5c5ef0206044c72090e1227e0aac61782751891040e37980fb01e217bc08980e90d821ab43588e4121c244fc0b594010452094412b8381048243840818b35168609d620585630a2a3f9c9378ff084af0e0416d831904ae1e44546416b822643840b5827506332bc43c88ad284eb05ac379811301e21b041c0827504ae0b6e1c189de84eb2a445018a9882d744fc8708e4101d2044c07d80f1020605ac2a28c3882d705ac5018183870628820b5cc330f223052081c241062e09840c18041291605ac80b40fb82263904870913f020603ec2f7833716fa03c4ad781ef2c6613b4b17825104ea1a3c3488621077e11441b1821d051b2b9c5018afe84eb03ec89f83370bde56bc0f780f12c6613b49284125985e31245018c4481f70cdc7208b7d01f504561e581a6820703e489f8103022a0f0407c8103227e04544a690e118b616bc08986f30d5a1ac472081a7048208a416d8c52822b040c2d786f30d82438489f8337022a01b418686290632049456b8362824b2aec12b8ac2822b390489f90e1066e040c089858f0b5e0f7c12882370b6a20ac86083bf022a0d8c1db8abb132e2b0a08ad13f02060cdc7208b7d0b5e094411b869308a1040e07483df07020c5c089858f0b5e03e437986c10d621abc870838322e6519c415883521821ee43db930f046a09040818389067a045409295a72c1e4bfcb174125950a00348fe41158712044c37986c10d5a1ac472090e10e061c1431e8501022a23fc548822915d5045689f92a10229040e07c81a7076e01b408192ff23b503e6092833701f1049672080f916fa19e407dc4ab23ad03e608980e90de61abc870913f01f6049461c80f91892163c56188491066201499a8c2b09de155444e40f981f6438489f8125187219e40898e4108161454831938922be03e4839412582261354089863701f61bcc36086af1c82438489f8125183a13bc4b885550b363032092c679181a12741f3905f20b21844092414789aa044a07dd13f1c82044c33c83cb01f617ca0a0c4f3028e050486d41959c0a37f42148423202105ae2098415006609d20a3c4f302d60ef207dc11301d21bcc3568e4121c206540a3922f01f6005409190d924260f5c0268f08828f43847208113032a03a40a389850779065677a8faf2712457c81c83d720be1094837414782460ef41eb866d20be3c24839842902d6389a089d0e11c8203a40a381950bde0a340898ce30ac6145478290711d3e49bcb1c8ef48227438472080e90226051c0ca85ef051a1bcc36086ad0d621294199843108d233848af81231dea4934917838117762daa218c38906ee0edc1dc82e101fe0c4c1c98014866712948708e4101d2051c0ca85ef051a082c28a8b6f071218b48358e9729ad0a366738d270a2a12948358f051f5e434477a420b8a2a24ba0cac1130702065437986c11c8243845868a9715d2095c0d3856311ba44fc55f86ad0d6208a4583936b04164d345ba42578ac6239c0368203071228a20cac1130de61b0435686b11c82438489f8195128a30c46288c431676158c120822918964f4cadb882b189a43044cb806c845348a41138bf724664924980419582260a3412080e9261e1ecc41893d30f6a20140a78887028e1bcc35886af1c8243841999335032a2e3c6918cbf239613cc4b88228832b044c146824101d2053c443930f0f6a20143d9883127a60ccc99a81471c821bcc8d9892b071210c41288b5d032a095a218c11304824f4c074814f10ae1bcc720806d076e0bd42188d1f1c122502218c6b126010cce08986f30d6239048708ce716d633849148333226a3af41e2c55305ad0cce1c49300851b044c0a380e90de61abc72090e119b2344c2b1828d20e243ac4b8933919650a36a0d8cb323964e820cac97121d5051e0898e41028e06542f78251051a2e045b58a97048214547e9428d8702044a0cac14702261bcc3578e4121c20e0c1c089fd17162dac5c781950a2a158c25284ab0ae242aa0a3c337028e0a3419983ff227e051410892f486670a340a38337227e485c0f7428d828e0cdc89f8e41077e0f7c87085ef0b860a34199910503dd0cce19985711d7a016a199cebf0c010a360d384a515b5051e72080e921c2051c146961e80b7016c7ea82791c490a362a884ed0ae23af47834147866e39040a385f284172c340d38b0704162bf20a3d13f2c5e56bc27681ee8227051c72090e117fa158c5dc811317da17bc5fc85150936061649791a525b1044e0a385151c82051c8708bfd02262f247b3856326ca06142a89550830b051c8708e4117fa158c0898bc9227e2e9c37986af09de58bc91483df051a2fe20a3ce4117ad044e7208bd701d23904870933917f903a60a38e4101d2044c5e4818521c22ff42428bb8822703a40a38e4121c20ccc0788112866703a41998e41028e03c44f34333830a051c720812d01e2121451c411394f604b465f40e9825203a40a38e4121c204a437986af264613c437c84f302261ab41998bfd17c62ee45fc94a70aea3b7c5fb936486671bcc357812909e21be427993230226051c3568e4121c20e0c53d8a3914c229dca538a7507023b7c5fb89fc830b051c37981290d5e39045eb81851946044c16bc38314a9))))) (q (q (q (ReplayFast.packedGroup 6 0x26a40c889c2814f1af443887f500aa020c03e8217055a189c37d80a7061a0444067801107e208bc0d094692bd62d440bd85211d85068608883f100aa004431381a11e9246142f4904283431af431386fb07e208bc0d08354845f14d411741a18c4e0c34162805500221af4372807b06ea06842c985e90dc5044602a830d0dca15fa067c8711026033c03f8083124214cc25f891a819f1fd4041807d07064bf445140a78222167c02a86e5061e1af431386fb00fe01f404080a704ce033c19f82750a7a39e219fc26700aa1b9418780a70d7a189c37d86132b5617a45a4841106e614f419f441180fe01f473e92151d05099e02a86e5061e029c2cf86270c2e49b41aa86550ca60dcc34582670775044608880550dca0c3c31384110862004487f82af25da0eec06b82ed087510c6313808300fa020475285e926a91046067914882230154372830f0d7a189c37d8fed2a56015400891df16b20cac6e0837504464a2429b8110861f0aec08d42ad810601f497e8960842f02d402a81e580220e549a282af274506e643880550822014c156830f0372085c0f28440842f0a7c707807b134e0e6c59f82970b320dec0e28216837321c402a80530fea020c03e81b925be25621ebc8ab0706249a0dcc8710fea06e49798916837306e41568871061e1fd4041807d07ae009c21843d78c5a21dc39483830cfa127445143d1852e0f420dcc1b9055a21c4187844a83730ab4438830f10ee20f42c6859f0b3a25240dc83d72b1a238a225c8710fea020c03e92df24662572187c05500a621040418081136a1824aa3830f0d3a06e43168de7136224f431586bd102601fc041853313420e0c81488ba855b0ab443887f525e623da156c38100aa014c438892711821e8402a82ad084b08d4008441190e2210420892eb1026109408e95fd1b851096438841110824bac08e892c882321c4212841110e20474220c7f5010601f4218d2df12b91046420881300aa01ec03f808301022ffc208830f037218b46e8893d0702244418f9345072a0a4c9ab8a3312f60e0c96488bb29322682212c841023a269c208830f1ba626c2156c07d01020ab2208c0550106020493543d98ab642d425f86d10816145464343d78c6e18bc4e543c1a59225b219bc4c906310cd65fb82138c4a0a5c3c7405580aa084c19b839b126e0e0c45b8381066a243219bc0550426274419b898c866b01541098211010601fc4ce833512f24b2440b87f900fa4b844b292df13990cde02a8213066e020c03f899d066a25e49648815101a200428791070a6210640fb433780aa084c4ce855b13190cd602a8213126e06ec9498383116d084e03d836d04263b04074852312d625f44d0848512a9084e07485230a1a01fc041821312d20cdc888421380f60db4074852304263b0440988210a1a01fc19a897b0c8a446a19ac55b097e03a42918213102a2034400850d066a450c0dc43358bd64c84ac08958842701fc04192c9216a25a202ac21300aa1aec19a81bb24a240a41e088bb1146121445343c18aa615444524335837657941c18334866f0f9c4a94335927a246448b84851235015602a89c7066a22dc2a9821300fe020c00b819b037a38dc19b89cd29423a1c3558d651382121c2bb433793a20cdc4b24055926e0cd445b807b25b6066c1c0890d052e021489c887500aa3d8a1cec19b0aa601ec03f808300fa020437d8f850d56358c6b28d4f090e05ac44980f501ee1a5219bc08300fa02047054213a0fe0e6c2a08335116e066c5ca92dd262e41dc1bd870f1332084c309909a866b0e0c49b40c99cc217e2044c089011603240658ed884ab0a3412a402b8d9e11a200dc01b00550a568e882c8851b00cc14a402b8056589414642958c4a16b414a8274866718a41868b54863317448be42e1a49e0952155c30d0bf10a3637c8255258509d630c87990c39095e00e805d252257740d1423d9ab61bea0f9c1f307b108de489895f19e108a62b1851282d73aa41bc4147ab56369c16141418da21b5455f40e986da03a2092c241047a2d2a08ad0b712ce1042089c38116d5040e3d3937c81f70e2419a40f9912a4a3497440f18592013c42e40e9a27e390408980e901e203ec5d040f181f217bc07481130de61ab43588e4121c2040c55a80f1022a4762081c10301f217bc07481130de61ab43588e4121c244fc0788563022a0efc28a812504c213d2092d01f24de3bb208ad3e30452280c2ba410381f217bc07481131c82438489f8baf17ea102c13085a908822cba07cc0f901d2044c870913f02062e8426a8bae820703a407c81130de61b043588e41227e040c31b8115123a04941c4837706f20ee48d083b7050a42dc170818b26a2586c10a82f501b2391434193a910ae215442090c11eaa551c3808bd30aea15641ce41258c6e1c0c4458729071a2eca08ac103028e03e2081c0e901f2044c72090e1227e2f7c0818ab504c2102c28a881d0aea457c7a390188207044c07490e117be2fd43c88bc081f70f2c55340f981d2044c720913f022a2eaa074c1131c8244fc07c8103022a03ec07c913f0206309c61a90e118b603a499c40fb820603ec07c86f30d5e43844b8857101520504255812502d610a42128e4882d7424c2158e38824b25c483a41038bde044c72090e1227e040c11b812504ae115c0b54257851a) (q (ReplayFast.packedGroup 6 0x11b60028bd700a642f4438882d15d209049e9811d19c111a607489830de23b02077c0ef08da0f0222bc841218245c21f9cba104c22f5a075c1dd05a203ac3be80ba84772b845778ad1298e08ec50a428787e60a1a1a0d3cd06810e861d78180829b189c949814d0bde17a4769801116cd053631386bd1b5a189c7f683a11f1a115c32d8b910d62053222bcfed0c4e0e847c6839b11790e8606980d7074219749a04451888222820c4c1891465110605a86e107df0d9c23e41898496062205ac6e10b3a07f494086bd063e00441258ccd01690f9629292e28033170c00c43a3894a16120fec24d0021046635e8118814741fc0fe85e9014507f61f785f6814718ac9618ea70c56425c96186b10d561adc05183a307ca0dbca9081fd077608540f941fd8bd61ad4315801507ca42741ba83270d62548435b86ab212e028c1d1866924ea4b0c37d88eb16520c2c7d180ad03fa110422584ed09ce125a225d63321f511060eb862b053e06940e69293002205d4aa580b31c8e3b1494a8fa887cb18ac35a80150d6e1aac84b80a3074619a493a85eb25861bec35882c300a22ca41858fa325763a240fe9293039643ea1d1d2c30d6a1ac438785e70e1a0dbc1d1848b07c9015602a925e88770154b0b42bf80aa0afa218c05522fd0f1e02a83c6883f0154337441180aa4602203c055080d0fd602a871e87bb01548c443db80aa1d4205dc05501750f5e02a8748879301543a343c180aa1d3a1d9c0550e350c0602a8300873b01548b44355a0b2170c7e8433fa8de147a184c4a51f39051e6ba814685e30c3439b82471eea0f2401442efab1e0012171c2ef05c60ed211cc26104710b9e1f4880e859708442f240f1a49a03c215acbe307062982156c2610de2010214cd07f037d099e29180e8848f3f14a344221987633cc09a8af28403208442b858904061a0417a946883db1b7c18f83aa81070e6c0418e6f054d06fe0df8afb03da343c3768871105a080467d8beb04824f4c0c88d08840307b468781bf0dda267c5f5838314d2046c686839f190502d61b380b5268a0e54479898883db03a42918cb119ae07b457d85eb17d625cc67d41ed9a0607b467d8cd70f22320a0f6c1ed0bde34320f6c4a50cf2340c66b840b103a34248af84ab037e42843789060837f0684687851919ad068628680e8822f1acc73b40ff87a60f6c2f340cd852a300a04bc6790375017636e808f01fe033415386dd011e025c8ba86df0d5e06fc2b687130912153c9a888db271e03140d085510df2023c07f80cd0dae06e404b86ad00ba0eec08b929f0dae48bc4bb41178302045c60088fa80bb05dc1d9803d0df2216c164805d0b8621720dfc1a10df203fc04780cd0dba54ec0df83bb14620854106889a837f0c14185867101b215bc38940cdaa761a9435793150aa641dc18284011f4615b406641b981fe068404781b9001e1b7435686b10d5e0de4980837707ea14f429b828f0e2619c446d85c307b906e604781b8834303fc04786d70dba2f6207fc08f01fe1ac45c98e2e81ff03fc29081a10dba1ac48cf92dd06ee2e0c3d141a1801e094435286230df61b0435883790a7a233431693970f0d04564dd9481022a2eb420f8b2c822b0e0440e8b7081ff1b5c96e8b66811f025ca9d808f07760c4408a87131eea03fc0b4819f040103fe04792e10d4a0eeca9d81150e260bc42a986d701fe2d9a08ac56d0ade3c7a07fc08f25c2003c07f927304a103fe04783bb06221a94970800f04a20cac3138b592052114c07f918f030103fe36f86af26a24d6a047c6b1011e0de2052c9811565023e36f86d7012e085410686dd2a763dd4389816d02f64c8c10883b302ee1a9429b91b529420944052800f000a29e408a81a109ee0b2c13082991f763a3c0478a42812f54ec35783b9076e03fc04b81bf03760c245ac81ed0e26153c32d8de0837f1b7436f83bf00820ee41db80ff0dae06fc108822100da06e2110c0a504a2003c0028a7904c2414c74941ed8ada3cf20dfc0970d622e4c36f86d7037e1b7c02991e8837f2cf45d64097837e025c1db85590e260b9c1dc80ff2a760c4c32d9178812f1b5c0df8247012e1b7436f86d7077e010412383b9040606fc0f6822104c22bd2123c3b904061b7436f81bf1c9a07b2110c6d70dba0014110870917c5088636e86d7000a1c24a6141ed877e07b45b5821787022f5a0f6c04103da2a441c08aa683db098459a8381174106fe03681bb8dae18120dcc6d71ff906869a390531d31044684b88c501b1033e387833b0cd617da014d53b0051029e5418a7f0c622a1a041c39b167e0a5c725925b01360dec0fc866481030a5c330407fa56e20e441e88411116470203ec11b143501ee1f8824680ab015485e8871108206e405380cf0222210403d92eb00aa014cafe8191125901ee03d807f010601f40408927070622ac2a9819b03761bec6a78f85073a1aac6b28d63090e4b6c5c986071d520ad47cd411190e2204c02a807f010604440d081bf00a60f044c941bf810601f408e9345254a0e5447282af04a236943d683bb229207b46ab81bf034506864388813108201540d08221042e014a110c07f0102264c4d38959218a1a749e74217822208d4420882d25d6123c1c092a5121236947d38789044106863109293023a015402983d68223003c02a40cf80aa) (ReplayFast.packedGroup 6 0x363413c82a086771af435f8d92863b1aec35f8421084e10ac18e85251b290c7635d86bf2be214946c7430f853e1aec35f86bd07ee003c53c93291ad90916122936285e31af435d95fe85db228453c421b8d7a1aec128821a85d7003c53c4205840a29f20f0c49b07ce0ab426e88030ffe1fe441081e0855b126c0d981b7280a4c242324147828e0ab216bc21111cd0a762e383ca8523009c1e8422ba1da218c2d2822a8427084c2d28bf6845b08a4067836d196908a6047837e831b0e9c18f818d0f8107ce1928e34811f033c04741bb80fe51a208ac07f2a65023e36b808f179e1b5c5ee86dd000a1c9c5df408f812e06ec36b808f198e1b5c01a8fe0811f1b5c36e8005022a1b7c36086b1011e069c62c8ced062e12e40f98d2b0b2e20ec43286a310861eec402912509b20e2479c837725ba0a1468593cf193107ce36b89cf0106545a047c1bb0dbe1b5c01a8fed002e2cf40dd80351fda005c0dd81f30736023a0f9c6d70dba001408a94cf1e3a0c5c1c18a670ab6486416b8597086a4ab453f41bb8dae06ec47d86d703e60e0c8d38a7083e71b5ca6d41bb837607cc36b8ae115de0c5c08a8ad10dae1b74002858f0d820c720f9c6d70dba00144bf94cf25ba3b2425c8f1c83771b5c36e80050b1e045436f8c29186e160c60c41158dae552a088c8f516c101fe83f8229019e0e6c7e2953b0422085475381bb022200140f995210e1e18b44cc8f7506f62e4425885f100fe587c08a41f3873601740ddc39b2a7608541088fc5045207cc3588b9121fa219c0d180d9005e4e3c14e822d037507ce1cd953b2a421c3c1d481f284531e3483f85f504524e5c3b842299fda17da0f4c4e70a49033e0f48229006a033c36e8eb2819f07a411480350736033ca909083209642041dd81f906f60e4c00842898aea467c4058b1a84770424203422983d208a400b878d0dca0c3c2fb422983d208a41cd870f2a421af406786e50f4a43f4a9582890f1a17da114c1e90476188c7f686df0dca08a211dc1e90022033c3588b9110ce4bb2117d5250e2108b67ba92e8817f02fc53741e9a56256fc0dcc39b22a504ce2b7819f24c9033e06788a1019e0e6ca9d81b92a4215bc2b6870f1f460eec10a833b022217ca067c1e90d7a04cc372839b2a761bec0dc87110ade14dc3b980ce83d33fb409986e503d208a67a385f70dba197a0f4d6250dca1ce422085f68267170400841138452142452e40b183d20f7203fc37106ea396201ac1c702264ba403f824d026628ec10b8345006a4f1431586bd0df602c403692e102f605b411641238a42146c65740b1816200d410b83450c561af437d811325d201fc2de8133147617a42f793c506de155c519928280ff044c97481330926085c1a285ef0bd200d431586bd1112048c2e280f70d661ad437d88b30142155c0078649003a13cc00281a30a1a06bc023837907121cd461f8af900fe341a099c217068a170c95e88888227044c2e188890d12085c1a285e90c5611649259042822704cc3158217068a00d49e286bd1476044c0be8171249a222412686fb045b2a3c2ab4113826618ac1868217016217a408982ed0d124ec401a822d091a0a5c33b422d861a19e414f8e03273e36f4148806502d237a416792e117ca0dcc4d58c7311223b8c18041338c560c3410b80b10bd2044c344834500da239c1b9836f165608b49da848d08b21ea44c28127a49a2222089c2ed19722922058c035042e0c34315829f11ae0b1492685e9088617bc1a285c31e922d54522918501b6134c82183890d2a49b43d5862d0cf236f47018de511220b3c03289b703be0c04861855d037d00d675f862b0d7a1bec10b830d006a4f7c2bd81130bd20fc482140359d7e18ac09380b111ce17a401a813311121acc42d85c481630d9c05883af024e18ac75f94f106da00d42f488890266493435984cb0b8a5a5c2254035824e4f14126824b006a17a4099c21701620dcc315830d0266153c65c8613208d04ce1f88132824f0fc410b86bd25d21924186862b030e53c42f78525024e17a475f86fb0162071c11783730dc6153c35995b316be04640c04127a5d217bc2f480b10c563afca788217075e040423d8eef06e60e542a786e30a4a1acc2658b5f023207ba058c06d06ce01b41b68ebf066656ac970806d29e2085c18693c52a96149439b845902c208340bb816d0bd21b8c05892e91f5e3bbc09382eb001e37e411d42eb8d7a0bac2c940b18bd23afc19992e101624e2401e4217a78a085c1cd808f0e1e1cdc19d42d794ce0f6452d4217a34e4f141cd82f082270c349c888d681572ba40558bd708da1aec089821716d610042aa82d682272f5c089846d01562f5c35d840108d233641e2846d0d761004013855688d302ac5eb824108ee31c2055cbd708da11a46738ce1233e11f466c824127a60e0c4168a5510ae31c4ab78ce30c523984aa68ca3199e02ac903447d88da099c6518ce117ae587c638838314aa154c24b447788da2f5c074850d0d760e045b583830802189452a85552052328cac28cce88db11b466c847717ae0e045b5862b07064a4c52a447797ae0014651851d08da33641c08b6b08fa11dc1c18a5518e2004411a91510252009c670821128e6125eabc8cce88fb0e045b58983217a0e0c43b8a550e5231c40e3811d03da338c670956f19cd))) (q (ReplayFast.packedGroup 6 0x17ac1df804104c2382467f40b98172007c63080e70bde31e483f83eb037e31b448f85ed18f5039e63f8049003e255c636836d2b523b041c4820b037d02e600f8f67009102d61b4801e80ef18c42ba4055871e1f1c077401f803e01dc0c880b500aa01dc00f90bd10e220b4024800f046a4f4c6828c7d1cc2041465540b5816a015403b801f00a6012405c8be6816b01dc45f801e80ab19e4426801f8092007c05a805500ee033c0df811b01ce03f45bd811d166e1094090c6c30dd221bc860863910f2209c3dc88770e5221c43d884a50a424c3c91290870f7e162c31d86ff0ac608ec1fe40fd803e01540248077019e046c1c080e780ee14845548b2324e22f9a05ac01f016a015603b80cf037e039c8aa88770e52015401a80fd18fa087ca8a40fd80ee033c0df80e722aa21dc3948055094255bc66885212215039e013804880ab01dc01a8be7009231fc0088235053e033c0df86c322aa21c443c87f5104e393c656851d22a204bc10f8707280a0f9c2b3878508c9007e4b78077019e06fc361805519ee1ba443b8729003e33d4ab78c78803f01dc06781bf132a012431282971b9a0204679801f222e0ec202ac03f132226545798077019e06fc36180490c5252841868e61001e31e465482350a3a1bac43787b901ce33d4a3e8be10f5a4544a728329025604bc0e38c3b262a0e2486194a51e32556443d86410c86159c12e805507ba03c41f1843700ea38ca073c03f044e528200fc5ad0066007c03b80cf037e01240c8829b04be33cc1c4868d19ee188413a40b5802e012203bcbe900ee33e41a48c8100ee33e41f490c7016a342c24e8347163e581c17a808d1776341c31881bb037d02d6640807719f20fa48638be9009218a41868789195e048c24d85b702520844b03808d2c1a073203bd0c70092009c01a8d0b1a0e01dc64084a12a2a2154860920519a901de863862b009200d468581bf25260e6c03f808f02460eec387952105ea18b42ac923c809b18b431b82ee809301241c18899009a2f8401a8be700ee2fa406781bf0d861ba443b8729016a15d4563862d27f62ed205ac049070622640268be100ee2fa406781bf0d8600d45f386e910de43047c5951880ef18ac1b480e90bd62e8c554814717c501360248383009a2fa4074907f0a1a01dc5f380b5176a129425585711f160fa4156909309d63c5a05ac049070601345f4807720fe2f9c5e28f8b13e901de0248383009a2fa444c838300ee099c5e2404d8b5e013203bc03f0c521bec2d78923044e15d449f8bd2809301dc533836d141e012403b8a67016a297c0738a6113c209042f68a6501fa0e241db82f5068e28d207eca0f00ee299c44c8049016a297c0738a610bda29944f08241144641fc0df86cf2b6a298c31282972b1e18b458f8a3481cf288c4f0836d053902d60748a2313c217ac53086f1053901de0248a2311321b240908a5f006a299403b8a63158e18b451a8f0b0dd101de44c80490242297c01a8a65019e06fc51186c90dd221dc394956f1469012608e836914c6299c02680cf009206fa026c04d141e297c0678191037e298c361859124222782026d0bd10e220b41c18be103221c942474049913242f443790c110e2210418f91c1016a0ad201fc21b009a1434073803f00921bd4926821b05921af435d82ea809b584403b8049007e1bd434a8b5b01fa00fc02486f70d7a1bd492690d90592013411e817d02ee05446b88d59055235a211ec6f500920b2401f86f70d7a36246b5823d1aa605e46b382a983aa580a0a8c03f02fa054210dd601007d01deb028077007e012435e86bb02fa35fc2fa924d2c02171c2ee8d591ae20aa46bc415182e2357203bc03f02a201dc5648d8482a303f40a84131a1764ad449840779b0e1af435f84191b0500feb02803f063a352201fc6bd0d7e00fc18e83f71b1d00fe35f86bd0d764ca4067803f00ee122c37b86a921da04c203bc6bd0d7e0fdc03b86bb0a4900fe35e86bf061e0c7401f83f700ef0d442148d8a807f0bc423f8077063a00fc18796110dee1af435286bf0d52582c344840f0e1a0f4c2a396051b1e478c5448d7907d609ec1a640e7ac0a35c203bc31d00921af435f8d7f07ee086a01fc30f05e258440248d810d7a1aec01f827b0bea35ec2f1833b1b2d00fe0248d810d12366c16986792c16364401f80e700ed0cee35e86bf083a0fdc6c8430f8d761afc187831d8d761afc292430faa963522178d6052c22012437a86950d761afc56482f10a4a3522178c6bb0d7e14946cc421d8bb617d210dc0491a7a10a46be421995c20fb4568404980921af435d868b0bf1012635e86bb0bea0c7418786bd0d4e1a9435d86bf0dea0bc42fc830d04a2086c2f38b31080643b419d8d4b1a8e34e469d8d4508ea29e403282dd0432033c5ab821d1a9234fc361816902f605d44278d351a6e34cc1e18049021203b40ed841086771af412886bb254249341a2421b8d7a1aec2fc830d05e2178c19d88d911420d9c10d433b8d7a0c7435f8d471a8610646a0431d85e20cec87686bd0d761afc2fc85f5061a21f4128831d07ee0d161a282eb1aa10d1618786bd0d761afc5a28b5316962d3c2408b4686771af435f82f106760fdca58433b85e21af435f84212c690c3e35e829f04a20c3a18ec6bd0d7617d435f831d1ade0cec2f195f11aee) (q (ReplayFast.packedGroup 6 0x9041f480eb00e217e43498fbf07ee139c054407184f603ac12083e9036a01d403085af00e23f2c7d986f10bea17e42e385dd0cf205d40bd81691fc63bac7bc8f2705a611e40ed8109080e0f0421d85030a0e1f3c18b88530c8d01c617a80eb00e216bc92981910bea1bc40d48362832306b407581878b5e0fdc27380a90bf103ae0da842300ea0184038824107d216e441987e703221fec24985af030e06fc6fc8fc71fa6494c907876f1fe640fc7ed847903c2171c0d685f90cf2107c7f8847b1efe07740758f51060107862d781e0836b01c412083e90b7220cc3f38191092616bc7ee8fcd085a494c28681bf1f820c840da81e18bea0dac13841bf8d2603a42fc41b58b8e494c7e6807500c201c417a83210bba1dbc7f58fd9035a17e433c9153083e07d47f441ad8bda12aa0c8c49308063ebc45a842f1c36178c0c88fbe83532a4c137419184f63eca0c3cdf11fba108c7ef417d832a37e41908ab71296106c13b4163898a169c07e41518bda02aa01fc03f09fd053601f90f2828f00fc7164139807e0b52091c03f2051044e01f895a820b00fca4140fd807e0d4a034c03f00d1039e01f928e81c300fca5040cb807e511a062c03f07a902a601f925880df00fc35c402f836a007a00cc01900fa01bc917804f0092093c9e0802f02e205f42e18a8e805f26149df401980fa01bc0278019005e00cc111822521b2030406280a9019e4e142268e9f110902a603e82230092168c019862328de09d403e8031044a1b94261803f0ba617da037c07d0092170c01884ab00920064067806f0e2a1ba443c88270196587c2a880e1007a13a405440e1807e154400f86e5006217dc38a86e910f2209c4378809218221c43d884c5003201f411a840308de43cc290831501c20cbc094838328b2044c0d781f71442295cac38a58805308541068ea9005103862398f8b0745032e037915b00f901be01f80310dca033c255804901ce006403e87150dd221e441380fd01c2092c08280a90826103c0658a33151e01bc87940a98ae200f44a188910a1a044c10380a8820b04e44d190f105fe103c7d587a881fb00fc26189711caa0d048778175044a1b8c87987a881c300c407040e7803201f40188049049a4a4406780e1854a007c29086671c5d006602481eb009201f400b8211235a0062061c0cf22aa0d9437440bd807e1bea03ec011009100c602485e900921b940188035017a033c08d81f1290e1b9c43b883d018615d48cf91bf00fa0e14795828880fb046c03e92b7140d030e8ec81f1019e521c3738877107a0e042688383140a27f495b89f08063012405e8011171200fc02486e5017a033c08d86271cae01242f480110b3e02f4067803522b63c3401886e50236114c29280c3007e1b9402485e9017a033c3718525002200d48ad8f0d02364e7c02790d9223a473406086b724da079c1be40c3867e23348e68447009e00f4324919d263102f602486270dca039c0a6811b0bd202f42cf801122b63c3406194391096473411282750dc64482061c03f23be170c8ad859f0bd205343138e5504ea473402780c3007a1ea40bd86fb0dc615c426f88912c3a06b408940c38d12098c46640bd8a42012407380110b86456c05e918f01860abc87f92ed020a0eec1db8a9302f600f2061c03f0092189c07386e5029a046c2f480112bca1bec2e1832b22b602f48c780e106f60e5c06140e1803e068c0fc80d50c92105c01e88910abe06ba061c04901ce1b940a6811b0bd2004431395e5225a170c8ad93c9017a463c2de837b248a0e6475494390186131c345869308261ea45a084908187039c0248011279202f406c84670dca053408d832b0c4e57940d185c30bd235d48ad918f23be030c07080fd020b17a4313828b112a1a5207ecef5075e0dea070c67902f6058c0208413030e01947038a811c22231c16682a301c20c02061c03f00921b94073814d0236004419586272bca068c05e918f23be170c8ad93c901fa4e1435b87f70df60eec27981af071201bc44181a9022502f601f804901ce05342f486e50236189c05e80c301820c449da8695020200448ad832b0b864bb4af280fd0a424e1435b87f707761bec2798389035e13ec44140fd8d624e12073c035009102d6057801e8093228402480b50a42033c02991d300a60e0c89e8879104e28dc383856314a502d60248053019e02d40738c4881df066c00f40e7819e42f443c882710e21ffc3d885210dca003c6468235280a4c3c101812901ce51cc05c8cb6816b1b9407381f10169039e3c485f8816b44f443790c1016a56fa05cc615003d012602995bf019e2fd48aa886f218221c43ff85210092284405c830d0c5209a400f94f1178e07845db40b9819e2fd48aa88710ffe21bc8608b25009314840678bf50092005c05ac03f061a18a41349029003d012601f8621252640a45e3801f0c2a2eda00fc0b9003e03a42868049016a099cad48c9f0712126c1c38298816b02d40738ae50172121414c801e816b02e400f80b5185a121414c40e781ce03bc00f80b506da0a742f580aa81df039c05c83e7099e007c1fb836d01de007c05a836d0bda0a7405540e781720f9c267801f009202d4ac0880304220db439483bd05ea039c1fb80ef061a17b412883bf044208fc7e540ef817212ac24d905881cf02e400f80b50bde) (ReplayFast.packedGroup 6 0xd423980bf0a3a1bb4438887710f21ffc39488270aca24ec5d786c90f7e129491295130932162c31a82fb03be0f6c1e4881b0eee08241038307130e15aa05fc00100a61b9401a8473001e033c00880bb17a2030c318826b10ed02ee2908575070600d455786e910f2209c43787b910ee1ca443887ff00fa08d405d915102520ca405f87bf094a4894a89858b05a6567c17d81df04121ddc1e4959b128d02fe01a8a7d00aa464464940bb80fa08d46608cc502423092029c053002e1e8a029c0530176455443b87290aca18ca05dc0cf14150026000800900cb00d4759405589764d0c00f40098022033c007801700a6521c8cf87a31c5e00242e693d880a70044018402fa7f655bcacb402384060ef2008c1e5000100263178e188003228400080cf0022014c305400180220004029819c800301240e3915510de430443b87290d860a7c0088053001e012419880230c72546482695151372159c17d82f7000222a402a4001a2aa21dc3ca805307060e3c3e187c50f0602ec03280610002002412482808047004402980be802355cc024400f8022033c54f8023001e009c00880cf2245008e0088023019e2c4a011c02f003242f443b8729001e01c401a81a70022008c0678b0c805f003c01a81a70022033c0178ab511da14741c186ed073e2b4a022d297003d00be00880cf15c50046008856301da003c01783f1006a069c29084a5031e2baa008c00f01da00bc1f8915510de430401a81a700221bf47a09519008a2b740388018805f003c07686c3003e157c01a87bf034d004600780ed0c56147489e80110b3e0fc401740118022003c28e913d10f2209c43b872901da00d40d3813111be10c456641318d86147489e886f218203b40078035034e18e443b8729053e55bca8c951513724134464856709520b441ce4011801e004428e913d10ee1ca407683830262230c551801f039200d42ba956f034d04c628e913d10f2209c43888130ffe2112076c1610a3a44f4438886f10f21ffc40990c1104e04c400f855f238a44acab1902d21ce490c99288830ec6078c23a845505be03b446480ba8263003c00891c7026247220b0c00f0022471c0b689d70262058400f41318aa6066c098416da38e058400f86510dfa0064261831f001a47620b0c521227a21e4413800f0abe199c8739509034e1384a4d8ac4801f0584029800f019e2c12007c16d00a644f443c882702e2007c2a9819b02ea220c2c3838904060dec0e891cf001d05d62b18ae682e305b489e8879104e21bc860887110261ffc0298acb11aa157c8739243264a220c47e84950946077416f81a701761d8c8958e6115b105b6029851715cd0586029917a8263074c922410f8c6e4fec9fc405380a6211c0e388be8217048c00f41098a8e007a083d609143103aeb078a1a815b316462a94a7183102a611a800f00f25854120821880f301e45f98b7f01d602a400b81070c5202b2083c0a9148d03ae0758b76815349044d6839b015204cc02ec07f00ba51a2054c0a9135a020c68a839b1a322fcc00f838314e207b46458c4709422c0c77880050dba47ec38785590c5a080440993a48153085c920407997e62dfc92080950aa626b4108810703364c5c5ca81bd1c6e17942438ea901b201e412382450151041e2618245012a150405440ad9a3a02b46458123003e291c3c490ad196903ae5818bf3135a047462394db010a1894057829704aa0a346e6809d01ca46f40408231075a0fea056c56319b902a668c8c8b094234740578d15065a337202ecfa300ba08ba04ac629024501e60cd81fb06f501c6940831f03124d5a02bc0eb07be118c3c99159048216bc038805702ca3f5c34480ad0be617741b1407183b602a47924057848216bc03883df08c621c485e91591bde22d47e684231fa601e402b8e9300ea01cc53980eb012a3c9409883811dd2220427583ff08e20f347e74095848245646f788b51f9a108c7e9807502ba3ba449881b10671015e02b92bd079e0fdc8e58c7480f309048ac8def116a3f342118fd300ea01cc53980eb00e216bc204840500f23c940ae8ee9012a02a41eb873d0eaa24c474992bd09820fda054c1df03ba07647ea8fc91eba021c0549350812b45646f788b51f9a108c7e9815d1dd201d4539810b1eba021c9a8809503be07747ea8fc901530d647948362812b0f5c39e89311d264af425592ff015101e68ac88b514e609047e683df03b61414283850307ae3f543f5873d02c2041c18d8109021e214c1c08ee91eba10fc04a84eb2c66070403c8eae82c30fd420883170b2a4bea075c5af01d6058429183f682cb0b4c16e827e82c303a4075c0eb048245646ee88b51ef6108c0c38f7e81d716bc2fc86890d2617d41ef846310e242f43c9824100e203ac0b081e9015105862fa85f90d123f4c0b6816126460fda0b0d0e5100e26dc7f840eb916a456407584231f9a05b4286954b2646439440389b71fd103ae28682811bde096c0b0878118e901c612083e90b7220d43cb807105060a0416788330fce124c219842f0ff616bc07585f50bf21a3c344816507ee579428a8493003e433cac5887d0a4233a20b2cfcb1be23f8c0b8816508f23bac0bb8f271ef213f411d40eb84820fa42dc88330fce124c03881a1086501c612081b5084601c40758e1702d31a4c25540eb8b5e)))) (q (q (ReplayFast.packedGroup 6 0x1e435a85a5260200141c48f33041103863128089052e036e5fb801081a307dc0cd40b1832204842b1892b240a079c31693f300190176099839b00b9025604a91a70576025610b8fed073654ac08a807f28d21a2c34880bd0e1e1c4c29b86b103f213949d5407d9f221bc47d2406b83e2058201ec32711dd000e001803d09260c3498a8029006a076c04a801f00f24f142fa806b04260032035d42b10661fec402958b2b2a06a201ec30d0c5200d401483f7006200f2001c031005200d4186862907ee000c01ec5250079000e01a85f5037200a401a81db00f207f4006942b10661f9c344849307ee00c4186800325c201b4199821508f605ec1b3925d2a9656ac0358433208a05b2001c689006a17d40148629017a155c1868003234651c477783952b560dcc2a786af0992045a001c389005200d40ed807903fa0034a1588350f6e1e5c4198805105620dc3dc90c107ee0c3431480db01ee04041628889052a0e541428373046a4ae43f492cb000611d403e80650312063c03480c3261e56b40b283170d9e44d409580b1067900c601a86290062049a01ec695043a00f2014c1c729e20c3401a86290052034434a85f50cae176c07089ab01e20e640ee889109ce068a068c029071253c400f830d006a18a424981fd032a03841cc80f101a203dc0808889052a369495c81eb02b205f40c040d1861a00d431494f10f1200a40fe819501c203c400680d1072e0e642498389003e4f14256925d2346120c2fa829303d605f40d181630d5e1acc8c341a389da56bc0ac83a103dd058e66d907d02c505f6286817c832b53c401a8a95093d05f639a81ae8053477403692e10f1253c49e2830d006a18a4070807f06660a4c07895ab0bea085401493c302f6171c32c92e928e249740ee817d0f5a369478981a32726336a0bec30d11124aec0ca817d1c521e2c6ea4209819e081e1c180c283fb044c9e28035044d02a603c909f01521fa20fdc20d048507de1c18188820f164414293ce805b00341f4802d003e130c48540018002041a056c001015901e6000807881230004048404d800201320f8c001298107b600084b0814f000405340a5800202920f5c001046d07a60008264800b000400241e7800212f20f2c0011201078e0008b6683c30004b0a40b3800202ca0efc0012081077600089b683b7000499441d980020bf205bc001016d074e000820e83a3000449441c9800224e20e0c001126506fe00088b8836b00044e941b1800233b20d6c00117b906a60008c688343000460c419d80022d4a0cdc001177d06660008c748323000464c418f800227aa0c4c001147d061e0008a8282ef00045d6417580022f3a0b8c001185105b60008b1882c300045b1413180022e5a097c001173504a6000890e82470004698412180023272087c00119e103b60008c5c81c7000466540cf80023022066c00118b1030e0008a86817f000456840bb80022dc205cc001165901f60008a1880ef0004559406f8002296a034c001145901960008a4c80ab0004663400d8002003400f80551a5e01a481e8c95093642b46618ce90a2a183c0c582ca801b15d4000929b00ca02542fc800100ca015469789c9006a34ac64a84a100d2066cafe84db10d206f462a86cf00de28ec00a826d018609342648e3d172a003447c867327321ac488785e705f901be2a9819b1c6e345c19b8f5e80d300043318a7e80cb0004a404055800215d494d800100ca007c00b8c9500d201547278cc3011e54842ac90ac80d3469c00b4065802e154c0cd812300fe0adc0e84055800201e402a80d50c0a412a02ac001002e007c2ba8c9500fe1a6c9498b111986038c19140538002315462c863118b9013e0008c0900ee11ca024c199003d003e261801e8003033c0004009ab5609c43d3955a8003002437285f5000200241ad40018002003c00480648003012408e80008063493491780cc8033294c0968ca0801f0004007811d0061003e71780cf001e0a9400490bd10ee1ca41c0838313fa0e344f9400f854a002485e88770e52043c9b240098012003c02440139eae16943d68579052e001c5fb862500222fbc0f9853d0179004618580131f45003e18f845100021694370806f17ee001c8128007052e0412004c4410002002400785db158d003e2f4807d001212ac2e1801900021b9429283e505b249345dd4009800201f48ad832b0b8617a42d28009001e51bc2ed85d924da12ac00c86e52c4a041435b80690a4a00f2007c00100fa473402785e90b86390c00c86e507c900262f480010c4601f400c86e522b6170c2d293e504ea473402783e4800300040048441003202fc00780cf0002004402980bb0172455443b87290aca0152061c55310d21de45b24055801e033c000801100a602fc05c8383017601f411a81fd006a14848aa886f218221c43d886c30186305c6338a3d062e4c3c108812928e6015400f8865205a17f492140c3a2aa21e441388710fea1ec414f849b096a1c1c87381df0ab2007c71e8a2b14964c3c09783e7294502e61c180bb00fa08d401a80c317524c445428cc90dd245444388c9b02521ffc10894730171030e1c186e526661294a8990bd05f60bdc43b886f10f21ca43dc8827093216142c581df04121dfc3bb87c707920e4403183fd129d02fe00780cf0002004402980bb0dca) (q (ReplayFast.packedGroup 6 0x58400b80f70216044c3118131033a02dc03c83ed01764874ad694ed0ffe10d4410957f0265003e01380170252003c0138e61002e047405b8555013e084409f8f0f039e02ec9a8818103161434307400f81de003c0a1855501de00cc0f9813b2ae900de013806a806b4e0c0448016806703ec086812a805b00b404a85f6805b009c3c68016804f00b401380950bf100b6001802700f200dc0068591006a03dc077802d254a244c01e8389006604cc0958559096e1adc9db837d050a3d94022831700a500ce01e8389006a03bc07b81bd1c6e4a9401b800d005a10d40459399254653cc7548005020a121c01980490d5e1acc18c94630bcd00f601b800d006a03dc077802d2a760de435b812b003e00cc21a8559298a001201bc0b5006b00d401e8297165644e41bd808b006d00f6001800d008e00d4016803d254a033201ec1910872009c03c8591007a1a8418a941706f220641c4888d1f59011e0168035008e003401380790b22529c0cc94a70cf212fc36680b1110e21044328ddb2bbd011e33c80350c4a0a5c89c808906f600de35a8334806b000c0c5802d004e01e401a8045006e00342c8800d015a0c5c01e94a70c62234c0cc403d832210e406381b0806f00d4016855f0326062c3128297006e3a3492d84350c5a4c3440c888d0e02011c0028dcd00bd00de0018035005a157c1c48625032e064c043802700f202140418335046a001443686b308d63ccc443805903be426201ac02700f200dc01a8817107e4d1408e8106806b00dc0c5802d006a04740064037805a157c001818b033202c48db912e806b10e4986402d800600dc07b802d024200d40da802700f238dc040800d021e00cc007936701c500ce07b81bd1c6e0204952812b003e4e649519583090e00cc2d39305035500de0168121004e01e401b800d0b2210e495280ed008a0c5c0bb810f03d642e201bc02d006a0a5c041837a805b00d4013819301de00b414b85a50c4a017c5fb861d013639443d68156805b03bc0c58121004e01e40068037005a043a01bc12101c607940b240358242013c07b80ef000a009c03c8003024603fc01e800d03b200d401b843502fa0792027c04f001a000c01ec02700f2048431280050b1e06d409180ff007a215c41685b12526079201ec297007a189433e8e090c5a0bd40728ee6809f04840138439000600d62fd8079000a163c09180ff03b2180a013c1b91c9e00d4027802700fe003405985f70dc2028c04783e700a901fe03f9573004e00d4027800d013a02fc0d081210abe08e204ec09d024605b477880ec813b10e42af94c480ff013c0138035000a55cc03f80b3013903fe25081228147028c0c8812102220cb40cc40a383a610e4ac587f310220654296855f01c653b4087409d8496003425582111c76170c02a808f07ce027202ac0e300aa15840b8409d88723e048478159091203fa03fc005009e009c00680350c56258c1ef80b30422023c03f82f505860b241dd809d06de039a047c19103421584090407f8872562c3f987fb1022217c342812322520742027c62b2526023ca90862b004e4a4c1cd81bb00fe023ca9d822f1f46013c0d180a2837303dcb0f413381de03dc09941af840a29d20d1c39903f2090c157837a833f0e042394107820e0032052c0a5031d03d600181e280970ef405e80f5057a012a0cad0b50361063603c8241005e0bb20bec00f025505ee28a8b6e82ef157c2ad810e82cb12ec59341638a4e13320acc527089d007e2a4801e8267152c00f412b8a9a007a093c54f003d045e0cf801e821b112400f4105888a007a080c56f003d03ee264801e81ef154c00f40db8aa2007a063c6cd0c9902362e18ad681073d5c1094071812a020a02cc05904ad017e7ab81fe80bb08b465b404f96f20eaa022c02f009e1b74977802f012a11cc0cd808d001a01142068078809f00bc04a847303361284046800d008a01e42c881c9000a4de402e801e808b00bc02280050dba4bbc0178045000a1b740cd808d012a11cc0e484a100fe0e6ca909469045e15647d182010266204c0f44045833601dc0178045011e0254239808d001a18bc2cb804f069e05da027c5c7012a0632022c02f012a11cc046800d0c5e165c0d68975008900be06d819b0cf200bc03c808d009e017a017c0cf033600d4239802f011a013c07b817700e205d40d680c72b0103de3678473033612748878563035900be0cd862b0cf20a440068077000a165c0678637069e00bc0bb885708ae2152078c563221d038604a811a811b023406dc00308e502360e4867901b604740418177019e01dc04680d18cf2001407d82a6811b189414b86790392020c067804d023a05dc367808d003e1694003843501a2221c38085690359036e0e4808d003e19e43128297053e070401380791b9a020c0428081019e08d42af80050d2e0afa068c6790392034404180ce81a3204c046801f222606b2057c92b0359017e24e80cf27f6215c3fa83e90966003458f82350b5e0aac02f40118c4a0a5c27c8bf7010a00443cf933a80bf47fc02f408d81c2055c31292c3015e13e414b80db01a202341f880790b4a0d2c00240e181e202bc07040f18cf20fc4078810d010503c614b86b51721038607886250cf2022414b9233000e112407091a3243e02643088f630bb20412078c23507e2) (ReplayFast.packedGroup 6 0xa45d9849b06da03a42f785eb09560fcc781804102de040a014c001001e03a42868029173e2e7499a849b07ce200c418802f0bd600845d3402f8002003c5cf8b9d07ce126c1b683f7174a4164a3384ab0bda2e9a014c00106da003c07486d500520fdc0168eff02ba05cc79b8e1d006605bc0a28f8f005e416425586491526433404a85ed11ce41544de827308a6141402d4033800200b41b6800f07ee387410883bd1f1e00bc0b49058805f000400780e90a1a126c21085812bc22ec2016c00f05ce377a014c00106da003c07485ef0bd60c242558f0302ba05bc0b98f3b1f263884031814900e600a40d281030e5a01043bd827904ba09841aa83b307c22f22014c00101d205cc1b6800f028a1804209803c804f003c6f6401f97aa2fb45fa907b1229006e00080e90a1a239c036820307124cb200ac5630309004e00084a501d214341f5931d002320844a8400f84ce0002006c4150f51001e29d84190b9600548364005a0be41bc20c90668007000436c80c502c60532000c00d003600bc00f800703d60004001800527e618b4007838300de030c0c484a101e10016002801a800f000c370801107dd00060008029006e000401480548007001c00185f6800b000c017800f07060012003c5f700aa01ac2f840018002009c00380b900ee0be40ba81ad0336144470483e72636215a003c045000302040198027070601940df802d001a001406180010026093403f80070942146c0234013800202040138383001a001401980c3002201a401680a500260342000c081004e0e0c00680050c4a00cc0618297009a06fc33c800109f2055c2af82f5010e0e241a1402d801a02040088033070601a40df80270cf2001406182970c4a0134016830b031e03449f990df0732021c1bd82c70316045c11a8f550f5e4c3a016c081004e0014312803301860a5c026801100d21b3c33c921f09f2021c11a83890af9009e00f80f5001f11cc1c18381001e061a010d10727fa42c2006c00d0037007c0f1400d803600340228383004e06ec182830b073654ec04a8187031201bc04b9521259e08bc2ac862d01b207e4080837b050a0fe200dc62500e2006c05e40078b3e01ec0428006803f00b402440158ab602aa008d28106d2047400a801f1d4e004200fc0150dc20da414f800f25020d5c0008395254a0c7c1b3814b06c2054cae14015853e0da4007811d268a0a3c1498395254a000c940823306ce4ec400a815506be0d740a995c30002036c157805905c2056c6df9226802b0d9c1b48003072a4d14147811d04660764336829f001e4a9494093b102aa0d7402081532b860004157898b076a3c240af80dd014900463709345055e08d4013804505260a141ca92a5063e0034001888f06ce0d840a995c30022093401080788023489c07d803e800b009c00180a7011e030a000c0050732045c1bd8297001a000c06a8eb9050a0114060816b0d6a1ac435b92a5004e0044095801f086a005403c85912596210c1c18829000216ca00ac0150bee4a6429f4011800a0e6408b837b0006004415882b3254a030406a816b064a034c1368297050a011435a86b1004e036c10681ed009e0054045811924ea3764061404f801a01e40c68021a13e0e0c053401183f600160018005060a0a3c161862b0bf10016022800300be1ad40088089011617c4013804500be0c7c01086b500220224001808b00a63d8c35886b70196013c00286f921120b0c04c837501b21d340934005804e000c022805f0d621ad4008831f0112022c35b80cb009e014c002809101b1014e03c800d0d6a1ac435b800305ea3e8c0a3804f0122036c02986310cfe0e0c42b808308c6063a048c1090e9a17c2027d2a327323ada010c05f0d6a00847d18bf7009d0086010805f0d6e011401380890136001406c80a1020a0244160400589f2000c7cc800d0d6a1ac435b809d058203cc1dd83710256007c21a93990ab2531407e8004813b1adc1ba8e9f003d026e37c9089267602841b790b2809f0084001805f008a0c7c044808b001a0c9c35886b7004e3e8c082804f0df2036c99d8053050a18c4054404f8212013c2f8409186ea04aa045c00d000617dc35a80b3002a0f7c18f8045004e171c04580532a2a0e0c42b885910aa217c034818900ca1fd43ff87e32182209cac3802b08ca146c26b93d70ace0e2c06f83c70859022e315828714823d8a02fc003008a009c02980450116017c00680270c620e0c047c06f094a05ea02fc003052e01ec91c830b00be17c2045c0450113009c1034087852e496c746848906f6189404480870116045c05080211ca1022e14b925b1d1a1224312805f04b1021e14b8377064e0dec74680c10132570c042c10d1ec5020e03283ed0311020601981e280ff06a4096818880d7000c01b405581c2078a029c383030d013e06b80cb09c500f682c8e21083a418201bc03d03c500b601e8623001e0244027800f033e003c0168381033500b601e8049005a042c94980370976003c029885710aa204c8608381019e505c9ed80ae80a714bc007404f805a046c01e4049804e005a01ec00f0702032403c800f2aaa06b40f08175220e200c41893ff00ed00ce1c0800f804e003c24d819c801f009c0ce8027005a04bc019800f02c200f4023c55f07ce425201ec027001e4872019c00f004e))) (q (ReplayFast.packedGroup 6 0x1600580050156003414e801f0006060a002c001001a004c074850d000a1294003885f00224cd43ff88210d0d0046000800f0016000c074850d0022070c6b04011822a000c00f800f2315001e000800b022a03a4286800f100a209c99a85850b16158c1018043000e0102002c001001a004c00885ef00160efc00a800100160454001801f01d2143499a84b90ffa202400b8c5b189a00142b19140802f0e0c00c401380020da40008017002217bc0058003077e004c5158019826a29da009c0010006002c00b8013002217bc08a801f01d214342528019015648fc5b78387065a18b41c4925b035d006600b8003022a0a7451084d5145d005e1c1801e802b002c0078cbb053a309a009c01f001a004c09683810016003c5ae829d1665004e0008011022a000c00f80e90a1a004c00a838113ee070c5024015800217bc0018e2e8027002c0019507003d0046008800b000617cc00a80131649005600585f3001e045400182511b4a482c3d68031131603e45358019003626ca008c00b0006007c00782410be6004433c801504a236949058031061a262c77f8e1d04a640d401d830300810056000801f0482004400580e91f962df402b8fcd1fa210846f7817925420ef2008c001001603a41f483eb002200540bc8173249a059c7bb8ee91d260ba4792401587be37bc43084271f5e3f42009c00b08bd0046000800f001617cc08a825104a601041b480430036317a005c0010016005c2f681150006007c0088383150a4ce452c40118002003c00585ed00061782005c003003e003c0058011002647d2008c001001617ac001917a8017007c0058241000208d42f581150006007c2528011104a1ca41c18b250d0a19f407582f50c6213e45364011800212941b480e90a1a162c10183bd07720e6400083890bd60454001801f07062c9445680eb144a0c2c01581ff14d9002e000801f01d2143400584a5002a053c00840158002003c252800b06d217ac001801f01d2143400e87b5100a209c00a85851942158c02e401da61e478200ac00101d2143499a84dd07ce31ba005c00b0002003c2f58003003e005400c80132c25006600f800f0031005600084a501d2143400a4017800217ac2f6800f0006007c00e92ab0002005c00f80e90a1a04b425c8a6f07020fac50084610a7218b49f98a7c803b0454001801f001e33240968a84802f003c00f8a59025a3292005c0010bd6003c08a8003003e26cc009918a8013441c7c483eb13c5001e17182728007084400140058d961b340554003800a12ac00083bd00060ae49178005034a03a400381a7094a38847c98eb100720bcc0048f3a800f0ef4001922f000e3884039807500c20ae47588f9307720b940d2800b0f524164876845b20d2514c564809307860104837873b05ba11d43e683c9004a10f40eb906d0916129a005c08d0005001e001800f17120ef4001922f000d00260ae81cd06d24d42003c0010f52001c93792670bd61eb2003cde3084e008c7c74003802e001400483bd0772000c158804b038a072c0bf811f06f9000e1dc8009002e002c09b80050956003c00382c700a24f2c1fb80ef06e21ea400185f2800f0004004800f01d20ee400b800b026e001c00284ab06de0a4c37780e702721ea2005c1d50016073200bc00100120ee40748173249a00840ea800b86e612ba004c3b9077a0b940029157001e08a4007800907ee0ef400288cf2a6a0ee4901801f00161ea401390ed0542116c0928de3084e3f42004c00900020ef400283b905ca0c4c2f5800f220a4ecc0038fef115e08a400b8611143900361b48000801300042f583bd000a54d4467800c800f000400e83b9027a05fc1b49696800b0b5c00085ef001e0fdc2f680952b5208441de83110d221a4c345803506d2005c1cc8009021608ac000853b01d214340208005004e001c03e90610b024192013cf8f20b2008e2c0905c804349349a4401f80020db4074850d003e17bc2f5830909560084013802307ce2ef45dc840b13de41844fd8bc0804700040108027003e17bc255830906da17ac00780e90a1a2f245e6802313de41844fd8bd0804f003c5e183e717650086000836d003e00842f78309095617ac01380e90a1a41641aa8b7d0b7e4184011802917662f6c01687f50ffe11948e281b702162832016c7e110ae10cc13e8e08805300041b6801f0bd617bc255830920b22df4830802300ce009c074850d220e102c40187ff17f22ee4394882127ae06cc2184023801e49ea00fc00106da003c1fb802d0052007c18484ab20b1007e000802d001e0fdc1b68095003e2ec45e18bd10936158c82c81f520b9007e00085ed012a00b400783f701d2143400f800106da03a4286802f1766126ca6990591042162c3498022805f000404a836d01d2143425c91070a72200c2ba883127fe00bc5e0801b163900be310910710061fe424d858320b211742c68689261500a6000802d001e03a42868aa3154e2a945559107100620c401485ed074a2ab2014c001001e2a941b68013034d009e000836d01d21434007802915462a9c55293350ffe4ce455a80950dae39940d3402180022a8c24d8027001e2a9455380e90a1a17ac0108aac805300041b48001001e0db4074850d00522f0c5d9849b07ce13744018831005e0fdc5ea905928ce0544255402f8002) (q (ReplayFast.packedGroup 2 0xc00f80e90a1a001c0048f890bde4c0c4f689e513de069a003c001000e1b54002800b022a000c00f80e90a1a1ff4404838313da27942b1840b25a9001e0008007000a002c08a8003003e03a4286800f001a2ae45618abf13b205042b1840b22323e22004c001003e03a42868008800f000400283691575) (ReplayFast.packedGroup 0 0x836d0006007c00282db000a003c001801f23ea0004002800b022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39442 : (runProg 6 (evenMask 217) (s39442,get4 s39442 0) p39442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h48 h64 h76 h84 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7588 u28 28),(R u1 Z3 1)⟩,⟨Z754,Z4934,Z754,Z754⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5413 u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2738,Z6812,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,Z7787,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z5053,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5730 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6927,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u32 32),(R Z5180 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2202,Z5830,Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7130 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4603 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5298,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u48 Z2463 48),Z6522,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,Z7629,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4957 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z5467,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2800 126),(R Z6843 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4059 u90 90),Z7823,(R Z295 u102 102)⟩,⟨Z1077,(R (R Z5073 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u48 Z2044 48),(R Z5755 u107 107),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2947 57),Z6966,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5199 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u36 Z2259 36) 48),Z5864,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨Z3325,Z7202,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z644 93),Z4647,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u96 Z1588 96),(R (R Z5318 u90 90) u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2541 121),Z6716,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z7463,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,Z7705,(R u1 Z40 1)⟩,⟨Z879,(R Z5011 u102 102),Z879,Z879⟩,⟨Z1895,Z5487,Z1895,Z1895⟩,⟨Z2839,Z6865,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4127 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5099 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2097 57),Z5783,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z7019,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),(R Z4334 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨Z2334,Z5998,Z2334,Z2334⟩,⟨Z3376,Z7265,Z3376,Z3376⟩⟩,⟨⟨Z683,Z4707,Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R Z5372 u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),Z6747,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3603,Z7515,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R Z7749 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z5031,Z926,Z926⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5709 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,Z6892,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R Z4174 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z5807 u107 107),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7077,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4543 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,Z5274,Z1390,Z1390⟩,⟨(R u48 Z2406 48),Z6206,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3425,(R Z7322 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4913 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1714 36),(R Z5391 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2648 116),Z6782,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3653,Z7543,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R Z7592 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R (R Z4941 u90 90) u102 102),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u36 Z1770 36),(R Z5417 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6821,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,Z7798,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5057 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),(R Z5740 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2910 116),Z6938,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),(R Z5184 u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2210,Z5834,Z2210,Z2210⟩,⟨Z3256,(R Z7136 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u76 Z598 76),(R Z4610 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,Z5303,Z1553,Z1553⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6554 u28 28),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3500,Z7427,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7647 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4962,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),Z5471,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),Z6848,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4097,Z7834,(R u7 Z302 7)⟩,⟨Z1088,(R (R Z5080 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u48 Z2050 48),Z5762,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2952 121),Z6985,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4295 u90 90),Z440,Z440⟩,⟨(R u30 Z1294 30),(R Z5204 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2310,Z5868,Z2310,Z2310⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨Z654,Z4683,Z654,Z654⟩,⟨(R u93 Z1594 93),(R Z5323 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2548 121),Z6726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z7479,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,Z7714,(R u1 Z45 1)⟩,⟨Z889,Z5017,Z889,Z889⟩,⟨Z1914,Z5498,Z1914,Z1914⟩,⟨Z2849,Z6875,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4145 u84 84) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R (R Z5140 u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7030,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,Z4355,Z509,Z509⟩,⟨Z1373,(R Z5260 u102 102),Z1373,Z1373⟩,⟨(R Z2344 u125 125),Z6014,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7274,Z3384,Z3384⟩⟩,⟨⟨Z693,Z4716,Z693,Z693⟩,⟨Z1680,(R Z5377 u90 90),Z1680,Z1680⟩,⟨Z2630,Z6753,Z2630,Z2630⟩,⟨Z3612,(R Z7522 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R Z7754 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5035,Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z5715 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z6896,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4180 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z5812 u107 107),Z2175,Z2175⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7085 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4555 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1427 96),(R Z5279 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2413,Z6334,Z2413,Z2413⟩,⟨Z3441,(R Z7357 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4918 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1724 36),(R Z5395 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2693 116),Z6788,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3661,Z7549,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7605,(R u1 Z15 1)⟩,⟨(R u96 (R u76 Z796 76) 96),(R Z4946 u90 90),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1814 u100 100),(R Z5458 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2758,(R Z6829 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z268,(R Z3903 u84 84),Z7808,Z268⟩,⟨Z1053,(R (R Z5064 u84 84) u107 107),Z1053,Z1053⟩,⟨Z2024,(R Z5745 u102 102),Z2024,Z2024⟩,⟨(R u116 Z2917 116),Z6947,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4251,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1228 96),(R Z5188 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2244 36),Z5855,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7153,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4625,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5307,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u57 Z2512 57),Z6618,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7446 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7679,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5002 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5476 u107 107),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2827,Z6856,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z309 7),Z4107,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R (R Z5085 u84 84) u90 90),Z1105,Z1105⟩,⟨(R (R Z2080 u102 102) u112 112),Z5767,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2957 121),(R Z6996 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4303 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R Z5211 u102 102),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z5872,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4691,Z663,Z663⟩,⟨(R u96 Z1640 96),(R (R Z5363 u90 90) u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6734,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5021 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z5502,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2853,Z6884,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4154 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R Z5792 u107 107),Z2140,Z2140⟩,⟨(R u57 Z3032 57),Z7057,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4367,Z519,Z519⟩,⟨Z1377,(R Z5265 u102 102),Z1377,Z1377⟩,⟨(R u126 Z2380 126),Z6046,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),Z4731,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5381 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z6759,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3632,(R Z7526 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7763 u28 28),Z141⟩,⟨(R Z967 u84 84),Z5045,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z6910,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),(R Z4191 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z5816 u107 107),Z2185,Z2185⟩,⟨(R u116 Z3117 116),Z7096,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z586 76),Z4571,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1485 93),(R Z5283 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6386,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3447,Z7392,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),Z4922,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1737,(R Z5405 u90 90),Z1737,Z1737⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6798,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3670,Z7561,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7614,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4950 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1819 36),(R Z5462 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2767 u125 125),Z6834,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z285,(R Z4051 u84 84),Z7814,Z285⟩,⟨(R u93 Z1064 93),(R Z5069 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u36 Z2036 36),(R Z5750 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z5192 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2250 36),Z5860,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5311,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u57 Z2524 57),Z6674,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3517,Z7456,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R Z7692 u28 28),(R u1 Z36 1)⟩,⟨Z868,(R Z5007 u102 102),Z868,Z868⟩,⟨Z1879,(R Z5480 u107 107),Z1879,Z1879⟩,⟨Z2833,Z6860,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5092 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z5779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7009,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4308 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1361,Z5216,Z1361,Z1361⟩,⟨Z2326,Z5974,Z2326,Z2326⟩,⟨Z3357,(R Z7250 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z674 u46 46),Z4699,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5368 u90 90) u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6740,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z7496,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7743 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5026 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,Z5506,Z1931,Z1931⟩,⟨Z2857,Z6888,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5802 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7068,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4531 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,Z5269,Z1384,Z1384⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨Z3417,Z7302,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5386 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),Z6772,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3645,Z7532,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3863,Z7771,(R (R Z190 u84 84) u100 100)⟩,⟨Z973,Z5049,Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z5726 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6920,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4213,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,(R Z5170 u84 84),Z1195,Z1195⟩,⟨Z2194,Z5826,Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z7103,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4583,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5288,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6434,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3470,Z7403,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),Z4929,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5409 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6802,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3675,Z7581,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z7589 u28 28),(R u1 Z4 1)⟩,⟨Z758,Z4935,Z758,Z758⟩,⟨Z1765,(R Z5414 u90 90),Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6813,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,Z7788,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5054,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5731 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6931,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),(R Z5181 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4604 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5299,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u48 Z2472 48),(R Z6538 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3491,(R Z7413 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,Z7636,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1827 36),Z5468,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2803 126),(R Z6844 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4079 u102 102),Z7824,(R Z296 u102 102)⟩,⟨Z1079,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1079,Z1079⟩,⟨(R u48 Z2045 48),(R Z5756 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6975,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5200 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),Z5865,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨Z647,Z4674,Z647,Z647⟩,⟨(R u96 Z1589 96),(R Z5319 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2542 121),(R Z6721 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7469,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z7707,(R u1 Z42 1)⟩,⟨Z882,(R Z5012 u107 107),Z882,Z882⟩,⟨Z1897,Z5494,Z1897,Z1897⟩,⟨Z2840,Z6866,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4128 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R Z5101 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z5784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z7023,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,Z4337,Z484,Z484⟩,⟨Z1369,Z5221,Z1369,Z1369⟩,⟨Z2336,Z6002,Z2336,Z2336⟩,⟨Z3378,Z7267,Z3378,Z3378⟩⟩,⟨⟨Z685,Z4711,Z685,Z685⟩,⟨(R u1 Z1666 1),(R (R Z5373 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z6749,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3609,Z7516,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7750 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5032,Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5712 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,Z6893,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z338 7),(R Z4175 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5156 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,(R Z5808 u107 107),Z2167,Z2167⟩,⟨(R Z3069 u107 107),Z7078,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4546 u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1392,Z5275,Z1392,Z1392⟩,⟨(R u48 Z2407 48),Z6246,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,(R Z5392 u90 90),Z1717,Z1717⟩,⟨(R u116 Z2649 116),(R Z6783 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3654,Z7545,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R Z7593 u28 28),(R u1 Z12 1)⟩,⟨(R u96 Z787 96),(R Z4942 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u36 Z1773 36),(R Z5454 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2745 u61 61),Z6822,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,Z7799,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5058 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z5741 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2911 116),Z6939,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4243,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),(R Z5185 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2212,Z5835,Z2212,Z2212⟩,⟨Z3257,Z7145,Z3257,Z3257⟩⟩,⟨⟨Z599,(R Z4614 u107 107),Z599,Z599⟩,⟨Z1571,Z5304,Z1571,Z1571⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6602,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3501,(R Z7434 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,Z7661,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4963,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z5472,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4099,Z7843,(R u7 Z304 7)⟩,⟨(R u30 Z1093 30),(R (R Z5082 u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5764,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2953 121),(R Z6993 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R Z4298 u90 90),Z450,Z450⟩,⟨Z1296,(R Z5205 u90 90),Z1296,Z1296⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z655 30),Z4686,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1595 93),(R Z5324 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2550 121),Z6731,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7482,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,Z7723,(R u65 Z62 65)⟩,⟨Z897,Z5018,Z897,Z897⟩,⟨(R Z1919 u102 102),Z5499,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2850,Z6877,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4146 u84 84) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5142 u84 84) u102 102),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z7031,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4358,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,(R Z5262 u102 102),Z1374,Z1374⟩,⟨(R Z2345 u125 125),Z6026,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7275,Z3385,Z3385⟩⟩,⟨⟨Z696,Z4719,Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z5378 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6754 u28 28),Z2632,Z2632⟩,⟨Z3613,(R Z7523 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R Z7759 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5042,Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z5716 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z6897,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z5813 u107 107),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7087,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4559,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),(R Z5280 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2427,(R Z6362 u28 28),Z2427,Z2427⟩,⟨Z3443,(R Z7359 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1726 36),(R Z5396 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2694 116),Z6789,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3663,Z7551,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,Z7607,(R u1 Z16 1)⟩,⟨(R u96 Z798 96),(R Z4947 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5459 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2761,Z6831,Z2761,Z2761⟩⟩,⟨⟨Z269,Z3915,Z7809,Z269⟩,⟨(R u93 Z1054 93),(R Z5065 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2030,(R Z5747 u102 102),Z2030,Z2030⟩,⟨(R u116 Z2923 116),(R Z6949 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4255 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1231 u84 84),(R Z5189 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2245,Z5856,Z2245,Z2245⟩,⟨(R (R Z3261 u125 125) u128 128),Z7154,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4627,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1578 u32 32),Z5308,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2515 57),Z6634,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3509,(R Z7448 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z7686,(R u65 Z33 65)⟩,⟨Z859,(R (R Z5003 u102 102) u107 107),Z859,Z859⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5477 u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z312 7),Z4111,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1106,(R (R Z5086 u84 84) u90 90),Z1106,Z1106⟩,⟨(R (R Z2081 u100 100) u112 112),Z5774,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u121 Z2961 121),(R Z6998 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4305 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨(R (R Z2320 u46 46) u61 61),Z5958,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩,⟨⟨(R u30 Z664 30),Z4692,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1649 96),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6735,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3568,Z7493,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7737 u28 28),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z5023 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,Z5503,Z1923,Z1923⟩,⟨Z2854,Z6885,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z330 71),(R Z4158 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z5793 u107 107),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7060,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4519 u102 102) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R Z5266 u102 102),Z1378,Z1378⟩,⟨(R u126 Z2384 126),(R Z6062 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩,⟨⟨(R Z703 u94 94),Z4732,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),Z6760,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3637,(R Z7527 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3860,(R Z7765 u28 28),(R u36 Z157 36)⟩,⟨(R Z968 u84 84),Z5046,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5722 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,Z6912,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5166 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z5823,Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z7097 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4575,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1487 93),(R Z5284 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6410 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3449,Z7398,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R Z4926 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6799,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3671,Z7563,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7623,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4951 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1820 36),(R Z5463 u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2769 u125 125),Z6835,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z287,Z4053,Z7818,Z287⟩,⟨(R u93 Z1067 93),(R Z5070 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u48 (R u36 Z2041 36) 48),(R Z5751 u102 102),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u57 Z2941 57),Z6956,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5193 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 (R u36 Z2253 36) 48),Z5861,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨Z3321,(R Z7178 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z635 93),Z4639,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5312,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u57 Z2525 57),Z6706,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3519,Z7457,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨Z873,(R Z5008 u102 102),Z873,Z873⟩,⟨Z1883,Z5482,Z1883,Z1883⟩,⟨Z2834,Z6862,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),Z4119,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,(R (R Z5093 u84 84) u107 107),Z1115,Z1115⟩,⟨(R u57 Z2089 57),Z5780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7011,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R Z4309 u90 90),Z473,Z473⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2328,Z5978,Z2328,Z2328⟩,⟨Z3372,(R Z7252 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5369 u90 90) u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u116 Z2589 116),Z6741,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3574,Z7497,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7744 u28 28),(R u65 Z70 65)⟩,⟨Z917,(R Z5027 u107 107),Z917,Z917⟩,⟨Z1937,Z5507,Z1937,Z1937⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5804 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7069,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4535 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u48 Z2402 48),(R Z6130 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7304,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4910 u84 84) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z5387 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),Z6774,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3647,Z7535,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7772,Z194⟩,⟨Z976,Z5050,Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z5727 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1201,(R Z5171 u84 84),Z1201,Z1201⟩,⟨Z2196,Z5827,Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7106,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4587,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5289,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2453 u107 107),Z6438,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3471,Z7404,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5410 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2719,(R Z6808 u28 28),Z2719,Z2719⟩,⟨Z3677,Z7582,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7590 u28 28),(R u1 Z5 1)⟩,⟨(R u48 Z762 48),Z4936,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u36 Z1767 36),(R Z5415 u90 90),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6814,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7790,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5055,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5738 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6932,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z386,Z4235,Z386,Z386⟩,⟨(R u96 Z1210 96),(R Z5182 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,Z5832,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7133 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4605 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5301,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6542 u28 28),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3495,Z7416,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7644 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),Z5469,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2807 126),(R Z6845 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4083,Z7827,(R Z297 u102 102)⟩,⟨(R u30 Z1081 30),(R (R Z5078 u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z5758 u107 107),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u121 Z2949 121),Z6976,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4289 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5202 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z5866,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3327,(R Z7205 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4675,Z652,Z652⟩,⟨(R u93 Z1591 93),(R Z5321 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2544 121),Z6723,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7470,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,Z7708,(R u1 Z43 1)⟩,⟨Z884,Z5015,Z884,Z884⟩,⟨Z1908,Z5495,Z1908,Z1908⟩,⟨Z2842,Z6868,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),(R Z4129 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R (R Z5138 u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5785,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7027,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4352,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,(R Z5258 u102 102),Z1370,Z1370⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨Z3380,Z7269,Z3380,Z3380⟩⟩,⟨⟨Z687,Z4713,Z687,Z687⟩,⟨(R u1 Z1672 1),(R Z5374 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6750,Z2611,Z2611⟩,⟨Z3610,Z7517,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z7751 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5033,Z940,Z940⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5713 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2865,Z6894,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z339 7),(R Z4176 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5809 u107 107),Z2171,Z2171⟩,⟨Z3071,Z7082,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R Z4547 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1393,Z5276,Z1393,Z1393⟩,⟨(R u48 Z2409 48),Z6270,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,Z7338,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R Z4916 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R Z5393 u90 90),Z1720,Z1720⟩,⟨Z2658,Z6785,Z2658,Z2658⟩,⟨Z3656,Z7547,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R Z7594 u28 28),(R u1 Z13 1)⟩,⟨(R u96 (R u76 Z790 76) 96),(R (R Z4943 u90 90) u107 107),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1791,(R (R Z5455 u102 102) u107 107),Z1791,Z1791⟩,⟨Z2746,Z6823,Z2746,Z2746⟩⟩,⟨⟨Z247,Z3885,Z7800,Z247⟩,⟨(R Z1049 u29 29),(R (R Z5062 u84 84) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),(R Z5742 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z6941,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z395 1),Z4247,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1223 96),(R Z5186 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z5836,Z2242,Z2242⟩,⟨(R (R Z3258 u125 125) u128 128),Z7147,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4615 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨Z2507,Z6610,Z2507,Z2507⟩,⟨Z3503,Z7437,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,Z7668,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5473 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2825,Z6851,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4100,Z7845,(R u7 Z305 7)⟩,⟨(R Z1099 u54 54),(R (R Z5083 u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5765,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2955 121),(R Z6994 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R Z4299 u90 90),Z459,Z459⟩,⟨(R u30 Z1305 30),(R Z5206 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5870,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7216,Z3339,Z3339⟩⟩,⟨⟨Z657,Z4688,Z657,Z657⟩,⟨(R u96 Z1637 96),(R Z5325 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2551 121),Z6732,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7483,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7726,(R u65 Z63 65)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨(R Z1920 u102 102),Z5500,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2851,Z6878,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4147 u84 84) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),(R Z5790 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3030 57),Z7054,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4360,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R Z5263 u102 102),Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z6030,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7283,Z3386,Z3386⟩⟩,⟨⟨(R Z699 u94 94),Z4723,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5379 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6756,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R Z7524 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R Z7760 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z5043,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z343 7),(R Z4185 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5162 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z5814 u107 107),Z2180,Z2180⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7090,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4567,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5281 u107 107),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2441,Z6370,Z2441,Z2441⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z4920 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5403 u90 90),Z1729,Z1729⟩,⟨(R u116 Z2697 116),Z6790,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3665,Z7557,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,Z7608,(R u1 Z17 1)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z4948 u90 90),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5460 u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2764,Z6832,Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z3931 u102 102),Z7811,Z270⟩,⟨Z1056,(R Z5067 u84 84),Z1056,Z1056⟩,⟨(R u48 Z2032 48),(R Z5748 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2928 u128 128),Z6953,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4269 u90 90) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨(R u48 (R u36 Z2247 36) 48),Z5858,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R Z3263 u125 125),Z7163,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z629,Z4628,Z629,Z629⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5309,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u57 Z2516 57),Z6638,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3512,(R Z7450 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R Z7689 u28 28),(R u65 Z34 65)⟩,⟨Z864,(R Z5004 u102 102),Z864,Z864⟩,⟨Z1871,(R Z5478 u107 107),Z1871,Z1871⟩,⟨Z2829,Z6858,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5087 u84 84) u90 90),Z1108,Z1108⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5777,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4306 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1355,(R Z5213 u107 107),Z1355,Z1355⟩,⟨Z2323,Z5962,Z2323,Z2323⟩,⟨Z3353,Z7243,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z666 30),Z4695,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5365 u90 90) u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6737,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R Z7741 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5024 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,Z5504,Z1925,Z1925⟩,⟨Z2855,Z6886,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z331 71),(R Z4165 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5794 u107 107),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7061,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4523 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R Z5267 u102 102),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z6074,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z7299,Z3413,Z3413⟩⟩,⟨⟨(R Z704 u94 94),(R Z4904 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z6761,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3639,(R Z7528 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,(R Z7767 u28 28),(R u36 Z160 36)⟩,⟨Z969,Z5047,Z969,Z969⟩,⟨(R u7 Z1993 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,Z6918,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),(R Z4209 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5167 u84 84),Z1182,Z1182⟩,⟨Z2187,Z5824,Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z7099,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4579,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1490 93),Z5286,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6422,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3452,Z7400,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5407 u90 90),Z1758,Z1758⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6800,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3672,(R Z7568 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7626,(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z4955 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1822 36),(R Z5464 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2770 u125 125),(R Z6840 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,Z4055,Z7819,Z290⟩,⟨Z1072,(R Z5071 u84 84),Z1072,Z1072⟩,⟨(R u36 Z2042 36),(R Z5752 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4280 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z5197 u90 90) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2254 48),Z5862,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,Z7195,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z637 93),Z4643,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u96 Z1585 96),(R (R Z5316 u90 90) u102 102),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7458,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z7698,(R u1 Z38 1)⟩,⟨Z875,(R Z5009 u102 102),Z875,Z875⟩,⟨Z1893,Z5485,Z1893,Z1893⟩,⟨Z2836,Z6863,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4123 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5096 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2093 57),Z5781,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7017,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4311 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,Z5986,Z2330,Z2330⟩,⟨Z3373,(R Z7253 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z680,Z4703,Z680,Z680⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5370 u90 90) u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u116 Z2590 116),Z6743,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7745 u28 28),(R u65 Z71 65)⟩,⟨Z919,(R Z5028 u107 107),Z919,Z919⟩,⟨(R (R Z1945 u46 46) u54 54),Z5508,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2860,Z6890,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5153 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5805 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7074,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4539 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨(R u48 Z2403 48),Z6154,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3422,(R Z7310 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R Z4911 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5388 u90 90) u107 107),Z1706,Z1706⟩,⟨(R u116 Z2646 116),Z6779,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3649,Z7539,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,Z7777,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,Z5051,Z982,Z982⟩,⟨(R u71 Z2007 71),(R Z5728 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6925,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4219 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u32 32),(R Z5178 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z5828,Z2198,Z2198⟩,⟨Z3211,Z7124,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z592 76),(R Z4591 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5290,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u48 Z2459 48),Z6502,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3472,Z7406,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),Z4932,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),(R Z5411 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2731,Z6810,Z2731,Z2731⟩,⟨Z3707,Z7583,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7591 u28 28),(R u1 Z6 1)⟩,⟨(R u48 Z773 48),(R Z4937 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u36 Z1768 36),(R Z5416 u90 90),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6819 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,Z7791,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z5056,Z1030,Z1030⟩,⟨(R u71 Z2018 71),(R Z5739 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2908,Z6933,Z2908,Z2908⟩⟩,⟨⟨Z387,Z4237,Z387,Z387⟩,⟨Z1212,(R Z5183 u84 84),Z1212,Z1212⟩,⟨Z2209,Z5833,Z2209,Z2209⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7134 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4607 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),Z5302,(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6550 u28 28),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3498,Z7418,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7645 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4961,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z5470,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2809 126),(R Z6847 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4087 u107 107),Z7829,(R Z298 u102 102)⟩,⟨(R u30 Z1084 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z5759 u107 107),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u121 Z2951 121),(R Z6982 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4291 u90 90),Z436,Z436⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5203 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨Z3328,Z7207,Z3328,Z3328⟩⟩,⟨⟨Z653,Z4679,Z653,Z653⟩,⟨(R u93 Z1592 93),(R Z5322 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z7471,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,Z7713,(R u1 Z44 1)⟩,⟨Z887,Z5016,Z887,Z887⟩,⟨Z1911,Z5497,Z1911,Z1911⟩,⟨Z2848,Z6874,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R Z4131 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z5786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7028,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4353,Z493,Z493⟩,⟨Z1372,(R (R Z5259 u102 102) u107 107),Z1372,Z1372⟩,⟨(R Z2342 u125 125),Z6010,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7273,Z3382,Z3382⟩⟩,⟨⟨Z691,Z4715,Z691,Z691⟩,⟨(R u1 Z1674 1),(R Z5376 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩,⟨Z3611,Z7518,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1977,(R Z5714 u102 102),Z1977,Z1977⟩,⟨Z2866,Z6895,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),(R Z4178 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R Z5810 u107 107),Z2173,Z2173⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7084,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4554 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5277 u107 107),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u48 Z2411 48),(R Z6310 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,(R Z7355 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4917 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1723 36),(R Z5394 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3658,Z7548,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z795 76),(R Z4944 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5456 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2755,Z6824,Z2755,Z2755⟩⟩,⟨⟨Z267,Z3899,Z7803,Z267⟩,⟨(R u93 Z1051 93),(R Z5063 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),(R Z5743 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2916 116),Z6946,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5187 u84 84),Z1224,Z1224⟩,⟨(R u48 Z2243 48),Z5837,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7148,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z621,(R Z4619 u107 107),Z621,Z621⟩,⟨(R (R Z1574 u29 29) u32 32),Z5306,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2509 57),Z6614,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7445 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7673,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4965,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5475 u107 107),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨Z2826,Z6852,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),Z4103,Z7847,(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5084 u84 84) u90 90),Z1103,Z1103⟩,⟨(R (R Z2079 u100 100) u102 102),Z5766,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R Z4300 u90 90),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5207 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5871,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z660 30),Z4689,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 Z1638 96),(R Z5326 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,⟨Z3563,Z7485,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7727,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5020,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u102 102),Z5501,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2852,Z6880,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z328 71),(R Z4150 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5791 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z7055,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4365,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R Z5264 u102 102),Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z6038,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7286,Z3388,Z3388⟩⟩,⟨⟨(R Z701 u94 94),Z4724,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5380 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6757,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3627,(R Z7525 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R Z7762 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z5044,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,Z6900,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z344 7),(R Z4187 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z5815 u107 107),Z2183,Z2183⟩,⟨(R u116 Z3105 116),Z7091,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z585 76),Z4570,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1484 93),(R Z5282 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2443,Z6382,Z2443,Z2443⟩,⟨Z3446,Z7389,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R Z4921 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R Z5404 u90 90),Z1732,Z1732⟩,⟨(R u116 Z2703 116),(R Z6796 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3668,Z7558,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7613,(R u1 Z18 1)⟩,⟨Z811,(R Z4949 u90 90),Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z5461 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2766 u125 125),Z6833,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z272,Z3955,Z7812,Z272⟩,⟨(R u93 Z1058 93),(R Z5068 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z5749 u102 102),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u57 Z2939 57),Z6954,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4271 u90 90) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5191 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2248 48),Z5859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z631 93),Z4631,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5310,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u57 Z2518 57),Z6642,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,Z7454,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3784,(R Z7690 u28 28),Z35⟩,⟨Z866,(R Z5006 u102 102),Z866,Z866⟩,⟨Z1877,(R Z5479 u107 107),Z1877,Z1877⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R (R Z5091 u84 84) u102 102),Z1112,Z1112⟩,⟨Z2083,Z5778,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7004,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4307 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨Z2325,Z5970,Z2325,Z2325⟩,⟨Z3355,(R Z7249 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u30 Z669 30),Z4698,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5367 u90 90) u102 102),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,Z7495,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R Z5025 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z5505,Z1928,Z1928⟩,⟨Z2856,Z6887,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5149 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5795 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7063,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z531,(R Z4524 u102 102),Z531,Z531⟩,⟨Z1381,(R Z5268 u107 107),Z1381,Z1381⟩,⟨(R (R Z2396 u102 102) u112 112),Z6078,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3415,Z7300,Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R Z4905 u84 84) u90 90),Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),Z6764,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3644,(R Z7530 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,Z7769,(R Z162 u12 12)⟩,⟨Z971,Z5048,Z971,Z971⟩,⟨(R u7 Z1995 7),(R (R Z5724 u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,Z6919,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z364 71),(R Z4211 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1189,(R Z5169 u84 84),Z1189,Z1189⟩,⟨Z2188,Z5825,Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z7102,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4582,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5287,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2451 u112 112),Z6430,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3469,(R Z7401 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R Z4928 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5408 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6801,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3674,(R Z7578 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7627,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),Z5465,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2771 u125 125),(R Z6841 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z294,(R Z4057 u90 90),Z7820,Z294⟩,⟨Z1076,(R Z5072 u84 84),Z1076,Z1076⟩,⟨(R u36 Z2043 36),(R Z5753 u107 107),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u57 Z2946 57),Z6964,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4281 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5198 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2256 36),Z5863,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3324,Z7199,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z641 93),Z4645,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u96 Z1586 96),(R Z5317 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2538 121),Z6715,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7461,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7701,(R u1 Z39 1)⟩,⟨Z877,(R Z5010 u102 102),Z877,Z877⟩,⟨Z1894,Z5486,Z1894,Z1894⟩,⟨Z2838,Z6864,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4125 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5097 u84 84),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z5782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7018,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4325 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),Z5219,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R Z5990 u28 28),Z2332,Z2332⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z682,Z4704,Z682,Z682⟩,⟨Z1659,(R (R Z5371 u90 90) u102 102),Z1659,Z1659⟩,⟨(R u116 Z2598 116),Z6744,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3579,Z7514,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7747 u28 28),Z88⟩,⟨Z922,Z5030,Z922,Z922⟩,⟨(R Z1946 u46 46),(R (R Z5708 u102 102) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2862,(R Z6891 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z336 7),(R Z4173 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5154 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R Z5806 u107 107),Z2163,Z2163⟩,⟨(R u121 Z3057 121),Z7075,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4542 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R u48 Z2404 48),Z6202,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,Z7316,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4912 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5389 u90 90) u107 107),Z1712,Z1712⟩,⟨(R u116 Z2647 116),Z6780,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3651,Z7542,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7778,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z5052,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z5729 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6926,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4220 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,(R Z5179 u84 84),Z1205,Z1205⟩,⟨Z2200,Z5829,Z2200,Z2200⟩,⟨Z3231,(R Z7129 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z593 76),(R Z4602 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5291,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u48 Z2461 48),Z6518,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3473,Z7407,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z751 71),Z4933,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u102 102),(R Z5412 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2735,Z6811,Z2735,Z2735⟩,⟨Z3708,Z7584,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39442 ok39442)
