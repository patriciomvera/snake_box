import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s41519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7674737344151785357360) (lf 90117)) (node (lf 18143888236565) (lf 7084369465202851627036) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639129) (lf 1053947873035321408) (lf 12416639129) (lf 12416639129)) (node (lf 5570617367) (lf 8191075026037589147668) (lf 5570617367) (lf 5570617367))) (node (node (lf 10268844169) (lf 819754097556504628) (lf 8191291226307494019142) (lf 10268844169)) (node (lf 1335331) (lf 864785691287486508) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 116555749572692) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 5973352481) (lf 972878684648833046) (lf 5973352481) (lf 5973352481))) (node (node (lf 5436219409) (lf 954875280517398604) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 918833287546896436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263053914246) (lf 7453250292487068925960) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856716849) (lf 7674593220167616217120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 837753098406936600) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912544912) (lf 100062404050998) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 7674539165976971395084) (lf 14027448519) (lf 14027448519)) (node (lf 3293453) (lf 7969903257133114802212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3187075) (lf 936856486981271620) (lf 1204359)) (node (lf 10805813389) (lf 864776897073512476) (lf 10805813389) (lf 10805813389)) (node (lf 34088820293674) (lf 116554944118856) (lf 34088820293674) (lf 34088820293674)) (node (lf 14564368537) (lf 972878684514615316) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017453136398098442) (lf 98963563118603) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351717) (lf 918828889500385324) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 128650377511012) (lf 1597507) (lf 1597507)) (node (lf 128658095751330) (lf 8781559988681230073878) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 3422740499) (lf 1144030862645379156) (lf 3422740499) (lf 3422740499)) (node (lf 26391299309604) (lf 98963563528244) (lf 26391299309604) (lf 26391299309604)) (node (lf 1663051) (lf 8191210127429340741640) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 1071957877122252832) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 954846689523990552) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 954865381221662778) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 7305676342096147333132) (lf 7583965263) (lf 7583965263)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 954846689523597323) (lf 999917876880851032) (lf 2483134469)) (node (lf 12819112095) (lf 954848889621086236) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956091) (lf 139646433280072) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 828747003898052630) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 253963) (lf 981886982677020730) (lf 253963) (lf 253963)) (node (lf 10846928735012479320070) (lf 9371999926323713490988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 7674593216869081333786) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190542357) (lf 702645111464624152) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 7822284278442500816950) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478159274122) (lf 8191327221019652587528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2089087) (lf 7969930276531855818784) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 8634031073187070640152) (lf 119309428007061) (lf 119309428007061)) (node (lf 30239992635415) (lf 981886980865081402) (lf 30239992635415) (lf 30239992635415)) (node (lf 745555) (lf 7305766414088694906892) (lf 745555) (lf 745555)) (node (lf 3211559) (lf 891813892698193962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 85771235688476) (lf 8191264200311683235902) (lf 73735)) (node (lf 4362346525) (lf 1053928082228723740) (lf 4362346525) (lf 4362346525)) (node (lf 106115691372719) (lf 1144026463994675276) (lf 106115691372719) (lf 106115691372719)) (node (lf 8523604047) (lf 828753600967917590) (lf 8523604047) (lf 8523604047))) (node (node (lf 1433735) (lf 116557292929096) (lf 1433735) (lf 1433735)) (node (lf 12416589989) (lf 8633941016587685855284) (lf 12416589989) (lf 12416589989)) (node (lf 954875284410613892) (lf 828747002958528520) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574767) (lf 7453367395972985421850) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 810731500642664472) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 918834386253217846) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 8781316788803793485836) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 9371999915328597213208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 918839883945574464) (lf 105015642742935) (lf 105015642742935)) (node (lf 396363501956268052) (lf 828744804740546580) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3162431) (lf 8191264189316566958122) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 8191264192615101841456) (lf 155655)) (node (lf 144131132739452940) (lf 819740900933943324) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115288703129) (lf 105560633294912) (lf 106115288703129) (lf 106115288703129)) (node (lf 531476438982475798) (lf 828753600833699860) (lf 531476438982475798) (lf 531476438982475798))) (node (node (lf 221195) (lf 98965106786356) (lf 8781650087062056714310) (lf 221195)) (node (lf 3422871587) (lf 918828887084433452) (lf 3422871587) (lf 3422871587)) (node (lf 4362584112) (lf 1144030862041284692) (lf 4362584112) (lf 4362584112)) (node (lf 51682952740896) (lf 7453340372176197894166) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 14026940557) (lf 112157031759883) (lf 14026940557) (lf 14026940557)) (node (lf 129205167055019) (lf 954862083894837300) (lf 129205167055019) (lf 129205167055019)) (node (lf 113263053914246) (lf 882806691161735176) (lf 113263053914246) (lf 113263053914246)) (node (lf 7583957040) (lf 7674611234566125731872) (lf 7583957040) (lf 7583957040))) (node (node (lf 819738705199775878) (lf 8633913979596758794264) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557187603) (lf 100063075156022) (lf 3557187603) (lf 3557187603)) (node (lf 14966972619) (lf 7010483400919983849484) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 100064618266635) (lf 909835988728627270) (lf 1335435)) (node (lf 2214846491) (lf 9371810766343270563868) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 1144030862041055304) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 7305793440084505690132) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 95118293049477) (lf 100064618414134) (lf 95118293049477) (lf 95118293049477)) (node (lf 55528357404677) (lf 8634031084182186917932) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033746499) (lf 1144042956669141094) (lf 5033746499) (lf 5033746499)) (node (lf 6778552356) (lf 828750302701420570) (lf 6778552356) (lf 6778552356))) (node (node (lf 12013707411) (lf 119856096477274) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 1144013269855240244) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 7969876220142187741192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1040503) (lf 7674701306558673305632) (lf 1040503) (lf 1040503))) (node (node (lf 101715094462613) (lf 1053925882802536472) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 1053944574500208698) (lf 29140413874196) (lf 29140413874196)) (node (lf 7583965257) (lf 7305703363693911605260) (lf 7583965257) (lf 7583965257)) (node (lf 3244315) (lf 7453367402570055188518) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 981868290979348504) (lf 7453367415764194721854) (lf 4630814725)) (node (lf 14966579355) (lf 9371900838335818137628) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 8043735291414593568844) (lf 69823350956063) (lf 69823350956063)) (node (lf 1794253) (lf 6493974572352735019030) (lf 1794253) (lf 1794253))) (node (node (lf 647199) (lf 1144016568389681163) (lf 647199) (lf 647199)) (node (lf 12282290339) (lf 819754094939258932) (lf 12282290339) (lf 12282290339)) (node (lf 46734412128323) (lf 7231790284410349322248) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857656139978) (lf 7453277323980437848090) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 83417800140907063963435012) (lf 9371648634557661675544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 8633941017687197483062) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826907979838) (lf 7305658340891777351716) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 119309428007049) (lf 981868288496320536) (lf 119309428007049) (lf 119309428007049)) (node (lf 65424633159703) (lf 102262098411578) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586579) (lf 8191210129628363997196) (lf 6107586579) (lf 6107586579)) (node (lf 3326247) (lf 999900283755282474) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 954848892238331932) (lf 8191327250706466537534) (lf 1122439)) (node (lf 106113677910173) (lf 8043591158634331406380) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 1053954470507790412) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451407) (lf 828755799991205910) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1695919) (lf 119852807815179) (lf 1695919) (lf 1695919)) (node (lf 1515685) (lf 954862082686779444) (lf 1515685) (lf 1515685)) (node (lf 116561924366468) (lf 7453205256490795139080) (lf 116561924366468) (lf 116561924366468)) (node (lf 110620845065368920025317422) (lf 7969903251635556663322) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 8633886957998994522136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446929) (lf 9371864823832450269238) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 6493929530858903093260) (lf 1695823) (lf 1695823)) (node (lf 3293443) (lf 999900283352629284) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 8043555121041219354652) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 828747003763834900) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309887) (lf 891813893100847152) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 891817192172601406) (lf 548883)) (node (lf 17594132365324) (lf 837755297430192156) (lf 17594132365324) (lf 17594132365324)) (node (lf 12416622745) (lf 954875276826345544) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 828759098391920660) (lf 5973385241) (lf 5973385241))) (node (node (lf 1269899) (lf 918833289358835764) (lf 8191327260602071187536) (lf 1269899)) (node (lf 12013838499) (lf 94564845682732) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 1144034160576069722) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 7674728322658879438870) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879587985) (lf 116554944118791) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695816810634) (lf 981883681524891700) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 972878683709308936) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 8191147090228696973344) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 7822284261949826400280) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 1144014369366868022) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 7969714092754625363980) (lf 16040845519) (lf 16040845519)) (node (lf 3178773) (lf 7453277330577507614758) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 702645114081869848) (lf 1071965575314260038) (lf 1597603)) (node (lf 2080595991) (lf 85768618442780) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 119854284357704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51683154018330) (lf 7674737328758622568468) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 7526974222789667537028) (lf 954863185889493046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148056227) (lf 981879283612598316) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 5682227753418909384712) (lf 14161584323) (lf 14161584323)) (node (lf 531485236082262086) (lf 7674566195271317061658) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 14161207443) (lf 7517028363) (lf 14161207443) (lf 14161207443)) (node (lf 96768634470540) (lf 7822257256844736544822) (lf 96768634470540) (lf 96768634470540)) (node (lf 120410282221763) (lf 7969885227341442498568) (lf 120410282221763) (lf 120410282221763)) (node (lf 974903) (lf 7674728328156437577760) (lf 974903) (lf 974903))) (node (node (lf 119307817394327) (lf 8043699234030272217112) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167217918116) (lf 918836585276473402) (lf 101167217918116) (lf 101167217918116)) (node (lf 114912791199888) (lf 855785093665898508) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178785) (lf 7674755353052736733222) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 1143997877564981272) (lf 8781532989073698357310) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 9371927859933582409756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 954875278705459276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1679517) (lf 7674566193072293806102) (lf 1679517) (lf 1679517))) (node (node (lf 1187975) (lf 918839882200645643) (lf 1187975) (lf 1187975)) (node (lf 12416508069) (lf 9371765743541136310324) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 7969660047360073564168) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071985919098699946) (lf 909828290133966874) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626131) (lf 7527046284777389129752) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 954863182198407222) (lf 12819243183) (lf 12819243183)) (node (lf 43985633050636) (lf 828743704692031500) (lf 43985633050636) (lf 43985633050636)) (node (lf 140204310257855) (lf 7453250307880231714852) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822186296669536392) (lf 83569729634328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957911) (lf 981890277923422272) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 7674737324360576057356) (lf 14698569923) (lf 14698569923)) (node (lf 3260715) (lf 7969849217236121141290) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 1144000076588236828) (lf 7674737355146901635140) (lf 1122313)) (node (lf 106113677893777) (lf 8043600165833586163756) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866543) (lf 981901273845153876) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610177917086) (lf 7305703369191469744150) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 2214731789) (lf 6711476235) (lf 2214731789) (lf 2214731789)) (node (lf 1450121) (lf 1053941275965325364) (lf 1450121) (lf 1450121)) (node (lf 5302198343) (lf 6493992579054663139336) (lf 5302198343) (lf 5302198343)) (node (lf 140203773485263) (lf 6493992592248802672672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 7084369463003828371480) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 8634031089679745056822) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 7453160222693544607756) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 7674701308757696561188) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 810733699665920028) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 954868681635692608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 7674539170375017906196) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227973) (lf 999900284157935664) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 999903583229689918) (lf 1138821)) (node (lf 86322065875085) (lf 864776895194464284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515673) (lf 1053954470104891464) (lf 1515673) (lf 1515673)) (node (lf 5973385289) (lf 882806691967041556) (lf 5973385289) (lf 5973385289))) (node (node (lf 42334217805837) (lf 981883680853491723) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235080355) (lf 7822338316140471222316) (lf 15235080355) (lf 15235080355)) (node (lf 106115624272048) (lf 1144034160576168026) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181459523) (lf 7969885235038023893014) (lf 7181459523) (lf 7181459523))) (node (node (lf 1204243) (lf 1053958870366240852) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 9371927873127721943092) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 7305766411889671651336) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 909828290536620064) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233367) (lf 8633941001194523066392) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388627) (lf 8043645209526441345082) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 828753600296828940) (lf 5436465229) (lf 5436465229)) (node (lf 3326229) (lf 909828290939273254) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 837753102903230488) (lf 1071967774337515594) (lf 1409359877)) (node (lf 6375596055) (lf 1144000075715379228) (lf 6375596055) (lf 6375596055)) (node (lf 102816283967642) (lf 7517012040) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070875) (lf 8191264177221939052564) (lf 14967070875) (lf 14967070875))) (node (node (lf 139275) (lf 1144014370239397942) (lf 139275) (lf 139275)) (node (lf 810742502000967812) (lf 1144008871808630828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7674584209669826576410) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 7084252369413516525592) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 8633913996089433210934) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 8191264170624869285896) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023641) (lf 7969885240535582031904) (lf 2023641) (lf 2023641))) (node (node (lf 88520954912905) (lf 9371864807339775852568) (lf 88520954912905) (lf 88520954912905)) (node (lf 101167217803412) (lf 954865382429720634) (lf 101167217803412) (lf 101167217803412)) (node (lf 14027423888) (lf 936849886958714892) (lf 14027423888) (lf 14027423888)) (node (lf 3293473) (lf 828759099868315690) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074183301) (lf 810733704162213916) (lf 8191246185913173721150) (lf 11074183301)) (node (lf 4362346527) (lf 1144000075715608604) (lf 4362346527) (lf 4362346527)) (node (lf 106115691405495) (lf 9371927886321861476428) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376087631) (lf 6493992586751244533782) (lf 6376087631) (lf 6376087631))) (node (node (lf 1302667) (lf 1144019867797536832) (lf 1302667) (lf 1302667)) (node (lf 1450151) (lf 837768494254080052) (lf 1450151) (lf 1450151)) (node (lf 97926090784102505085681668) (lf 7453160220494521352200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574823) (lf 7453340374375221149722) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525703317) (lf 774702705636900888) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 1053942375476953142) (lf 16040452267) (lf 16040452267)) (node (lf 13758980293) (lf 7453151215494289850380) (lf 13758980293) (lf 13758980293)) (node (lf 140204243140798) (lf 7453277329477995986980) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 32437673631771) (lf 1053925882802782232) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802102669463) (lf 105560633049152) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 8191264172823892541452) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 918828891312324652) (lf 8191327254005001420868) (lf 9740205138888510980100)) (node (lf 864779649745649816) (lf 9371765739143089799212) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084410014100092207262) (lf 1053958868151599188) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1144036915530023070) (lf 882806692101259286) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 3288473609) (lf 9328967752) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 8043699249423435006004) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151012419) (lf 828753600028393480) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407344681134) (lf 6272640670563140157472) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2080579607) (lf 819738701910687768) (lf 2080579607) (lf 2080579607)) (node (lf 12953460909) (lf 981884781170737206) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 828747003226963980) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 7453367401470543560740) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 810733701679185948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 8634058116775067467840) (lf 12416639157) (lf 12416639157)) (node (lf 6376071191) (lf 7305631310497920057364) (lf 6376071191) (lf 6376071191)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7969885249331675054128) (lf 155653)) (node (lf 18143888236557) (lf 819740898920677404) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 105560633278528) (lf 1515703) (lf 1515703)) (node (lf 6375923735) (lf 828752501322055700) (lf 6375923735) (lf 6375923735))) (node (node (lf 684626317392527492) (lf 837768495797583924) (lf 8781587036667273412678) (lf 684626317392527492)) (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 1144030862041202772) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6308954192) (lf 999900282413105174) (lf 6308954192) (lf 6308954192))) (node (node (lf 9731940489) (lf 981896874993221643) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 9371864822732938641460) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263053914246) (lf 828759097586614280) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584202832) (lf 828755800662294560) (lf 7584202832) (lf 7584202832))) (node (node (lf 100615985504407) (lf 7822257240352062128152) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466419) (lf 1053942375477182518) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 7969687071156861091852) (lf 14966989007) (lf 14966989007)) (node (lf 3326221) (lf 8191264186018032074788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3219847) (lf 972885284000301124) (lf 1335431)) (node (lf 10537312397) (lf 864776897207730204) (lf 10537312397) (lf 10537312397)) (node (lf 34088820293658) (lf 116555078336584) (lf 34088820293658) (lf 34088820293658)) (node (lf 14564360344) (lf 999900282278887444) (lf 14564360344) (lf 14564360344))) (node (node (lf 95118293082253) (lf 1144013269854748683) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140078338083) (lf 9371864818334892130348) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1144042956669141092) (lf 4765294659) (lf 4765294659)) (node (lf 6778798148) (lf 7969930271034297679894) (lf 6778798148) (lf 6778798148))) (node (node (lf 5570256915) (lf 1144030862041055243) (lf 5570256915) (lf 5570256915)) (node (lf 26391299260428) (lf 1144013269855158324) (lf 26391299260428) (lf 26391299260428)) (node (lf 58829979623499) (lf 7305793433487435923464) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255098540210) (lf 7231979448788838760480) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233353) (lf 981868287690866712) (lf 48930482233353) (lf 48930482233353)) (node (lf 29140480991253) (lf 981886979388538938) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 7453250294686092181516) (lf 5436448841) (lf 5436448841)) (node (lf 3293463) (lf 7305766428382346068006) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 954846693215076376) (lf 1071975470918910040) (lf 4630618117)) (node (lf 14966595743) (lf 954848889755303964) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 128650377510984) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 7305604289999667413014) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385035) (lf 102261426962443) (lf 385035) (lf 385035)) (node (lf 10847144907794593103878) (lf 819754093060210740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336097181763) (lf 5682263782215928414216) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407411962027) (lf 828755800259641370) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801155093) (lf 702645111598841880) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 8043645207327418089526) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 8191291205416773091360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349897) (lf 954846691403137048) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 102261427306554) (lf 34638307581975) (lf 34638307581975)) (node (lf 680003) (lf 7453340366678639755276) (lf 680003) (lf 680003)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 7969930293024530235454) (lf 188423)) (node (lf 4362346521) (lf 9371999917527620468764) (lf 4362346521) (lf 4362346521)) (node (lf 106115691372703) (lf 1053954470105104460) (lf 106115691372703) (lf 106115691372703)) (node (lf 8523603999) (lf 7305658333195195957270) (lf 8523603999) (lf 8523603999))) (node (node (lf 1695879) (lf 116553870278667) (lf 1695879) (lf 1695879)) (node (lf 11879620745) (lf 864790092018352180) (lf 11879620745) (lf 11879620745)) (node (lf 112163408068740) (lf 7453178234893030866952) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826438324327) (lf 7453376403172240179226) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283269) (lf 7822230218754297856024) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 918834386387435574) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432077) (lf 6051207673089068548108) (lf 14027432077) (lf 14027432077)) (node (lf 3195139) (lf 909828290805055524) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1143997876692451352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 8633995066380284166208) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734747664404) (lf 7453160227091591118868) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211583) (lf 8781559999676346351658) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 8781560002974881234992) (lf 286731)) (node (lf 17594132414484) (lf 819740901605031964) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526453) (lf 1144019866924924992) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 7453232284685629177876) (lf 1777753) (lf 1777753))) (node (node (lf 352267) (lf 98960878764043) (lf 8191291228506517274698) (lf 352267)) (node (lf 6644097059) (lf 954857684640268332) (lf 6644097059) (lf 6644097059)) (node (lf 4362584096) (lf 119853613351002) (lf 4362584096) (lf 4362584096)) (node (lf 5906235424) (lf 7969849206241004863510) (lf 5906235424) (lf 5906235424))) (node (node (lf 10805715081) (lf 1053954472319729740) (lf 10805715081) (lf 10805715081)) (node (lf 129205167022243) (lf 8634031088580233429044) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 891813890416492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 828759099197227040) (lf 974947) (lf 974947))) (node (node (lf 819742003801809030) (lf 837753101091291160) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959873587) (lf 1144014369366786102) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 7305631306099873546252) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 7453250308979743342630) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 9060286475) (lf 936857586492899398) (lf 1597579)) (node (lf 2214846487) (lf 918820090991411228) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 119853479051336) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 7453367392674450538516) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552835717) (lf 100064886849590) (lf 112711552835717) (lf 112711552835717)) (node (lf 10773132750418740527108) (lf 954857686519414828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 3615931174303144902723) (lf 139646433362022) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 56631493189671) (lf 7010483408616565243930) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14161191059) (lf 1144034160575987723) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 7084387493895012302902) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385855918090) (lf 8191237149027105013768) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800631) (lf 7969849211738563002400) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280507029) (lf 83570400493592) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557064724) (lf 102262098165818) (lf 3557064724) (lf 3557064724)) (node (lf 5436416017) (lf 7453277316283856453644) (lf 5436416017) (lf 5436416017)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 83571944243224) (lf 7674728344649111994430) (lf 9463472261)) (node (lf 12819095703) (lf 981870487385358364) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 954875277900152908) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794205) (lf 828750302432985110) (lf 1794205) (lf 1794205))) (node (node (lf 647215) (lf 1144016569262653498) (lf 647215) (lf 647215)) (node (lf 12282355879) (lf 819754095073476660) (lf 12282355879) (lf 12282355879)) (node (lf 55530505150531) (lf 7305577260705321746440) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857656139946) (lf 855785094605422618) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83418980732527781374738436) (lf 6715389545532692463640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 864791191529979958) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826371108926) (lf 7453232293481722200100) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 6789122479188201341064) (lf 8634058094784834912280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 531458844581576742) (lf 1144016568390041658) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698586323) (lf 8781505939988143390732) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 1071957877793341482) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 8781623061066245931070) (lf 1237127)) (node (lf 106113677910169) (lf 6863008545114027376684) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911309487) (lf 9371999943915899535436) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523604047) (lf 7453250300183650320406) (lf 8523604047) (lf 8523604047))) (node (node (lf 7600842271574581133446) (lf 119856096297032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351817) (lf 981883680853655604) (lf 1351817) (lf 1351817)) (node (lf 1630279) (lf 7674566185375712411656) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567638062) (lf 8191264180520473935898) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 810731503327019032) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681342992) (lf 8043735279319965663286) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 828744804203675660) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 1071957877390688292) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 774704904660156444) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 954868680830386240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 7010456383720266088468) (lf 14295916741) (lf 14295916741)) (node (lf 3350935) (lf 909828291610361904) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3293521) (lf 909831590682116158) (lf 548899)) (node (lf 88521223397525) (lf 8043618171436002656284) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 981896874993221704) (lf 12953526425) (lf 12953526425)) (node (lf 729161) (lf 7453277320681902964756) (lf 729161) (lf 729161))) (node (node (lf 1400971) (lf 954862082686615563) (lf 8781650096957661364312) (lf 1400971)) (node (lf 15235063971) (lf 1053936877918814252) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 119854284456026) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806339) (lf 7969876227838769135638) (lf 6778806339) (lf 6778806339))) (node (node (lf 14027071633) (lf 116557293060180) (lf 14027071633) (lf 14027071633)) (node (lf 8633913990596238000266) (lf 981883681659109428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 999900281473581064) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 855785095008075808) (lf 679987) (lf 679987))) (node (node (lf 13745439023113) (lf 8043645190834743672856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 864793387868880954) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297862) (lf 828752500785184780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 810731505138958360) (lf 936859785516154954) (lf 7158066364012550996100)) (node (lf 4228112411) (lf 85768752660508) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454634) (lf 1144034160575987784) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033282596890) (lf 7969885233938512265236) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 7527046280383705464964) (lf 981884780365135883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148121765) (lf 8634058105779951190060) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 5903588682303826657288) (lf 15235326147) (lf 15235326147)) (node (lf 531485236082262054) (lf 7969714100451206758426) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 12013756563) (lf 139646433280011) (lf 12013756563) (lf 12013756563)) (node (lf 95119165653132) (lf 8043618185729653817398) (lf 95119165653132) (lf 95119165653132)) (node (lf 129206375243971) (lf 8191246156226359771144) (lf 129206375243971) (lf 129206375243971)) (node (lf 2089207) (lf 7969876233336327274528) (lf 2089207) (lf 2089207))) (node (node (lf 101715094462601) (lf 918817893578801176) (lf 101715094462601) (lf 101715094462601)) (node (lf 101167217918100) (lf 918836585410691130) (lf 101167217918100) (lf 101167217918100)) (node (lf 114912791199888) (lf 882806691430170636) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211553) (lf 7969903258232626429990) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 7453376422963449479230) (lf 10000375941)) (node (lf 1318945) (lf 85768752889884) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 9371900864724097204300) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 119860996178076) (lf 7969714098252183502870) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 1302673) (lf 981890277923356683) (lf 1302673) (lf 1302673)) (node (lf 1368229) (lf 837768491569725492) (lf 1368229) (lf 1368229)) (node (lf 42336097181701) (lf 5903633718300100444168) (lf 42336097181701) (lf 42336097181701)) (node (lf 1957999) (lf 936849887898239002) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 7822194189957278826520) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 7010429357724455305228) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773386943) (lf 7969759141945038684196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7969822190145161576584) (lf 1053925882802765848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091751) (lf 105559827742784) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 7969885229540465754124) (lf 14698569875) (lf 14698569875)) (node (lf 3309867) (lf 8191210146121038413866) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 837764098019508268) (lf 7969885260326791331908) (lf 40133852209157)) (node (lf 106113677861009) (lf 819749697026965548) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551866527) (lf 981901274516242516) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652943790238) (lf 7453277321781414592534) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 3288473613) (lf 9328951368) (lf 3288473613) (lf 3288473613)) (node (lf 1515657) (lf 98963563282484) (lf 1515657) (lf 1515657)) (node (lf 56630151028807) (lf 828752500516749320) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203773485231) (lf 828752502127362080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238247673875) (lf 819738699897421848) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 954863184077553718) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 7674521151578461880332) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 7969849213937586257956) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 7822230220953321111580) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 9371900858127027437632) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295802005) (lf 7969687075554907602964) (lf 14295802005) (lf 14295802005)) (node (lf 3260741) (lf 1071957878195994672) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1071961177267748926) (lf 1204357)) (node (lf 10537361557) (lf 7527136358968959959068) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 112157702848584) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 891813891221798932) (lf 5973385241) (lf 5973385241))) (node (node (lf 80999653353768227677749252) (lf 98962892029963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013887651) (lf 918828888695078956) (lf 12013887651) (lf 12013887651)) (node (lf 106115624272032) (lf 128649974825060) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181459491) (lf 7674755344256643710998) (lf 7181459491) (lf 7181459491))) (node (node (lf 1543675923) (lf 116557293158484) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131661) (lf 98962892423220) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 7453340364479616499720) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 936849888300892192) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346057) (lf 864774698855563288) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 864793389747929146) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 7305658327697637818380) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162391) (lf 936849888703545382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 864774700399067160) (lf 972891881070067792) (lf 2483101701)) (node (lf 6375858207) (lf 918820092736274460) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 139646433263688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569931) (lf 8781559987581718446100) (lf 14698569931) (lf 14698569931))) (node (node (lf 253969) (lf 102263641669690) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 1053936877919060012) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 828739306377019400) (lf 14161633475) (lf 14161633475)) (node (lf 60480320979018) (lf 828753601236353050) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 15944596496403) (lf 702645109585575960) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719399) (lf 837769593765707830) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8781559980984648679432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023609) (lf 7674755349754201849888) (lf 2023609) (lf 2023609))) (node (node (lf 101715631349909) (lf 8043735262827291246616) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 954865383100809274) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 972878683977744396) (lf 1728595) (lf 1728595)) (node (lf 3195173) (lf 7305703380186586021930) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 8781541996272953114686) (lf 13221666949)) (node (lf 35736342732825) (lf 1053928081826037788) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405487) (lf 112157031956556) (lf 106115691405487) (lf 106115691405487)) (node (lf 8523604059) (lf 828752501456273430) (lf 8523604059) (lf 8523604059))) (node (node (lf 1433739) (lf 112159246352456) (lf 1433739) (lf 1433739)) (node (lf 12416508041) (lf 864790089333997620) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 7969669054559328321544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856897103) (lf 7674701303260138422298) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516071190661) (lf 8633850929201975492632) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 100063074910262) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 7674512144379207122956) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203706269886) (lf 7969786163542802956324) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738724379) (lf 83570400739352) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 1144019866924679232) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 8781559983183671934988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244337) (lf 7674737340853250474026) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143286557491204) (lf 954857688331354156) (lf 7674755370644922777670) (lf 9740205143286557491204)) (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588751548590) (lf 116555749556308) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6376071249) (lf 891813891356016662) (lf 6376071249) (lf 6376071249))) (node (node (lf 5435957257) (lf 9060614216) (lf 5435957257) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 918833286741590068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6912794691) (lf 7305658325498614562824) (lf 6912794691) (lf 6912794691)) (node (lf 1144045712696787118) (lf 828753601639006240) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3691192343) (lf 819738702581776408) (lf 3691192343) (lf 3691192343)) (node (lf 11879686289) (lf 8634058111277509328950) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 7010456379322219577356) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 7453376408669798318116) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 8633886960198017777692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526455) (lf 981890279399964736) (lf 12953526455) (lf 12953526455)) (node (lf 5973270551) (lf 7453205263087864905748) (lf 5973270551) (lf 5973270551)) (node (lf 3227975) (lf 7453367408067613327408) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7674755358550294872112) (lf 286725)) (node (lf 15944730714125) (lf 7822239228152575868956) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 1144019866924908608) (lf 12416639129) (lf 12416639129)) (node (lf 7986536471) (lf 7453223277486374420500) (lf 7986536471) (lf 7986536471))) (node (node (lf 1138699) (lf 837768490630152203) (lf 8191327255104513048646) (lf 1138699)) (node (lf 2885984291) (lf 8633941012189639344172) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1053958868554301524) (lf 1581121) (lf 1581121)) (node (lf 6308954144) (lf 1071957876451164182) (lf 6308954144) (lf 6308954144))) (node (node (lf 10805715085) (lf 981896878281670732) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 8043735278220454035508) (lf 129204361732267) (lf 129204361732267)) (node (lf 13356253318) (lf 7453277314084833198088) (lf 13356253318) (lf 13356253318)) (node (lf 7584202800) (lf 7305676353091263610912) (lf 7584202800) (lf 7584202800))) (node (node (lf 6715326495144419672198) (lf 8043618169236979400728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 100063075139638) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 6125039685380314759180) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 8781559996377811468324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 83571943604235) (lf 999906881764573252) (lf 1597575)) (node (lf 720662262378037388) (lf 8633941003393546321948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820228122) (lf 1053958868151468104) (lf 34088820228122) (lf 34088820228122)) (node (lf 1794139) (lf 1071957876316946452) (lf 1794139) (lf 1794139))) (node (node (lf 112710479126669) (lf 864791193073483830) (lf 112710479126669) (lf 112710479126669)) (node (lf 55528894275619) (lf 8043735273822407524396) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 139646433362020) (lf 5033730115) (lf 5033730115)) (node (lf 6778798116) (lf 8191291199919214952470) (lf 6778798116) (lf 6778798116))) (node (node (lf 10134659219) (lf 119856096378970) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 1053941276368257076) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174300739) (lf 7453367386077380771848) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023543) (lf 7305766425083811184672) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929301) (lf 83569595187224) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179428) (lf 102261292859450) (lf 3557179428) (lf 3557179428)) (node (lf 62127843418185) (lf 7969759128750899150860) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162395) (lf 7453340380972290916390) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 981868290710913048) (lf 1071978769453793374) (lf 2483200005)) (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 1144042956669141064) (lf 35738356211743) (lf 35738356211743)) (node (lf 999919527894007962) (lf 7453178242589612261398) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 385031) (lf 102262098051083) (lf 385031) (lf 385031)) (node (lf 10847144912193109417990) (lf 7822239241346715402292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734143692867) (lf 5903624711100845686792) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411765419) (lf 7453250302382673575962) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004465157) (lf 8633778871607937433624) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468971) (lf 864791190724673590) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 5682263784414951669772) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826908110942) (lf 8781587015776552484896) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 119307817394313) (lf 9371900836136794882072) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161703) (lf 102262098395194) (lf 65425170161703) (lf 65425170161703)) (node (lf 679955) (lf 7674701295563557027852) (lf 679955) (lf 679955)) (node (lf 3260711) (lf 936849888971980842) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 918820095219302428) (lf 8191291221909447508030) (lf 319495)) (node (lf 87045020344130017658339344) (lf 1144000075715706908) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200686117047) (lf 112157703061580) (lf 140200686117047) (lf 140200686117047)) (node (lf 6376087631) (lf 7453232285785140805654) (lf 6376087631) (lf 6376087631))) (node (node (lf 1433759) (lf 116557561364552) (lf 1433759) (lf 1433759)) (node (lf 1450149) (lf 9371810779537410097204) (lf 1450149) (lf 1450149)) (node (lf 116561454579844) (lf 828750301493461000) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438291535) (lf 7674737332057157451802) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6641530511650192507012) (lf 810731502521712664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 8633995060882726027318) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758931085) (lf 6124994649384040972300) (lf 13758931085) (lf 13758931085)) (node (lf 3227907) (lf 936849888569327652) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 774704902646890524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135801968320663) (lf 918839884616663104) (lf 135801968320663) (lf 135801968320663)) (node (lf 48384216432660) (lf 7674521155976508391444) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244351) (lf 855785096081817648) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 7969930285327948841008) (lf 548875)) (node (lf 17594132414476) (lf 9371765730346996776988) (lf 17594132414476) (lf 17594132414476)) (node (lf 12416622745) (lf 1053947873438023744) (lf 12416622745) (lf 12416622745)) (node (lf 729173) (lf 7969741118750436147220) (lf 729173) (lf 729173))) (node (node (lf 614411) (lf 98965375221812) (lf 8191327257303536304202) (lf 614411)) (node (lf 6644129827) (lf 981879282807144492) (lf 6644129827) (lf 6644129827)) (node (lf 4362469408) (lf 1053962166686482522) (lf 4362469408) (lf 4362469408)) (node (lf 1859683) (lf 8781505945485701529622) (lf 1859683) (lf 1859683))) (node (node (lf 11879456905) (lf 112159515082828) (lf 11879456905) (lf 11879456905)) (node (lf 6862972516324592599178) (lf 954862084565925940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 909828288926007304) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 9371783742546483036184) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 1053942375879884854) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 7453205258689818394636) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 972886383511928902) (lf 1335443)) (node (lf 4228128799) (lf 954848888547246108) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 119853613269064) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083914) (lf 7969876226739257507860) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 112711552966797) (lf 918834388870463542) (lf 112711552966797) (lf 112711552966797)) (node (lf 10773348923200854310916) (lf 9371900847131911159852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 1144042956669190250) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7305631313796454940698) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 1144034161448697946) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 837769591081353270) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 7453376393276635529224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974951) (lf 8191210140623480274976) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 1143997876692123672) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 1144016568389795898) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 7674638245168773726220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 83569729011723) (lf 7969876249829001691198) (lf 10000343173)) (node (lf 14966579351) (lf 981870487519576092) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 954875278034370636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1745101) (lf 7305631311597431685142) (lf 1745101) (lf 1745101))) (node (node (lf 81605370723245044590002182) (lf 105557948628999) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 819750800901554310) (lf 8633895980591412068404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042021443) (lf 7453151213295266594824) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857655943338) (lf 882806692369694746) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 83418980840616371454885892) (lf 6862963498122637312024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 9371810780636921724982) (lf 11879702699) (lf 11879702699)) (node (lf 43985633099844) (lf 6272559594774731063308) (lf 43985633099844) (lf 43985633099844)) (node (lf 140204310388959) (lf 828755800930730020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7969714099905612644488) (lf 981868289167409176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 531458844581576726) (lf 918839882200711232) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295916739) (lf 7453367388276404027404) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 7453340383171314171946) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 981870490002604060) (lf 8781650082664010203198) (lf 1368199)) (node (lf 88521223381137) (lf 7084369473998944649260) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015911309471) (lf 1144026463994773580) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612367) (lf 8191120063133374562326) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187857) (lf 6711476231) (lf 1187857) (lf 1187857)) (node (lf 12416589961) (lf 98962757976116) (lf 12416589961) (lf 12416589961)) (node (lf 43435608825923) (lf 7969714090555602108424) (lf 43435608825923) (lf 43435608825923)) (node (lf 110621361578709332299202606) (lf 8191291202118238208026) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 9371756720948718764056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 954863183272247350) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 7231799293808627335180) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 7305766427282834440228) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 774704905331245084) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 954868680964603968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368581) (lf 7305604288900155785236) (lf 14564368581) (lf 14564368581)) (node (lf 3178821) (lf 936849889374634032) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 936853188446388286) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 837755300114546716) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581241) (lf 112156897542216) (lf 1581241) (lf 1581241)) (node (lf 729113) (lf 7969786154746709934100) (lf 729113) (lf 729113))) (node (node (lf 1663115) (lf 954862086377865268) (lf 1663115) (lf 1663115)) (node (lf 11476983971) (lf 94565516771372) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1144034160576086106) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7453376400973216923670) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027202705) (lf 116557561495636) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695749628042) (lf 8634058110177997701172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 1071957875511640072) (lf 48933166964745) (lf 48933166964745)) (node (lf 64877763379250) (lf 882806692772347936) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 48929945346069) (lf 864774698050256920) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550856883) (lf 7527136375461634375738) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 7453223273088327909388) (lf 1712209) (lf 1712209)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 819738704125280280) (lf 972888582535184458) (lf 1089541)) (node (lf 6375596059) (lf 1053928081825792028) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454618) (lf 6845923400) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070931) (lf 7674755343157132083220) (lf 14967070931) (lf 14967070931))) (node (node (lf 7527046286980976582794) (lf 981884783653765174) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611185285) (lf 9371927868729675431980) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 6051162634893771505672) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 7305649328194964455450) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 6346382606463792283672) (lf 14161240211) (lf 14161240211)) (node (lf 96768634421388) (lf 837769592960401462) (lf 96768634421388) (lf 96768634421388)) (node (lf 129206509461699) (lf 7674755336560062316552) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023607) (lf 7453376406470775062560) (lf 2023607) (lf 2023607))) (node (node (lf 119307280507017) (lf 918817893713018904) (lf 119307280507017) (lf 119307280507017)) (node (lf 828761849185206420) (lf 918836586081779770) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912791199888) (lf 891813890684928012) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244321) (lf 8191264187117543702566) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 810733703893778460) (lf 7674737351848366751806) (lf 11074117765)) (node (lf 35736342749213) (lf 1053928081826021404) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608588390430) (lf 981896875664425036) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 8191075027137100775446) (lf 1826911) (lf 1826911))) (node (node (lf 1433745) (lf 105559961894923) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 8043618184630142189620) (lf 12416589991) (lf 12416589991)) (node (lf 55531042054213) (lf 828744803935240200) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 999900282681540634) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86321931657349) (lf 8043555118842196099096) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 100062269603894) (lf 11745452199) (lf 11745452199)) (node (lf 14027432139) (lf 7231790286609372577804) (lf 14027432139) (lf 14027432139)) (node (lf 140204243271902) (lf 828759099465662500) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7969822190145161560200) (lf 83570400722968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091735) (lf 105559961960512) (lf 105015777091735) (lf 105015777091735)) (node (lf 981901281160872082) (lf 7674755338759085572108) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326251) (lf 8781505956480817807402) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 94562832187399) (lf 7969930296323065118788) (lf 9739988966106397196292)) (node (lf 7084274890716363292816) (lf 8633895976193365557292) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 140200551833775) (lf 9371927890719907987540) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144036915530023070) (lf 7969786155846221561878) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5435957261) (lf 9060532296) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 1144013269854912564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6912811079) (lf 7231862342004387381256) (lf 6912811079) (lf 6912811079)) (node (lf 139654017663182) (lf 7305649331493499338784) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1677910035) (lf 8043600154838469885976) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783085) (lf 9371900852629469298742) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 8781325796003048243212) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 8191210142822503530532) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 8043591149838238384156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 981890278594658368) (lf 12416639157) (lf 12416639157)) (node (lf 972894631594852500) (lf 828750302298767380) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3342661) (lf 7305766433879904206896) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 891820490707484740) (lf 1335429)) (node (lf 88521223348365) (lf 7822284264148849655836) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 1144026463994478664) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 909828289731313684) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 81000833945388945089052676) (lf 1053941277911760948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235113123) (lf 918828888829296684) (lf 15235113123) (lf 15235113123)) (node (lf 106115624206496) (lf 7517028452) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 7969903249436533407766) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812111379) (lf 116555749425163) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 98963563511860) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 7674701293364533772296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 972878685319921696) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 9371810764144247308312) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 864793389882146874) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 7453232280287582666764) (lf 5436465225) (lf 5436465225)) (node (lf 3211543) (lf 972878685722574886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 83571943997464) (lf 999913478834339920) (lf 4630585349)) (node (lf 10805829787) (lf 918820093407363100) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 128649974825032) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 7969930269934786052116) (lf 14698504347) (lf 14698504347))) (node (node (lf 385041) (lf 102263910105146) (lf 385041) (lf 385041)) (node (lf 56628540137507) (lf 94565517017132) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (node (lf 60480320978986) (lf 7305658335394219212826) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 29139004465171) (lf 7822122132363240767512) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 864791188845625398) (lf 4228259887) (lf 4228259887)) (node (lf 8634004080183119200394) (lf 7969930263337716285448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1777849) (lf 8191264183819008819232) (lf 1777849) (lf 1777849))) (node (node (lf 119307817394325) (lf 954846690597830680) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307680295) (lf 9371900854828492554298) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 999900281742016524) (lf 696403) (lf 696403)) (node (lf 3227941) (lf 7453277332776530870314) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 85770967253020) (lf 7674755366246876266558) (lf 13221798021)) (node (lf 2214830105) (lf 85769423994908) (lf 2214830105) (lf 2214830105)) (node (lf 106115691405471) (lf 1053954470105088076) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 7305649325995941199894) (lf 778319) (lf 778319))) (node (node (lf 1695883) (lf 112159514787912) (lf 1695883) (lf 1695883)) (node (lf 1515687) (lf 7527136372163099492404) (lf 1515687) (lf 1515687)) (node (lf 117111747289283) (lf 8191029983444245594120) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 8191210137324945391642) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 774702706307989528) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 1144014369366540342) (lf 16040452263) (lf 16040452263)) (node (lf 13758980237) (lf 7969660049559096819724) (lf 13758980237) (lf 13758980237)) (node (lf 1148553160883421374) (lf 855785095276511268) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 32437673615379) (lf 1143997876692369432) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642841239) (lf 7822338327135587500096) (lf 105015642841239) (lf 105015642841239)) (node (lf 48384216547396) (lf 8191291194421656813580) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309873) (lf 7674755355251759988778) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143287027277830) (lf 981879286095626284) (lf 8191264204709729747014) (lf 9740205143287027277830)) (node (lf 864779649745617040) (lf 837764093523214380) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9371810785588751548574) (lf 1144030862041186388) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6376071201) (lf 909828289865531414) (lf 6376071201) (lf 6376071201))) (node (node (lf 3288604689) (lf 9329049672) (lf 3288604689) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 918833286875807796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6912860231) (lf 7453232278088559411208) (lf 6912860231) (lf 6912860231)) (node (lf 139654017433774) (lf 7305658338692754096160) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 3691241495) (lf 9371765728147973521432) (lf 3691241495) (lf 3691241495)) (node (lf 106114751766673) (lf 981884781841825846) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 7305604284502109274124) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 810733702350274588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288719513) (lf 9371927879724791709760) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376022087) (lf 7674566191972782178324) (lf 6376022087) (lf 6376022087)) (node (lf 3260743) (lf 7969876242132420296752) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 7969903263730184568880) (lf 548869)) (node (lf 18143888187405) (lf 8043600157037493141532) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1053947873035337792) (lf 12953526453) (lf 12953526453)) (node (lf 531476438982475846) (lf 7969732111551181389844) (lf 531476438982475846) (lf 531476438982475846))) (node (node (lf 106507) (lf 864790093561856052) (lf 8781623065464292442182) (lf 106507)) (node (lf 2886000675) (lf 9371810775139363586092) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 9371999948313946046548) (lf 35738356162593) (lf 35738356162593)) (node (lf 6308888608) (lf 7305766419586253045782) (lf 6308888608) (lf 6308888608))) (node (node (lf 11879456909) (lf 112159246549068) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 954862083760619572) (lf 129205167038635) (lf 129205167038635)) (node (lf 13826056326) (lf 855785093397463048) (lf 13826056326) (lf 13826056326)) (node (lf 62129789599792) (lf 7453250305681208459296) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 711652314142883974) (lf 837753100420202520) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 1144014369366769718) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 828750301761896460) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 7969930278730879074340) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 85771235328007) (lf 1071964475802632260) (lf 1204363)) (node (lf 1302559) (lf 864776897878818844) (lf 1302559) (lf 1302559)) (node (lf 32438948806682) (lf 116555749425224) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909905947) (lf 7453340371076686266388) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 112711552868493) (lf 864791193341919286) (lf 112711552868493) (lf 112711552868493)) (node (lf 55528894341157) (lf 954857685714108460) (lf 55528894341157) (lf 55528894341157)) (node (lf 6644342851) (lf 128650377511014) (lf 6644342851) (lf 6644342851)) (node (lf 55531914428452) (lf 8781650060673777647638) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 10403094675) (lf 119853613269003) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 9371999930721760002100) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 7674728314962298044424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 7453340377673756033056) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 83569729404952) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 102261427077178) (lf 3557179412) (lf 3557179412)) (node (lf 7583965261) (lf 828759097855049740) (lf 7583965261) (lf 7583965261)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 981868287690473483) (lf 7305793463174249873470) (lf 4630683653)) (node (lf 12819095707) (lf 954848890426392604) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956087) (lf 139646433361992) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794261) (lf 7674539171474529533974) (lf 1794261) (lf 1794261))) (node (node (lf 385055) (lf 102263910432826) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 8043600170231632674868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530236715075) (lf 828743704423596040) (lf 55530236715075) (lf 55530236715075)) (node (lf 129207851638955) (lf 7305703371390492999706) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801187861) (lf 702645112269930520) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 864791190858891318) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 5903624713299868942348) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826908110910) (lf 828753601907441700) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 119309428072601) (lf 981868288362102808) (lf 119309428072601) (lf 119309428072601)) (node (lf 65425170161687) (lf 1144016568390025274) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107586627) (lf 7969849200743446724620) (lf 6107586627) (lf 6107586627)) (node (lf 3309863) (lf 972878685991010346) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 954848888546885643) (lf 8781587032269226901566) (lf 581639)) (node (lf 88521357631641) (lf 810742495758942252) (lf 88521357631641) (lf 88521357631641)) (node (lf 140200686117039) (lf 1144026463994691660) (lf 140200686117039) (lf 140200686117039)) (node (lf 8523604059) (lf 6494019608349008805910) (lf 8523604059) (lf 8523604059))) (node (node (lf 1695903) (lf 119855827861576) (lf 1695903) (lf 1695903)) (node (lf 12416491657) (lf 918833285130944564) (lf 12416491657) (lf 12416491657)) (node (lf 954875284410613892) (lf 7305631303900850290696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291503) (lf 7674755346455666966554) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 810731502655930392) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 918834387058524214) (lf 62126769446957) (lf 62126769446957)) (node (lf 936861435992506508) (lf 6272568601973985820684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260675) (lf 972878685588357156) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 7527046286976412385308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 9371864829330008408128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 7969669061156398088212) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277119) (lf 882806693846089776) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 882809992917844030) (lf 286739)) (node (lf 15944663597068) (lf 7084387479601361141788) (lf 15944663597068) (lf 15944663597068)) (node (lf 1515701) (lf 9371999937318829768768) (lf 1515701) (lf 1515701)) (node (lf 5973385289) (lf 7453250299084138692628) (lf 5973385289) (lf 5973385289))) (node (node (lf 1155211) (lf 918833285130780683) (lf 8781650089261079969866) (lf 1155211)) (node (lf 11476967587) (lf 94564711465004) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 119854284439642) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 7305793441184017317910) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940553) (lf 981901273039798283) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 9371900851529957670964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 936849886690279432) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 7453277327278972731424) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 864774696171208728) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 9371999931821271629878) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 7674566187574735667212) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 7305703377987562766374) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 702645113813434392) (lf 999907981276201030) (lf 1597587)) (node (lf 6375612447) (lf 981870486714122268) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 1053962166686400584) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154083866) (lf 7453376399873705295892) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611185315) (lf 981879283478380588) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 7453205266386399789082) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12013723795) (lf 9060532324) (lf 12013723795) (lf 12013723795)) (node (lf 96768634470564) (lf 7527109351664846848054) (lf 96768634470564) (lf 96768634470564)) (node (lf 129206509478091) (lf 7674737322161552801800) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349911) (lf 7822338305145354944536) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 7822338323837052616762) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027440332) (lf 7969786150348663422988) (lf 14027440332) (lf 14027440332)) (node (lf 3326235) (lf 7969885243834116915238) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 83571944325144) (lf 8191237178713918963774) (lf 11074084997)) (node (lf 14966841503) (lf 981870488190664732) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705567) (lf 8634031101774372962380) (lf 69823216705567) (lf 69823216705567)) (node (lf 1745053) (lf 7453205264187376533526) (lf 1745053) (lf 1745053))) (node (node (lf 1187979) (lf 105562176553024) (lf 1187979) (lf 1187979)) (node (lf 11879637157) (lf 819754095744565300) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 7674512142180183867400) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207784521898) (lf 891813891624452122) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516071190675) (lf 774702703623634968) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 918834384642572342) (lf 11879702695) (lf 11879702695)) (node (lf 43985633099788) (lf 6493920523659648335884) (lf 43985633099788) (lf 43985633099788)) (node (lf 140204310388927) (lf 7305676355290286866468) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161576596) (lf 9371927857734559154200) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 954868679756546112) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 7674701312056231444522) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 85768752300043) (lf 7453376426261984362564) (lf 1630343)) (node (lf 106113677893785) (lf 819749695013699628) (lf 106113677893785) (lf 106113677893785)) (node (lf 140200551866551) (lf 981901273710936148) (lf 140200551866551) (lf 140200551866551)) (node (lf 139652943790286) (lf 828759098526138390) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 1140957193) (lf 9060515912) (lf 1140957193) (lf 1140957193)) (node (lf 1515697) (lf 98962892193844) (lf 1515697) (lf 1515697)) (node (lf 56629748359235) (lf 6272631650169745866760) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361574202983892762670) (lf 6125057710773940551712) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957885309060) (lf 6863008534118911098904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645491191824) (lf 954863183406465078) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376005711) (lf 7305586270103599759372) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 7453340379872779288612) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 9371720694350722990108) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 8634031095177303195712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368533) (lf 7453178241490100633620) (lf 14564368533) (lf 14564368533)) (node (lf 3195205) (lf 972878686393663536) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 972881985465417790) (lf 1106053)) (node (lf 10805813403) (lf 9371783744745506291740) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 112157031759944) (lf 12953526425) (lf 12953526425)) (node (lf 5973286937) (lf 855785094202769428) (lf 5973286937) (lf 5973286937))) (node (node (lf 1155085) (lf 981883683873701940) (lf 1155085) (lf 1155085)) (node (lf 12013854883) (lf 1144008871808401452) (lf 12013854883) (lf 12013854883)) (node (lf 869299194036617376) (lf 9371999951612480929882) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913024067) (lf 7674737329858134196246) (lf 6913024067) (lf 6913024067))) (node (node (lf 7674638256168252833928) (lf 116555078336523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 981883682330198068) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 7231979435594699227144) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 891813892027105312) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768329) (lf 864774698184474648) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 7822284280641524072506) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 7969732107153134878732) (lf 44535523156041) (lf 44535523156041)) (node (lf 3277077) (lf 891813892429758502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 819738704393715736) (lf 999910180299456586) (lf 872488965)) (node (lf 4228112407) (lf 85769423749148) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 128649974808648) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070923) (lf 7969903248337021779988) (lf 14967070923) (lf 14967070923))) (node (node (lf 7527046286980775231620) (lf 100064618741814) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148056197) (lf 94565517000748) (lf 12148056197) (lf 12148056197)) (node (lf 14161600707) (lf 6272523563778688778248) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 7453223280784909303834) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7748434236364146507923) (lf 6862891440528599253016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 837769593094619190) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 7969903241739952013320) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114783927) (lf 7674737335355692335136) (lf 17114783927) (lf 17114783927))) (node (node (lf 119309428007063) (lf 918817894384107544) (lf 119309428007063) (lf 119309428007063)) (node (lf 99517749035156) (lf 954865382295502906) (lf 99517749035156) (lf 99517749035156)) (node (lf 14027440272) (lf 909828289194442764) (lf 14027440272) (lf 14027440272)) (node (lf 3277089) (lf 7969930279830390702118) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 810733698323546123) (lf 7969885257028256448574) (lf 13221601413)) (node (lf 2214846493) (lf 85769423978524) (lf 2214846493) (lf 2214846493)) (node (lf 96114251522628260181950494) (lf 981896876469731404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 778331) (lf 6272631657866327261206) (lf 778331) (lf 778331))) (node (node (lf 1695889) (lf 105560632983563) (lf 1695889) (lf 1695889)) (node (lf 11879637129) (lf 8633913994989921583156) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 7305586267904576503816) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 1071957876719599642) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 774702705502683160) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 100062403821622) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 7305577262904345001996) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204243271870) (lf 7305703376888051138596) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 1143997876692353048) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 1053947873035092032) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7969903243938975268876) (lf 1744981) (lf 1744981)) (node (lf 3178801) (lf 7453367404769078444074) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328710700) (lf 8191291225207982391364) (lf 79791760533807327459983364)) (node (lf 725166411895472272) (lf 819749697698054188) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551833759) (lf 116555078467668) (lf 140200551833759) (lf 140200551833759)) (node (lf 139652943691934) (lf 855785094336987158) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 2214731785) (lf 6845693963) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 7822338320538517733428) (lf 1400875) (lf 1400875)) (node (lf 5302181955) (lf 7453223270889304653832) (lf 5302181955) (lf 5302181955)) (node (lf 139654017663150) (lf 7453223284083444187168) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 30238650343447) (lf 819738701776470040) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 981884781036519478) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 8781505953182282924068) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 810733701544968220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107974297) (lf 981890278728876096) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376071239) (lf 7010483405318030360596) (lf 6376071239) (lf 6376071239)) (node (lf 3162439) (lf 7453340386469849055280) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 909834889216999492) (lf 1597573)) (node (lf 10805813397) (lf 8043645193033766928412) (lf 10805813397) (lf 10805813397)) (node (lf 32439015923739) (lf 981901273039798344) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 936849887495585812) (lf 5973286937) (lf 5973286937))) (node (node (lf 81000834017446539126980612) (lf 1053941278180196404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8338730055520019054755) (lf 8633995055385167888428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115221553312) (lf 139646433280100) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442787) (lf 8191264178321450680342) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812127763) (lf 116557561593940) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 1144013269855141940) (lf 26941055082509) (lf 26941055082509)) (node (lf 396360752573235268) (lf 7969849198544423469064) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1859763) (lf 999900283084193824) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233365) (lf 918817891968155672) (lf 48930482233365) (lf 48930482233365)) (node (lf 6863008549520194945170) (lf 918836583665827898) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 828755799320117260) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 83572212432920) (lf 1071971072872398928) (lf 1409392645)) (node (lf 10805829783) (lf 9371864809538799108124) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 7517028424) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 8191291198819703324692) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647185) (lf 981886979388424203) (lf 647185) (lf 647185)) (node (lf 56628540203047) (lf 1144008871808647212) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 7969624018563054534664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830449360938) (lf 7453232287984164061210) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 29139004497941) (lf 8043483061248158040088) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 7527136373262611120182) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226456714) (lf 8191291192222633558024) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16510550200) (lf 8781559994178788212768) (lf 16510550200) (lf 16510550200))) (node (node (lf 119307280490633) (lf 954846690732048408) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 981886980059775034) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107603027) (lf 1071957875780075532) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 85766739034123) (lf 7969903271426765963326) (lf 1105927)) (node (lf 2214830097) (lf 1144000075715624988) (lf 2214830097) (lf 2214830097)) (node (lf 140200686117051) (lf 112157703045196) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 7453223278585886048278) (lf 1040479) (lf 1040479))) (node (node (lf 1302663) (lf 116553870278663) (lf 1302663) (lf 1302663)) (node (lf 1368201) (lf 8043645206227906461748) (lf 1368201) (lf 1368201)) (node (lf 116561924366530) (lf 5903651732698609958920) (lf 116561924366530) (lf 116561924366530)) (node (lf 69826572574799) (lf 7305793443383040573466) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626117) (lf 9371720692151699734552) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 7822338321638029361206) (lf 16040583343) (lf 16040583343)) (node (lf 14027432133) (lf 8191020978444014092300) (lf 14027432133) (lf 14027432133)) (node (lf 3162371) (lf 882806693040783396) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 1053925883205468184) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 918839883811356736) (lf 100617327796375) (lf 100617327796375)) (node (lf 48384216547348) (lf 5903633724897170210836) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326257) (lf 7969903260431649685546) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10268778629) (lf 819754091852234763) (lf 7969930297422576746566) (lf 10268778629)) (node (lf 864779649611399312) (lf 9371783753541599313964) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 9371810785588751483038) (lf 1053958868151615572) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6376005665) (lf 936849887629803542) (lf 6376005665) (lf 6376005665))) (node (node (lf 5436088337) (lf 139647037456456) (lf 5436088337) (lf 5436088337)) (node (lf 90068884532267570048622602) (lf 8633995059783214399540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217785703672605851654) (lf 6494019600652427411464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712696787118) (lf 7453232291282698944544) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84022336846697872777953286) (lf 7084387477402337886232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 9371927874227233570870) (lf 12953460881) (lf 12953460881)) (node (lf 14027448523) (lf 7453178237092054122508) (lf 14027448523) (lf 14027448523)) (node (lf 3260685) (lf 7674755351953225105444) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 105559962189888) (lf 12953526455) (lf 12953526455)) (node (lf 6376022039) (lf 7969714097152671875092) (lf 6376022039) (lf 6376022039)) (node (lf 3293511) (lf 7453376415266868084784) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c937c7010b5949b62438264a4d7064c03a52698fee1db2933c1ff04e9499618b836aa4c712a49215261800a01d28c2d1850199497e1a0914ea4bb045492d48059046201292dc093069a03aa29fc0950a7d496608882768a8302542a0525780da0d3c075525587864592929c301001e0782928c7310e29493e01b809ea49b471c3e752498ad601842549248a4970184924c51309fd491e40685aca2b7456c066478f8f1e0332922c0cd0f0a20843b68078a4871ae42965241887e099291fc785019917f62fe8714a2a7454c161522ba4560332900c09b24021f1a91ec4ad0be2138291ac061246948ee20e8450a473471c3ed523780c201f291ac03b00e948ce0cb80f706764592918c06122ed48be2438370a2cb01848c888170f8e0b04007800522c9464603087750f4646428c2d185058948b63a18454a4571e2c3f3c81b0fcd48a608f8231011610741e181e12422461c3d4516b802a03348b58762a44f205c3e95225824a4882911c0e90b6d4886035824d030d4876119808924391fc640f87f0a43f04948f048018fd6200290ec45103c2486e3f49219902e1eb28d3d1a70199485e3c380cca2db1074066916d03c147268e48264a42b0184077809b00ee484e8e3877ca423047c0bf42fb883a0bea907c5c1241b195c317520b86a211fa904c08b05f5481e40d87d0a40b026c901c7d32403205c3c051ff811e041c19591b4a3fb205c3b451fb893206ec24e51f9a30e1f3a8fbc78d019947d61c383a6a1d71f2c875836aa3630a1c8d8914ea3e70b3c1f451f18e5247be32f8748a3db0b9424c51eb820a45f23c9c79310461dba8f4c3870845479e2c280eaa3cb164433a51e3820645fa8a2c0d301b245128f0c06b04960f540c251df838612448eec10b04e9476e1c383a4a3b30bf48ebc0cd22d61f328eac8210f95474e0cb8074a3a312141b851cf850e1ab416351cd811603348c2914ea397207c3e151c98f6a471e40f8770a38b080413251b980ca46e28e1c19704c94706089827ca37f039c24151bd85d20cba8ddc7cd23160db2871c04d21c546e601c80748ef7208c3bd514ba2960db28dbc109236b015405751b381160194143919923630bf48d7c7c1235b208c3e65185a30a1f0a8d5c065233146a61148203019a02748d3c78510421de28d2c0f3063e0db28bfc08f009602ba4f5c9eb13f20a9c529476b8dae297a3b0c7bf0f8e1d843b5876d0ffe45fa8d1c789019945fe8bf8078a343033427f87890ff7207c3fd519f8496467603583d50315466e3e388170ffd466614382c2a32f0be45e4519581d6009c0c35193823e460a8c8c075000605fa8c0d1810199463e04d836b231b1dec8c5c8230fb1462604a857f01d5460e8c180cca30f207c3cf5185903e1e228c1c78b21c205fa8c0c78d06de1f763b587dca2ff001c27f517d811e08748a2517b90421e6a8bcc063007603dc0cb917780ea452606691490ed945d640d87aaa2c345843df5173846205fa8b8c8210f7d45be41187a68fef20843fb516d8f4e45ae4118786a2d3124c23f515ba2b61e320fcc09103f1459e09281848f431e8440d87c4a2cb05fc03a91638f364586410876ca2bf09940a487b322bb208c3c951518126454286cc09521b1456e16091598ed61f1a8abc6910d75455607f8264a2a71f1c066876b0f1945461ab831083fb02440fe514f850e0b020fec12d03f945361b5914b819a1f5c8a4c8210f09451e172849ea28b014c057514381aa120a8a0c7270e8d11f604881fc88f711f4072847aa27f039c23f4299852e0a64391513d8b521a0a89dc27322730dfc24f513784ba1a1289ac1db041544ce1b08488a26316f42ef512f8e5a13d4303512d871a0eca895c24f08fe44a60748676a24f1cd41ff873ea24b1cac3a4512382ae447a890c2630915447e1c7911d88220eca88dc261091544661c7815d0765420e36c84f52105445e0bd83cca22b105439f51138e661d5a888c435086e0e6c187510f8e464436016802f0d41442e398861502f61822884c357061917261aa830e8b7316fc2e484d9002a1fb4410875e8b5f16bc06b85b8a20f1cac22383caa20b183c881c5bd0bb9440600d802f09c143fe21a843921fb024c1478357061d43ee2c690cca1f3117c21a50f784f209dc1208498a1eb0eb40948164a17312d485c50f3812a161c25a8540a1e3101c1d850ef824a0592876c36d0f7e43ae41087d6a1d3034c06b8670a1cf163412686708fc320843f050e581ae039c13b450180de1402871c069021606e404150e190361e8286fc38f0761437606e80e300650a4e14882930e45436e03785870a0143662c48540a1af1ccc33750d583760ebc0b250d3821608fc0d68274a1a3164407550cf8b0643361218670a19700bc25884b302da0eb439150c9821608fc0d68276a18f042c862c069038a020a861c12502cd09fe06880df04f509e613f80d304f14306399873ea17f160c2db50bd81ca09ea85dc3530df942e604a85870a7542de1218276a157025425790aaa16b1604859c06f0ce712b4281466f8ce6039c33750b18b0216da857c2430b0619d2856c069021e020a855c5530afe14ea854c5810a01429e291862ca14b0a5418650a38a4618ca850c5cd0b9e00ca84fc3670e1142761c5843f0841426e14a83550599426632b90978b8218b284ac3670641) (q (ReplayFast.packedGroup 6 0x207c41187710f0e01d403e80cd007a13c42ce9292878f03e41438089067604141e3818f0326389c10e917d062e0bf43e688230fb242bc1b543c7823e08c407c828701120cec03283c705fa1f3c3e687d3103e208c40b87710f0e1eb48dc923500ea01f406681e31c4e3dbc01a84f10ad207fc86a9053086300840178502878f041407c8089011e0c5c18c91eb1ede389c02a91b9015e1db40ff88210f4a078a1dfc08924310a361b784311f223e2c67e8ebf1cca0cf4045841d00c203e4119811f0f362ce41e383bf0f56079c0f0862523623bfc243828d1f6a1fa43e688230fc6114c8dac7410cdd1fa6045833d06020a14313c2e91e950a3604586270fd20c041468714a36307fc045833d020a2cac84b80f900c20cf43f44b2b8116023c18082ff050a0c5c8da8f4a8fd31f34411878725451eae07c8061083a022c19e87a90f56207c40d87710fa20c0417f8005062e1fa48e98efe8fd301848f5926b1c151e6e08f823301f2018420e808b067a1fa40f381e103fe19947da879b032e3bfc0828b2a8f3708cc07c8061083a0cf4908879b10421db4030808b2322205c3e9926106012cae0c790b68ccb199c332922b08ad1fa6030808b0f521eac40f881b0f3e1f4490882ff032e064c18b8eff23d6382a218c36f00ca0d1c2188b39078639147398cd91cd6022411980f9083a0a1c18087cf0f9a1f4c40f8823102e1dc43de87870fb21f8c3d680cd0ad21fa43128b2b1d3e46c47278487245e114c36f87411d421bf40728674a36303e41198105048646c4242927d04ea063c0dd91b91bc549f604481ff043a078408e8de2a363090c1a3845316671d0433a4b2b81f203342b4927d1d3604242db47e981f202240f381e50232000c08e81ff00ea378c0c7805302ca0e841d78e5f06320aaa218c34700ca10c46718ec91d8a391407c808b050e08dc919914f22ca3abc3e18193103e37bc3e791eb062e0bf2218c34700ca02249528233068e3ef47358d01246603e47839165020a3f0c0c781931c1e087485b84310fd209e2218cb3308624a3c3ac8b7b0e2e1b3a1b7d29d165618948d88b3925323e447c58cfd1d7e367419e808b083a018407c8233006e0c6c17f87cd0fa6208c40b87870fb21f8c3c080cd249e026c0ff8203040a3bfc70581bb253e3ed41b790af890a09e21b7c33d08a60dbc3a0859b215e3ec294fc0f900c20cf4951529987864a6472251b1a53a46c494e8b2b011208cc94f8f911f1633f47328d9d067a107403080f9006e0c6c17f87cf0f9a1f4c40f8823102e1e7c3f18781242248ec04d818f032e12140ff82791dfd4a7e119808900ca0d1c94f8d051f7a39cc6d5841d050e047c077803706021f3c3e6881f10461d943e18787002a0b1c06692a9894213e42b492a78a023ffa94fc34700ca022494f92a5883a0a1c18087cf103e1f0c8a7529f868e08cc04486251cd6340491980f91e0e4a7c32b8fe08fd30d1c11980890c4a12143f48fe1253f090c94f86708fd30d1c03282330112199c22a87e9102e1e34951c66501994a767d28ff71db23f3468d8e891b86019419d8089050e03e4118811f006e0c6c17e87cf0f9a1f4c40f8823102e1d943b887870fb21e0400a8079019a0db404f84c309da4a6e2cf9293a092414c85a905c96574a7459591b19d7e3b246bf8ec500ca0d1c043831b23612cae94e9293011208cc94d823301120d1c5958fbd1ce61074143811f2433079c8d7d20706012cae1a382331656121490c80f9252246bc8b28fdf83361cf47ef52a1848619da94fc0650ad216342c891851fb21ab47f1521ba1ca19da599c4371c1e486c599840723ea2b1a90dc6450ba6172c10f840b02d1486611980891a02336420e923b023e486c0f34b2b868e08cc044929f24322cac07c9291235e047c91991651e0e063c121827904fa07fc06b81e30cee1e9c3a088230fc61152595cd01083a10dc5955219868e01941198089090e46bc08f92191a02368c78380f922ca00dc121818f04f209f40ff811303c63f743d487a70f4a207c41188210ee21e1c3bc8079019a165c04e5219868e01941198089083a48628d7c34700ca02247358d71083a453c18d91af05fd4a7e218928f16862df41b3833114e14a7694e8ebf0786391294ec08904664a6494dcf911f1639946ce833d083a047c18d81e705fe481e90387aaa53308cc0448065068e0f0c7398cd91cd635c407c841d050e00dc18d83010f9e1f343e9881f1046205c3b887870fb21e0403a8079019a0db41b5809b013e096c2b4859f0a86393c74d9297822616ca949ced120262ce49498f98a52b205c3f45291868e0194119923b2522453a949c34700ca08cc0448fc31cfa107408f9219a29e079c90c87c6a5231f0c40f87e4a51f191438c8758886310c436784370e3a19145998b4308822dfa59cd28d1f3110c65bd8b8f16921914220872108622ce2946c3c31cf9202e3f5880aa51720843d25201867603cc8a7831b24014a2604380f3063e010404d51fd802a47f43e35287823606440bf5285847e03aa8ebd1d706014a0e02890ac8c5718ac38a5281863e03cc8a642c380ca0b0a93fc069010549f6080856f01991e2e3c580cca4530194914527b822a160407552798b82429a93bc11524eb160c0754a0fa34e027a4ffc9ff088e283a939c37701d51e5e40d8796a4e3) (ReplayFast.packedGroup 6 0x3abc043831b050e48ea09dc233027601940c48d011b463c1c07c8037090e080c9528e0f0a061dc60c792ae8a07472403a4189867a01ac143929f2456062209dc089067a3e2c67e8eff1b3a107407c8203006e0c6c7da40cda4d6459c11f833d00d6022c0668def1d7e338c6bf803900ca0a1c07c831b05fa1f3c3e687d3103e208c40b87710f861f643c0929b229e0dac04d818f027611140c2802f253103360459167047e0cf40358233083a4ad414383010f9e207c0668185031e06bc94e40cd867a022c20e828706021f3441187870f9e207c3e1876500ca08cc017811922fa4aec07c80cd233215a495e82050072005427c85031b9d4af62b48d59006e005427c85031c5d4aee666820519794ad60458d9d1c160c6c08e820505fe481c0f05167847e01ac0d29166a1ab0a3486a8ec91f223ef40448233083a0d1c14383010fa6205c3d68feb256a4ae678792b71c2606a495b92af1c254ade044811d0402078295ac06b047e06bc0c2811925254356278828d21aa3b147c58d01046649ac7838487254a383c95792b383523f0a958c69d00654abe09292ad80d60622955c5610b654a9607c819d040247248dc526ba4ca46de0d78fc2a1ab13c4146926b21aa46dc94f8ce31d5e1e146f792a383523b4294fc28700ca022c19e806b0466107495283010f9e1f3440f88230f861e1c3ec87e3253e06ac0d490351e32343407b8487245e4a448cc80cd08a619f41e286db0e894a7e20e823300ca022c19e8ccd1bf603e4243922f019a4a448cc8453078a1b6c3308744a36f0cf467e8ebf1dfe03e4119841d090e1e9c70581a91f31435603592a321aa338c7578785253e37ba3e5c05302ca45141d7832e8f0b121c11680f9050e0194045833d011e06748dc876d0ee2208440f87850f961ed43ed80cd05fa09949178317063216840ff8eb7236e3b9a86ac06b254a4a7c86a52a5867a022c143841d06021f3441187870f9e207c3e187710eca08cc032811d22fa080467480f9007203348cc801500f215a425084ef0a063cd286ac33d01160a1c20e83010f9a208c3f187d90f0e1f3c40f87c3046601940358ccd1bf603e424380cd233248bc22985690db61d0471d86fd01aa039486a8184a5470cf40358cfd1d7e3bfc07c8233083a121c3d38e0b253f04940c447a7833a08043d38264a4d7022c19e84f1051a49ac1439265031e06bc0d2929d103e1f3c180841d1da14a763b88d0d1c3a4a6e07c91b8a5330a1c032808b0f9e1f3440f88230eca1dc43e18787002a01e48cc80cd09de15a42818ee2a52704148be928f83fe09da935c28d24ca499e0d78f98a4cb08fc0c5c06b031549860828276a1ab046400d841d01160cf4047830122fa1f340ff8823015e1f6493244f189e24352929c06b047e06b40c252058112046409281e1040a384a86ac2f31fd513c614690d509e21e228bfc2e71ea113c619e808b050e13c48bf92051afe3abc18d923b85fa1f3441187d9235d4816143833d240a36dc78c80f30636080c908522b823204948be9219a432080c1008d58a43336341028dfaa40b0a1c902831b06320b9c6ca520583660cf4045841d06021f3441187d90f9e207c3de91af1b1a03cc9088205240a01346fd52118116107418087d3102e1e048be8003013546be19e91aea40b07fc6c682051bf604940b283a1075e3bdc02082aaa2ff45fc1798ed0a2ff0a1c0458065067a08cc20e83010f9a1f4c41188170f0e1eb48bf917d03ca046408e82f3067a01ac70e8f19034e03f40c280cd049a46c632c9036a2ff040c0ff917f062e0bcc8d851d39e32080470e51b18f9a208c3ec833d1e3246be07e848706d5462e17e87cd0fa6208c40b87d90f020dac04d848524cd45f60458233083a46bc0f050d59f163afc2788eff090e03f420e833d21aa3e623d3c08b0f6e1ecc40d88230fa21e9c92950d581160b9c7a58285063243ac18050afa3161f32278c06b047e06b40c2801b09e13ed690282fe89e301ac0d6810b01050a3614684f10f3d1f1e7b782e720251e7e179901289e313c47648f911f7a39cc0448233083a047c1a3828707860c041df87cf0f9a1f4c40f8823102e1e7c3f187ad078e48ec22b81e1031e121412d866703fe3c3c804810b048609d23c6cf5105ce3f0a2cdc0f300ca01a4141831f00820b043e387bf102e20843c687690f021f5c0668015013e0db425084f70b363f648548fdc8f570cf47c58ebf1cca36740458233083a047c18d82ff0fa6205c3d681e10406081477f90e31c1513c61b784f10f130bcc7e144f1867a13c472283c3050e022c032914f0f86207c3e782fd0632142675b82e71da113c6143808b067a107418087cf103e1f0c032833d229e0bcc59c43c7846601941e1921086df0bcc7cc428d86de0a347d28ff71db23f3468d8e89202642641e3407d81f201d401e904900fa023c18b80b30ac2417433f851320c2414c037858d0ce50f1e11880f9050e022419d8065078e3c9c0cb84f103fe0804713850923660bf43e787cd103e208c3b887870fb201d403e80cd06da00f4279929a8a1303e419d8065011e0c5c18c8f6f00aa02bc05b80d101ae04241d7905d0f56207c3c480cd0ada414c28487e9805e19340b6467380ea00f433990488f57065c032877100fa144c283905289e3065c08f8231011201940f187a90f4e))) (q (ReplayFast.packedGroup 6 0x3c145828905063d44330814d1c1e19ce0928186829b00dc079808906760194339921723461dec8ae916f238e02740f081e300f201d40d091db029a16fc26785dc8ce700dc07985690ce61db43b7928b22ba07840f191db029a16fc38a86af242119ce90f80788cc307fc10286611c1d166e3c680f306760104141831f05821f048b8877b0fae026c1b581ff090a434a276cfcd07ce39ac1dd80f3067608cc044811f0b36340401b91b709d9166e19d82e70b363d42330c12521d50fbe3cd8287067601f404183bb07de35fc18d82fd0f9e472c88443ef850e0cec1f7830105fa107418d8dc280fb1e6c04183bb00fa2caa284c19721e901f6284879b01060eec03e8ec51f9a340404482330ce63c1c2438821229e39ac70792b30776208473581251f9a03e419d80651f8648847f08661058246de141905f85d23d42330c4870f8a45643f391f70cc21152339c0f9067619cc8db833b01f219cc11f8fcd046602241dd87851c1e047482f82831ea20ba47e1521f8ad213cc908c5071fb1417e11f87851c1e00e407c833b09db019416087c122b21dd48fb856900f21d8c25084ed0f9714047ec4785843a4982339c1051f9a08cc1dd83e71cd645940c781931c1e087485b92611fc2039c3e5802f0a02180c7ec407d8f360cec284806501060eec045828724221e1468d8ed91e4e03e4410822909e244247448e270f82456403591ad0eea47dc17e856906323dbc03e818f035648dc339905f0a2a414a03ec12500a6023c03e81a320be4884830857920a6404c092806b07b20f441d7816b0bd21c8c14984b9006501f607c807d246e04242ce905ca43b0c048d687e28f0b0a1c045833b00ca0eec88487c10f8a45648d687e7060210746718eaf01f21e142438821045a37bc22a8e4523ee4a8c092866124423baa908c28706760eec082921d22121f048d682fd062e0c649088f6ea43b0eec0828287067644243e091ad06020bf420e831706323adc908c055233702cc32880ae9f4b04748be45098f36020c1dd850916573fdc7648fbd0fd30d0c20e82870f130c041f7c7cf23960b021f3c3e70e360fba284c5090f111e9e162879fa33613fa284c79b0676020c1dd828722121f048d6830105fa0c643cf841d0a111e6e04183bb1d7e3e947c58f91083a0d0c119879b1b3a4ad418d80f305fe1f4491387e70f0245cc24284871dfe3e640dd87a719fa00dc04d87ab83fe09e23d3cd9d01e63e2c18d8ebf0f560b9c8698f4b03fe0a14908479b9d7e3e941198f8b068610747c880830776023c1b78cfd01f21e6c732806b16563bfc24384510f4e1f8c70591ad00a6049418082ff0502003c1428317006648747a581ff016e1fa41d78f9896573afc3cd8e6524ce3afc20e82330f36399411f8221020a0d0c13a8b2b090a1f443f3845080fb018403e47a784521e9a90ac23b0cc91e9619c87a4a4230d0c90847e9803e1fa28c7c087231d48060439200a40b021c9404a0f810e283a8a9c06522a546160329184a35303c48d445b98b8e16e2865c05b2195479e08092708ec3019c3b05179845645e28bec34322f90bee04582faa3bf0cf491751cf811a490a8e4c08d24c546e603391cea367021c90a50f78ca243da8ccc22b250d208e037927a904308ac919481f8ada492a40ec087249d206e1a091b280f3018403c407580c201d203dc06100f501de030807683c302240f042c180ca0b0204fc087013d0bf604582fc83c702240f141e78112079a27fc06709fd026e043809a8a53023429441e581120792163c065058d0b1603282c482ff018c0bf4527811a149a295c08d0a550276043809c8143021c05048178b4e1532180c08b060114b6046852c85ff022c17f4765903e1d923dec81f0f791e5640f8794902b208491f475f90421d7a401c82110051fae3f588148feb1fac3fa47ef902e20723dbc81b0f6d1d8e41187628f77208c3f7476990461eea00ac76900291d9e3b380148ecb1d9400a47638ec600523afc75f0029140e07b80610a0545ce20e8233068611428a7c061045203e40ce80390402140a884c06524bd43d608f806322e543ae1d780590376059286dc229256d435612091de8b93024c2e450a981264422852c05921e9426e03790a89f6b043c85847d3822642fa29dc0950a7502de04780b68167023c059453d812a14f2166c06d05990c560498314861b024c186430f81260c3a188c09306211f3604990a48627024c189418580d606120c6c06b031902c604780b0815f023c05740b5811e02d20c3c06b030d07de04881f683eb02440fa41fb812207ea282c06f0a09141e03785068f8706a490f47bf896a436a3c3c051218d0a36036909a819b0d7c8f34083851a03347d28ff71db23f3419d8089050e1e1c79380fd0106370c18d820305fa1f4c40b8781013600dc02087c71a35020e7fb87871e4e3b647e680831a3613c471392af0352404a3d2d0eb05f913c607e8229050e022419d8065023a0674100803923721db4410875f0f4a1efc00a84f1256d020e04181b32025020e025810300d6020a3c3d265035e404a278c1e32332453c34b85c7083e04ee3978714819b0a3427890d5019a3b247c88fbd1b5602241198347083a0a1c18087d3102e1eb49028feb02764ae20c4c1a9255d04ee035823f035e0612066c33d019a04ec75f8d7f1d8a) (q (ReplayFast.packedGroup 6 0x7fc0f152c584464ada95ec31925794ade02980af256e0cba961c18f0326393c8cf8f18a583092c0c552bf8f0a005478c92a3257b0ba477b52b98836481e0f0920706014ade1d78055016219340b752b59e764ace2b892618ade3cfc3a98f3c8f0b0054041807d0f0a063c120822124c14a9614982b8a4cf471c03c4fa98b1e42ca3c2c24101f21e148f5821d062e3ea42428e3b820a09ea3c2c7851c76499c02a92a3020a0a1c19c8e1d023a4a6c01c876d0ede47548ae82fd06020c5c05781ff24d538ee9338055020a03e41438339092206ec0d781c71c761f048ac91ad0eea0bf494d92371c560c5c71b851d0166158471a4e3ba546041412080f9050e019419c808b05820eec94f876d0ede47548ae82fd06020c5c20d80af08f207fc1af8e3b023a00e49354e3ba516378c71d8231023e20540f185710afa189471a90cf1c714a7e07c929b246e38ac71b851d0a2a38d485a8e2ea4cf4a8c7b192a3020a03e414380650672022c0dd81af250e499c7028e5f03fe0c5c08e929b007208c4057876d0ebe205400f80570ad23de425192818a023dea3c2c241253e1e12715c0f9253601d401e8e2a8f0b4a8c14383390f0a498470e81ff25014a8e07c83390632463a94fc105253b090494cc49104f94a1e143833924ce0c647029281823a4a6c01c927b8eda1dbc8ea915d24e30c04935d1db0291499e07c82870672463c17e8e050f9e471c94d47d98ea611fa0e1c35f0ea9005603e801501e61f646c681c3197948ce25184fe838703cc6db80ed0922070c92547d9802a48cc03e87d9020234d40768d0d0482124413e81af038e336469b85f91a72433c325827aa4c703a423c47d980fa090407687d9043a497e0dc82768fb31f6418b822123c51f6604182eb050e0ce417e87cf0202019404587d9035a07140e18e1d1cfa40cc7b19035023a01142fc85fb0eca40dc81484a10b0614023ecc04b01da49fa00ac083050e022c03e843d0fb20054927cd8d0f130c6c3c45243849648fe0928184802b0a1c03283390116490c65e831b10360bf43e7922723961e0416083bb247e459c66c8231023e47dc27e85691a5a140425084ad002a010c692523f997a4aec91f8ccca48710f492182e71b6e0c6c143808b0f11492e120827ca48710f4143848b01162cac3d2831b1b2948fe01f809a8fb31f64919d23319d146ee19c91bb05f9133614383390632206c26682fca4670bcc78c4d9d8096040c04584850f4a0c5c8f1865101651f66041807d1b3a34343ec831923230ba467b4fb38ea619da406c815101a184c2d647d98922090414380650672022c40d82fd0f9e46b491391cb0fb20b041b683bb1f6606bc0e38cd91a6e08c48fb85f90db634e469d91638ea60d7c2404fb3820a09041108274899b0a1c3e787bd0f2a489c032808b099936767d98d9c9c170c647054fb386320bcc7054fb1805a04bc1d982b89dff44243d090f49ccb0d7c0754d9d80fa36740414e0b85d63d8a266c045002a0ab40a58697099a1a8a6cec28701161e9467ec43d0915189e08f82290efa1de43bf918725161edc0bf81e104ca0eec1b7c41b090a11e2041c0831dfe03f403e836f19fa189c6ce831b040600dc04d877d1f32471c8b180751c16065c3e18e648c4f189c7cc45a18b420dc27d4c33901160dac3d287db000a3d2e8e380748f1b08a410080390a05189e07e8339087a458c70580530f8639947a581c11f661e3418c86268f1b065c114878d23221db403a9237007a147428a8fa91f623eac2b084ad09c546468ea82ff0e62107c1e54f4b832e014c07e9191062e0c647a583af236e07fc9088075246e00f47d492331f6248ee0848561016548ce28e85131f663eac917c5f1243f12b42725211823e08a43b6928b2132078a8dbc05302de193405b5191867203f40cb8627231f0a1401d917f85fa493403a516380c203f41148339011608040ce811d007201d43b6876f251620548ae81e3029616fc875c6590c593fde02082851f9b026c90182fc9657022c18c82850f49020e03e808316563e627a8c11304ed2cae21e8d9d0c4e03cc18d825301160a143c4c48b0f49020e041807d0f123e623cdc4b309621c8a3c6d19121ea489c87082fd0ee6001403a4789877609041ea86611cca382c1798cfd01f2064c01c859b80ea458c87a40839f320dbc67e80f900fa0904041859b1c1619860dd87848b37124408282410cc206bc732859b03fe09ea330c491020a090413a81ff0b36062c732459b80720474118819300ea1db43b7917b22ba05fc0a48597870a0e92041c0f9067200ec18c828505fa1f3c8e38075031e1e14705873d03423eca03ec0830f3601f47648fbd1fee0a1c1a183ef883a0eec3c4414d840a3e9203ec07d0f36020c0a683ef1f9a3f0c6d18f07090e3b1410185971ea208cc1dd859b1a0200dc410914f0a0639ac707818f024a01641d781650c9e05aa2cdcda31e0e121c762820322fe165e19d84ed81e6010418f918e829b020c3cd83ef1d8a01f46d184ed1f9a0eec2cd8d01029a3f0a145d1492535053601b80f30466022419d8065029a1f048ac877b0eea47dc03c856905163d44330809d0a86165c94b8fdc851700dc07991590eea01e48b887d70f821da43bd833b05060c7c156881d06da1344144c5a50a9905360d7823f04660cec1dd82c1058a) (ReplayFast.packedGroup 6 0x4b26923831725463dfc1d78223236d4ae601884e2a363034c8cf819d032e46746f14ee9802a3aba702d1b120160bcc03e843d24e238146718ee7253a37bc0e086811dd138168d89271031e402c03e81c92572014c02a8e04a573063c95c87c30382491c18b80af03fe0ba495fd2a301fa397c7bf8f812422147491b5247845203f414380650672022c17e881b248e1f3c8d691c7242e48dc2b484f30a0e41ea95cc18f233d4a7e2788e34a4e3063c805828706720bcc00a8ce31d5e4a8c0dd81af038e3adc6f78e45253e015401c929b02360c5c3b6876f015e47548ae81ff24e146c680582f300fa10f484691b119c64a7495bcdef0f8639140cb92a305d23ada94ec287067249ee0ce929b0eda45c48ea82c1060247861c58422a3634234805807d039246c400d805300aa4784702819d032e378a8d8c22901fa0a1c03291b10f8649ec940c1971d364a04943c2e91cbd4a0619c808b063200ec17e91bb0f9e46b48e392170b3e01e293dc28700ca0ba4951822901fa3dfc72f9247062e02bc0ff9211246e147439e8f80a48f0ce404582fd23761f3c8d691c7242e167c91b51b1a322467e1748e05a5464a1c1008e04a32306740cb919f1bc54236805828706720bcc03e801519c63abc120849104ea19840ff8def233a00e4722819302364a8c93d929aa0fb45ec3c8500b81063afa804c56f2016093c804500b8ad215c4075835f201538de2b78e37049e3f82732c815248d38de2b4857101d60d7c7f14e0b809649fa6cec35f0df9203600a80fd01060a1c03e8d9d1c16203269bc5db0295203607e8229050e019419c808b10360bf48dd87cf0fa246b48e59175242e387416090db0db6080408e83bb083640e40f1847b0ea646c20e4c015010601f40e4880d01aa034c06b8103021234d471b81c10d0234da71bc7c319b2047c02980fd04520a1c0328339011638dc8fb9159244e1f7416083010776106c6ea8479090a0dc43808d3b0cfe464271bc56f0ae234e47d98d3a9bab120c20d8439240e0e3c1ce81ff02c9203603e8083002a072402980fd04520a1c032833901160bcc71b81c11a6e37543e18cd900a620342b48287103646ec36d8d3b06be1bf42fc91909c6f01f404180150392088c03e8083002a4adc0e44dd5a3ee489c17e880d862e088c05747b98ad215bc2b685711a7234b469d824f00de39920e4c229050e0ce46ea818f0392040c0848ccd1a6a080408e92b90f7107266ea818f039220323c2c2290fa246b48ba921703c615a431286591a72093c33846eb8ae21c048fb84cd8fde1baa0e4c18f01fa08a414380650672022c0258d9d0366072426682fd06020c5c18c841b015e02cc0ff82e71c0a397c7c0811d1dfe0eec23d87851efe15847bc80470bb6052c3c89171102a1d7c8d58569094213e49404785863203f433f87851f061d4c7c244cd81fa08a4032833901161f448d69175242e15a471b8201023a078c3128659099a41f412782e71f0541f694e907d0ce2423294ec2eb1cbd41f62fd86710a0e41f271bce371bc617ec927c5071c5d1ee606980d501fa08a403283390116376c23c8483090a09943d887b9102a1c048e8c56f1a7646463a98d389bb70eec1ea8eff19b11ee606980d506721ee43d887dd23a24b126eac287067237546ed82fd063246446668191233e33620e1c1c308f146461738e050322467c72f4ddb850e0ce43e791cb05820eec1798ccd03224b0466c4dd98f2e1d9a6ebc6cf0d3e0ae26eac2f3101b3334100811d099a46423d2c21d0f1306ec13a4785850e019419c808b0ae21c048fb880d244e150c17e8317016500560418287011601f421e801501f21e149278785002a03e4041833900fa09043d280d502261e240c78273258a1db403a929d006e06ec6db478981f20a1c19c8dd70f1240cc6db831b006e0bf48dd87cf244e471c3c080790b4a20723c4d2bf01f20a1c19c808b087a12443e1878904820a1c032808b1baa35c4118811f2592106c23f8479077644248ac91f70ade15c46ed8dd8a5930c043e891750f56078295fc28706724b246db831b257e475417e52c984820a1c19c8491258a4afc6ac8193233a35c295fc76d0ef203e418d8037103a026c8dd8079040a169471a4dd781f20a1c19c8dd7257d4b1e03a80371b6d375e12080f906721244962876d00ea48dc01b8dd50a3a1cf46eb52c5850e45c48ea92c385820c041dd841b08f14a7607c929b00ea00dc6ac47a58f0a005407c8083050e0ce403e87a5253a063c0dd92bf9b6e45fe18d803722fd4a76120828723164a72959c17b0581376e3a98dda8f4b1e1400a80832566063c3d2818f01f20a1c0328339011606bc0e3929f063635646b88dd7023a00e494d82310eda20543af8569094217ec95ec5011b9d4a7e143833905fa1f3c8e3929ea567020c143801500fa09048c58785253b4a746db518b81f20ce4045831b006e462a3d2c287067236dc70e831b2536493417e4785802a03e4041828700ca0ce4045807d0f0a4afc0c792c31bf63c643e192c51c9e035406980d7021208c408f8f3b0f4a0eec88487c122b245bc8d691f705fa15bc959831706323cf477b8679075e46dc930c625258d1e963e18e4f04624af414380650672022c17e87a5237646b42428701242e498424052c58f0a01f400a92bf258637ec0c792c4a58f)))) (q (q (ReplayFast.packedGroup 6 0x8a407e87d901aa034c08490330d0240d42d08075246e00f4289901f245e40a22d0c0fd01160cec03285a08fb313c4029822901fa1f647158317015e02cc0ff85612422381480f47d981fa40cc9238317015e07fc908867f00ea48dc81b803d0a26407c81487cb895a1b6e2c6850089e313c470e428b8f96040c00a8083014a01f470581bf051608a407e90350fb20a1c045833b00ca0bf48dd881b235a485c2b486db0bf240e481b880d8ea636723ecc3170446478a3e5c0a510190a2e0818e0b034e39f2052c07d014a0a2c7c88ec91f7a36ac0448e371e1e08a40788ebf1a0a1f2c01b87d91c261f0c7bf8e729d8b4a2c0f147d98f961f6275fcdab1f220d047648f0f040603c473582e71eb139ae18e8ff69c6f3ef41438ec9068236ac24882f31a0a38dc70981bb04f207fc6d1831d1dd138de12087d9031e064c8ce8e729c1f41f40a44da3806e03bc7e647d9840a047401b80ef050e0d0403a876d0ede47548ae82fd06020c74935428b814a01f4041833b051603f43ec8ec51afe0a1c18d82fd0f9e471c6808def0f8639141798ce3006e065c03a4d0181fa081c01f8e368fb3340475f8da30fb206740cb8e0f0f8639aa3ecc037040608a407e843d0a0601d43b6876f251645743ec8e0f0f8639ac08f8821213a07823ecc11d0fb13afe19d82871f0a00dc75f4f8589e235643e18d71032e4a8c1748d949e0f065c143806500ea1db48b888150ebe46ac2b484a109fa4af2680cf0705e634027c0c54b01393c1e7c08f0705e632f466c803f0f8633327c0c28706760194179811f011203f465e831b04061e1417e4f07850e0cec75f82f319793afe07e82031c6f0c6c7e6428b81060cec052807d05163b146bf8eaf050e0c6c079824105fa1f3c91391c70f0238dc671803700ea01e440e91bb031e16948c581131dcd38de17390d51d6e07fc7fb428b8106029403e80151b463c1c12082f31a020a2c0c78fdf233a39aa145c2f31a020904079833b051637547354661835e062a145c03700ea1dbc8ae876d0922090404480650462047c2cd881507760f041458fdd022638dc14186611c1e06ec13e4661840a0e940a4428b8ae215bc7f191631fc1020e75f80831f15029603e82f3014a3e447648fbd1a0a198478787cb051640143e580f7045202241a08287087a3e0403a876d22e2475488491ab06020e2c39783cd01123dfe08f8f7e9f0304241a0828700ca00d401e8ffb0ac202cc18b82fd10361f3c8d691c7242e42d491b84f31ffd3dfe1a0828700ca01d43b69171102a1d7c95491aa8f9706740cb8e130f8639ca145c0f70452023c3e58e7304961f0c709803901ee08a404483410f1a01d4242876d0516035496247cb823e02243e5803b1dd30ba47ac47cb86820a1c03280750eda20543af85690ada128495346619d923ef471786611ce6384c0c98039011208c43e5811f092209041a0828700ca3ba403d876d22e24b143af91ab01d2128427d92a69dd312441208221020a09d47bf81c700ae3ba27bfc10504ea02c40e385611dd3401c28d8ffa9d3b16042d847cb89220414120808f200a0a2e07d834100ca01d43b692c5102a038480440a585e601f40528f8b1d8a340419d808901f20a2c70787c31cd6047c3308f070f96417a71bc56922e2019416184fd1fb2140485a84a11fae00f43af47cb832e01941419235007645e43b6876f0ec615a48b884a1058613ec3e5466184821982145cec5087a047401c828b1e0e08040ce929b0eda1dbc945915d0fb3436c0a483af870e1082145c28b1fba042401c8ec5023a03e4044833b00ca023c12084911c5e39ac11881930b364a6c1dd876d251620541d78fe30afa3f84867926104f50ebe2b4835f01d6120403787531fb215e47f0428b81f23b14044833b00ca023c1458f07045206748a7929b090a1db4945881521b60ebc2b8856f083603540698fe30fb23f82145c0f91d8a022419d8065011e04141d78e2f1cd608c40c9828a9c5f09046eac1af23390ebe71b856d00de3f620e4c1090446158c05840a5814a0424805828706720bcc03e843d075e03f40e48ce3253a37bc02987c31c8a065c410822b078238ac18b80b30ac23b8401e80750eda475421183008393029408483af201601f40e48dd50f8638bc0d181970e7a3a72717c7c300a608a408492a31c560c5c05780b303fe158494392a301fa38bc01e921100e938be1748f789c5703f4084828700ca0ce404582fd10361f3c8d691c7242e01d491b8569007a13cc2d985610a0e41ba702c03d00e937568cf818f23210ebe938908c814b3814082900b05e601f477480a519c64adc1438339087a49ea052ce05020a3ba407680d301aa402c0328339011601f40e48229014a063c95183af0382375471585a18eda1dd440a92c50fba12142d04e2ba46e14741748f809bab4a8c1748f7e875f063c6ea929f031e08a41d74dd581a6035419c914f25361214375d2c50ed90ebe07680d700ca0ce404583af0eda20542b6924e875f03b406b92371c56144c8598e2e814b08a4076828700ca46c43e1928123621f0c02980ed2546491c96483af03fe029417492a31cbe4afc9088075246e00f42898f79247a3dea1d7c3170f86014c11480ed01a6035414380650672022c33f83af1cbe3e0c08f8821077637543a087530dd63e121d7c3af236d) (q (ReplayFast.packedGroup 6 0x2742a185990b6a417227cd28b09f137361a0808b00ca1f3c8d691c72396485c03a9237235615a401e803709e637348598dce9ef3005477484a709ee3de48098f7902e2453c1a08287246a3e163b6917123aa44248d583010e5e107c1e64f7b86820a1c0458065023a00e410080750eda4a2c3af81e30b8e3e2a7bcc341050e022c032841d1f0a0c040ff87cf235a47fc8e391cb242e48d403a9237235615a401e84f31ef242cc7bd44f9823a08143af81e3013a052c34b84f90b8e13242554fdf850e4a441dd8db722ce05360a68e1c89ef0d0414384f71d1210747c2830103fe1f3c8e3923500ea397c01b90ea89ef0d047ef91650786404c08f84f7229f0b847b744f7868245941e182870116019401d92350eda20543af8569094213dc2809052a1d747fc6b84659862e0cac8c78f6e894f3ba400a8659094e1f1a873c6f10ea9129e1a08287094e034c08681070222045465e8ce91a6a080c11490e719b234343e18ffb199a106c08e9206a1cf08a41a88341050e022c032811f240e106c873847908fe0eec87a90e10f1615c48e850e7891e3432846c3511dfe0eec686848f08f1129e1a0828705e2129c6eaccd91a1a1e2612587c31ff6333420d83010fa245d486d8dd519d1129e6868341094e32f43c28ce9040639ac1708cf68f0b123c1208ce303fe1e2495d44a7891e047c1a88341050e022c032908d19d2129c3c290d185fa1ee618b8380894f123c8468ce9011e047c1188341050e022c03281ff1fc208048ff8317199a33dc17e80530f9e46b40589187242e43d43dc83c9078234d42b08d2500921d942e184a70e29423667181ff20bf090413d500983fe081413a81b91c393fee1258351091e0f5423c4f7f845208c47274ef786820a1c0458065234647dc8e592272585338e120849306a20d041438231023e481c20d847907763bfa32ccee906820a1c0458065002a19640868107022204546718d1b19d232f47fb8d35083a080c90383011efe000c8d68779242e166404e4659802a19643e3c7c719c536ae03291990f46456488447c785da3b4232ccee906820a1c0458065002a19643e38ff7131236ac68d841d22fa0c0409187d1235a45d490b90eb03c936ae1a08e6b05c60bb47b14989812e0d0414381ff040648646748f27009a107418087cf230e1ef41e38e4f2456069c17181651dee0e84020831d05551f1e1a082871fba1f1c68d841d029a48a41808ccd19b21f3c7fd91668f8f0d0473587c706820a1c20e917d060204643e791cb131236ac9294fdd812e0d0414381ff040a34ec68d92bb083a0c043e787d1230e1f9c1e38f9119b208fc0d282749a7740241a08287083a0c043e787d123961f9c4c490d3092a3e4470e498985da2ce488446599dd20d04143808b00ca00544c48fdd1fee417c68d8cbd083a48a4047830119b21f448d6806b22ea485c0f285690c4a196469c824d21ce03ac69683530af634ea82fcee9002a40241a08287083a45f49148301023204743e791cb20be0bb470e81a720fb4424837c3bb2559417e1768e7c9fbb26247748341050e00547ee8d1b197a10748be92290602047466c87d1199a08fc0d287e7043a3e4413a4fdd93123ba41a082871fba370c20e917d24520c0408c8d710f9e494c7fdd1cb1b553f764c48ee9002a0bb47ee905f1ff53f7600a82ed13123ba47ee905f843a4016809828722fa047470e4989802a3ba41a08287011601940ff8989200a3fdc1788d1b197a33a420e808f04020c0466687cf235a014c8c3921701620f1c2b48cd900d603ac1268d390ade158c69a500b85da36da804c2ed2025401e1bc91e2a00b26240ff8ee906820a1c04580651ff6346c65e841d0466023c18087cf235a461c90b83c70ad233647ffc06b25093fee7748341050e022c032801500d23fec6e1841d04660c043e791ad230e485c1e385691ae208fc0d680eb086e20e27fdc341050e478c18b82fd0f9e461c1bc90d305da404c1e38e7c9fbf08cc1188e88931307fc7748341050e00541a98fdd1fbe346c674841d04020c0466687cf086e1b348c38989078e33640d48d0c9fbf0d041438fdf1b86486420e804d06021f3c8c383c71ae2069c93f4fdf83fe3f7a7fbc23304523c9a7f1d187078d3f860ff91e3015e33a4029820119993f7600a80e51fba09ea7efc37323c53f761ba84951b6e478c6864fd98d1e1a9a7ebc0ef006e01d27e6c34523453ef607485b09f23121424a91730776459c59c4f8b80c243ac40a4f859efe1db403a8003000a45f27bfc41d06864a2c8ea8f0f001e0c027acc22123fd3c3e20e823303c13ba67cc8ec985de005275fc395087139ce8b787b304c938de22e80ea9c570d4412792769c27093c14540a582ce05bc09483b0802b029400a8fea9c1704940c640cd849601ac0664e058862061a6d5c3bb2211368e3bd87b2802b029400a8fc29a0b1e6c27247d9806e080c28144f18b222032145c35f21a102862c685068107026c0a4807d8f2a1df200ac0a51da2020c143833b00fa0c6c17e92270f0203cc0458065014a0054114820323ee368c05085690a8616646869033021e16c203ec0a51da202946db80150106029403e828b1a1a13c40c7819d032e387473e85a1849619ca278c4f10b4239f402987d9039240ca3ecc1250cfe40dc3409035035648822d0c4f100a6) (ReplayFast.packedGroup 6 0x33a666c8e7c99c70a1c1a0841d06021f443f38233090a11449468e1d047e04749494cd983263872666ce9b0ade3a7a65ec08f04ea03ac035927c9313047c0c9917d1c4d1e8600a87a105de34323e3c41d0f7b047c1e187b9a42a0efa3d2c41d243a3e423d0c2f100291e261e883d9096f12e425b87228f0b08fc13e46eb81160d0c8b643c781160d0c20e91d6835300540d481d985de3f0a0e4c563044202c20d4c1d9017602f40768ee9002a06a407b80fb01de0f1c7578ee71afe1bac6f7805303911bae04780390dd60d44249824110464b14771876d00f6143c77085610b5d1bae76c86971c8a3b4411f8495035e09f234bc3c3023644243d0817e878f07640d480ef002a0f1c1778db6878f07640d480f7002a0f1c34b85c70926090410e8e3a8d2f0f1c0ec81a901ee3ba405e80150b8e0a1c8f5821d062e0bf43e791cb22120eec8b384f71672404a27bc495037609e21e3c1d903523ba400a83c701ee13dc2e3c2ef1e3113de07d82ef1c3a40cc1a88241011e208c05e8493258a1db401c807b023a1e4414380bb0b8e07fc6719207029639f420d90290bae11e428783e307ba13dc80f45c78482124c076827a89ef015c2b0879b09c10f1e0ec81a901f603dc7748287017202f403283c71e4e37ec79d841d023a00e418087cf238e472c3b284a100f646ac277909b1e690f1e0ec81a901f602e405e80ed1dd200541e382ef1c3a047401c9013050e019420e83010f9e471c8e5876500f646ac25084ef213640a21e4c01b030d0f1e143905d1c6a107408e830122fa1f3c0ff9187078e3a6c27b9032835300543e381d901da3ba400a81a90792171c1788cbd01e233a468687c30f0a33622e3c3c905e23434029813901da123c3e18cd90b8e33a407f8d35023e0d4424782e119ee0a1c05d80bd01da376c77f83c10d2e481c20d847901ce093c69c86030a0e34b234bc1ff1fc202c418b856105fa34943e780490f7a1baa2e3c2410f490f2614380bd0792171c95d8cbd01e233a46718dd48b8f0bb42e38db701e23c622e3c2ed01da124c12085c7035a09f22e3c241092603b46db900919c639f21e4c0b9017602f41788ccd0792365468680bd017602e41e48ce9023a0a1c903841b06a20194247878905c2336467b8dab008a0eec23c80e7049e34e42e387650942180c2808d2c8b8f02f407687cf21a10f266868f5919ee0114120811d1c5e336414380651dfe42341e483c108360c041df87cf23961d948d586970b8e1c520d4c9890f723ba40ec80bd002a34ec68682871a36107418087cf2396363409281a920f934ee1769013050e02f420e917d060204643e791cb22120eec94681a7255926263dc81391dd2076405e80ed002a34ec4c48dcd201632f26e6c0151dd2076407680bd0f7204e469d8dcd1d6f0bc46864dcd80a60bb467480ff039234d269dc1ff1a76373468647b99dd200540ec80ed017a1ee48028ee9050e00540ec80ed017a1ee41768d1b1f4a33326e6c4f705da36361438d1b19b210741e391f906011ee66c691d31b1a34340ff8fdd0f72434c24290071fbe370a3dcc2870f7236dc8f1831705fa1f3c8098fe31cf936366c682ed1b2b33341008ce89b1b07fc27b82ed0f73346c66c83c31dfd1bae0ff80af062e0e9c15541d983b23b247e1465d850648d4253d161058107761c683b083b33ba400a84a703b2077432e8d7f006e0d0414380750eda47547b7465d83ba3b44083848f05c23adc1a883410f72463a0eec65d046a08a4113835106820a1c04580650dd636546c68f3d006e01d43b6917123aa44248d583010776106c0ee84830ebe1d4c2508f3f0d5a1b6c79a4d958dd60bbc32e822706a20d042498d948dd70bbc32e86eb1ef2041c047823504520324113835106823dfc79e806b1f160a2c715858d1e7e3cec79a86ad0a261d848d546eb8452089c1a88341246a1db496284931e3119763758dcd0cb9397e2b788148cbb197421e83611b6e3c6424487d89b9b1bac32e83510682124c1208d95a58a1db4963465d850e0d046e6830108360d442478ffb1cbe0b8414383411b9a0bf4783808b00ca36543b68815258a093c32e8f829e0f0d04045803b063a35c46c6811f1e0d365691a8075006e365272fcffb091e0d441a08241258a11e4170876d077648d477f8e5e8dd71bac1a08f630eda0a1c8ea82fd062e0c0420d87730f6e45c488483bb05de3c647c28f7b1c393e161a8810700a602bc0ff8265090a3e1423c4f8b80d6092c0754f85844645127b1d23505de0b947b146eb86a20d0424982410dd648d41778f799eb23d8a0ecc1d90b3200527b7c2fd063a3adc1708ed08b330bbc76841d9894e3ba400a81d9020e04442cc8dc31e4e080c1a08e6b1ede0b848094dcf806e14642a580770cb3484c04e45999fee0d04143841d1b9a0c020a6c14d1b6d13de11f84f689f309340c244f7892a13260d7827483b3129c7748341050e022c032801509ee05c427c82331fee16646e1803700ea1db43b7917123aa1dec8ae910906020bf41dd81d903ba0c748b3809d0ebe3dbc71385430942052c2eb84c920920174273459984663fdc1a082870cb247ac71380391f0a01d227cc0151dd2129c27b8341050e022c0328f791b9a0c0420e8dc3006e01d43b6876f22e220543bd915d221246ac2b483bb09f2389c8b38f270406))) (q (ReplayFast.packedGroup 6 0xec2437c15d08120eca0b7c12703e905a60b7801b02d1213636b8746841b226c0438ce910de022410688c31266182c12e884d0c42245c47b865f0b7a44147278682913702244618933011a226c6d68d95122d226e674886f0112021c107820d0272051c0a088d511362134744c71b2239393e30588c312661ca4303850b11ed3916205843d093538ee1fc83ea9c730d5c2404e2f8d1a1b22713c5910df9235669c825d11aa213470ec4170e7d13a62de85e289bf137c00f84e89bf716a43844def88321cfa6f1c38f0871376e20483b89bab0e1422383cc876b0e341da4dcd860e10e26e1c383074d36b632d86309b570d5c23f4da384c61a2a498c147041d249e18386ca92130c1c21948c381120234461892710dd230e4618d3911a9230e3998da31186117c3ac865512622424044808d0c6133a6044808d124f193c325891719d2249a6d1c733011202340458425087a1d6432a8631126224264938d3b0c9224226cac647124d36361c384269aff0a3c1874d3b811a021c69d4d7186f2126269dc5a70a9d34e604480871a5b09841064d2584a6126a674c5bf0c65338e03287ff0ff645648d1800b058533360468577102932f6047810501d52ce61328da30135262602b80b09047107422b47e981f603bc07c8dac8fa313fc93480788f87090c08992748f7b00fc03180f10f7246648bd87788f73081c04d47a5867a121c8fb929508a11e8601e850f09fe49a403b47898f12400c28d8ff88f13143c28a8ffc8cd3012c05845c7825a494a2d0c245025a07d22ccc133071e07d227bc487045a140a24ac40103190f0611b83c302fd08761a0828725361db48b891d522120c041e083c30845076607c8341050e45fa091c64709cd005600a812303b106a60448065068e08cc8ad412383520054774812301da1e8407b80ef0b8e0874768821d031e12546db832b0b31125610e818f19d208fc1f7901319c609f21f7c23f197908760c7849507de35fc10e8def03261e1472243ef892a0d0414385a1043a13dc6b887c322ce0fbc6e144f7831e047c13e8279048207fc8be8dc2843b087427b45a1850e063c3c2818f04fa09e412081ff1312378c7d28e888b33087413c414d8b1e12fa091cee90682019404581a9031e1e840a681231d5e06740cb8ed11bde391409287c324423b64775822d0b323b9c2d08ee30af22ce22d0d2ad0f12426a2ccced1033a37bc0cb8e450f863b64116818f024a4884775834100ca022c6964123829a1e840d4818f002a166409185a10f710efe1258186824700540d48ee90f420534091859906820194045818f1fee0efc3d280e704a204943349061167215e428390528cd3063c09185990f4a039c12881250f7a3fdc83786688f7b0d041438f27083a0c043e791cb20f91e960c786730f4919a61a08287083a0c043e887e722e6115c12d8741217619a23d2cff7022a0d0414380651a4a10741e383010ad2489c3c087a5032e3a7c2be85791d423a541a98823011e16cc6b88543006e080c04e47a5883a0d0414380650116393c3de8f3c877f05347fb801503523ba43d081230b321fa41268d25077e065c12687a496671a7c95847e9831e19cc2c18ff706820a1c692841d06021f448ba87e7077e0f3c3a0845304b607943e3c6250ce10f3e2c18676877f0a1c1a0841d06021f443f38e4f023e0f0c1df84570c4a46d2091c123079e092c3dcc5c7032e1e961778e7c879f048c2cc818f079e19cc1a88f7f0f4a065c73e8ccd0f711e961a887a50f8d0f3e2cc818f244a048c1a88341050e3dfc1e787e9032e1ee473e47e986a21f1e78c87b9891e3bda1e7c3510f72065c73e87c7091e1d4c240847f079e10e23dcc5691efe0d4472792b5023e3c64247847f0cf2106c3dc41238b320d04032808b031e3fdc0918b33024a09343f4905d20c234b62b78b39a3ee456483e47e9831e41bc3f44b338b32048c0738ff7050e01946928251078e195459981971d3615b42838e9496670a1c1a0841d06021f443f38f3b1c9e15b408f819b07860efc22b87290b82181a091c18f0ce63fdc1a0828700ca022c692841d078e048c666811f032e0f0c1df92151e79048e14383411a4a107418087d122ea3fdc03283c70caa2ce4599825b22fa0794091862c96670a1c1a0841d06021f443f385691c9e047c1e183bf08ae18945994d259e4e065c7444b3986820a1c032841d078e0c042b487d10fce114c3a086768b330bbc2cc47b98c4a0efa3d2cf3b0ade3cf22ccce1d033a3c620a6c0150b32005408887a11dd206a40c7814d0f4a34b400a81a91dd21e840a687a505de3494113823f0486404c1a0828700ca022c20e8b39206e1ee473e466986820a1c032841d04660f1c18087cf0fa2472c8ba87e7058e079422b86690dca423a3d2c341050e124c3d24d2d8482346e10f827499b31a8439147c79d3615c475047a5892a1e94809432b892a04448f5821d00a60cac058864d01490536088818f0f8e33a411f814d197b124c13e414d8f8e33a411f8cd902220d041438065031e404c20e8233078e0c042b487d122ea338c68d8cbd0299338e1438ce302991f1e088818f092a492c24a8d25050e063c113823f04861f1c08e81931d121eac8be47c786820a1c032808b1c4e378c3e38e388f73047c3dc4d258222063c13e4d1b8222063c67bc0e504f9) (q (ReplayFast.packedGroup 6 0x49a6031823923ed498606880cf095e016c0195253834a061a163c341058d493e098818ca49b162c36084bd0a7927de4fb924d1282050c520524d827e051c4de49f792ca27dc0a08b06a32b01ac8ca524783b618ba91ec73508061cfa90ac4d523af1a4435143f787ee44b28d8c73708ca1d62748c4d10d4539b61208fa49cab242c38786ba9b3f1c3c2ec86a69adb1a3c351491981321542485c65b0c59241636a86950d75240602b80b691d7126445ec3610e0922d68138d150a1e40c2458ccf91f2a143c7cb48ad9f123e6435c8fa091570054047809306f22236159832c91030acc1dc48798c421cfa439c6550d0d005600a841510e6231c06e80cf117a16dc2d4808f012636e47e2831b063a3fb41728f6490e3195c43b48698e5e1a5438a485b8e4a10f43ab4853871611348ce47d9863e367a313c1390bbd0c8e2d28702802b105442d83230c4e005432588810e6616d639f81598c9e188a00ac65503fe10544348485236a037406d80d9019e0254047802b0032024c048818f04de089424d865102b2120c32587330eaa1cfc0df85b50a021be427086b5002a15d443888530c061f646da485390a635cc2a28d6c90e3195c48248538a8e152474847d9810a024c031817d0c06342c077803700ea140c3b68f051dfa0d0440a4627864607fc20a885b090a46d406e80db01b2023c01580190122214c399873f10e2192c3388dbd1daa193c311818f04de08943288879037e1384446817d1e3e03c431387d91a5634fc0218f80911b395466e82290fb121c6399873f01ba03643ac849b0ce209bc323862290a710548da80dd01b603642418677093609bc04980911daa4064226841d10a205ec736432390b6105406e80db01b20244191867110a61ccc24188811daa406422691b103b621c2440c6570cbe24b243ec4a922d521de0bd8e8290a71054191885301ba0364338887701ba036433886570cbe23ac49687550da624a443dc5a90e0521e606e80cf0b6d21de0478dbd01263f2418d831d1fe20b947b4486981b600a4166485381ba0364338809110a621f40ed86571da921962d386828647192420a888d0e7e182c323885b064621ec43c85bd0bba133c43b43238c921054446873f0c16191c398838b012a023c049886506461c7439086cf110221a448c809905f2367a432c6490c8e025404989010b7a1c543468ce90d9e2192191c091012a191432a84150e7e191c191860b0d06168c4724323882a1cfc3058027005216f438a868d0e4633a42ee839f02720c8a446c0dd01b2025404887190e6619dc3224323812a02441d983b90e420a8432286550d0a1a0c129854b093e0d8419148658c922194485814705f2224490a8426910316f43068ce90bba04e41d98881028e2194267886091032244267888c90b7105404a8091115622d432388b1115a33a432a81390c8a192c390885b0766051c44048ad811e024430685bd0d0a094c2ef8139044a216c10091d69157484442d864f2422216c32b862501ba036433888b1019e00ac00c8651115a22ac2d884e10b46133c83b522f8c461cfa915c4d70d45487626b85dca433148c84c5215812a024409c820107661a1439086550c8937a66fa8de904063542908c1db241d481e1c28858912b0e141d34859827e0e9a376c5770dda1fbc8fb4843854e476a419c859112a20cc0a38842912b050409f889490b320c442c814310d1445e3989116a407051c1d351f98e6205ec3088608a3d716fc30d91bb8286177a46cc08f01260cc245cc08f01260cca453c8d91172110445348d9887e113446c51b1925a113445a4eab871646ea6fbc6910d49362615983329af735ec8d88df7040a36226bdcd7b1d55475e04780911d5235e41038de8a3a70b8c24f51d1850e1d7a8ddc1db084546de137849aa36b009c06c818c9b03081c1008d809bd716fc2ef4d7b9bd6081c6bd51b18402080c6a94d91840a3642460c65b118146ae02b80b2a33f1b8c8a0519d85f2108214dc29b053a1c8a8c8c67701a616d28c7c06505061d7a8c5c08d0aea20528bfc3470476468a8bec40922db056c1dc5167820e0c9c059515b848e10b40fa514f8222090407550eb8222434e12180eaa1a3408c28c903aa15f163c283508f869a0c94846c28f061941f678b8fe9202209041a8849308f141be027927ea0c316fc317505d8d221a9a829c05d1a0941267d280eb012210e2483d00b11b61354483500b89ae133c477500986ce1222803cd5d0336350a73ac193034239d2802c113020a356a7fec0371ff7151c04e4ff98c52149a7fbc31b1fed3a4e28e85191d253fde04d920324113f8e35c85289fc345d43bf809c9fbf08c408f81e09e973d2c3be4fdda426026a69bc0471a6d3e96049835701d53e4607c80749f07146c2ed8f8300ed3e1608d811f1a893e0e3c9814a9eff088413d4f7ba49a48227bcc31b1edf0a1c9044f6380ba00ca7acc0d701aa1d4c37d4f3f86fa029c1984f3d86720dac85792089e4f0ce4142831905f93c1e38083709def0914096818c9dd7091c216835708f13ba621690a89dc31cd41fc873e9db31af421e82f708653b2610f849a9d5f1164750c39508653a7e22691249c9f0d442414d958b2242ea692c43d1a4933a62de860d0bbd24ce3478714922f1a3c35248f786f2127a46ac4111187055c1d9489b8566) (ReplayFast.packedGroup 6 0x333e0dd80e301a216c4328864d0042005c714841102d9332e130868a83770af4037900d199606ec66792b11c6241fc33f8f389c6301bc035851d0bf23a5a667c5f700d64afc28986031d4506ee06f80d10375332e0378ccb199e38cc28e8e30999f14542898e3c999701bc0348ccf19954036037900d25921454965c51320754b2681692c58a3a40aa95fc06b00d2180c66d52b180de01ac0348d310bf2335a8d4c28722a50eae15383aaa12708dc92a4ead804a005c756500d80de01a46858d110a22343a805c025002e157c2f984e09e833c6c2898f169e633cbc2898f309d5b38a4270484b80de01b47d7884b1f59333e6688511199d38a601080170ca2059a6bec089235133ee40287c099bf0d1c92a4cc98c261a0a661ce79032e3c52659c50f204132c6012801709c924be7a5809c80fb081c03e491b92363ab41028d8a9237081c1008d7c837706ec10f8276922701bc0358e4d032637e2483c283254d22d62548526914b16fc2ee484f909e331465782031985213e4278cb3040a337a427c207040232c2279c2a70d5101f604e807d02950af606f80d100d213cc45282bd0e7a22d4483862104fa244c289850b1a1217c4849884e9227188439e92c51c51241e0378069004a005c4838d0b09ca3e1a483c069004a005c289850b257d22de7c38d0a916b229439e860b116e20f431088b511c122de45287390e7a0af406f80d100da01ac0c7827d212604e48068cfb07da0e5445d91f511111f4600980050fa122d6035806919d21a1409c825303950af620a88b7114a13cc15e86211c51217621e91f0857b229430582bd11de24bc95d8912857b217447d82bd0272217448d88a50c16178242ec4f310ba0af22f0c4d50b7a178242ec1390b5233a447046058c9219c215ec2bd09e6009400b860509ca3322302c8b7114a182c0358069107a3d040e544fb91c2051c42e42bd920e00e4964860500d201ac0e5826f04a613cc07d88b700de017c45a902f1d06144c08d882b11c201dc42e88f50eda13ec0a3875f11120af467d88a8916b03ec07180df00de009400b8677256213947c388f52596402c3a988b4a597238442e8147111241f68f683b8916b00e4037806b00d2017c8188e85116a409c08d882b00ee22a4251876d057a1d7a805c025002e139495880fb00de01ac02f86d30ae21ab41a491131cf6407421e845f0a3241f441588e111521c04805817d1cc91816034806b039609bc01c84f301f622dc07180df00de01b402f8e611f2e3e7c2b685130cee20ac470807710ba4ac48e38605028e22a4444817d223a447c8d183831176112c1e552c9916e13cc714c84f1079241e07180df00d2009400b8e2911c213946898d09120e19c2714c069004a005c71492bf89ca3422714c4f300de01a42858d0a999301bc66485130a3238a2664c06f00d2332c2858cc8a12701ac03492d69e83094c34248b780d6229439e806d116e0f9c21e92b109e6038c06f86771e8223fc844c7290e913d0696580690a26344a45bc8a50e7a13cc7a088b7201a144c28c806f00d639ec80e81930be2386a806c8a51e821cf407180df00d622a40bd8e831f6f191c33848b7916e3edc45448b789e616a445b8fb782f6229439e806b00d233520b9c17702e645aa7c3c5130a3240727a0d2d311493a9e289902e99bb050c2f248a59d4e33742798f411f0e4b7c20a840311493e1e03780691a82144c84248a581be034413e806b00d2213c7c38cdb19da05ec4524f8780de01ac2898e99032e3ce2427c5a9109d3d067538cdd01be0344035883d25ba1054201827d259222a40bd8e529d4f337420c92e0857f48d43b682bf1029337627992e508324b7c39f80e301c21ccc37e8cdd1d4e147447d88f50db223fa67dc73507f24afa3d0c4a30f41212e037806d00d2144428e8cfa89e7422420c84f2904b48e41b644f3a586424c84480e301be0344037806d00d601a413e82ef05d216dc9728d3d1d463edc83f8f871e8240340cb92c90676209442584f322f14b9630a86131079424e20a908899bb01bc03580691a8233742fd8d32a1134b0c96f92e49d4f01bc0359093211217ec75352e78e4e1b643a252e580d601bc820902f25c717ec74152df81c6037c96f52dd81c6037c03592dd25c2066c96f8e82a5c3038c06f904125bf1cfc3998676a5bb038c06f80690e7e1ccc33b8d12a5b734440cc8cd4a5af378496b8cc700d601a496cc19119a94b5e0358de100d233926f0d2d7032e06746f052d79bea064c72552d5832e3c7a969c18f0c454b466898e830326388a967d02f0d5a4112966c5b720794b2e037902ea24b111c89248a584c62292964c83d04c6233a963c14b0f271e4c03a52c580de01ac0348e7b1a16065c78b52c38c161a0a95fc06d00d60e341f649078c92241a95ec72d12654aee2de912ea56f038c95ac0d10b6d4ac6036806b08ca0f9a954c14319d14a9e19d91528ec31d8416152a3848a4a7e0da8186a53b0a0c949c3490585499e9338810a523012c081927ea51b007c012802b006242842fa52878ad6151429384d90fe2201a942d0dd0a014a062c78500a4fb156c93dc4af0a7549d608e820503c53fde39b87568f5b0cfc07991a285f7190423e4003883a0c6c17d81e10006003c7fb42fb8f5a45d4913877f05f6001404d52718c52079a7fbc3391fed))))) (q (q (q (ReplayFast.packedGroup 6 0xb02334c1030cd1368625285450a4d366e21c84828b930a542e44d8381de3f7403a4cd78b12190c33a4cb18d3a14cc3644b39842e09da489c0391f211bde12584808deb1bd407486f690970c1c197482d80a249fa0ddc3850e29017e3569292802f01ac00b81bb00be20b428a8513256e3a8a416c06b00d2336c2fb82bc9053081c41644ab8c8607da13fc3bb1dd5095610380f11671017e39e805e843b081c1008d82837706ec00b41c98c06350202fc01700d601a402f8cd50377180c15e405f80be06ec80685ed196106ee716805e81c7411481b86b91f91017e00b850f0a264adc810401781c603440378cd7002e017c7c385b72055017e66b801700de06ec0358e7b03264adc81580fb023601b47cb806900be008c012902f047215bc0e4821d1fd20cec94d876d102a022c04380891f8236d476782f506523ba210ec01719ae06ec035806f1cf6064c08d8039043a4adc81580fb004a40bc11c856f0392037c068849304f607fc65885d7258d0726035806f1cf601b47cb805f07ce40441a383c31052460a012c6550579005e10e8cd70376038c068806f00d60bbc39e80171cea400c28e90010b6601bc0e48da901de00e42a180250ede01d2012c0ef00de01ac738806d1f1e00e4010877b013a027c17481ff040a3d5c763831d1d7a3eec32e915b07863fd200bc73d04aa08740dd8cd70072244c0c9811b04fe0724425929b0ede45742b280d1004a005c05884e103fe12aa6c5c553024642aa13fc913032603e401c806f1c5a212c94d876d0ede45ec3bd82e904fe374428e8dd284ff009400b827f0a86138a13fc06f0046027404f820525ae0c5c18d827f1d6a3ba47a7491381f200e4037806b1d3214740d08e9700ea1dbc3bd81c91ade244c2a1809f063e0ba472e491381c603442d941c981a2005c0e4482d863e026a3c4c23902fd09fe037806b1cba3db408d83c084ab335c037821d04aa1cf413f45c386ce1232292c4d50c1e41ca12ac2ef04aa124403780e301be0344036806b0b62194413b873d031e1e2407c85c30a363a3c7d38525208d170e07c806f00da01ac74c8faf20ae149619d909284ab038c06882550b6109fe13f851d0a3641c213fd0730a3241fa12ac0df01a2194413d421d80de087478b825505de3c3212ac1bb00de01ac10e8e4d023601b477e8f170272335c48980df00424a6c19d876d23aa45ec1e08f2504aa07fc13f8d8b1236456c0fa8f0508363de213fc1bb19ae08740378f1704aa07fc0358e4d023604e4489806d1dfa4a6c3b6917b07821dd43ee833b01f2034400b80af062e122c1b5425580de01ac726811b0272244c0368efd25361db43b7915d0ef603e401c814b0bae095479b827f1e5e133c262809d1b160ba477a918f011a20b42ab8f3484ff01bc012801709c2150c2b0809d1b15095603780f9004a005c2ca85191e6213842a1809d0aca362a10ed2b7043a095466b81bb033a00e4037806d00d64afc8158fad1d2e400408d929b0ede45740a5827f0bae38a483f44ab8bae052a12ad2bf256e01bc177902a843b4adc66b81bb033a03dc06f80d100de01b40358021002e07fc1038201043a3eb474b8dd11dca08ac05781f5062e106c12a91ff064e3df47ed923505060d047bd42558042037c0fa841b00d601bc74b806d1f5a400475e929b24aa1db482a91d522b63dbc7ed421d8376081c0ff8cd7033a03dc03780d100da01ac02f80170a32390c10e8e7b1cc635bc74780b1015e156c18b82ef1d2a39c475e808d0ad64a6c3b68775102a1f7412a836a843b00840ff80df0376335c28c8e4303ea081c03780d100da005c10e8f971b363e9c05880af05de156c7c78fab011a15ac25592ef085a3d247d1833d22f112ae17791bc843b08ac0dd811b03fe008466b85191c860804103819d01ee00e4037805f1dbe36d41778da91d7a4a6c92a876d0ede37048ad8da10116087497688150b86149434c84aa9dbf037c01081f701a2005c32480b09d7b01bc010833b068e0d047fa915b1f75390e10081ff033a03dc03780d100da01ac02f801712363af47678e431dbe02c4115855b1dc60bbc046856b1d8e4a6c19d9148a5d7081c97552ef81a2005c19480aea5db022c1438762a5d703c404e52e98ca216c2972c03f040a052a970c14b25bf1e543d4407d807e03c403e4cd780d201bc0358cd71a1609fc39e8d30a57f19fc15e427f8bf20af20ddc1bb0e7a09fc95f82bca56b4ad468552bf80d201bc685806b256b180c66a427f81c64ad413f8519257e06ec037873d205520861e18820a5bb1db403a52d7863e027a13fd2bf04fe06ec037873d20394afe0dd873d257d4b261dd9184a57f143c13f82bd00d64ac63018e7884ff09fc39e81baa0170a0c1604ead85f2427271ec6d90d6138c636c8447228138b607180d11c6138a620c862284ff06ec15e806f004a005c2f684e10abe38a413f8e1b20563ab40de867f1e2d38a60348025002e17b4270855f1a1e331c75681bd0cfe339213fc025002e06ec2f684e10abe0af403585130c0639fa0ddc0e301a206ec13f8e291c5a38c62af85b29c5b01bc0348e2d1a16146c80e4e2d8a2a14346844e2984fe06ec03780691c423444816900b199f143c811427f8376038c068806b00d216c42af8651199e38a497281cd082e09fa714c06f00d23344719850f1c59) (q (ReplayFast.packedGroup 6 0x4f9e2d385a3184d4f9632a843d23212dc65b889c1268b170432b910aa147168c9ac46318a46428c318870f0caa4d129f1c6d7260138e621c8e3908694f86237937ca7bf035c33b53dd8dae1cac3a253db8dae1d129d6c45f27594f662c4853ca7af19543414faf8da61d5234dc6550eb11a662cb8045070a06ec34d86989dfb098c2464699a14e1c5485182350d3204749eb4dd9882646da151c3a7074a0a8c18e8efd023a37647d753d783c245d43b353d5899e44129e9c6ad254d4f463379040a79f061c1f353cd85d607429e5c5a70b522b9a9cbc73308be4ea488985910ce203649cb53c98a7e4f1e2c4858b268d4f064b48acd27824f162e0910aa7871a5436a86bca783195c58a53bf8c2618544b053bd8cbe195c58c53bb83ae43fa9dcc435086e024c9d953b78122024c21b4f299e5241943408f2c9e5319f433d8f28a76b3cac831867f20d14ece1cd839d00654eb621b843501261c6c9d653b188be126a9d7c43d0eb14e5e1249396a75b117c888843706b21d5a9d5c0e90ce14ea622f8758a74f148c35f53a58a4639528c9c06323254e8e2d385a318614e863098684a6b3187c6d151418cbe3322621c5a70b46310a76cc6950dc63b648a04eb58cbe3ad2386c5a70e0518be386843d0d7a18bc17b9358a73f0e0c1d2539d8daa1c0a9cdc6671d694e6636c8702a72f03941279110a6e710f49be4dad86321c1235fc65b1b5a242c0eb870f0e1a1afc3a482f726e5420e2d29082a6fb1cd41ca8433086a17240f481eb26f94e563858746a7270e542378434a7230bdc9c7c39508de10ca9c6c6d30e094cce1b39332a7170d9c38253898b4e1c22778c36704b63bc29c3c65f226d3b7e39386d926a91d6e3ad8edea70b0f8421d5383842607da9c0c053015d4dfe12e820aa6fb0fc47638405030d4dee2e48432a6f310e421a937786ae0c3a9bac1d726e710f421b53718e3e10ca9b7c05b09c54db607e8906a6d7111c2445369872a1cd43915367890210ca9b2c4d709aa30629b1c05d09c94d8637187270e894d7e267935d8c32229290ec5bf0c1a48729adc65116054d660eb8436a6af02646de4edf88be3b7a757c3951d5e116439a83ff0b920fa29aac65f0e894d4e39a83ff07d14d4621e9132a50f1ca4943534f8e56111c8f752878b7a197c943534d81ca09d29a5c43d0e914d261ac8432a68f1ccc3aa4fd9854e3f629a2c7330eaa4d0e36986baa683015405b533f854e37da99ec2a70b2d4cee34a86e30d754ce61ca845908694cde00b88a8a66b0154058533384c21232998c2a1265f0d84197532d8d2248aa8a7d14f0bc513a60a384e8a657168c34553298b7a4872993c261264b197c3424edf9dbe1d62991c4470e914c8611e8241086d4c7e84c8bfca63b10cc12381f6a63702ac19849318112021c49853198e524c5e3338748a62b097434551bda37a2882989c0e7090125161308944a623005c47f48cf802e233a194c329064e0bd2987c357261b091c23f530b870e4af2984c02f003e05aa983c6e319154c16016847ca60716f438a53018e56111c3a3426784ce03aa97fc6671d3d4bf60a391f49dfb3bf435f52ef87064bba97dc43d0e8d4be61f592f7848a04b40fb52f58e26177a979c1130b6d4bc632b86848eb7117c3ad52ef83ae10d2976c04f06694bae39e8ce4a5cb1a3c09dc38502754afe95f8c84a5af11b41f552bf8db231fa95bcfed1e1619fc7f84c3f8dae1b8c61f52a384d6105c24d52938dae1b8c64052878bba181c2858682a4e309843424e6582023992868d0d11a2139c673881d28047008c0708314a4ab1b54641525389aa4412900c379066938b67168c42a3f3051c67451e7828e177a8efce171c4a1d0c71151cf8db245028e4c23d01d5222600b8888a37b09744ca51b984c246ce2d4868aa3330a541aa83148eb71f443ad51918e661d628c7c12702d945fe11e827aa2c70dec19a514f8e260e9a849c3590df5000e19e800282470174091505d849a0632375c2330dd50f1e11983c69f6304947d8500d80ca4802414c0fd105138f63938e3ca007129494347ad810e1eb27fac4d11ad93c1e0808f069fbb01948bf4fdb8b064642411c34310451a5e11b86969a030ce46804fbb8ae2479a145c08f05152ce611e8b3887df04441f74faf823a4b927d6c04125ad395636b8e549f5708d49384f8181ea3e027bfc2431efd3e9e1a8914e9f4716f48fc47b9807e1ee26e7c0f51b9d1e360ce878c9f2303f48ef4f8f8aee473a7bdc57323913de61a291b89edf00dc8d94da18ad6368266bc24919ad12ae12484aa9edb00fc9754f57847e494a7a7c41710f13d2609692a29e6b093c8b14f3180c6466240ec0ef10393cbe1c7843285f7092417d43f782ae0fda3e6c3550f993c960d890e49e0b1ab43b04efd8e1e18ca6c6c0890116363277ac5911dc70d640754edf8e3610ca763c39507d13af61298361093d3ad639487449d6711947fb4e958e420fb2747c19d007213da73ac38f086939c60c58e0b03a9398e18c91ae8fa3162c1ac86c50df11d863e887609cbb164412787530ce90b1e14382c69c9b135c82e4d9189ae246210ec21d1b223aca721ce2d18821b546224e2d8db21b5c61e4e2988720c9487f4dd395da30840a38a309b8331042688c669b0700dc6c142fb826a0bea145c06902060a2a6d4c283068e) (ReplayFast.packedGroup 6 0x193c24e46bf86423abc10d81ef0c960a8c31788690e52193c32f88710d7e1d1435b8a7490e331bc9548749138e10f46ec48698e52197c5888871082e09bc9a5849a8c5f32446518b1f170e17041c28869193d086e190821b150a192c327862f1d5e242c24eceaf0cb647c421e920f171e075c0499111069a126424e841704a62dc4306868492172dec99e8ab28c5f1a4456086911d5e197c3178c7312162df2542c21b06420a8c325864f1d5e106c24281ff150a325c643920f0cae4aa45f34a85890a07fc3488af9150a2d940c78be320c22f9e3068ce90d0a1a0c86d822901fe39ca5f1cb750b822e0a5b2cb650b7e47ac4be8b83870a49425b2cb75278a271257cc6910cae2a165bf8c7512170e14398930284370c841518a850436192c9de8eaf0e521d2421e874512162c546ec93c092171a4436b8b170b8229d44854a858546086c593864b16324ef42e090a726b5259630c913c90e32b249e2896483df0c8475782a3071e448c20593e9150a0ecc0f782130cde126c21e8af923e22e1c43889d695f332445bb89c70cbe21da542cef7255a00b41ce93788e971834994462fa7ba4f82190c64b0ca20c84151862f0e962a1432f8af9274e44945c191f095f31ca43a4843d088e4df45b04a8598c24864651474b9922197c3948749087a111c9be8b768c5f30046028bdf17ea148c72a8c0286431944151864b064218bc542874a953f13546294a85950a2a7c57c865b274e44948f8843d26fa2e3257cd21919592a7e5428a9f0cb644945b2869115831afc53ac72923e2483c53a862a953f2c0c55182a7241e165c0eb8b69072a1cd43279400950b502454f8ac1274e2a12560d3a715c20a9c8f8920f087a075c9cf8434953f196c5f186910e5217043a4920f0e2a29d621e92ee8e9718bc19086510546192c5fd8a9f0e96197c3948749087a111c9be8a708e97315c32f91250e962b045bd474b94ea193c3a54a759c9a0a9c3068af88e972b045b5462f8ca20a8c317874b224629d432d8729241e4fb43a44a7597ce29d490c89e097cf26e453ac65726bd1d2e3179123071e0c84151864b1932197c892874b0e6a4df41fc846d07620ecc0a8818712b70b4c1f6474ba6be25d2317c321181a18bc151864b0ca21d2c1908be50a46487499d864f17d91d2e5f38c0f0a464c7a317c64b17f60c8632882a30c961d2c4ad8bf90642196c603862f0e521d2421e844714e9301e190865b06ce18bc892938916c92e3e907937523e12d965b28ac1a6e647c2190cac106ce301c90c8b27054e483c190859703ae0bdc75f8b8e980f2c0c153920f212a165c0eb82f71d7e2da25fcc2a30c9619443a5895b153e2fe432f8c4a97f32fe436b8b15054e197c2cb93e097f34c0432f93e0953f4cfc55a495ba812197c5fc862f25ce301a3a5c6510546192c3a591230ca2192c15193431dfa196c9ac9397153e256ca02c5a728194e5e32d8e550a464d7c4a85359a24650149ac4efda72e197c77e5343a81e4d0c560caa324322b029a1d343280b075ca028e74a81f273c62c82630c2a502e2d3868a8e9750243a5940aa81b1854341474b871e483c207874aa817197c5fc540997ce2ff490c8c0ea77719fc246474ba7760ec2317c65b0d221b5c3a5862f0e89501e0a192f5074d501621e9008a67f4cfc58c4b83887a4df45c14c4b98962aca9f0c72923e21d1421e86d726fa2dea99fd33f192d29d69be8a74a72f197c4aa935f84c64d7630a8684a6b3197c9078efd86ce3bf462589ca97f3312c5fc5343a686170c131920f139d4d0e9078c9898971ca49ed4aa98dae153a549c4050e7d0a8e32882a292231ccc38186d3268e1954341860b1bdd23c615383a50e221a92476c367201210f434cd38d222518c6399840f245d153e34886bc8a9b444c2c8919089a71624338447188e2444c1ac8f2e85474e5c15144c3854e0e92151c69911da0a8c3278c78854723b434c821b27c223c45498aa918960a8c327864b18dd0a8e2d193590a4618c42a6854f0112134c261864f154e24445b683850545312e3278c4a95532f7c90c935c9527193c58348f18c9e3082476c69904364f844768a9311e24d0c26884f30c9e2aa29a1ca9f267a2d92478c64f161523b634c821b27c223b49a184d123ad23b610d869911da193c3258c1e91db4f8447888ed2687193c57b8b5f267a2a62996ccfd232123c69f09219280d23b62d184d10a46153234cc21b265a1a6462e8c37099e1864452864b19191a6699693e103fe106c34c88ed0c964f5462a48ed8c9630aa34cc5bf0d324d7c57d8b61070a21a462d469995da305447888ed16aa148c1c290a7074e195434c93470e164d0a9aec64b17e94cb69f0935d265a5014325936509e62acaa02c64b16294cb69f09215265a501a9aed40526ca4d74549cb5915264cf45785405a80a16fca0384d70a46429c452867b0a99501e5448b4f267a2b9aa02c61909aa22929d6c1431129086e1c7840f04354e5e9d681ef272d2be6588932915f150069bc8439005a5002a01c4b70a01500601885d505354ffe26b88a4a7fb04e49fdc60b0bbd4fa61c7840b27d14fe6309861513414fde07385b0a7eb1b4c32a9346a7e7164433853f186ce1c1c24486d3087a444a9f7c01711f54fb60eb93eb887a39d29f4d0ff0761086e1d883b3043643fa383c3670e0d))) (q (ReplayFast.packedGroup 6 0x9daa13c591284d36961248da489db121c19e84ec86d70dac91a5497a68e38ac8895421809650826bcc307086e10cc38f813309561b3a349c59127c1132ea5294971af10ab618f8013000e1f043bd87691f5a0ab434984cb0d45529e1fa81dc9dbb08a4117822d1db952961038d78a6871c649a14b9d98162e742268b469e0b15ec78254a385f22e7c2918ba2a94303bc03c549f8dea1be42c88758a93b0d6418a549b8b02141aa4cd4250eb137e612694810cf211847fb4ded9bda355a6f9cd5d1be6080c6ff4ded9bf2080c6f64d799b0e08046bc5497840a3aa296dd2db0346065c74054958056138aa49c037013552460c78186a91f0a6c186548d8b1249eaa45c62503ed522614d90a886d748e41b55487868e2052a42c4a90ae613faa41c03700ed51fe00d947ea90309340c54d77811602246bb4f3d850a0c6479e547f805e138aa3ec031005e0e7c3cd547b81160ce418c914ca8f31fd43c154779286098c511478582161e12a3aca390cb628ba9dacf29276950560969414a1df01348775473809a05aaa38c10b04f951be0c592ad01a6338e00d927e801b338c27f800d0026454a4a4c949133a0974514494984c609844a446ef8afa1bbaa36d29105e951ae0ae83b8904b03e44128078a8d315ac2d6546780ba0ae2a32d3750066053c1d954638b1214eaa1fd43f109919ae335878aa8c309ac2318496a87f10f4a1f48eb887a23aaa2fc3f3225951761f981dca88304042b7914ca7731a44a2086a4a75f01746d7532d80d64ee40968032a4df18a475d430386120c0c0f75245847a07d28b4c10124dd424e12091689f0701849224f11a1322d4a3efc10106da16b43f587de9e1b00e408e820101ee078ca0780769c93024c1aa80ea9153047411481e2912f0c44186829d0d91221e09684aa90ab00e47c148458d8a424a41dcf111e1a180c724482f8b4e1a1a1e6c621218103867ce83c3202d037e4178731077623fca2680e101be0af432a86570eb210f4422817b079a225c42a883b08f12156a2693a9110e192c42a43cd908a05eca2682bd0caa1d6421e8731070a0f32441c64711cd211600b883c90771d649d4843d11060e2c1e6469b887a1a6a41ac0f900f120be012801711fe20bc8d888a8905f233c417912111fe51349d7482f91fe20d415e882f23624cb441d482f906a195c42291b110760984325882ea8b70e541f648ff91fe0af2490cce9124151663018e8090ab446c42a545788020f9a2e2c11b0b8a182296ace8325aa344aa2ad01b0d5a40423cfc57b05061e7aa29c5210d915146362853ca89f0a9c48b46078b7a181a47fc01711fd513600b82bd0e6623fe32f88fea897051c2f254499f2e180c7cf54478e3e1c5c1f6544599f21ab46855443871610fc1e554418a9e0a8417b832ea87f0d8424c543d924e0c1c9b851fd850647f46d44829807e20a2783c33f1e0d208e11988228517093c1454fad81e63eb27bfc1051efd1ee607887b89eaf04947ab42bf80ca0afa0b9c06302e51bb604686eca307018c8c147a5845a1e923cfc6ad0f3e017aa1dc519007a01daa1cd37511a90dd61be837501d550de399875506be4642a1ac04d24fd50ce1b08708a8631b4c381542f87260eca42cc38710b150b62df942b8282177aa14c499284f0d4c875542588d2119c07543f187d60b441f8542383020fb2a10c1030165000e0798002a83f1104569541d8e3e1c5c1f5540fa2de1dba982c2251dee072a96cc0d90ced25be220896e9f7f035467b4fb980b605aa7a6c65f0d0537866f08ce525b2331a3eccfb90fb23d327add30506193d4e80790250e86409a6d7c095281d369612784349b2f365c7df8daf063a3d6a6cbcd9706320c7c6d24d979b2e0c6c7a94a6b888e1104535541b8882108aa0cc34d0621505e1a6830ca7ef034c9fb5415848a061a7c0c0431f01504e1c783b2a82309140968184a81f12bc019540d81d20c326f3d40d1bfe33440cb8de6a81b502466d819d1ca550260c8819319d950061ab8314a7f31ae417e53ed897614ea9f4c3ed077e0fa29f0c35f0dfd37563958dd4a7bb110424553c58cb62d0a7a0cf4119c94f06820874320854e9e2208b2ca73f0fb49cbc1310e454df606a80d308fd4d6e9ad903ca6f70544019537587220e4c019535f872e4d7a91dc05724754dce12681d2a6bf0e6401952298b0616c276bced71f963e8480d92291d092d265a486e3168d4d6e81f874320294d660ab83b8a6871c841f4533fa02e3fbc2438f1ca67710fc4c6531f8c1a4fe2981c657139d4bbe5cb844d1681494672e824d07cd487662385a318d947ae39a8fae825704a40958722a223035c073827c9f5f0e641f4426784da099a77ec73d20410f1e14383c69d7f11048e74e378b4638da757cb010b462bca739c5a92746304a71bc4cf0c3241d222dc45b1c6d393672686110c1e26a2726c9c10c2e3092656cd7f1e5d312e18f8d82980f0354069848097f30b241f64be7895a14125f1c17b1d012e3e53a83b096e3102c24d4b65888e402257cc4d709aa304a560c6d50c5d2ace34a86bc950b19547d74a7585620adc019490b8a4218b2438c72b262d21a62b5916a8d7f200c3bc462f9bee1c1418c854e893b135c26a8c1a86430e549bd8ec6854746442a68670843713d474c41ef86423abc151821b03de192c31786bf191a) (q (ReplayFast.packedGroup 6 0x55dc6ad856d2a12352c03282272b06351c07f86031abe093c1248d531a8a3e141a383c30112468c8c191cb031e065c65795091a96034c837957eab07090cac0c6031abd0bb61768caeaaff36a46a4557d8c06350aabdc6031aad55e63818f90aaef039c06985b6aaeb0b946a4557385360c52ab8c0f92ad955be8598d56aa3f547c6a9556d9bd232ba8b0c57b0aee4582aabd557195d55ae91a8d48aad30b546a85567a1663552ab2c24b0319558e01d9546aac30cf41a58d4f1ac204542c29256aabf063c2fd817f1aba08ac0e38d46880310046a8555d8ad6556e2528528aab30b646a7555785b63542aaacd4f2aa70bbc6a8555186be4a042c7802b01d5553e20e81e69ccb1c047325397825e4e5a79ac48f1e6955360c78197241306146a1436f86720c641b5836f2411552e301952aaa931c041b655479aa20b446a455458d6a0c52173c2e71a91550e034810d01d555066af85f7036e3572a9fc41b03fe07d21ebc22d067a20520e6c1cd036e0f5ca9ec1af1aa106de0db8d50839b06d40e6525d86760d046a7925d1a9954ee2c28fb2839b06b4a9b81cd1ab554e680295378ada15ac8b0cd57173b1efc6ac43d78ad207541ec83d1039a356c2b694031aad07360c0818307ae043c0e643d7830601ac0c783bb1aba2e7465781d507ae0f641e88d4b22c2355c25b909aa2c302fc06585690a2a15cc2bd8d591ac2025407583591a9a0a1c1609161246d54d625a909aaa6735441eb8d4aaa6306c49104f638f363d8aa7fc12d030d06a6141833b020216442c58d5f1ab206a4a7ec67f1a8d171e0da8d5c835302342b680672a4a06a43ff87fb22b2468c1608239046a0eec6a185c71a8952eea9280671a9e040401d80790eda45c4a5d8d4b06760a0ca8b82c11ac20eec2c8858b1abe35648c58239046a53fc6a154bbaa4a353c080803b0ad254346b085910b16357c6ac808d0c0617dc6a18d5d036252eca0a83e11a8a354c11994fcaa5f0c646a6552d8216401465795250076549aa95c18d1a8554a600782c0835312a42b984ff0352358435682df1a9506a6a94952b1a8608fc0d4552b821617ec3018d5d1abe07140ac90b68353042c0d68187282a062c8ca801b1a8a0eec1a9835f06b20d748568d4f1aa635346a58d5b02020a1c0d4552981ce16446af85f70c0635746a181c5030e006c863552781f601e2176c2ed1aa1549628985110a1632bc6ae87871aa9548e18c836caa430f5c6a8551f87a6354299dc7bf1aad46a604591a88ea335347758d448c830174113822f045a08ac1148d5f1aa6350c6a2858300d6024409686770ce23bdc3a8864107ba0a4c99d52dd858a46148b8800125b95476a8b9512aa371ab42bd87fb239613fca8cc01300bd545e08083490a263c12a8ac319103543ce32190f2aa2732bc173c2e71aa154463308d50aa1f0b446a8550d9a9e0cfc08085131e0a542e6a5950985ba3542a83c24b2a0b062ca81cd512a0306cc0db8caf0a2a3572330c2272a0219846a35501845253fe77b8d44a6771e6c01951c380be355a6f4c2f31aa12e760d98d5097372e6c694851320e92e6e285850f1a792d161d8912d00b2059a59ac4cb1bd12a1e5ce8bcb087e2e2a53fcb87180a10fc5e34a7b94f62d142268b9a94f7111c2208b3494f32e742238441166d29ae5358a6d14f611345434a6b94d629e421f8a7e933b25bc99d899c92df25bc4be4e599e3a33940cd8e4a9bbf066c0d081a31bbd35a607b91c29ac7358c18e83191ad1358e6b1831b1cb1330e6618d089c6b53fc71a85491ab553fe2a585451ab153f619e8f82a4cf03ec9339468a9f7046c8c154e581165392a7cc05b02d951a62a29468a9ef10e4123843293f3250c521814313f125be4b78970a9eb04242b19228a9e71c8c21486cea9e30a8442554ef826607d29d3c10f2869490622393a68eff2dd45de843f17e518de08f877d0ef21dfc8c3928b0f6e43d492081e08ab3156431b948c9be7007401884e4892b098489a41cd83aa12540e64d89811e024c6c4421d843a37caa76c647004e00643258166a9d7195c34154e98c1a2192a73c09501260244322871d0d9d53961a19182915733bc4554fb785420cb267fc41319fe037406d8095012609bc24f837929ca00540f78ded8dfa1b32678cf13032e39da65cc1931c2d32de06e80d91f6d21f62b9887c9237246c6f64cb5996e33c465a8319197133c618d831d19e133fe20a8cfea9cb117c1bc8014a9c7036c06c801508f153862268748a9bf025404986cea5b317c42724de381ba4b6267fd3b71ae20052677c0930122378a65bccb719de0c7c67f54dd806200bc1cf54db85664d62a6cce530e7a392a011c333066a008c92d4389860e212c1998107016104f61c4813d074d535e1178502a9ab162c6ce54d3a4262072a68c10b20dd533e29786c8a99b190c8665239a4720dc2a65c557021215fc2d954c985b21262a63c2f1093d531619d82c2a9871dec7b654c1814e0cd2a5fc561131152f616682f4a87703eca1d54bb830a52e601682cca607197c98154b78e5611343a354b5881650a622f854d232250a488954b3882a35c2a14d429276152c621f909d09124cbe17b932ea7730d849dc54af88ee061a9cfc3e907da092c9cf8186a95b117c24c4efd9dfa41d295cc01d257152ae07c9234a953014c05b54a58216) (ReplayFast.packedGroup 6 0x1ab448382e6836700bca8f9571019a01940968d450112030c8d1800d01d200bc7c285011aae1ab4a8d918507765412066c00d01d203540968d45018600bc01080271f0a02ec11a82290466357c6a38d531c2637a47d3835b1ac232bc6a78d4b0a02355c78295170a2a356c6ae9229036247043248df8801b00bc066800d0a02355a006c37d1ac2009c0108f85019a03ac07681b31aa652e46a5812d1a8a030c356857b083e351c114800c883f03b46f490052a4a3c14657437d86fa033437e400d8112461400683bb2a0d0df601380211f0a033407580ed0366354ca5c8d4b00ca04b46a28089026204bc061802f0e9e1d4c3918d5f046a0f1c6ac85750c521e3c405837d0df10f1e360957a878b0f546a840cda972352c2d283c71a9a15a4032812d1a8a022406180cd1aae16342c3858f1abe35646b082350c521ae43c7880b078903360668d5b2972352c2d283c71a9a0a1c2b48065025a351404480c3023214ac6b085910b16357c6ac82350f16454c8ba86ab0d5e3eac20f85fc8a570a1c2b4812d1a8a030c00d805f0d5a1f248d48801046a14ac6af84a90b123562066c5a5078e35342b480d70366354ca5c8d4b025a351406180270b0203342c18d571ac2357c3568235235116966f48caf01f255521e3c1b31aa60f1c6a883d50cc10f1e2b494b91a9601940968d450112030c00d878b23ee468c3c7917522b21fec40583bd1ac20f1c2c3857f1aae356c35695190a5715a406b84ff103e144465785c724fd0f1e0968d450112030c2b494b91a9601943c591750f1e202c1de8d6123461fec06b81b31aa6046400d802d1ab20f1c18a841b1f56357c2c685831aae356c35684a9249213fc6579507030249fa1e3cd591ac215a404480c300ca1e3c40591a30ff647dc3f786b5078a18a46af858d0b06355c6ad86ad09521ba427f85a50a510f162b4802f003614b429584a50a86138c6aa43bd8ad20464016858f0b22162c6ab8d5f1ab218a47d584a91c5106cea5c8d4b00ca04b46a28089025e030c08c802d087a08cc0d986ef103245d41de85690b1e16442c5878f1aae357c6ac880b0c523eac254841d259214b21dec81922ea06cc377812d1a8a08cc21e94b91a9604c40978119005e00b4404957f077a356479294fd21b23534312954e877b00bc0d9957f2502355c377812d1a8a022406182332972352c032812f026220243c7880b10321f9c8ba843d023200b425483c729fa1bfc6a687410e9a1074411872303ce0f141de868d0c550f1e0328f850d6a14b4312958d0e461b0c1e3558d8e9a19e2abfc1b30dde04b46a28089018608cca5c8d4b00ca00bc097813110121e3c405881922ea10f408c802d1abe55fc6ac86291f5610746a694fd06fb1ad41be557f9a8a3c94abdc5410c9214f2792c0650d6a1b141e3c3c71a992066017812f026206cc0968d450466022406194b91a960194377878b0ad220264048d5f2502355c2b98d590df21bf4360874d0e4520262bc82ec8ddf00840138f8501da560c07585851ab506ce0968d45046610f4a5c8d4b025e030c08c8021004e00b47c28d61036603b4ac180eb1ab616042c1857f1aae357c6ac86ad0e8618a42fb8d5d1e4a206440486ef1ef64b2635a94fd1a993c96ac18d5b0b06357c2bf8d590c5245d40f181ff04be3c946a341b39ac204b46a28089018608cca5c8d4b00ca45848fb87ef005e06cc6af92c90d5a55162828d56a5931d0c06186ef0d6a55120d9d161005e1b6c6ab8d512972352c3568065025a351404480c30466468c8e387fb259252040c781b32a0255fc65752c9a972352c356812d1a8a02240618233259155a67c28676aa8b04b46a28233087a52e46a5812f018600b4a7e8d4d235200bca8fc5710af6356c84d8d56a9fb10d418a54b9aa4252e292ec2df195e0b64a864e298a5a106caa247afa1d65432061c337005a030c3d782cc9b573e1430186771abd1ebe06195691a9e0cf4a8f40c58a2655b2061c3371a960d246b080c30df2352c1a38d5301860d246b080c5101a357a062cd4b068235341a48d610d8a356435a83471aa603142168d450836032c08c802f0c523eac3d7880b06fb14b425482eda502355a062cd4b0676353c7c28027066e030c1a38d53004203ac1a08d4d06923584017802d062a42a41be84791b560e643a9958d1abe04c4940957b1a85030e0108d4b24ba356c19d8d4f068e354c1a48d61066e16446af958f0186424ca7e40c3869235842c58d590b1e355c25485911abe00841a08d4d0676353c1a38d53019603140618119005e006c013841b276610b46a286291f561ea43d7880b0a5a1ad47148d4905061d9401d82ecab1f0d246b0858b1ab2163c6ab84a90b22357c1a08d4d0676353c1a38d53018a030c19b8119005a1bc41878315064a106c2168d491a8a0a0c7d587a90eca00ecab6525d869235847c2858524b956363a786c30e4555ae3aa87170d9155862a190b888ab08e411a822f1a8635146a3812d1f0a54f40c343d38e82351c11583bb01da033c6a78f8500e2065c08b8d5107a6354cab0848708aa1f948e382d12ad5562e2b8834b234556262bd86ad09fd561e07b81a300ed47060d891c0a7f30d149fc5585803e49faac1c0fb2ad93e167c28d5701ce141aabfc077000e13fa7c2d5771ab63e146a1823f1a8e093433f8d5e9f0b)))) (q (q (ReplayFast.packedGroup 6 0x15a433b402186ba0d7c6a588211aa50036017837d1aae06cc6a28133026a00342b4857b0af215cc6b08d5f1ab2190c2a086c10e461d3466b400d8246352c0f08d5f06fa355c7c2800d2b0655c41738d5b1a9e03a420f8353069a19c46b08d4d0d5a0b1c67d82d4801b0df46ab800d1a86048c6a581e11abe06cc6a281190042009c061822b046e05f46a38d531bd214ac65784c91ac2356435684a903ce1f0c6ad9517103e353c3fe90eb09264384888955f1aa1079e06a80e92542433423381ed22fd030e0918d4b06fa355c2008d5301860d441ab835f1a9e35346b0808b050e4f4a061c0c303ce0d546b040c3801a350c16d817b077610046a9837d1aae018c06191a3238e0ef40918d4b036635140068d4300c6030c01691a922a63534141842d1dd23bac6a4908f062e12148a68d4e877b13d491b956c85b710046a981e11abe0b6c1de8d610b221d4c37e440186fa355c0068d430246352c03180c307860b6c1de8d6103ce468c8e391cb080213d46d482ed2a263522200c0c3024646146a543bd8246352c1be8d5701861ab48c2835586fa355c091834f1a950b6e0918d4b06fa355c16d808b1a9a0d646b0834f8d5a083216dc1231a9600346a180630186468c8e582db1ac20d648848d4c85b70df46ab80c30d5a0b12091c1e11abe048c1aa8d4d06ba358404580c3069e353cab8800d1a86018c1ad8d53046e1e3c40582d501d23e1433842d5836635141be8d570c4a190c7bd8d588247048c1be8d5705aa49746b042d5801a350c1de8179024616540f08d5f05ce06cc6a2813306fa355c03180c30042009c0168f8503ce1644166881501d61db46d587530e6e0fc41f58d4905aa0b6ca968116877b555c1be8d57001a350c09181e11abe0b9c0d98d45018604640168431077a08ac11b8d471aa614ac6b085a501ae100433781f321265432200c02d1f0a0b34759840104f916961be8d570a56358401080270f5d14ae2c88753254113262c494cc886307846af81b31a8a3e140468d590b12190c33843bda3060eec166412383c2357c17381b31a8a0df46ab800d1a86018c061802f0042009c7c28d5b0f86160c6a380eb0456043c65781970ce218943218d59011a12a490b9231100a00f401d85271aaa35242a1812285cf00840138f8501da560c07585831ab5079e0d98d45005e00b4045808d1a9a079c6ac42e18d8a52720f3c58b0d8a0c540f98540836706cc1708d612a12352c0068d43046202241be8d570186046401080271f0a0d4c37781e701d6550c0888115195e351c6ad81970ada354430191831abe0eec1e18f351aa5079e1708d61001a350c1be81e71aad06ce1708d61001a350c1be8d570366079e2c8958083c30df46ab800d2af906ce1be8d57001a350c1708d61036654246a583c31aa62034ac041b39a9e06cc6a982e11ac200346a1837d1aae00840138f850c06357c2c88e130ea654ec9508de9022d06ce0d9957105c23584a848d4b001a350c118808906fa355c03180c3005a3e140f39217099207848b788050c06353420d8d5f077a0c5435a86c51ab212a43e3852c83cf0df46ab800d1a8600840138f850ad215b40758d5b021e401465788211a8d06ceab882e11ac254246a5800d1a8608c41be8d57018604640178f8501d20d7c1ac8d531a9a0f0c20e81b30992079c2bc85730c4a357c6ac85410de619e2170d5091a9600346a1823106fa355c06186ad0af60b841738d4f2ae216941e184311aa50b9e17080e906fa355ca848d4b001a350c11881191f0a0d341a88d4d1aa610741e186031ef2357c3e0916f0f8e079a170c52b06fa355c2bd95091a9600346a182310112018c06191f722b216941708d4f05ce017c65785c7800a05ec8bb42e1801a350ca848d4b1aa20df46ab857b0462030c044806323ee456435682e1253a35222d2c37d1aae15ec0068d430462030c04495091a961ab48c2452b86fa355c0068d430042009c7c280ed2b0603ac6ad85832b0111462c1867083c300346a18089046204640619183031e018c8fb9295242e45bc3d2845103c2351c24287aa899300346a18089046204640619183031e018c8fb9295242e45bc787841d22e607fc3d2848504f2351a218c35106ae353c6a695712351107e0068d430042009c7c28e2b022a354c92b83c31a950df6017850485db0bb403c4371906a0bb600282c083671ea48e58287019b0f0c160400d805e06cc6b082ed001a06cc6b083531a9e0d746a58065025a35141af8d5306b2353420e82872ae2033404480c3023235441798caf06fa063ca8081af246e351c3b68775090e47543f0928b102a1f741b884530602079c2b98e5486fb00340d98d6106ba352c1be83591a9a44241dd8f8503150df600681b31ac20d746a58065025a35141af8d5306b2353420e828706a6353cab880cd01d202240618119005e1f048e591ad22de468c18081e70ae61ad420f41b388621f0400681b31a9e0d3c6a5834d1a9a0a1c1be91c2886304b46a2800d0366353c1a88d53069a353420e834f1a960a1c06680e90186046401791ad22de0c040f386b50d72107e31285411ab106ce0d98d5706fb00340748430836706cc6a58de9195e01840968d45001a0d6c6a983551a9a1074ab880d502323e142bd86eb03fe0df424284871a8e13246a8437daae23cf4aa342e7aae2) (q (ReplayFast.packedGroup 6 0x140768de9195e01840378d431aa608dc00091a32396461c40a87b10eda031406b80d11aaa05e46a583c319be0dc40be807305da55ba0bccde9195e558c062806f1a86354c11b8de9195e018400280ed000220543b680d11aaa00347c291772a9a351c6a882d102f23522068cde9195e00f40d74001818a354c0378d43000a0344006808b011a00040058d4d1ab206a46a4828f275e35540d7876d22e20334a878d4a835f00140768de9195e00347c281ed00ea401416d41a9811a35640378d431aa600140d48d472a12352c1e18da922e21db4a96933a835337a465780891a8a02346ac800100de350c11b800501da00347c28197090e13dc91a81ff0eda07d425587e10836357c32f8452818b0314a854179800a035c0bc417d80de350c11b800501da37a46578061001a3e146ad9005022a351c6a78509090e1e946a2953f1ad105e6a96956e818b01bc6a18d53046e00140768de9195e337c1dd806f1a86354c11b800501da035c6f48caf032e351c80281111a9e03146aa90b31aae144c1b680010016129c41a40c5807a07b428c8f830eda002c8b882c080df00347c2818d2a6603146a7806f1aae00347c2818d030e07340c783bb000a03b406b8de9195e018415d833b02f21ab40be8d611ab6045c289837d04da06bc91b82c70eda45c4aa082c10cee002c3a987372346354c7638233035105e60628d4f067637a4657806f1aae00347c2818d030e073400280ed2a061d82062c00d1f0a063406283c51aa50316002800d1f0a06340c3818f077603b46f48caf018a352c1a3865d2ae903160068f852a420632037c00d1f0a061c0db800d1f0a06340c3800501ae37a40379005018901be0068f85031a061c00280d71bd201bc6a78111018b07541ec83d1280501be6f48595001a3e140c3800506c254f408b4005818a355c10b80050b1a11546af4005818a355caaa95091a96085c0028d43046e354c7c282311a8a024403782391abe384c6b081df1ab61c047d28d4d067655c41b587750fba548c6a882e91a9100160ef8d5b02f203146ab806f2aaa54246a5833b1bd232bc0068f85031a0eec1b5876d22e2442416082c51a9a001404987bf216603ac6ac8d5506b20b9c6b0436b83be356c0628d571bd232bc0f69566842f077c6ad8179018a355caaa95091a960cec6f48caf2ae2085c6aa803d0a323e0c0468b9c842f03146ab84ad018a55120f6c03d0a32549a0efc0c52936355a0bcd1611ac203148578d56818b00347c280c50192077c0c381cd031903160068f8502f20eeca95821702f20dac6a98de9195e5554a848d4b067603146ad817d2ae21d8428a8d5d1f0a08ac6a38d51038e4a620bbc3bb001a3e140c78177241105e610b83bd031e00347c2817903d90ef6a848d4b018a356c0be8de9195e555419d82172ae21d842878d550a2a35740068f850cba35243208d4706fa350c11c87d31abd0df60d88186842f54246a580c51ab605f4aaa833b1bd232bcab8800d1f0a077c0c681870776063c96e417d8d5a05f46b041df9a865554a848d4b067637a4657957100c2077c6b086ad0af608348a985c72309077e062817d1ab5031627595552a12352c19d8de9195e55c47c29517018a144c2b68d6103be3534049835901d601ac6a1821710560db6030881523463e0c3b691cb000a4acc91b41dfaa12352c6f48caf2aaa0cec2b685132a2e358427580c5001a0a1c1b68d5306be0df410b8d431f16024404a8d451ab208d411484a91abe351c3a9953127c20b1c35a87cf100e0c040ef852c842f00347c28231047208ac6a28d5f1a8e085c31c81f686fb54246a58287011615b46f48caf0a26555419d957100c200347c2881523461db48e592370582063c0bd81ec86db54246a58287011615b46f48caf0a26555419d957100c200347c2836d102a468c3b691cb246e0b040c783c303d90db66f48caf0a265554a848d4b067655c40068f85046e350c1b582c122e21db4a48923686d708dc6a183bb2a210d5618b836c85db144ca9342e78b2a146471a9267094a549c36a876d100614a216dd54d1a8d0b5619f91a2835307d46a240cb8ada142c91940c59aae352c0628d4903523584a8b956c818b0cec03395830ad200347c2951d1ac2162c2c88d591abe023406280cb23ee20548ac876d2a960eec1769512819708bc11c8d470196350a0d4c33b06c2162c6ac85911abe031404695830ad203a47c281a9195e00eca5d8f83045e351a14bc29707be0b32163c33b2ae200347c291c7239648dc1b8818f200e0eec0c2417d8b2a1b4c2c295531a9e55c46a881e11a8e06cc06a810f195e018416e8d4b06760ba46a4873d1aba068c0be92370df21db43ba86b523aa1f7479395791a9a354c3e884f11ab2030c6af41ed830e350a0f3d15b1a89078608981b38b0a16da0bec51b0a2a04d6ab78d54819700347c285f7030e06c46ae40c3845e462a010cd47195e065c05f80c90196008403680c31a96353c6a881351aa63cd41dd9164826b02fc064806d0247337c6a5402182463e14010835324ed048e0068029003200ac04a8d590ae64a146ab40c39f0a01b40618d4a8043351c6578d4f004215a47c280eb0246352c09a817d07a615a4ab4417d9aa6121c6578197017e032ca878d4906d60a34a9741358ad23e147d941239f0a030e4108d530ea6) (ReplayFast.packedGroup 6 0x430256bc61315e125a62d4874c913b2274593865f1a89227644e8aff19ea195458a8ad712d133d659285a70d061ccc30586151c3a25a244ec64911392b5e39993a915ae33d48c84b158e662c9420b8d4d15e22b362d4889f8e062a14341489d913a19444fd489d913a2b5c9088b14913b2c5432b85c1113a227ca1483ff082e2b3488589689aa70fec3f04cf5887a119467a4d51885e4c6c9d94d4f8cbe53826a6c60b2181352e39e8f1a9a93090c90d4d47889a47c26a2caf119922c926a1c64f13f533262d48cc899f71cf473f4cf5959a33c61c5911699bf1cdc9c9839508de4be266bd433093d206ea21881b213932be34786b0835306a483f47699f9636fc18d8ff2855b33c468342ab9e423a140cb8d14827b0a0c032831f0082021c3e082ad0ef61da43b19289027a0aaa3d3c57b0d5a1e9a635c0eb0cda1bc4ab54c578e6e0fa4a5783ec973b1b3c3648a9386b21bf2377c5f10ddd298e04591d8947f016c96c46e98dd2358c6b349e1822209f2308d4dd096d04ae0958a6f0c22299c09c8894853f0c2c14f496f80b617c4880816a825704ac54b896f13c22a024fcc387075127861ff865f0e524d2c24d84991eae0b641f3496f92de253c0958a971373098c32f935c92df04ac54b8735080a1cfc4dc839523e2110453e412b92de184453389e10e6a04ac09c8735080647d41d38a7d070611bc4bf83ea93c304e420289f892df04e44b7840513c22a5c4fcd0c10c4233a454549e18e3e26e439a8a929373101439a81ab10ba0faa4b7ca950c22299c2018139152226e421e91cf152e11bc4b749b995221c7c346873507d6031409282bb12fe2a5c393899d8db21aca4bfd221232125be8fa8a7c92cf3bec730819719f121f67c4841d1f25215617a883586b60b32415c2470901202621f91208c23202409c882b151618442de85df151520ae4158a8110122a2c4a7841121be29f441a90c10f1e2a5a41ac5bd27f920ae4048a8b0b7a04e49fd8821881620661d8880d8e361cfa404c15d129e05844f28139081e437c53e825d226a191c54647ef8e663d3a3f3c46505851f8637f87588f87117c37f93a88f5f18343098a8a8f5715b42d647a580861364a3c809c8f1f11048f8478b9e8e3d741e18e5a893b127461384d118a11d863258e5c8ea30674786474f857e1a84886801d02c91d3630994ea8dff126c24c94270ead002e2bb800a8ddf016c98484e48dd3025c6b18e57063e399a360c09706361f62357c0370082010c67a46ab803a00b40b3468981aa4d32330caed0cbb2b9c26b8ae88c83016c682462b93f218ac0a0814712cd18ae4df813f161117f608280b48b8f0ff48db45a588120ec20e1c1c30eb114ae125835b08f114267778d85063a3be227bc43f089a2f6a269c11d10a9129e2ba8ff88923023443e448f80c20cec8bb4455881e226a200c12703ed08f6093823d03ed0f6602980b087a70f4c2f7864d0c8e19bc1ec8c590b82188432b89b90802442c5b44401937209742298b03027e380413c83ff1c450f6632383d908024864619440187b20f4c323860b08020974995445387f244b2218c4b70a0910063108400883f195c2e0912e8803273c981927887b30f4c32686470c1631ac64b8621188a27842d1825d0cae1a221e9ca630c9a28fc323921914a10f164a482791e390ef673993a318ad0dc6018830d06260d64658436f9a063fb428c8fe686db010c07882031fc2078a1b5c1bf274d0b9e183833285b732449838c8c85ab060c1ca92d685a3016402781d0858f0acca5342c3871a51741f991f309310afe017801f02c909fe13f8141028627f213fca47027e2c32136c57f0aae14fa10bc0950b12434a0f3ce7f1c3e064c68741df8cbe32620e6c24909a506de38c872107d506be17c84f51f8106a65cd85191a6105f6a64935282f3045485f4177a5b6396209ac24f0ced048e18386ce81a308f47ad9413024e4e0a062c71f0e2e0fa2060c0fd05a901ce4b7899d088e11344bf406f82360f0c8fe402186a60e02006c0ff1cbd002e2528fe2800b1bd437e858b0d9d0006a858d5100020cec1778d4e800300140009539000237a40108005022e002c6ac800d2675002e0378d431bd215dc2ba800a8043000400281152a6e356a006c06f1a8600146f4856d0af615e46ad9005001735840108d5e8003542c000806f1a86001407680d51bd232bc0068f85018a352414180d10eda1dcc8ea91710f6e0b041dd8d51001601cc6a7836f1a9a030424284911a8e08ac6b4917903fe02240f340c19bd232bc7c280c51a920a0c00280ed01aa0004068876d22e20b041dd800b23aa01cc6a7836f1a9a0b0c0378d4301823bac15f82311a89002e0378d43018a352414180d10eda45c41608d51000200140768de9195e01840cb81771a8e2054248800a81a303146a48de9195e00ec0378d43000a03b406b8075032e351c80281ed05da04d2062c2e91aa1002e0458089001635346a2827f058103060378d43000a03b46f48caf011602240608d4d1a8a09fc8b24073800201bc6a1800501da37a465781111a8e08ac8b28d510776123c039808b01121d42039c06f1a8600140888d47045604546ad80ed01ae37a46578061102a45dc3b6803d246e3554289956e800301bc6a1800501da37a46578d53046e00046a781111a8e065c09195590003))) (q (ReplayFast.packedGroup 6 0x1b3c14ac2950f9a437402592ec853b01a499c94ad0c6a0a7439085d30ba2366c1858f0e853b14dc32285910d921b3438f829d0d3a04dc787c07f21b918d60759049012a539c31a871b0e3e53ca732c64b1c1f042c12082769a4f09fc4a3814712d5244e120810b24bd1d9e02682eb014914ae09b807f00650f062b88e6481730bac6874083847e0632001ce1f0172504c1e085a11da601ac1d0912d07720ecc8da839300063fb48ff908f059e36e47e28f9b007e081414380650106128453a4083823a02243b287670f521e5c7878149202a063c125818480070ee4159912d07660e4c1e08003202a092c0c2818f0e361c841dc8e1f0172504c2d08ed3023a0e8429594891b723f1401f820501e60c6c041400387660e4c1dc912d1c3e02e4a0983c10b423b4c08e808907420cf411988810a5636e401f820501e6000c7e287cd211a3e6c072835900ca061481f818f02921e443ca928b102a33343be81e30af640cc04e86252ac240aa1e0c3c107720acc29547938eae509c3ac43c187720acc70f83c11cfe504c3c98fed211e0b3c7e28f9b1226349c34b90149a4f090424983511a4e11e41c6873707d9244e17181e68f27387c6dc803f078239fc05c941307420d843c9828f0f9a42348548f9b01ca40541e18f7b1da6081470784991225383e08d8e0f21e93dee05c859907651e4e6dc8e1f078202e4a0983a11f8a1e4c1028ed3248a04cc1d94913831e47740f34793863603cc70f803f1cfe046c04d877d0f2a05240c794d103cd14ae05c80550a5602ba1e0ce1f1cfe3c6c05c941307420ee41d987210e360f046dc80550a560acc05743c18456064408d803f040e03c40a4915f07821e543be809b062e3e0c24443c1845a046c0a4915f0f22121c8bd8fed07820b3c7cd452b8172041478d8e1f0206343c0ce8039020e3fb4076941307421e4c73f85a11da6047410082290292457c3cb8485090e1dcc80a929b0a563e6a3c9c1051e36387c0818d0f033a00e40838fed01da034c06a822b1c3e046ca0983a1225a0ecc2cc8ed30402457c242848708f24052148c03901ee067403a40b987720bac1d98393077207fca098e1f0742343c0308039052239fc0f3811b02921e443cb877300ea01ec48980b901de005c7f68db9211e0b3c0478fc51f363e1453a4291a25a3bdc1d98393225a387c148818f1ef50a468969413236a01ac70f8ed3023a022401c806107660e4c1dc829103fe0e840a487910f2603bc07c8db91fda0154167908f00663e6c7e28f85894247423c9ce1f074200e40ff8ed3023a1e4c0a44f83823603cc01f81490f221e548bd877d01360c6c7e287cd29123e6c1e090149ef706740c2823f1e353de6045833923451bfe08a85b6800f410c7b3903b205a001c7ce43f3a36211941f986fe9d0f17dc2fc8e86883f184c20f4f5d8e4e4c5a7adc25d22693cf62d4939c9e6b186ca1649639e6a258430c89629e6b187c30d8ae89e4b09240fc4f0d8c36186449d4f07812e3eda77ccfad231a4692777d24117593bae00c94949dd3286409f898e8d37098c890869b0d093b8e508813f13013a5612081c2998306646604e73805e007c0b6435b836e0d6c5124e6780ba487a4ffce5713fd0ad615782b50065395e72b8a29089a280272fc5bf23cd396621f91e09caf110421f8a0c9cab133c2d186190bca1a2c724c2070aa138d680a8fe50e02406a714c4d528952b665dd8a15028e2b62700c2d923320cb26fcc34706863e22066c283027a03326f4c99b04c2251a53fc93b04c6286253dca7b14fd36ae38d87212ae5361609795649aef04cc0fd4d6981ce03a406e93b326be11e257fc23b15fd359e307928687a7193c1e9475184521d426b1c24f2a7503361a380cc9ac333bca5a4d5f845635a26aec57122d1000e1198002916b15cc45a4d5b8a8a55720d9c115036514ae1f0852a9ab306fca1a4d57822a00821bec23f06f9355620694da8d271d4c3494d4d834e43ba6a2c0ef2905350e01b94a08f0b06b43c24d2786a2424a422c58b108922a610088a89a4701b47244cf587fa518211ec21304792e6e0438d7683fb09140fe4b27821252fa585c01b1f6106560ca9408903f197c61948018d921b3c2c78ee28fb704144c441cd8c8607323e4c64702d10f9601792ac86ab00bc95683df07ca12da1a7d187239654a41e042ed8636524a12cc063046e47da003c259000e36ea12cc28300be45c43b6804105da344409e82f11fdd001e141805f0f92200435680cb2046472c3ed834905420aec12c90350ab6001c7f782f502021c041aa942084b30a0c02f87c910021ab41a791cb0fb61f041a4857b00ce12a4924881f1a223fbc94881011e0e2c2c8a982591e392c9602b84af0ab6138a585d0e3035a3884740804502361d8a003c6ad253a45c43b6881f000e0bb4585481f8d5a4a743e48801103e2c2e1788d1095ff0d2c9164af18c86436256bc3590d8a35fa3d3c3490f4d289638c8e94835306a45cd85150a22143469341a98352289428d85171a5d2896838851d1a4506a60d49072916f22dc81549998e2e1c7c2184945928a09741318a24928b25144cc49fb94c6109a1b2c3650dba1c1244ecaf115ae27ec57f889d16162b862679102913b27ec57f8b250b4e2b5c44e8ae11996350a4fdc65113f62bc444e8ae1164a2b5c8dc4b158832) (q (ReplayFast.packedGroup 6 0xc6432883f90b7e10940ed85bf248e19549a391910da610f438191e915b619fc24544258ca227c41c392bd14650fe65e98dd3092a28c218cc8e5063230c45e88a8d07f22d4c21f900887f33b843058651145e4e2c36993470caa49c218cca8f06322f641fc8b5b087e19447558a3687f33b8430583f90b7e177c09c912c86330c642df8c13063216fc328838b13ca28649c591530e2a42743698521146a0bdc36643198b7e23740ed92470caa4d1c8c886d3087a1c1421184250e221a9418c8af914dd23762df8af911b92a3e61c8bd311da2a3a472cc2f17a223941638b53087e446a617c5bf171d304e0ed924727ca478253ecba317562e4c2df8a7d15a6304c0a386511421304e44a85df165a182c20190c094fb16fc5c788ed14f92e3e15990d495f33b849fe8452920b1c3c352485b802e11946a947158d2218bc8ce87150da6216a472c651145d23763288a02914b4ee4382463f8ca228c2291c8dd07160e1c5a783f315cd028e60980a311ca148c60f8af90c7d148e47289050a46455c36988a5268d241647280a3184a4d946b68c3c91cb028c61b8c2b0a4630e44828c3487e7005c39b83f2914b195484b463fa3ae30ba138d0e3093d028e47285bb014630448b28b9e8147239431f871d21ce1b2436786f1012622940518271179d028e6118c210146309a452c8e50c7e439c5c784d7114a457a5c7cb8f1855439e5d28b33174118fe38c93ed0c7e439a472c8e518272e7c6088c130b7e459660a8c170d1e245c15090d515ce0e1c3968714a1ab103c1dc93fd1031239686a8c271842308c4728ba10e66028c5e782710de215349e386cd087a4594a4440a3802e245c15086530b4e1c349c4909f0da60d845459113268e0cd421e824f0146459419785891f49459636686c905ee1c7c1d7845515d143568b284d722be4594452cb3321aa45a426b8d6d17aa2294354860b054248f4a588b56a2d3453430593fe9667135c5995165974a30ac2df8c39171e14848b24271802e1ccc20a90eb06fe127c1388652a2cb18b48b0c6551c5f45949a34b8f8b7e30d461c8b8f17a6453400b88f30e661cf43f0846516aa0e2c39785a70e061c543698e2e971f30e45c78a8f22c24596369870ca2c3444c36686c9087a0bdc38f83af08aa2bb28afcd6d1859454e9c593f50c59435626b90d4a29b1ccc88a50d5a1aa35b454884f315dd4356452860b1fc7103c8604f4f8de24d1a5c7c5a727e12cce6b68ba692430c1c9b8812291ff182c399873f08324c7a45dc961054e2692444c0171665220e0a7886f802e2e3a41ec4d7179d13ee00b82b114ea1a747f142bd84f639c2035c64d02d101a600b815f26f500969cb8186802f009420a8069057a195c00b888280d301a431190c111fd01a6012806b00d20af432a883d289a23fc00b8f4f2322117c44488bb23ea04e427d826f039520f6437818f002e20f2437c2bd004a430486a886f0272197c490463b869218ea89dc4a309b11e7e251879ea267094c3455121a05a3e743569042a2171024a0981bd276123ee7798f690cfe3d9247acce51a2619fc68748ef8cbe4102295c38f0a55239e37c875491c3189429d40df81660892012c8e1004a103c06f48e188320092056c0ad0669233e174884a81c30384740406d8c1644c2012c8cf004a01ac036801707ce10f403488ef11ea245c150913305e9236e34784d50d45009699b88cf004a005c47d93010db223d2012c025262120f6477883d0c42238415e86570e96239c32488da804b01b4034801727de23d4477910105ea0d84399938d004a1d52880c2a1122d1f0e22f93b70f8543be310886ea1d750943f050d9882644ea86ac06900d60742437c15d1bb621bc204912d23da36149e650d38d921b3c1ac948ea0f703a483d5093887a1f825dacbb5173e169c5d54bb58b4616a45da508da9024b048c84dfd8a8e2072583cb07040a080c6fe4b07800208046c74afb81224722330c661160e133c57d508ba11636e40808da6a11703cc07a8feca10715c42be85772115364e18c8d92a0f71d5424150718cae2fea81acdd120f6152483850078112464a31fc63f0b124fb2802cf1f1b7a080c76a4ffb81b233bc23f4fb182363ec27fcc4a31047019c2bd91a08fc708cc411841d0fc645bc0f24fe58b822fa27f1c7230ba7174c2e880329fc3410c3808fee8cf31d5c33c4fb7890e46027d9c03f040a3fea7d8c23729c93eae088849307013e165198f850caa4d1c369887b14b93e168608a33258616a452e4f839f06184c50c4f8394463dec50e8a190b7a44142678a1b225e195c3248a1e9ef7101439a88789e1f15944c44ef58246162c4934e658cbe329248dc4f51235395e5ec8261146d1dd63ba87dd235d32e62438b2a98b722a4a078290942f32e468349ff860e0cc2489c58b28a123660498ef48857091c21594ee8d77305c62684d518b518ee0778f048c6b27fc72b8a168a6f151435d452b88be10ca14ec95d12be25648418950852b39940eb864b052a0d5c1af829d06171a7429c86d0853b075c3258e65052a244c1ab835f01b606b403486cb0d9a18ec38f869f0a550a560d6891321aa042c120806904f6124c14e829501d62364a7184650cee539a14ac06901ba14dc6358483061619142c886cd0d921c7c38b869d026e0a541f6430b8a6e1c742e985d1144a) (ReplayFast.packedGroup 6 0x30842a385451b65308680f854b1b6d2e866dc90330a924082547c6570d0d05860b094128d5751f4271434d8e664d1ca1b834d038514ae561880912c1117e47283ec876f043493f434d81ce1be2036c64f00930124036832588be4edc20a8b9e85a31aac1db4273a216117c9db838f07e614ac73a84090b4a3bdca5693b128260c94168828f069a09ac139814f047a00cc1878539174123661bf8a8e802f005c46c4afb802e2bea60dc01721d5174e00b85d28f87005c3e14793802e1e4a15ac0170569304e00b8d689003005c4004ba1802e31aa5cfc01728511f8600b87e0971f005c6a84217802e085a599c0172aa12be600b918895d3005c7b14ae7802e4eba547c01724e52a3600b94989517005ca4b4a7d802e35821bac01706e929d600b942493f3005ca1c49e5802e5192488c017284d099e00b8266920b005c6d7445b802e116a47fc01726e9239600b935e91bb005c53a48cf802e39b2466c01724b522ee00b8fa48d33005c8244627802e3e9a2dfc0171979148e00b8e12884b005c71540eb802e03aa019c01700650fe600b90a080db01240368c27179e109451682610fce4f9c60883f90832430430592f10c92307a1fcca2d179e09844d0827907f22ba40b4813f240e37d42018b50884b309c3288c110b4e24443288c110b4e268413187e687f30e3c12d85c308aa2a2a1d1c38f0e6611bc71d406d80920e8c5ec83f9143201b48fc8ada80db01b450c898f0c3610945e6942b0b7e19245e843f987462f6432888cd17990e8e1fc86270746148c51b43a387f2189c34c83a323f2183413087e7279619249788aea8fcf1a1c9fa8702874727c41d18a328d330fe43138dd319d1189e1fc80490c4e30e451b8699135601b688f8411027201b486046998282186c316861b285616fc3248c308c5b12742f246278092189c34c911f082204e486090df0c160a84316469980921a643f388bb2666253a45dc25b0282082c0eb93eb22351a661fc804914fe1f9c2e189e48c5b24142ef4473871e11cc6d291908c4f0fe45188261009216f4306862d0c4e447a316c60d146209e44d28623028243047708dff16aa06240bd94d887f3194431686990092194431688dd07f21d2c5738a89054e4cf484a9391169d0fe646e86510c5a233c45d88e518320fe4452c6d51149239620c90c10c16109245dc6510c5a4c7c99488ba919f237402486510c5a0c1c9c788cf08324304305842515ce2d3c60b85bd25c9233e31190c105de233a46ec049224618c2316c6510c5923362d3860d0e064fd434148bb95ce4aa44cf481789ae267a3f3c38f08a91c4ea0a83ea8c7f0e3c206889a87f31d2c60b4049809219241fc45c7a6b2188a291d1f915e5108617c86bc87f310841fc8c1127ce148c32a841525864302291c3f9184e30449f3863e87f310841fc80490b8e195438984152182182c99485230b7a192c51586850bbe094c1008147084639145734713987253a460a47118c1a1a0a2e3c5c7084246c439983f90e22387430593290a462d3c2de87311266305a388c623229918fea189346884318fc2108c270d331d2c60d44218842195434c8c1111fe219234cc63f0d321d2c5e6469987f218fc21086550c1a1a14388843d090e1a62210d3470da610843868c10884323fc1fc863f232210f43f38bcd119a135c9c48865281617742f2881701fa08bc3898d9f0aea51ec21047e787f218fc8c8843d0e2340249948a89265216f45c78c1726162b9a31fcc210c5b30e460a85c70caa53a22e3cc151c5e30e224ac73710b510968b0886487f3012432483f8874716f467489170e5a0e8c49943f9974a2e845998b9e815711942e340a3862a52741ab87568093028c0248c1f1742170432b92470929012602480a301560fe421287110c7e18b46158aeb10862a3231fc41708ca46c475982a324a20b6467a462d8c7e194420b80150c5918fe2df8657248e18fa388c0ab014601241fc84250e221f9c5758a8d13460e1c0a182a707511f9e051804901560fe421285bf0fce43043058651117650b446e48bb929e258449d88bb028e27e23f3c41500911c5699e894e8e232bb495489a4884b028c02480ab07f21ccc20587e7002a1094328862d16a60e2c2de8731126630b2316c0170e661f8421e85bf0b720e2c755873112663e122dcc7111405109632885b881570124051865107f202ac38a84250ca21ccc2df88e5082e1c4400b89f110c21f8432b843d08ca18b45018b830a420ebc346869105ee1b3c51a48e58ca22394479c623218123962df88dd07fe16fc60992fd158523764f88f0d237624ea38ac0170e6630ac4798aed14620e1c0ed8f35134a108c20b90928157028c05580488e23195c92340ab8816430418c840b0ca20acc4409201015602922dcc01708161ccc61588f314620fcc3f081db16aa10f48f043f98ca22e8c50885bf07f22b4c0a392030bbe0e14305912716590fe65d185bf0ca2284420590c10c16195c83086850402177a18cc379110206f424f40498146150c18c8c1f174230841fc8ae9009212563288a2c80930e1c46f88e303b6108c21e91910caa308c9238d6d122e012415285b887f32f3c0518ba1183e194451681db092a396409c845316a10c660518a7d063219441fc842595d64bf451743f98ca20c641fc8af3146e051c72b913487f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30367428e7f0e0239ba600cc5d27aa30da360c40b28ba517c1c687350d8204944ad4bef97de184c5eb4bef98022f5c60685a9212a303c9298bee981f082c7a68c0ea12b25143454ceda5d633b2849cc1d264e28aa5e1c9d51e7a27425b5cc9f0f1e2f0a5a0c04915e928161ae875683b72d045028b3116d62dd40ed941a8b335304075416f8b3205ba41ec4d11079418652184f5145904ee2e0813a9fcb16f47f25049887253dc200500997d62f4c9ea8bde9ff716a44d34fe38b4e26d27aecb6f16ea3d745b54b4996922d327f0cc851fc231fa693cc7f189e3fd4612427f9a4e09fc4e14fe19c62321a7dec049185110eea7e843a81bf062c77b92af01a608fc06f4fb385423eae1978335051a51b2510ca2104c246f2441c38f11053e9e07a8fb285db03bc1764fa586a23eaa61dc049187536161ee8d849f0b06f410f85ef02d105f61ff817c80df01940374b4580ca47f2248c0670921123e07c848e8d830e345a243c1867e0f0231bc2330c6d134e1b086c0897b068426943d781fa0f5a006c22f00190f1e25e83c69e0b0d247824f63a76e4cb2510ca2104c62502667cccf1a213cd602d80a49e5f4abca1792ac911b1c544464f0d814e458a4d7c4d509a226bc5af4eef89a2313a4d7c17b135d3806a7b93669b57014c0268e0105e922361bc8423080e058c4464373866a0ccc1b98314911b0acc197919911360acc17a929124fe223406a8daa89cf1e6c02d84e69dd3135426889ae975f13542688bae9ceb39d45b94ee381b63fea76cc5b70acd3ace15b805b07713a5636b943f0e0923f647e90de90df3a543ac440d881a23fc75945cf880e1c842e785cd10dd3b2e328826f260a43640594ead990e2ef45f98ead15593ace4f2802d10dd39d66428c891556214c5dd4e6d83164b0411f849a9c8b074c72295649107103444194129cb30adc8be4a8395062fca72bc6d7193d39160ea812503a531e61c28b3a8607275c4bb8447132907a673a8f2f03d20c0c0754c5b849a092c3ac4a879d96404c68390191e26385c2e9c62918b507c60f885d294f329e45434b97976e2db463c8aa71d5a2faa4bec14312f910ae215824702df05bc1d94069972e0adc1588068972f0ec41dc815f11fd01a603488ff07652a0e5cb8a8290570e3c86f8e3b105643fa5cbcb9710a62fba71dc38f21be35fc21942d187220b426b0cd61065d32b6082833088bb039422e8cac9c5f133c62f4e2b90a62f120e0c1bd0382126a709c0d70701374e07280249b870e5476c4db781aa3ef26d7c18307cd35a613094769ac34cd41984d539a2238840ce8f1c9aa3035c073827a8ba7174c3224cf199d231da134c2690935225e44b86cc87ab0f541f64ab994b22ae404c8c60997b034c9ef41c7838e06c41f64c1188ea03aa236c46b08da03aa1eac38d07aa061c09283b2965b058c5964bd19cfe065c6874713872a1c4c21a4ba3848e03aa5c9c24f01d52d4e09381fa965b054c0194aed8b82199c9234a7f8732508a518c4a9104528be39b846f1aa2337a50cc12507d928462de91e693470e3c878840711fb0adc87f9413117b049c0b3485b9fc240ea42cd03b0fdf4f9c6084715871e101c44d45c38482450c13b45b9a9023a0227bc37928da4802211c40711010e8e1d18b3d074613dc5c943a39dde10fc9208b5c864b0a6c189421188de0e8ca0a8e748417188420890c080db19c40e14049809208443f787330b7201b420a87c31302484432389a280db01b4211804904221fbc10585b9064a170c678843d2322195438a4325864a084238ac25d0d0a481c9df45c3997a2b4a211c20b009208442dc85c30c8e1fbc21192111345108e1c5840b2182182c12e93150d0a19548c8843d0846076c32683bc8b8716e4108840b00921fbc860860b14fa26043238ba3226d16e6108820b00921fbc036893b268a191c517420b8416084439988fd10b62d6a105c5b900920844399806d0b86082c1ff8465236232dc3f0420b8fde25cc561825d027e082c0eb8859165a370c87c45c394060ffc893846523623acc30586550da61a1412988bd092d16e6024821100da29f41f985b90c8e2d4a1f9d1b1196e0fca2dccb2d0b8216e2295c4650e6e0ff43f0425ba93e1d5a108cbd100da08448608a191ac22b6c20c8403131e481c59e421197a22c545e8806d218208444d58a37081e2bcc903840316b508466b0806d17a214ac02490c1146229fc20182e905de170c326884b066a0cbc04b82f70422269c9e189a88423096c3f38211027e4f2a2e1c5c312e61c544b045c384b6170c5084a7f94fe01243f385a70c9a28aa518ca31134a103c2018aed240e2d52508ca67240e29ba295cbd1162a14ac5c9806d1ac22b6c77491f48a572f44860841917a243042018d6100da012429586471aa514ae508852b140535865e88fe29aa7354c6b0843f1cb2122c0ed825b134535864b988591585354e5698b2d197b3b8c44a4bd180da01243058cbd143218845e84d5189f60c8265ec60b197a01240368d5097a3263c12e86850cae191c5e84ba38cae2e8a65ec26119793546310860b14fe32f634293e5091514ae295843f070e122c1d38a7f040247a261ecc6b187a444a635c24f275611e261ec7330ea6527c07282a286f70dcc1bd80ea985f035485e427581ae039c13a4c2b91121b425d0cba11843) (q (ReplayFast.packedGroup 6 0x342a17cc515258908f6141813d298906be32685ae832f102c0cb860b1dc2208439f90c10e3643bc11e4197881643bc0cb81af21821bd48218e4305f106be02481ae85f3311c4d58a3704ba30fc1ea41af8dea43bc16182f9035e390c2058f2f1d0a0fc45b890e51a920c621f8c46919ae0c6682285070c0640c20d7cc4716b6351c5d541978816065c41090c10dea0bac82182d305ca34444ef83191f3a3fbca8b8be72059065e0cb89c1035d0be620585ef282506be877888d08160be45b8849921ca04441bb850704ee38ec188823f0c8e06bca2e838d0e6a0fc217cd0ef111a102c161845d22a243bc7978cd70c8e141c0d7c1af146a278c4c592ff1399065e21590ef08160fcc7978a7d111a22ac56084210e661f848a884670b9e24d40bd82f90df21a4c8728585093e0bc496a8f410c06065c68542f9a0623f2c27a8b3705f229ca49ace850df216142d48e7e8b9f1b542e7817b0b524c5450445cf8da61ccc3f08e690d7239f49e38bc514ea0dfc6064421958243bc446842b14fa2f0c3488c310b9e24dc21089348b9f1ccc20583f311561f8423385cf21de321437c93c721ca127c52282e502c617c41d888ff1a971c7c25f4c85a68e40c432a84f51ff61a0a618c6d30daa4d1c7fd93d6981f2cb41d9442ba1de102c1f98f2f0e6629f444688ab0fc245442158ac1146b06bc0bd8e691cf613d451a41af96762e240d78a76958302848579346946b465c55e442b931625744ed82f90d2a13d435e8fc10da602849a34003800610aa3b5d2c129021d62265c9a7129e2b044d2442b880e23cc215931f0c461cfc40c871b07661bd46078e43208510ae479931f0c461cfc40c871b07661bd46079043059f30fc62340038812000c4108e1d0e360ecc51a90c10dea0b3c2158e432086056c20490d905660b9405787af23f643f43b4442b904216a4309831993be40ec2af85ae859f10244108e1d0e360ecc51a815b21820b3c6238c27187e183482142cf8812063c30990d905660b9416980af208634447f78f9d1b760d2407c92391fad000e204800328ba0c64a2f42738e5a3a52001c2730dea000c3058409031e10ac95181c116e2126488f83b90362423c167816f09961dac76b442b84e61bd400184090856182c2048c8519ae132c5e2876b208a40fc2d4865f14711dae36a876a978b1bfc979849e8997132c32f8a6489072eac6238b5b25fe30c20efc65703bd000e1398409000610ae88f90df063306f48a3400388122f142418cd70a0e10242158c850dea3964455831921b2103405785b7005e000cab285a91c863a1481886032089310e7c3850b1a112f16204848308120c646218e5921b202bc642842b19ae141c2db8bc50005310e6238b5b1756214c54a4bc588120c6462181bd07720a846fb8ca5170a2f144298ab699af03a48df4c85881211a4241c1c120f911a6127813501d2120a139c46908121ccc13994370eaa42bc37c8585009232142d4902b0e2a4182265ca3714ba4aec5234273881209cc3998049190a22ac18c90d90b521f848a88c1b217e148c81f8fc5278e1ae4819446988d2335c050840904e61ccc72c88ab21b210343f08c1b087a10ac9e3866d099606f41d987210e3e12fc26091d7170a2f147558c8e8997102486c8e59063202bc305849f09960b941d887210e3e12fc26085e523ae31ea66bc40904e61ccc305943723221d5421590af0df2161406e80d7278e012472c8319081a02bc0018c43037a0ecc1dc87210e3e0a8425f84c11bee440c63d4c43893e4014178867f1e8111a620482730e6601242d48e5911560c6486c87e1015e306c234842b000607842c28a8b093d000e0018c43037a352a642ca57242a291a621ced3040636e2612c5191e292fbe753903c97c7076444e4a8587620ecc02c90c294c30d4c37c43d58cbe3c846a4904483b32fbc1ea81d921de2956309860d18492916a0983b9085647fc59a41d9a1de076242dd1f11889076642d81d893bf408c4ef90d0946b06e48e949df85d6526c688850f205907662048e1d0e360ecc0ad8821031e436422a82e505a60bac15880af1fde47ec7ce8d111b7607649bb8fc690b7216c6128049188a1ca48988139223e114c5d48d4f16b1216e39c840921b2277c88f845307720b9424f849904d6078400185a910b5078685f85b703c241ea4efc409037a127c1b08dfb10b7329c65088db190915562d7949b0aaa12fa1eacbef07aa182c20591271042430439f8e4d0e3608f61d9888d05ca127c24c824104ee03546bf8d9b0c8e08f21eacbef07aa216c4ef840b224e3cbc5f18b8c90b7188c161840b14c2277c12e8f2f171a05eca6c90e525e639fc621864d18d10f5620583d51042430437a82e5093e216c211d0e525e50f564e0842307aa17bca2f43d5946a26a412e840b1e5e2d640bd94d921ca4bcc73f8c430c9a3062161c735071a517420582c308c60b4c1ea49d3814212fa4e0c40b138111761c790df282643fc22e81530c8e07da4e0c5a919ae1b0612991b288471b0439c842293473cd41dc44238816108c4d189c1148a425461249a39346012438ac87b150a2592211c37908461c541598dab0149268e4d189d317522d646228e43296d274e71689d314aa42562d493149c5b13542ee870f0d45333e7168c44981f01640b3802f0a0a40b417584e5199d) (ReplayFast.packedGroup 6 0x24ec4a382d1213d0aa66b48996825304a44d183b9014a013400190df08f609e49578623263e05dc039904d1e563a2c51081850c9216bc4d785a520c50616337930320d105d61c094bc82530ec41dc812921be0e4432381fb02c6000c23d871b07e6035406980d7061a061433a8c25016e05d4981894b00e637247e9831d1ee905d639f90df061a058c05b8b9b0b5e000c23d8279165a191c33a84a10be20b3437e85070da2310c290954310aa38d431a8a6b02ea3bc43c58f69278a2d320bac27914f229ec53586e902ea252436c876882eb0aa428483c302ea2d1242ac1df10aa42645be4c43a5aa0f542e743f38006437c323847b07e601cc337930320310fce1f983b9000609e495785ef02ed30fe283940d032d30c62d783d49857195434245358de214d43644c258e3e14cc47f40d1871e10cc21a83091dee03440e94c1b978a537a60ac30d0009303e11c8ed4978b1a7451a90dd0df914ce29986ce8da31a74368495f8cde257a5d8c6d51cad257e0ef904092ab31ec6f58c8e90e33d744388c70929b197c32b8c949297252c4a6895525fe257a54dd06f24fe01341dc485397622d8462e8a9b10a6318250bca171ced2ade55b8bc5170930367178c7a9533134426a8a98978b32947158ca096e3023c04a80cf01ba3b6253ace7f202a0f0c7cd4a7396b6169c5a749e38be20f524efc9d509aa270a410d0630a324132205c40b002b0054287851920a9102e8258d170a26411a204d27b1739101e01784e482bf53444ef400382be101c204800307720b8c24f826f29a1057e20384090006055c0af90e3227249fa204c00308120564001840b0e7e1c6c1d9882105ca087c4f14a459d463a4c66d499f8c9e18ee32884de881309bc0ab84088007101c00145a59356169c4cf40159a32142c68e4003800643bc00a83f306fe042c24f445b9d66025425783f0885719bc16893032121005600a80030bda1cfc38d85f307650b0e17c8a74802b000c00a83b90bde20820cbc7bf08b5005600181970c9a43bc15982b705620b4c17282c3002a02dc1fc89e309323cbc1f8869d0b4a191c39f90c1103e439486b86fd0a0e10ac2e789b70c76344a2d2c7390b5e43943918507071e16924dbc94f133e4d5c49d42c3a1de0b0a45bca7319f11be60c98e7a802b33bc00a45c38bde0ee22d2c5c307aa0122210c66f035229120ecc4211351065e0018485032e0762167c2cf199d108e872849e87e323fc60742d18b4616a44db40038006101c1f882eb0005071e04a8533081907062db80dd0b0a32c420640038b4a0704203800328ba0b440f040038b4a101c0e086f900060a8415b82b1056629f445588b70092108c5b88bc5016e2f8c1618499106a071c5d094d50c7618546948cbf0a9634f25f1c9a7122e26925e2cb710566000c20381c1056e0ac445588b70092192498f8bc38cde29125b8c1c10c4518ee59b8b71033639ec6b5863b1d092dc66dd902d0c76410a59bcf9d03363982455c4df09ca12bc658802f0d3a1b3c1ac88aa916f000c53e8423116e06a253ec7bf215e266436448b78b4a070420382c309321ce453e88b70a0a0e3c25b4a7d880e0f52455c30d02ce504a211c1c10b4a101c211849e8b4b0704172862310410c2e4d589a7135a1b6453e41c7982e245c60a41c1838e51742d28391080e07840e38821038e376c0de83791cb20dfc057840721be16941c8941728ba22ac47f83930e3e1c6c390800303822dc445b830b0fd212fc1ea8535009236723f4c9050d9d0c2e65886d10616137c29a8c1b026a1a4e1ea812b0b9e36f47b4831d1f9116ce2d9858515f20374615445ba15e1b42135c5af036632c20e3c40705ca0b4c1598e59031e000c35a81c113c6071c86c8499115602bc206802f09421a74ab28b37222a43041358e6709be1a4c2a18649173a435c2b481c905f2173c3f4876d100614a481b41c9948a116c5e18d310392336a5e1c5132059116e751907f0c064242135d0c10d3a09ac22d87bf10011fa668987e9246d116e39287190d3a10f40d484bf0a4214e429a85cf1e22116c3a48bad14723aac6194b378006396417289e305a6071c455840d0d3a0acc86c840709320704158860b0e7206f488e911f0e4222dc8548b370d261b3a59bc4070932000c34e843d115612fc29c85330a6a306c1ea84cb8996173c8444a7d930225cca5b89ac94eb40b49658d1094e73e5c2898f9a800b00143654a458b9e410251bc359061928d636586cd012a22224f1c40b093d277e87183b893a7016c272446989be0f52204c40908d2126a4e0c55f09bd24de6128f1a926b3d1c6cc831d1f1122de5608cd70a0d223633785cf10ab406474183c31f3d0e8685784be800712141d0800317c5207e06a80e504ed000e24280028df33cbc1c68a848d2712bc27245cf8cae207a265c049185230ec60e93ff186511a61d98d850395119e2b2833088bb00e401b8000838f449c1c68735038d10ae5e2850703510b3e72182ce8383526c72c81c10b5e2f1439f80dd0afe1c6438b840d0abe12fa210c4cb1355078642a849883bb274c32241c1a1b255dc5e290bf0b0a4d1c0f082e503ba437c1dc8e4f03810786abb8739093e12640de911f08a607821f9d06f24fe058c1dc43f185e209c41dc43d5916e310c6598d0e863340fc81986b91f890be617c8d0f0a22))) (q (ReplayFast.packedGroup 6 0xb3c833905b1d1a1fbc30085de85b701cc29b812b056651ac6c4840d09be0b6a0a6c71f0e421b140a686fc85b7226c38f87210ca614e41d086c883bb29ec0b783a311b629e20edcdf70d521a9442d84d50d1e31fa0eccdf70d524d94693416f8efe4bbc2208447166104ae00183f1025629ec2e183f307e204ac55b800314f605bc0ed86f508f619242d48b970c3241ac34182db1762196c651412b87e2000c0b786f508f607641d182cf02560a84185412b87720ec40958f770e421c6c3248325090636b47ea41d987e6000c0b783f103b20a8432481dc83b30ee41d88139070619242f081d88a6f0adc8b641db87e2000c0ed8a7b0a6e170e61a8c37233e30ea29bc3f103b62adc30585a90d061c0c32f8bb11945076e1f883f3000605bc37a847b03b60a84324866f03ba0e8c1f2c5cf059e41b20eec91714f2170c1f292151951076e1f8800307e605bc30583b9076204e41c186492262076673a81db1d5a2a0c9f18fe082df0fc41f9800308f6137c0b782a103b216bc37a816703ba2adc5cb88531c6e169c167906683bb0774185cdf710b5077635289170d22296c6938e5518c5076630583f102de4d0415083f3000611ec0ee86f503b22adc8048b9716d630048e786d51572372a0ecc6f503ba16bc26f847b03b20b3c42d906720a21a4429b9093107907761d18a7b03b31a9434886a91c5a3bba0b7c3f309be0fc4001847b00e60ee41d8815b0e420e0c38d80b7064a16bc0b781670616076455b85a91ee2418c6e28fcf063a1eba0ecc1d903ba1ebc6938e75233a3cf45dc430b8dea0b3c0958f771faa0c746e541dd8c3207667b98dc71fa20764826416f876216bc001839107060ee409c83f309be0fc423d80730c1606fc185816f02ce194c0ee840b10b60b3c09585d1233a2e922e8c62f0ba1077638f87210f7e0774282462d8b5240522e8c62d1ce90fc61f9807307e210fe3b383b90762056c390871b0e3e10fa1f8c07307e2203415882b713ca024c01380db18350fc61f8882107e6137c018869d187e1c2c2e882a10b5e0fcc26f8003106e26bc41848378b861e2e35489171b811c2e40c83f190420fcc26f807300060fc440682b1056e4d044f2802701b2037433b850129ce1c2a1f8c07310420fcc26f8003006200bc00f869d016e0fc461f870b0ba314e42e884be8e170a842d7847b03f61c2c3c588318b9e30ec5aa912517a51c2e23d85af0c16170c385840b122e06fc0e28d7b14bd1c2e41b84828b871a9438591ee87e3000c410801f07e61a74039860b07720ec409c87210e36170c1f88cf1201225548e78c3b237229621f8c3f10d4620c424e88371c5a3a4462948378b9e219460e48318d4612748e783e524561aea410c3f30006059e0b383a2901b0ee41d8814f02b61c7c1c894df00651e2e175840a8ecf0adc15881c70ece1c7c38b869d076619045b889e48ecf1b3c51b86c88bc318642f045c3a1a6025429c840c887f071c86943f380e605741d9871b10f10fc6387868f0bbe0f964388c8286170394069817483930b3c80d416794f629e434786a31fea13545d78b5f087e2f72052d0631a3e144c82b4073800609e405280cf19de3b8c54d807329da46d406e80d904f219d40b382ad25aa229c46088ca82cf20dc428883925fe2122039d1b5011e02446f080731af620c2052c0a511361c6c39f8623014a226c38d873f02ce029605281c906160e3c47e430b83920294185880d0ece000c23d8279255e05dc03986f5263e3cac8358949128a1b5c6f4430b8392188a0ecc31d15310726052800303920e3ca09882b02a603943c541c986160bac18582b1056e0fc405283f3000611ec13c83e502ee01cc0ec86470c9a07221f9c30b05620adc1f8802f000609e42e185ef0c9a378405b864707e5170e1f283f086170ec438d85c30e7d07262d782d10cde4c0c832418583be4062094c0e91c25029600182790252226c1598881071e1da40e480a51346007c31192af02ee0c2c13c817700e611ec28283d5263e061432485ae84d7208468f41c98252226c1c783911102058c1f8864705661da4001847b072609e40e492ad0cde05dc0398fab030a09ac794476995364a4417cc10d0669072609481678bde2202094c129056e22ac47f83b305f2059c0938649005e2a1400186230ed238e406980e71b4a55dc8378501263e07223b4c2b702ce00bc001827908f624e498f8b0b274e1da247fc38f11fe0dc461248ab85f204a415b82b111560a8400182790b5e252c49b897111fe00cc28283b3024e2c2c71c80d320de05dc0d48be296174c7c15b82b11156000c23d89af136f0e8c80b49af85d606a24b8c02f02ce203640683b292970be4311483d97a62f3441e86a69273140494087bf01d2225a49bcb0b25592156070933f16790eb649b8ce485f304a415882b707e21a7401783f900060eb41c794130e460be454d80d30f17191c0fb42f98c8e0be2215d33f01c225c217cc02f255a09e433781f701ca039c8a295770f164c0c37e850719621ce44db82f908550eb615b800305d6191c01792ad04f20eb43268de1016e0fca1d6c47b005e4ab434e8279075a191c391866f0e4a1e2c03993031e5a1d244a4478b8e7205da3b4c17700e60612374c0e501a60e020fbc1f71c711426a08924308690fce039847b04f207ec4a58d7b1272) (q (ReplayFast.packedGroup 6 0x192413544018e6e315c886939e87e7043c17a43f185a64fa21f2c67111cd0ec639b847505960fa21d0c73711121c8c9cf82c907f10cce15d83258d1e1aca189c59117390c2e86f8cef071a28ba16dc6d9271509ae9bc840101ca0c3ca7b4251881e005210fc7bf1f521b220cbc999032d084e07482cc83ef1d1c6148c3b0e9630720f4c6472605076e4d088171349034634f80d083934dcc73841c1838211342238b9483832cbc2208b3e830b354497941758c6a0e8c48d8a7881a322240e08093146902960c681ca80e712dc86e940280d316cc1ea401580e600541c7889b03de33bc03480a51962504c46190df02c2000c17282eb05a6137c2d78623263e03440b385070c9610820b3c0e9262503462848435042605dc21540a5802a000c0688651014903466ce835f2625029600a807302c216bc86f84df03ba0b4c17582e519de0e3ca0988c30a12000c21a81e90426163c1ea8159263e2152039c01501a201a4001864f0c9619446c480930032009c0398a3501ba033c2d884e102ce1404052415fa2224a82011c02325264afa052c073000611ec00a866f07ca193c20582eb07724d649578623263e0292068c0150ca200540688d550566193c311881881a30054039817502be12b40c280d1000611ec00a864f02ce16bc40c82a105d607640e48b970c3209aa068c01500e605d40af84ad0c9e000c0c28031062616bc39c80a1096e192c1c1816701a207dc15082e508f616bc0b381db1c6a2ada0fbc47b0c9e0ee410f81f70c5a2ada0fbc1f72096413c33f8f2283ef13545d784d115324674627418589721b220bac015133e061400a85af02ea000c32782bd11360ec412882a105d606a41d181f6857b1c846a54251802a01cc0c2864f0b5e000c018847b0626192c0b380d104a2102a068c47b0b5e0b3c15e906720a23f5406881c926ca1514a518a88857b0e8c18541758b5e01cc00a84af0c9e0614001847b02ea0acc6aa8769263e188c0d483a3059e41aa0bac5af00e60054257864f0a420614018800308f60c4c0ba82bd0616102c17583b926b20b6c95780a4861711ec16780d10392455c82884d718310af600a864f000629ac1d181a905e20baca1082db1b2d05d60c280310b5e0054257864f000611ec325853f02ce094407480d7081605d415081f783b607220c2c0730d3a1b24257853903ee06141758818830b16bc00a864f000611ec0d483a3057a0b6c150818485b74d6498f42bd835219bc2e7906883ef005432781f704a3005417585c683ef12bc30585af002a193c29c800308f6059c20584ca83e3163c37e4073a15e01ca0afc095096a01a2095c5e51b3e1772039c0730ca20052039c073002a04ac29b88c30e421c7c1c883930c9e137c25f89f921ba024c06d86cf0df504ae00a899f03ba2a6c37a85af000601cc36980150c9e057c0ac83b103520a841d181c902564e543c541dd81aa035c37e41c18dea222436180db1789057e390871f097e537c0344073802a01cc461871b0e7e01cc30580151aaa000c9ac8157012a01a425784bb003e162c926847b05d61bf437a80d50a7202cc982825302be07042e7868482bf16bc00183d50745037e17583d480e701cc00a888105662114111833280e7005404a8069003e01cc06f803103ba12bc327800308f64c7c0af85af01490776362831282bf11ec4db40a5800606a4948815f05e20b7c175933f01c2365c536407382b20052011cc8924aa321a00ac1dd014a00546778073110600c486f863f071e14dc00181f701ca36940f88251004620aa0fbc02f071e19240fb42518e7200546778073110618fc05281dd071e504c8a2879b2aee159a0eec0a5002a33bc0398883005e18fc1c785370006071c298882b01ca07da0c2c0d1030a072661a8c3918762d547188bd2814b01cc0528014830b061435440a5800618fc86f8cef11060e3c17580a5096e1ce4283814d81ae039c15e40a58b5e446426f94130272437c15080a503520344095870f0bc605340c29009269e30ea0c2c91709ae1aea0a6ca6f14062d545398d91169d04ae41e86a5186a30e461d8e3116a903466118c271f7a2f3c7188b50814b4464a0981390c1644c42d784df07aa1fbc5e78ccb1459008e17580d10482391200ac07302560acca35800308f60b6c7868649029a1bd401181dd0392000c44d888103ba0e44159847b014a00540dc82f1065e0c5407280e90ce216dc794401583ba11ec52a82bd01ce55dc283801523ae18645db8c7d18de4bfc5b640a58dea000c83580a50372069c17882df01c24cfc5a440a5857a039cabb85070149008e095889b029a1bd4039853705b636242068881056619245a9946b1e1a000c23d81bd037e06ac337825103ba0f940ee86f507221c7c390847b0046141c0748315065e0d846fd818480470704257855f0aca164c01141c18aaa102a0a6c0730a6e04ac16d8d89081a220444d82b30c9251ac78680030e3e11ec0e38533038232c418286d3029a2e7414684c1243e039c2c88e0b064a0c2c80b8e8720310c9623d81bf05ea0d841858325111a20c46b68b56864b11ec192870503bd0c9669090590a264192185ca7b1ada29e216dc12b05662064001807302560acca3588810272226c16d81dd09be0e4423d860b037e06ac185850701d2035c1ec831506650c2e37a85af0816) (ReplayFast.packedGroup 6 0x14bc44b443f961e38b45a0440fa80246641f4440d89aa13445ee440b88ee36ba0dbc47f036d10062378ec687f300b41cb82c927d10fde1788d0687eb014427243f185720a3c6eb43c783d610e2189c3130d910ee69098d42876b27fc17282e687630de410843a38746303c72043a3846208d474143a1820203e46874211882608421cdc06d299d0e4e1c38c78853f0e6c14f4391809230721c7c90926a2212a1b9c625217104ee347813a86db10f498b434f8d1e26721a6c9b3137a133c4d241db9dd2076a191c7010fbd0a7e34f829e85630f0c15843218d3a14d2185c58b078d0b1e34e8532857b104c76542b7802a4a92037c04500dd0ace118900685630d1c1a742a381222e3a14dc22906d9048e18383890036007c32381230e3e4c746e6412382463bd429d4293860e0012144c4d709a23ef2135c32305121b4ca29426788de3fdc9a4825a84a303a489f421184de127a105c23f07cd07de22c940083e73ebc91083e683b3108481d41c788ca1cdc3f04163a9a63f5a0b0c3a309ea29e2041c1d5010607420adcc8109ea309a0a9c283027a017a0a8c615270d01ce3cd8072829f11dc608407385263362036c6f30de203aa014c29b01450056207806d071e437ca098073002a448c0fb401580da103c86f82b1071e1154a098015081600a40368073029e1cd420790df056e0e3c22a941319de00540a88883038e1a7465890cb173a07742c2919b0acd0546014807300da103c1d090de829f08441fb814e80e7103c036941321be0e3c22a801504a211c40398d7f0ca219248244073881e01b4a09825108e6382c860860b21be0b940248ac10e6604e41c7845519de005400186510c92193431182a3110606f434e8cb10e461b4c3a985bb00e6177c5f4896917e101ce2ef807310f62dcc0a88c8080e7290463d8aa704c20d9c41d406d802a19440ad816100da076439a838d081e0fb40d58ee080db056c0b0815300e601b20a9c735071a103c0a9815d03b24fa20b0c45302b501ce039840f02b61cd41c690c108a6058431181ab03b20fb20b0c40f071a082c0ec840082b701cc00a800304a2192461e834c80e700a40ad801500e60b1c207843f00db1cd420781d900d9056e00a8073058e103c0b090c080e70054207800304a243043998ac10092182c0b182b308aa3624326864911020e441c9862300e604e40ad81bf0a62071c3698c2500660bd415e82f706c213040f98fe50e0a41c48978c0883e701cc36987050bca2dcc84e8bba82c7094420790c1002a0586326843f0c4505463978162829f529c15b83f5058e0e3c39b846f27260c2c09683ea80d313d473d40298c9a0056207802900d20e3c86f941311aa05440a781f30029053e014840f00d20e3c46a816111e501a6014840f04d600a420780691102226c1c882b3029e088c1b940698052103c327826700d1055e067927e80d300a40a7899f0c9e192c9e48733081e43040018623158201a4461935902ae14dc059839107260af4175930521ba132a0a7c029081e053c135c015071a0fdc22994a703ef05440f9414f829e00a420781f71aaa23ca0fbc14f0052103c0fb826787ee23ca0fbc029081e07dc461871f0e361c8429b815726b2000c175864b21a601a40398095278e02cc3798267260907de0a7863083e71cd41f841d985a6529a0a7c64f00530ec4014840f21be0e3c44d814f21fe0adca0988bd19de09ac0f988dd076a005439a84e7064212dc21e83b90b5e0a844d782cf03ee07643948c3a829f0ec420783b5002a00a486f82b719de09aca09838f0e6a13ec0a783a0876b0ec42078029076a437a1d8c64704d700a41c7840f28260fe400a873504d6437c1dc8ee084d70fe4207802921be504c15882b7071e226c13583b1002a1cd4169806c87f300a4207941321be0ac415b838f113609ac1d883b595820bac26f8c3100910ec61c78cef02a60fe4444872326d21ccc128416389ea32ba036c015071a2a141f64029881e00a400a923d02c6103c014801500da0ec41da838d0e6a0ee60d5895a876b0e84a5343b18052103c00a873500da0e340a9815d27d20b4c0b143a18e6a0e34542895a80db103c014806c82c7103c01494a7002901b68968014805300a4036840f218206fc560804902ba137c6184073a68e31ac889406d881e012403984df0b5e01b2039c20b0053103c014864711e500a6014840f02c60e3403990c1158210042d782df0092278c3114073881e058c1c6802900e60ed20b1c40f11e60e84001840f02c643043998ac10b5e01242f8806908190e8620788f3081e430456080490b5e0ee417580df8bda0f52036cac101be01b2039c2d3080100a6207802911e501b620783b88053191c20790c10bde00a2034c0d301ae01b2014c003081e09e40148391071a1c6c02485af158235dc1c992ad110212ec1dc82b726820bac6f082d107aa116c27186d10da61c0c13c8de90a12251a014c40f11e6191c20788f30a72103c0a981630aaa1cdc1d883a118ae00a404980cf01b201cc16f80491dd601a22aac53902c6054c207889b21821ccc2f4872311120364a7182a28a73103c1d94531859a20d45024509960e3ac2265d0cd10dd12ee18690a901ca03a437986790eb912e636586cd0d3a14ea241c1f9048e09243ac442b811a21a2210c2d10b49103693f83d48817)))) (q (q (ReplayFast.packedGroup 6 0x1cd41fc805905ea1ba42aa867328b6482a06fc0a700d614d416486230c8e037a164c9990a0e4da407480e708fe155206fc0a70c4619341b740b7814242bc3aa406b816e01ac02490c11582188c16f80df00d643040ecc64d0c4501e667281631b0d01ae053806b00f21cd42da407985a60b6416f85af04f207640b482bf0a0a4dbc1ea82c90f9216bc1ea866f01c6173c0918d131e3e409481e902f25aa3fc45a9806101ee00f403c856d07c23b543b6901901120f5a0ecc2790b5e0d54311931f1aa607621aac279075a14141aa86471bc20e621d6c64706df09e42d7866f07320dbc2e78d131c4609fe0ce8f1e80d70b6416980ad00d6029c16c82d3015a09e416f83170c9a188c98f83c51e3a38846a98f671a223fbc315827f008a03e403a8775239d0dbe33782791e82252432f8bef1a250b2627d89a6816f02dc86082c90c4502de39a80b7245d0b2616f80b700924304560829d8c9a037e2d780de832f3c2c7798f031b0e0ce473540b7816e193c2e587350e4210c42e682d305b20b7c16582c9014e19341d6830d084502de0cb864f0c9a1cd41ca843126d20b4c16c82df0592029c13c84590b921bd4350874f06de007c6f080b705391166053864d26d21cd41ca843105a60b6416f869d0c8e0eb613c85af0cde0e641d683d50b9e344c7f88f691e3e4b5481e806101f200ec03c8949282a0f848e387290e8a3b5476e90190112562a1d6c39904f20e549b78de1282a0f8421a43998cde16bc210930320790dbe1ca94152709071e2c286fc832f193432782cb05920c3439a82d305b20b7c05381970732191c13c85af0e6a19bc071842303f61efc283850517ce12dc1aa80e7057e0dbc1d683db038e121c5434197814e0b2c164830d05a60b7c0cb864708450a762d78421053a3fb42698db8884716bc3378423057e52a49b78692884719bc13c85af08460f542e78d131c463c7c81e819d0841108e13c84c128fe24040fd8b35081e3d04a3a8f1e881f28846b6947687330e64887435b8e6e11940f991b084d33e7c7b49045205e1e7c81241c783f209a2053c3fb038e029a143c02d00360ae20f5cf970af23e7a053d1270c46193c053413580ca0a1a071c66f0dea0b3c2e79044814f038c0f5846307f61cd41fc817d026a103c053835b11ed103e1fd80e30e6a07ac231813508b20fb41cc838302fa449c311864703f219bc242840f06fe124c178826902724e040b2803508460e9c9de44238746344c78f900525aa140a207c1eb01c604d41fd8463087a103ca52849e881f05f41fd873508b20fb489386230c8e07e430583f9090a0bd415082b928ce429432683d3003e09a47a8850504a60f5431785cf0e5216ca09ac3fb08c6449c31186470cde118409a837911ee439497985bf294a17b428386fd21160f542e78f9f1a2640bc7829044826b1ad40be846307f6449c31187350c8e07e4337846107f212148548197026a103c1bf849305e219342d285af016a0f542e78f9f1a263f246de8f69200a0d040778e6a881f1ad40be83fb224e188c39a864703f219bc24282f525225294002871f288e4fa46a6801b166a49fc85680ed11f64adc3298b2b0fb218b209ac73507f20ae400d80050e3e4fa2071d1270c46193c16c813501c509a63378de12606344c78f8ed50f1a388a09ac3fb0845038e89386230c8e07ac1ed817d05a60b6439a826907f60fe4207846308c203ac07681350dfa10f48938623090a193429f80e307a625348e781de84d3118c23083fb04d248042df88f684d31ad4231846101d603b409a912707f61cd41fc817d090a42a4329849f0c46182c12986470cf107ae1fd826905e20b7c0f5849684d31a441fd85df02fa0fec13494b3224e188c24287cd05a60b6434284970dea19348728d4925e617f428386472116038c2e783d50982116c2dd40e381c6194a348c3fb0bbe0fec13491270c460b6424b90e50d0a1934323853e8d0b0b2c1fd826905b2125c87286fd1a92094c169817d29661f3489386230c16121435a86470d9650747ff80ed0ca619e62e791b303bd194e7f88fc916563da2143c2870682298a31fcb071d622c1c6c08df086b7207c92c831506b518d615f928c86b732b46b041b786b606da318c65f26c118be2dd8684853b0a744a7462d93d2199c4f74471a3c617f423846198c26168c7a645e9807a140a2f1c65b0d0517862d18c5e8ba3449c2e8849a8bbf07ac24d45c394b2170c58f45d18362515a2e3c6d91945170e0a38c7c8b77197c9de930314b204fc52c8bc719223d6c4eb4471a9520752173c65f0e524c94105cd250e9104ae26a812a83d7082c2aa40a9872a24242388dcd08d60a4c34e81eb11120ad405482e6814f0de4a5988f703ee029c87b4459804a44340c3417d872a11640be45b38e921e2a2d2c66f0b5e51fc4b781871bc210849818f431dda38fc3c68d3e84d309a4a64855483ef0cc419a828f03ed164e37e88970a7600c434e8c148aab47ac9e74539929a4e640ef426988c609a229bc9ad24a6271229ac7350e3a1c849cf453383b635b2284c4d515ed13ee4d68edf1355139e32684e30be9135e1ca890884cf0e54238826689971cd439f44018e6e100225dc289153d00860ee802088e718848934471872a11bc484445ba3ae1aa46b6889d054e2aea22ac5a92731016602c82b888a7) (q (ReplayFast.packedGroup 6 0x1eb48e38423116248c4296c10f0226035c069818f1c0a259a211ccf91df635141fdc18f12ce06741fd44138ede1dec3b683f71f2a04547c6833f021e33e403081091b3200dc04381131df603b420983d7102a3e4c1158e61025a108c2a48f990c86221c0fe81ff05da129e2168f888847027c04e831b03fe456c7c444138aee3e6432190e887ef42d47cb857b022a3e3419f810f19f201840848d99006e021c0898efb01da034c1fb87ad238e48c4148818f12ce0fee3398e0887ef044c77d80d3045e08a47cf8ebb0c7211421d7c4e3147e150c7b68e0884eb098449e413784ea1a2457d8fff026d0aa621182a886ff1d0c3434377a3b60a84244932f075d0a8e4848307287a24846bc82c70e3610dc79f858b151a42ec151435d860e50f44908d790eb6162c0ee90bb1ac10c461fd88f685c70fec6b842d78dea0d741468004858b190ca3142bd894a152425386bf013906262c18b9282f31c7438f813682ab17c47dc40c98776063c0bd873d02aa03241799265031234c479c819d1c6505560f98be70a0a526c01792ad1489032639e8e98818f179c27240bf81163f32055c2f10156104c05f8179133e0f5205fc37f017e160c97440bf818e02fc137841305e23392063c0bf0826031c1788d0b015716340aa80d919fe02ac3258674818f032405f8413031e07fc24282bd03a6521406387fd0ffe1edc8ac82c522aa08b41fb41d385e2345435682d919f1031e127841301920af425480bf031e07fc1bc8485290a1ff43ff87b722b2031c162915504560bc40e98cd4858b343c81f82d705c63e6c94e8f64818f063c1dd80c722aa343c81f82d70f4e3e6a063c3bb018e08ac16282f119aa0f8467c42bd8ec246da0aac26f082616342c940c9817e16942098eb6817f16941378413031e07fc1bc837f06ee12140388539017e16cc91b87730f6e0554132822d04520324768901301223e2c291858d207240a478281d307c23e62064c18f082609bc2d285390b6648dc3b987b7090a07fc0aa8265019208a4116876d100645c405f807106f20ddc15e84a903a602ac3378d950c4a22d429686b506220c6417dc5a708c90af6038841303a60eec055817d0cee16348088ecf07c20f8c17d94891f2e44247e04155882609bc2d28f19031e104c13785390b6648dc3b7877b03fe05547fe82bd0a6a164446c808f1b0d14d613784131e410af60ff818f082609bc29c85b3246e1dbc3bd81551ffa0af478b8d870b1a023c46c42bd84de104c78282d91df5074e0c68e0b00360af20aac41304de3c6a05fc53900e21694137841303fe0de41bf81cb02aa074c05f80f701de03ec29a8f3b1b1e023c10c80b311b23ac42a1858d0b223cdc7a284a90b6a1fe48b788051fbe14a420d86b50d72506478445b5ab120b6478041d38b6a09bc209807103a6182c61545b5831e48dc3b987b7082607fc24282651abe08a4720818f246e1dcc3db81ff090a357c6ec876f0ef609bc2098071039614e42d2837f0122086446c85230b1a39f42da8d751ade3c1416c8d648b6b00dc04e85471cfd14e613784130a7116ce07b80fb1e3516961378413012a16242c9c8d90a73093c24d453581ee03ec72845038c4a19ba27dc03311ca2fe225bcfb3122d11960248c4723e230e40248c4708ca2d6c2238bd900062bcc25b933d152912de0248c4708ca2d6c22384b688cb10f42328bab08061cd438983950e6a10141f5873f0092311c32f872902e2182c3108c270b7a182225bc43d29662f6224bc4190799120e30d869a88cb11940248c4688cb1e3c5ec83ff224e182c17341578032055a231d41f15b5118608d878888bf1ab42bd92a688b3019c0468573234510e619d900a8847063c12e9476862307bc188440f9a1a101e689862919c10f961478015057103ce0798f7887a7142c3d543c5900636821d6c03d00ee50ec07b8f00873331845b0844717bd0dbe120824323210d5688881dd19ee1bf20cacde71bbe0d540ca819f19a50d566ef8cc119890a260248c3b05123072164c01b080d0a7688892f284d30d4488941f38a0e141406b9584832f01840338d0a80d715f42bd902e80b3016403590c10bde188a06fc1b3151501ae02c90c10c46193c311864701be0bac1789291014e09e403581f308ee14d431187370802120c0ec8b350bda0cd40cb41f38e6e07cc8c84197a52216bc845804908021cdc1dd855508ea52240cb927f01d600d49e382691f363fb46dc900d1f89065ea44827901ae43a41f293470d6a1b4c14e81971442134450d8a3d2716279a14ec2792912103c0cb40df9582188c14e804880b3132c0ac80590e6a01ac05380df1a9a013415f845e81bf4a4406f80e385e20bac19a40df8e6a0fe429a86230c8e09e494887350c9a17b42d780df072a4da49f483ed221a505459a84390d8e038c61082691455038e13c8f1b01c62522134c5a9184228f2071c66f0a7240f206fc7350c46191c06f83e7288e10f4a448269182a038a134c43d0c9a03a41af84b901c747c41e940df8c4619342d785ed0cde09e49489415166a037c07280e704961bf42c980e307a64d6c2d48a3d0a7e308206fc555030e4df467140598c46193c053806b0a6a0b2439a862304f2191c06f86ef057e016413482b5214a2862134c6230cde0bd432685af07320f542e7826925aa42ec073867280b3) (ReplayFast.packedGroup 6 0x3bec0798243289103ce0278f9502aa39840128efb031e00344168cf90326382468d80f3004a3bec0aa8e61001a063c0278f95105a33e40c98e0902d63b2413b416b892627820aac0f3004a3bec0c7823f03160fbc2aa410d824a0552079c04f1f2a063c006882d004a3bec67c80f31f3a2cdc0d08f571c1103ce0278f9505ea017467c80f3002a36640128efb031e00343778e090326398411f8363006e549c3b7877b01ea4a3c04e40f38b2a063c006882d00a72f9c45b404f9b3203d40c7800d0a96013c28585191f2e33e4175927f05e23d1c00f8f8d063e3eb494087811f421f7419f9548809f36642a5804309821654027810d00a603cc04a8f990ace129426c80150bae009c00c818f112205ac0a18e0881e70d8467c80610a9603d404380251df6063c07981ed0ede1ddc8e3877b0fd63e0440e85ad03fe0c5c92c8fa5044e3e4cac5870480a7013c67c8d990fea014a086c04f19f23e346cc810d0a961df44038811103a3eb46ae831706363d1c7d08f89051e2b5c1ac830f1f321ad4aae404f9b3207ac00f804f1e8e152c021818f05e23e347d6877d0f061fc43f58d5d1f424a047cb861522763e742eb862283d7063c006927e81e715c42b78fa112223e7a012c18f001a009467c80f31cc20644a1a8e088207152c3d240f3831e50540128cf9031e0034079810283cb0034081cce31c12003475d820120de4a447a38d9905e23e3427683bf1f2503ce092818f004a33e4026801502ca193ca394025804a01c4129819d1c12259c0c780f304960494956873507d103ce038825307f50096038825303463e740798f9f033a38244b3812501ee063c38d871f004a366401b832907760f741ca8397071a05547ca84f103d6374c08180371f3e08bc07b8203057a3e647c980371f3e01840f28087061a0b8418b8fa101360d2c8d344f1a82a3aec10182bd083b1efc7cc432980e2094c0ce8e090ee2259a029c7771a850096038825301e60674704896701ee01840c78025255e091475d824b1f2603940298f9f045e04941dd8395072e0e340b281ff065207967c48df9083a0224332841d011207943f191750cd50ca6194830c804b1c7c38d8024899b19fc7cd44138cfe3e7a1fbc6251b410f060bd8a00877308b41158f931b0a398219cc7511d750ade2788fa0804b063c01289668227017415b410f8d023e6a04fc6811df5003604f800d009232f2079cefb0a6a33e204fc0d7013e141c7cb409f81a6035406b809f1f363e7c33f8efb0b7e36640858cf9006e04447c6800d021e3e6408985a701e63e8419f88251f36152c7ca8f8d062e0c7c18d8f471f1201741f24113821e3e6406980d501ae027c7cd867f1df616fc6cc8087021633e403081111f1a15bc0068113062e0c7c18d8f471f122b5c6bf8fa10d6a0cfc38083c11f76198c26688128227034c06a80d7013e3e6c33f8efb0b7e36640858cf9001a0ee440e410f813e3e6c33f8efb02223e3406980d501ae16fc6cc810b19f215bc2548547021e37f43bc88030cae149a087c09f1f36151c00680d5062e0c7c18d8f471f1235fc35a8529021a201a079c1111f1a042c67c808700ce027c7cd856f001a03b406b80d30a86152c0878f951f1212bc19c853d0d6a03cc3e791ad244e471c90b92691a8a08d4730818f29fe3aea079c31b0672019c17e8f2705023d1c573810d01e608d411c8ebb025a3982087c5430a96244c2578f94821b471c6a14103a82a3aea006c09f1f36035c0068f9d0a2e14447ca90b31f2d003600690af001a035c7d0810321663e52081c1031f3e027c7cd851907ee33e2081c09f1f3615c400680ed01ae034c3e587bf1f2a3e642808519011a1514017801f19f2431c0868103253e3bec7c68d991cc2043c19f80630456469a006c09f1f3603b445b8f97021a040c08580670ada142c7c68d991df63e5404381130ef600347d0833f075f485c061c2290456010675d8f491cc100360868f8d00ce027c7cd856d02163bec0818d99010e044c3bc83d71f26200c02883af08263e7c0068f99116a189472e400d821a3e340858efb0206366404383d71f2612bc0208f89001a030a296c1b51cc1104e04f8f9b07ef042c33f8efa80831b147ac400d80824754043809f1f36035c19c8f271afa003435a8ebb1f3e190c2a043af813e3e6c1b1c5430a8e3e6425784e28227014408785471f3212bc1d7410f9f5a030e1758f46813f04240878d9919f2104c7eb841307ee3e840878cf902263bec0848d99022a3e342ca80ed0ede1dec1b1852d0a72030c7048cf9006e42bc458805b0b5e150c7d6809f1e8e164e18b831b07ca3e2229cc51b0a2a3e547d48f9686c70fdc7d0804903b9030e3b987b70ede1dec3b68061040e20a43dc826505da3d1c18b83631f122b5c34180c31f3114b6117822d1f3e358c7c94423835619ca209c10f19f2044c77d80d307f50fde0878cf90212366401b81131df603b41fb84231f3e14b4458841300ee14d60c78967033a489470444138a5a3e5c2bd84231f3e04547c6833f021e33e403081091b32021c0898efb01da1db4209881504523aea296c4231f3e0fdc7ca81151f1a0cfc0878cf900c204246cc803702263bec29687bf1f3215dc2a48d7d1d76104c7eb442387ee04547c6833f021e33e403081091b3200dc04381131df603b4069857d045e))) (q (ReplayFast.packedGroup 6 0x1efc7cb804103fe221c0f644b5839a3aea0aac155096a426c0aa85871f3a0694704804103fe081475d90c91cc217e4a668f9e82ab3e5c7ce81ed001a08fc0d68154867307247cc4295834a382411f824506723bea0e4cf9d0bee0bea0a4c5f71f2d040e85a8f96812f3d1c18f8f8d00820694704803f004a0bc42d78cf90a86014e077892e808305247c6810319f2010404b805d004a014c2c98f6e82930b9404bc097020706947048103023639840208f9b001a20b40da81ad013e3e7204bc09719f200946c14097899633e40d28e090206046c730811d1d76091408c8f9b01ea00fc04b8025001a24d446680750ede1dec7fe8f990b0e16247cb8f9f0cfe17dc77d837d1f39040e0208f9b034a382401f802502063e740a484db039233e41258d450a861dbc8ae814b0bae137a0e4c1490f7e01040818f9d02920694704803f004a3e5c27885430a5a052c3c8928b039212bc0d28e09058a52349ec8ebb0c4a22a493a8efb04660a547c9452d89e2150c0208051029212bc2eb84e089e33e6c0818f9d01ea0694704803f004a02743be87950c1a052a26dc51105f71efc7cb414982063e6c07a81a51c1200fc0128f990a8e02743be8795029618347ce41039f3603d40d28e09007e00940818cf902923e647a58ffc8293040c67c8f9b034a382401f80250f7e22dc17d824a8207182c02084c11f3606947048025001a1e1c4168efb036a39840818f970ada05247cc80951f3603d433f8f9f0b12073475d822305a3168c17d422380c60694704803f004a003404e8d7d0c6e0cdc5c98f928293151c03e86010bb9040e02087871df63e6c3e5841280833e6c0d28e09007e025c0128f951b9e3e0467c877d0ef21e548c388030206142c28b8f971f3a010485787bf029605247d08f990ace17646ad86b705a207140da8efb1cc22e0c79841039f363e547c0877910061df43ca80251b9e33e42a581a51c1200fc04b84f11f3a040c2eb80410292136c7cb87bf0c463e642b381c51b4228ac32b822504463e7a26dcf810efa1fc43fd87790a96021c03384a30196136c3af82a5122d01060d28e090236047402041039f021df43ca80f5007e040c008814a89e33e043be879501ea176c69b80110205132e67c8f47004a312c7c644938aa60fda147c1a51c12081408e876d0ede4a2c3bd828f03c50d6e0d28e091d76081467c80251f2a373c7cd857f252d0a3e0d28e09040a003411a82331f3e3e4c2c488cf0c4e0a3a13ec27d03d70d6c32581ea883b0694704841d0a863db43bc8803241e22d47da8f96883b39840068e9d2452512214dc5430a42154c2ab8f951b320a6c75d953508390a6e0d28e09023a426414d4451836a188a20ec41d0492190c228441d9f2e0ca47cf43f78afe00342d843ef834a3824100811d004a3e741f78d3719f20fdc7ca43fb9eda36621b1c00d15f215fc0d28e090f52436c1b18f8d119a0d4443e43638452003457c83fb1f420d8c114808900ce15ec06043fb804a0d4c1af8f8d06563e4a1fbc4af00a2362a1f7c1a51c121a047cd80f70cfa12f47cf8f950f9642ac7cb86250a2a1d421e4c62521550efe73085fb06c754d47cb432b81fa49b2194c60305c2505473042e18bee180c2968f9c857b00f4ac3428f9f120bb47c6424b9a8a03bc32c410f821e3e72111c58d039a09247cc83f70ce1069e00680c1067a3e842918f92834b0a3c0d381a51df606f431141a5801a069c6ac8223034a092c17041a5834a3e54006854307b236642a582bd1f350b860d28f950652128c1704329834e00940068d5919f206947ca803d01ee01dc3b787bb0c1604e489884d8844700340d38d5919f206947ca802503fe0ca47cd82231b9e3662194c1a706d633e407b8223034a3e540d3836b19f200f40ff8025001a366415e809d0efa471c6a288b10ca23a7215ec00d0a8615249fb8db715f23e62125c1a7034a3e5400682bd116242c47cd41a79f3a06947ca828f001a43040d3931f217e3e6c194824b01423e5a194c66f0c4a009467c943b0eda200c6d08f990b124a849b98676834f3e7c8608f9d0652069c77d43299eae0ca20d3c1a51f2a009400685f71f2e1efc7cc84a50aea069c67c803d0a3603dc03b85cf0eda1894401867f0a4e3e6c2a18e9c834f0a3c98f81a7065317e473041a586523e5c1958f9d034a07262fb8f9e834b0cac1478f9d263e0ca47cb824b0bf639840d284cb03910cae1b1855f06c60a3c31181ab1cc2003419583291f2e22dc3018f9f00920e36324866e86c70a3c26f432b837e20b2194c05b051e487a18dc5f90db63e7a147c28f1f3617bc7ce831b1f2e191c186431b8bde3e74147831b1f35092e2fd824b034e398218dc5fb1cc23d5c04f430d8d0219ec77d90fb1f3d0b867cb84a508390af600685191ab233e2147c00d0c9a17cc74e85b1245216147cf8647051e0dac45893470b9d0a3e7cf8f970bee3e72125c5f71f3e48940f6c5fb1cc107ae012866f26063e7a027c015014e062a012c04f1f36009477d818f001a05ae0b581938ca216ba0b5d57704ed05561e4927e809f009477d818f001a013c0aa816b19f219a48f190f706f209e20b5c155004a3bec0c7800d04ee055402780251df6063c120823f1cc209e40c98499065638220aac04f004a03ce1108efa809f013c7ca80f301ce42cc0aa8e61004a) (q (ReplayFast.packedGroup 6 0x1f54405800b0a8616c204dcf9f021e026c67c824f001a160c45d8f8905d60bc47a38f8d056e0a140098f99034a382400686b91a024aac6cc409b821e01547ce809b0a2a040a04dc0f7034a382401c8f9f049e0034087858311763e2402a8f9d2b0e1dbc3bd816b1b32081c04d82ed126a0b947c6416b8ede45743b691d5034a382401c824f001a160c45d8f8900263e64012808f24762c9c2918189084a0c5c0ff8fa1115a0cdc7c693f905fe3c9c007926a821f015408740c39f3a145c2888f9501771f2c7cb40559f3e004c7cc808d034a382401280a11f2e019c2b9805501763e6c06588b701fe3664061929105e206d47c68e61023605ac7c9828b1f420cfc38091830e6213d43a486ec82d7004c7cc808d0b5205567c883d70fad02ee7cf800d217d01567cf81a51c1200940068055017633e401c80f700ee1dbc3bd81550b0616c42a1856107f5055601281a51c123e7c05d8cf9007203dc03b87770fd61db4945917b238e01540098f9901423e5c2b98067011a3e6c0658d9900ae05ac730811b045605fc40a81550492093c75d8f930896436a0b5cf9f00aa032c6cc8057011e3e6c0508f9700263e642b984a9004a069470480bb19f200e407b80770eda1fdc27f872d0eee1fac8e380670c160234126815504520ee41168ebb1f2604b477b83e30f3600cc14085c50ebd055604780131f3215cc25487f709fe019c046800d102a0cdc0d380eb1f1a16447d080bf0dba3e240e485ac817702ec0658d9900aa00342b2899f1311032e0d28e09040e010205dc00d00aa20b40da8e6100263e640508f970ae6094c0d28e090b0616c42a185611b3203c4103841d0446075c112886080ab004c7cc80a11f2e12a42b98f95017613fc065805501ee03f47c681b303a50156065858300263e640508f970ae612a47ca80550f661e743b781a51c12011c033808d004a003403b8cf90186485c19b81551cc2046c0bf816b011e03ac0c482491f263aec22191c482d700340658583004a06947048f95008e004c7cc80a11f2e15cc25480550ede01dc67c8067011a030c90b833702aa39842d885431b32081c20e865110c2088a0aac24d036a4652065c0131f3202847cb857309523e5402a880f0ede02ec27f806704a602340128f9b075a03fca348cf9075e0cdc36e8fa10b22012437e40bb80263e640508f97095215cc3fc8055900a004c7cc800d01763e6c2c185b10a86015429340bb900a368402ac625009219ba009c7bf017636640098efb034a3824103804100aa3e54023802507ee150c14d8cf91162092a05dc55d00263bec1fb8f9b0176162420940bb85f6032c67c9421062e19a40ff804b07ee3e6c2b680670176004c77d80ff034a38240e68ebb01120474114864b0ce214fc1278f930dd63e2436291671f423e341a587011f6d032e1fb8f9b00aa3e5405d865500263bec0d28e090a420094a1d876d2516073475d811d0452080484b81e28177004c77d83f708263e6a05ac1e51cc1004e05d8d99002615fc2ab929680273e6c17d802500aa3e540aa8cf928761ddc3f5876d0fee471c07d806101763664009800d019605ac730837d036202d411f818b00363aec04481ed046a08cc7cf8f930b12085c23a92a083db15b402a8f95012a00348d1833701d6162c7d080bf0dba0cfc7c483d31f1a07262a1916682d715b401280551f2a055467c943b238e03ec030800d0c063e7c0e682171d760cdc04482312345055605d8d990026003402590c48177015400981a51c12003405d8ebb040a01040a481550f7e22c20aac00d034a004c02a8e0901763aec1028041029233e47ca8047004a092c2a1835a829307140b5413399f203ce1788f8c8177004c05a8e6109923e7c30182fa80ab004c0d28e0900aa36643df8f970926010410382051df63aec05a8e610c0613247cf40b5825a0df202ac057001a156c05884af0c9e1382009c01303923e7a009c1551b3215742c481a51c12004c75d811d02aa36647ce8025001a15647ca8055016a02cca1081ff003e33e469b84bd0a761e4405d86251d8901560d28e090ab23e54023858900263aec08e808902aa36647ce800d062e03cc00f804b00aa14ec9ec8cf91e8e189435a80610a361d4477d8217066e0c147c4828505fa1f3c3b284a305f503ce2ac8f9502aa366400680b103fe03cc0d28e091f3a004c75d811d004a34dc3ca86811f3607b412683be813f047410092e121b5004e0aa8d991f3a025400681491f3607247cf85890c860924075927d066e3e5428b801303fe12ac0fc801b005e04cc05880af15e224242a183170a460d447d08f8d0ae20c8a009c1491f363e740aa8d9903923e7c2c4864324fa3e5428b81a51c12176c0238249001a0254075802504da398408d8d370f221e648ea87f50bf63e5c85c90f30a861364009828f1e4a085404f428f8d6a0cdc20d830906023e22136c1551b3207247cf8887042a3bec08781498c7a00340aa8d9904da3e7c2ab8f9d21720522136c557012a190c12482c504da00bc00f869d08fa02cc493806d23c905560e48f9f096a055477d81c91f3e0694704820700823e741df824d03da1e541f741ed8f6a0d8a0aacf9d012a0694704802502aa33e407787bf1f2e14546a281ed1d76081425e828f00820f247ca41ed8a420ce47cf8643219e148419c8f9f1f3a) (ReplayFast.packedGroup 6 0x145401281a51c1200e407d80770eda1dbc3bd88030bee3e7c02a8f95001a08fc13b818100f601f67878d9880f7002477d800b047e3e5c0098f99034a38247d385471d76522c45a404f802e002477d800b047e0694006837d0362009c098812f009e04da00bc0091df6002c11f80170362062c0048efb001a09f2025c64b0cdd005e0048efb001608fc00b826f03d6062a00bcf971f3a17dc7cf81ff00123bec00b8d990082192c867401780123bec7cb8f9d0bee3dfc7cf400b9f2e002477d800d1cc2002c30185fb1f3e3e740e290b703fe4a440048efb001a36640a48040801701ec67c800b1cc23e5c0048efb0c063e7c00b87d3116d005e0048efb04860694704803900263e647cb84a90ae6009400b8f9b01f601dc3b687770fee200c3f59485116a14a402585ac802f3e5c0048efb00263e6401290cf002e18942b088b51b32201c8e38d4480f706947048cf90072002c73080131f323e5c0048efb004a3e5445886031f3e01547cd90cf0c4a22d440391c700f501560048efb0486004c7cc8573004a50ec07d876d0eee1e8440187eb1ab63684a34804b8daa18949f98fa0802f0034914400b9cc23e5c006854300163e6c30192291f3d002e2a180131f32002477d85470a8a36647ca82210fb5002600484cd0012195c02a801700263e640058f95094a06947048047001215d41178025016a36640578f9700fa116404b91c7100a149c2678077009633e2057c00d015d02d625285491eda1afc29340af8ac63a7204bc01700263e640048575045e0234033807d242d01560d28e0900163e54023800900263e6401280971d760474100862900aa052a04bc01700263e640058f95094a06947048047001215d4117808d001a16bc2db85430b023e5c033807d23461fc426c8329116101f607b80fd0265015696f88a8802f005c67c804b29363e5a025c009034a0ca430182e10169005e038800b002e526c4584017801601c400b8337034a3e540048253001a01547cb8581213600ac075804b039607642d84055804a02f419b80131f3215d43d080550092071a02acfa10dba1192025c0131f3209149378294802f002433e8f9c8017002400580131f3200242ba822f011a06947048025002e33e401c80f700963aec12280550c4a07f49188091001a0cdc07585851f420d2c1a284a71f25015685a8f97002e33e40d28e0900263e64148876d100622d42a185ae809733e40d28e0900263e642e98008802f002494181b51f3a17dc081400b9cc2180c081400980263e6400485731f2e15dc8578fa0801301547cf80090016030c7cd400b80fa3e8402a8f9d001214e467c810f00163e4c1168f9f04a6004c7cc808d034a00340258f952506073c12687cb002e3e5c7c48df900ce47dc3ee82eb05e23d1c7318f8c809701f47d080551f3a002428690af1f2d002603e8fa100163e4c11680551f3a3e7c0098f99011a0694704800d001233e401c80f72b0e02ec3b78773067a37e43bd87b71f1a005c04b82491b321a0475d83271f36080425e923b1f2900260058f93021e0024025833d01e5002602a8f9d1f3e004c7cc81a51c12018c00480671cc23e5c0578f9b0f963e542ed854502d502be0338f971f3a069470487cb21363e5494685db11bd012e7cf807d1f4216440058f93045a004c7cc808d034a3824006921723ee20543bd87dd0f62025c6cc808f009602fc0ff8201015e3aec18b824901d60d4c8d78f8c817f08b40098f99011a20543d88025065603ca04bc22d034a3824012820701961ee41958265062e3e342428d5680fb002c7c9822d00aa3e747cf80131f3202340d28e09004a1b4c1a5807d1f2a02fc6cc803f01e2081c04b80bb0f963e5c03384a9104633340e987b106563e3205dc0610259025e03e8f9500aa3e747cf809719f2145405d4097817e36640d28e09040e03c403e8f9500163e4c1a5822d1f3e004c7cc808d0f963e5c03392170ef60bac04b87b8825b4524ac340bf80fa3e5402a8f9d1f3e00343408f9b0b064aaa03ec00b1f260d2c11680551f3a004c7cc808d034a382401285db013633e405f80630012398403e8d99025a05ac2a186690c9e237a0b5c0131f3212940d28e09008e009426c87ed0fe6200c3cb8527029618940ff820125ee3aea096c0551f3a145c0968f9a80fb152403e40bf80263e6404680551f3a002c7c9822d0696069470480bf0a2e3e6c0968d9901e21524a619216825b53d47cf40bf80263e6404680551f3a002c7c9822d0696026c67c80bf021f03f407940bf80263e64046822d0696026c67c84a5034a38242ed8047004a468c90b8ccd0f2a1fc48d687b109b2150c2a48d99009619a4a1081ff062e0cac69b8f8d001e459c9fc8f888137018428d80f722920af2005c0551f3a3e7c12980131f320694704800d049e043c2c188bb1f12026c7ca80470bb612940058cf903aa018428d80f7057a1db43b791c710061eec26c85491b32023c2918fa1017e3e3c114822b0c4a3aec73081fd025a11b427c400b834a382402a8f9d01363e542ed8f9f00263e64012800d00163e8414585231b3202442a4807d023a3aea005c1a51c12026c7ca80471f3e093c006810f0b0622ec7c4825300263e641a2800b084a02440478ebb044a2cd46cc88270a9235f2005c0131f323e2435c8f95001a3e341758f471e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x945918afd164250140b88096804b04e439f87190bea130400990c10c8e2534326864f008e1c5c0128145027e27244ee89db136a4bfc9d28fe3130e276448c84091dea25620a2ca3b14ba50144a140258c9e004c860802514be05c452e4025831e04e439f87190bea130400990c10c8e25343268485028a0734655802518cd073609c873f0e3217d400990c10c8e2534337864d0c9e011c38b817118ca324c97f85c11792429c65384091dea2af4238935682e3004c86081390e7e191c4a6864d008e1c948938749087a113424c836105e21c2404181d1005a006c0178f630b4e2eca012c5a702e21a1a009c0252182004c32681cd036706cc20f864918e906ce76f8649083e31ca009c0252182004c0d981cd98523b7c23240138272449c860873f0e32011c01281cd0392191c2fa866f17ce51fc00980832192074c27a85cf25c62f0a0e9d02d205e17e473d41cd839a191c2fa8be728fe4ab40e984f50cde40b481786172605074e33781050b9e21da0e6c5af263e21640d9c1a71dbe31f47fa8c52834f31447fa8c7a82e324642a8825704a900962eb81a70286051c0b8873f0e3604e41d990c10366072401241b38bae28e492985c2834f05c439f871b02720ecc8608b4124a62c7a0b8cedf02e2051c0a181a7039211949298a56834f175c08289df220905c6023873f0e3604e41d991270c1a197c0b8809702f616e482041718cbe18342de80470e7e04e4392860902e207443a483c305be3e72023d127008e07340e981b3034e051c76f8a0a834f074c0d38047224e07520d9c1d3034e011c89381b303ab3b7c5b941b383a607340d9804683a7069c0e6912716de051c0a18a09039225e20d3c1390e7e1c64893864f0c9a191c2fa84c1034e28245b18b8916f2169c7248a8e834f1cfc38c8139224e191c32685f50c9e175c0238717218219bc0d38a0b16ce077c5be85c1214e2e34204921101d2035c59d898905264d5c53b41a7834e4b9a0e6c0470e7e1c6c09c83b30e4a43048938acb159e1b640e68647277a1d120e6d1270e7e1c6c09c83b3158a449c39f871b07662b0c9298ac8808f430439f871b02720ecc8938ad10e320734506814716ea19342fa8b69008e13040d38551040e1a1a0e6d0c10e7e1c6c09c83b3224e2b4432781c912fa2dd20e4d1271bb209bca638e448367050c8938edf12f621746ec41a78cbe195c5ba864716fd004e89380130935069631387928313195c528418186a609a2090c25d078104661b79470813709d44c840998286453a007c65f0e521d040c085430b4e4f6c75a86d90dbe1b8443287491a8e1a1c30a8613089e097c69d81190b5e07fc20d809b0132080c77685a11d4a09648c19227001e048417e84268137150c2a88ddd013619a469f41198a8607fc20d8fdb197a062433b85890b1a046410185510982026c7fc90350cd234ba08cc119034a16847738a311dc9069674d8a311d2d04662fd91831dca04640fa41898a86092412681891c8e018ca7d9183041e003c090809913f506260ff820104060acc6f283d91ae506060c08edf0cbe054474f878f03120834576804118e106265768bf7139211cc5bc41818c9205ac76f8c1682d7197c664414b8c9a0b220a4c149131a197c0a5898313162594082414b8292263432389850cb6262c97389868293262c399807d020904de2018131802a0162082c465026204dc4b9817d13020ffc001809723b60a8408182a7129e480418882e306f213dc1208221020a4394691832e826f0eec0988415134e04dc4a78379096e040a09bc131134e000c04b8133a89e040a098c98f026201244d68e31134d04c6098894f002a025c08182a7122e269a098c04912e6263c00a89ad026226042208377012d04c609889a9107e135c054843d223624ea098c049135a04c420a89a704e61192098c049135a1ca402489ad0206263c23293e312e61b5c3a3854f087a110417b8ea1130103ce223936b09160da407940c78962031a03bc12f00ed04b616487e8821f00ec918410d827e4dfa081cc3b08ca3b7c61a40f3870a4c048928597220e15f4117890681970a8c1ae40c99d221344346826a81871ccc13340bf8806016205ec60b1c5902ee27a8617019102d62088878815f53c41d24097812e25b44b0896b0b524efc7a6409792c225ac399807d8c262b3203dcf071a5901de1e892ac80ab13d4064404f83560432023cb690b4e2e42020c7290cbe16f4306932522623d343a28749045a03fc2b8834b29f61822012c53713ad005e018801f0571004eab281ce801b511468a400b831e4c7a004c00b0a0e00347ca800919f2002c0098f99004a16042c68f9b1f3e50ec3b68657078900365f3800a801301047ce800b002e12b40048efb001a014493f81ad0636398200bcf9500263e6400b8f9b00823e7428b81a51c12011c2ed90030c4a0c340054041802e002477d81a51c1200340e292911b3201041028b391d75005e0048efb001a0524005858100123bec00b8e61047e06b470240179f3a002477d85f90fa63e7a005c0091df6002c11f8f97009e3e742fb8f9f002e3e6c86083ce802f3e5c0278f9d0016002477d8017219233e428a81a51c1200e400685f71f3e004c7cc802500aa03ec7ca80770ede1dec03d8ef71d763e9c03e407b9f2e013c7ce800b00123bec00b90c919f2) (q (ReplayFast.packedGroup 6 0x7245f68beb0d1e2f3c35186510819093e32d92e683932f3c5f88bed039211545f941c9849e26440e48bce849f2c543058bcf049b1ccc56641c9943a187c84a4085810a0722023c085008d03ce04280f282ab02140aa424b810a53ea020c08500810926042845e821f02140874247810a4db2122c08504b108d6042848e81830214060406f810a01ba119c085246108c60428b44844702148b54217810a510210ac085120d05ce0428172842702147ee420f810a1d8a106c085242d082e0428814841302148d14205810a47da101c0850ec90806042918483fb02148a541f997b628e409f83a723ea0e0c1c78bac813f00e404f41f5a7963aba0f6c1470751057632e84d10a1102d605a815d1d1107ae310801283cb091c124919083c71d040ea41e1991e075605d805503aa31ca05dc0c90e6601f40a0408b81162fec009860b028201547168c728117015405d808b0282494c5f4408b80aa022c0ead253028102ee0a080c90e66005438a8b0480ab032424b8055028219344d88ff51391015605d80550282032439990c10c162b3205dc41508061cf40a086170192063c399876b00aa2b0405d818f0b52098c0ea84f516f205ec751829d1ca5075683f829d1e7102ee5a180bb17ed015649480550c4204dc06480550c4227345be908d02f607542d783bd19f5075600a8b17240e075202ac0c92182106406490c1080605044e6861f019243045be8055192507563288a4e82830124064cc33192203240a08bfc8193326430980c918ea193c8dc8a5082830504009862124a631d20a0c14118ea03246484141828200544e78b19125a029c0ea414182822ff20eacb7f240e193c5284141939e098c3268c990c26502c62c40c98192005458c40c9993230cc26a86a905420a9c55a81d50282316490a80c9192d07562748a50828302b41b08dfa811b1f64269831d1ea9022e637841518e2513c55288f704a6004c30591b3183d02160a0808d03aa021484c886a810b0754042808b1a72234a0eac64903aa021446b8d3b11a1075669c81d48283193c32586510116243c47493d5120502268098f19090e3faa043c4051f91021604380150112483c44c81e11132021442392a9121e05f445992070c9e21aa042c085082e022c44c8141173e07866c688be8283004c310890f11d2359c495408b8b8202240468632810f022c043801502820756325864903aa218c9ea885e83ab192c32388668283004c30586470c92050449888411246105c17341419126223c9ea888a810f00540ea864b010e4aa442b40878112021c12e8141041107560ea801502fa191c44988af240e192c43341d5802a07540f088c91dbe08320f0c1d51b1a228c325800f10ad075646280151b1a2282045c015010a1ccc0ea849510fe022c44287c303c2105c04b408b8112022c1c5842683c30054399817d2752191c43f86551f46224a0eac0130c16192c0ea86490c8e218c4338ae110bd07563238089010e083c009860b0e66051c4718acd1239074e074845282e31b640b841d19d7a4e220e6c093012a036c06e8dec82ef05dc161810483933b047238df11d7201bc76d41b3a5220be493f40f981f20cec8768438834f3fa480884871e2d062632f8188828b03549114013882a004a023c065290d00962828be72519004e00a80250392004a012c025008e430457a84f500262c7c2d486131fea2c0c32493bd0cde4214a4d90908027011c0a28015008e004c0d981a7160106ce3268ce91619069e0128ff508c9051600a8b1c808f07342328613039a11940238025218205140d981a6828b00940e6846509ea011c46d8145181a40b40e690c1194a009428290af196218c46504145828a073486090730142399483c4047828a073439f871921821194323866f03be193402385af03a2074c28d85171a7d074e83b851d1a550746323895e828b05140e680250e7e43045f3810309ea184c7329085197a435c85f86490bc241fa0a2c1cd0026449c0a281d1075629da0e8c0250d1e13040e882a10d4d07460e88565240107461bc88f7224e137c95c81e10216193c78783348297052ca3f41cd804a4304893814503922e1c5ae8ff516d2494c3268b748393009436c873f0e4a4d520b8c8eb0e8d011e1788046828b004c44a412b8a0a141c0188212808f09c42fa4025804a004c860804702562afc6558c410c261b0447b412ba1821cfc3928013004a011c0958abd0cbe4d2c6b8412b804a449c009816b112a2d5a023c047075632740b58102808f0c5c64f8c41008e0a9c309812b1b821934641404789e62af455f8a910c26197c2d488650e9a2a743248ab0804b0054012861315dd009600a90c105ce2c8a009c73f0e3604e41d98013008e2bbc009873f0e3604e41d98025008e2c243078e2d1635011e01280132182011c0a281c902e105160a2802500261cfc39281cd189a197c64085a704161a1a0e6c147028a011c00981c914ba28ec2d3865f0e2105168608013004a011c0e4814502e3297c0a38c82828b430432f81450c1a19249e8414580260094640816b1845011e01280130e7e1c6c09c83b30c5619440128013008e31340a189b4808f009400990c1028a26fc4ee89db1fc6183432f8046828b050c6418c810b4e197c30a8047a0763f6c82040258026430409c873f0c8e2534326871b0766) (ReplayFast.packedGroup 6 0x1c1c9dd8744815f1d0447681e081171944007407b89aa000a034c0fd03f901560dd8214801f01a40078bc100aa2fec527826127ba0782007c07b001e0154045400f80aa01a403d8b99001e287a03dc06900aa01ec50980af0e82043423d8a0708821d040c4866f1012406420c893e821b01a403d8a13015e11043a08055031219bc2019019000609449be85a9259902be064806902fa01ee03d81eb04c24f745df407b84c2075424580030b520972034c10d00f601a2045c08b17e901ee02a8015015e01ec56f40af80aa0e1403d8bfb112a480c09f81c91326125c0b58bf680f7098488d843d088e03240a081e1232216a44394069821a01a402a8015158e2d0c5be8261015e2dec999911b091a29c421e836100f60bdc9e18b7880f710cc21b838303ae01ec1d240af802a2b1c02a8b4316fa098488d9333087a29c4484848d07060d8405741eb8282184c8dc410d80d2293c08681d51495043600a89f5140e01540798a1e80d307ac086821700d210f406491cf1499043610b80690192015408681eb087a473c5fb410d84ae01a410b824f021907ae1ca843525ee1cd412a410d84c203240868aaf0e6a122c21e84031d8e2ac415d8727069d043613080c9072a07ac135848b087a10d421981d725ee0bdc0868aa913961cd420283ea84d732346e18c8a84af015400a8adf0e6a0e5488d843d086a4bdc12ac40307d5093e02a8015049e4ccc56f424f80aa23c49998bf4842f01545fd8a4f04c201a40ef93a1000507ae1308cfd09ad05f60f18a4a80d3100c66f405580d20054009817d0c16000c02a89f515aa2c5c127800f0191015602a81eb0006004c3058217000601a4009860b049e0864064424fa362195489e4219800616a4009860b1e99085e5278c731c52323a02ac0550293188c009405580d2000c009860b02fa01540a4909510da04da0a4c929026d01564e68149127e271c007805483f31ccc3e141518c32000a034c003002a01a40f58151160a494c588415180d205440e880130c16284452541d183d631ba0b5cedf0191054603481eb0006078c06480bd02d631ca05ec003017a004a034c151019242340f189c70192078c5bb80c903c61ccc001817b082a322c05b806882a31d0433780150cbe054456381f9012d054632f87410cde05440e8813f140e07e60bd84151cda3a0a0e8c65f0006004c305913d139905460a8889512e905460a88895140d073628b800282e3086473941338a863db2082c11104f5040e5c386d91709029e05386e30daa3292065cc9b17623272053c5c71941000e00a80cb15de032c001810317aa04140f588f9002a029a081c04908ca040c00180cb02662e9c1ca8c4111e247c475a8a91087a242472141338092032c3c78c40824711041bb41058092032c6208003020a0eec0658c2325520102082c01501962bba001c0cb16ae000c5ea80491882005410a8aee8007032c5ab80490266000c0f581050c9e048a099c0cb00062bbc0098c410e56308c311813323f228ca099c0cb1882192c6ec836d1859048e0658aef16ae481c51940cb826605c4091872701960124a5982cf25f505c6065804908ca0b3c0e682f7156605c409180cb16b238c45eb41cd8266012406582cf08ca040c48b93310e0905c609180cb08ca05c45eb8ebf17520e5402480cb059e048c3938747087a012406582cf0e6a048c393840302060ccc1f441718092032c16784650776048c39386950d7a1d143a383430476040c1928df727321c140328da922b2095a091c1030092032c6228133114a1192065c1330092032c0b88bdb024607341ca838f2202040a0e6c0cb009205c4091801515ea040c0998bad070e245c6b682a1039a19443278288839b005457a8a3903f2480c0828f7b1851048e065804916ba032c024801515ea0e140b88bdb0e5e040c09989171ada24cc44a82a10bb252c46148bad0c9e19340914171819601240b883910026182c20a81d108c905c60018af50026182c32886490c9a28e40a08e5f1851032e23282170026000c305817101960734325865115d607d42f141cd80062b4c00789f0819705c410b84650db201240e687270266093c97d80ca849f000c232864b049e2baa10bc17108ca1b643938133002a2b6c7188747158610f426b846282e3040c23286d90e4e04cc18b891727321d1c3a282a504760c943828065068e085c12b80f322b20b02099c103009205c4099944f152d04ce081826d10ea05c409981bb08ca09ac36c8705239e0d941b482550892456410241bb8e4e1a3c0dd8dd50bfe4492136c103289e05c6099801500922bd453382db08c904ce024826d000604cc57a8727082a05c4232413382061194099887500922a5c10bc6d90e4e1d1c381874504760c943828347042d09b65408103002a513c56d426b8d1e1b6439386b10af24b9a126c7bf13322002079ce3101e5086e126826b043509361268c7a84372db44de8c770e661dac30a817b0e66012431180b7043509ae48a8136849b1ccc6f7860b049a0122134c7330026182c133cacd009102363ec808d1b26369a132c0e7073508463ac85910ead02ae055821084bf1bdc7b1425d86fe1c0a10ad301224a15f422383850912122c2cb910701fa08bc10a41d183a2502a12cc40514fd095e080856f0409095639386d90d1e245c21c86b28393))) (q (ReplayFast.packedGroup 6 0x4c39a8717218251fc26081230b5e0344028882d120a035406981dd180e1b24a45843b06110346009864d0b5e1cfc39a92ad0c9e0342042c085029a1c6439f85cd013f19342d78326810b004c32782790c9a17ac775947f2572044c01982fb095a02140bb82eb013d05de042864d28fe3bac2f58113257200cc256864f05f6004c13c81b3013f16bc0bb40858bd6044c32781230be619342eb8013002a1064201827905e61cec17782dd05d2138c17d86ab0f3616bc19784a1095e065420d8389085210bc1c180970842096c0428503061a0e9c04f82fe865735b44eb421593ba265c10a8978829b193c2fa864d002a16bc0a684190c6a0c9e17985050175053600a873f0e6a0534071c66901c50afe136902c829b004c05d85050a0e053415f41138c9a007c08985f5009a141419341138c9a16bc02e8057066a01442f9864f0036044c177873e8653420484882931a7d044e00987350e762f9c089432780b616bc05d42fb8c9a138ca3f92ad002a1cd417d83d10e7d0c9613693248647046c963421184fa0842190ce230ce64b5218ec6570a0640f218dc0e522510c4e45c83750b310abe09f825784fa3d32127c13f05c108d603d85dc843f07ec024400384e2000a108c26d0d1507ee3e382110a0507de14a86f91c35045e6768ceb0536339a089c083255a034613c817681130b14039c40f052a01b68178ecf0c5240a2014c2d304ae0174202873500521c7438f8d0500e60f340684029880a0b4c00482570a86005439a818f0052537c0448317055e0ed415a806d15d22b9c26e83b10a5633d412794f929de2e741898d85009215a420783a303ed022602e80150e6a0f9408983f1146a031c9a190c129a901b6014821f002a537c20282d30012095c2a18735031e0c5c15783b5056a2b9c26e8cb10ca201242af873f29f207ec044840b00da0c8408b87c706fa0b141d182a5081e07de22e8163046a369a044c405173a0c4c1288d51011100a6169873506361c8408981f7005219349b141f783ee093a014c31b0e6a1c840898395063a00a4198431d85a6095c1cb8ae70e6a1c840898395066212b426e8015080a0c54a0080d501ca03a42db86770ca20124a7c948b04f6022659a82c51f06069c0448295080d0c6e02e87351ef6341208ac5af0a861bfc08a80e907020c5c0b142e385c6342414a901c85c70adc1478d0a85430b8c70c41ed854207b2188d00f05324042156cd07055a0a3c14a80e7201e42cc80842ad9e26341c156819d247e385a0cdce7f2076066c0cc8d0f21c63c6a186cd350c5234fa184c45b060b29ec053905b20ce0a6c835421d843a213c13a863e86032ed48fa81f485ff3d0c79d86291d610bf68108d0f053240aa17dc79b0c690be60a783e6842f195c10b42f78cae04ca176c26b0e450b16162903285cf409c14c903083b7076c1a642e3998e0a6470d42e180f6440a16dcdb91fda0c7c7b242cf9cfe064478d42c5a07a18a4769425ba322153412d80e50f8d0b0e60381670b6d0af62c187c68007147c00142b989de000a15bc50b00050a9e2d58002854b167400142a38b3e000a14dc51100050a662878002852b144c00142938a2a000a147c51900050a2e28d80028513131c0014285898a000a140c61d000509f62d4800284ef143400142758a3a000a139c617000509c627a800284db184c001426b8c4a1752132c62508f907ee31281fa801f1914007425d8cda003a12cd4df04c9095e39a825884ab086c63e424f87fa174210bc261105d07f6001816102de149453d41eb9fea000a0f1c4d1000507860b48279144227dc6ff41df8912288a0eacf170e7a3ce20e8c6110a0106ee14c853083530e741e3418988d2000a0bcc179111105f68a08002819710b498740a7814e032a0b5c3950e4505068818a46827f183c00141338c96003a091c647001d0436812901f0c523b32064cdd120020c7c7be40bb8352000a057c9571ada2562045c9411ada250a00ec01d003e1a8203ec4bb00050126324800e80831dec099400f801e01045fd800f00822fd403e8bf6801f003c024818f02b2004a024c00f011601246ec843d03a247c40ea40498092000c4e48ff5138d022e02493d500050126045804881530f540014049815e004c3058003189238b462a40418082005458880150082078c0648b1700921b64589404980822c4c0f180c90e4e0ccc0208049158e2c5c20181e30192473c39a8041087a11047638ad4809300540208b1703c603240248b6514d1012600a8041162e078c06484470e560124426889c80930054020804915aa2c5c18b81e301921cac35a8e31103501260f180c907761214045804901521c7c49386d3260102a618384331c02059c1af84b8809300540208b1703c603249f1889c8083010402481e300aa0322020c041015202ec20280490006078c33781df0c264104310925318e502ee02480af03c6032400184550176441463840bb801e134426a8651189102be327800e815301245be8b7900fb078c0b5404980fa01240798c8e80fb02ec0f0404980922dda020c07d1372010203ec0410192078c0a0800f0ca2428c62a4041801e193c02080c903c6271a020c9bb269e0102024cc8f0e6a02a403e8048815303240578aaf0152048c5df40a98192003c49280a904d502be05780c9191e0d9c64587270db2) (q (ReplayFast.packedGroup 6 0x1df473f82b90236080a092c04d01422b040f4903c81db005437790210e7203b402680a1207a141c2c7875503d205a408fc65103b503b609c8015009a025c37780a925220bac1788db905be3d947f68009027a225421c404d802a03b478d811f009a079c7c2819a823f000c0768f1b009a343c0c78f571c3e068481d92d30c9e09e2076c015009a343c0c781a3033a2f4481d8e1f009e049405492210f7e505421182c501ce048c9848500809b063c08f815b059e387c02683b71fda4a446dc943501da39fc0a886230be2408402182df05d607cc0048f6520560a0c11e833b027a128c27e81730581056e0c78157026e51ba0a8c015023e3c6c0c7903b0332067c73f8e1f024a0094a39411f831e042c08f803524fd047e08f814985be002208fc003031e51c4121903d0f0a39fc08f85f92075047e00187851cfe063ca388241202a44440858fbf15f63b4c08f8787204205248378f6482930f0c11884a109461404815414184fa4872086c60b0e7a075467682991e290356560827103a9004e086800301aa00540e48261003e086c0098b0d16e60e1490389c30832054486040d58006072413080c38422322200fc00303920984086814101aa09b4061801f1911030e00a821b0186004c55588f1161905060018403002a05a413c8df5106602fa06ac003021a07241308403002a063c136814102922c3406a8c89070e31ec0a8cac102b632042618f1703d630bc6a8836f038a16fc68581631b690526001826d0392098400f4141977a004c5dd410d80060724130832481ab000c8608f1d1912354495088ee817b000c0e4805516de07ac5af401384fa1f9a001c4150006094c009860b003e035405e8141021a32046448c7b23e2513c21e8d71155505060a0800304a6004c30593248283004c305910300f6052200fc27d0d15000e001814100f6054400f810d23f2295a0a8c003028201ec157814981aa02f400f80150b8633a20a0c8f701aa02f40a08219155a095405e80d51906513c086414181aa23dc0a4810c800723dc06a810d0282000c0a4cc811556513c63d400384fa050406a80bd0026182c10c80031905050608680130c16512c06a801f0026182c0a080bd003e004c305827d049e3d3452c40e381c627b206dcf5f098233cc06d828f29363d9206dcf611ebe0a6467940bd817a035413481f91776036c555810d1086086a05ec10d017a004c305814725ea043490180bc81b7036c168814881b709a405e80d503f204340a880d901b6037448f890d118e0c4c1c381ec82a309a408681f9092a0e4c1d38269021a02f406a81f90e66007c00a8ad9028e247c62884950fc201245b9843d1d55052647b80130c1644ca05ec01f04d2295c06a80bd148d02d630582e0816701ec6b6401f803e09bc0a440ab80f6179200fc49f05ca127c1bc849f05e20524055818f0ca216bc24f801f03fe035424284df11ea02cc6d98f15204a1abca6b40b3851e343c81e81511e35007e08380b32356007c2d780b482bb0c8413f8d1282a308bc2f4414d82ba19820a4c0d50291049e32b872d022709c4303410d821a044c00980150e66182c1338b1c82270434009860b002a2c7412b8b1e821b0434127801501aa09f4009860b0e7205f444f8b0e821b005406a80bd1619040e66382951c35035600985ed01a903cea45808881c7295c4fe884314290356009862101aa0bc439e864f093e383c24c40d5835e035409180130e7a193c310860b0152141c282864d01ce439401781871bc21084a7540d58bde004a068d027207e0adc818406d80da0432064d0bf014202a205ac505015102965718b29269e2b3a04dc2410901022e32f8b8a810b37cc0544083aaee061405240778392098c04d406d881e0a640364031838607ec93187c6804b01dc20c80250e7e1c640a685f31ef6193c326947f01c6020a012c0b50c9e004c7bd81230c9a106424b873f0b5e140c38c871b0e2e032406a808b06e600942828507215e1b2409c803101d23544042830f03c6380406881c12769035600980b51ef6048c326843d02ce367404284c103c617d409c931901a32c0c1d58aa28193004c05780c9194a296463082171809032606880c902a22f7a068c1f502f903260648b8516c2040c38640c981e6399489240af9702327c58d8c9d01e62ffa045c4190e7e1c5c38d8719092e19342d780b50c9e3dec09180af0d521a8c6b6808501161c3c32b89eb0da6075c9cd9247086a2f2a057c419016a004c26081e30bea02ec0dc82f1013e2b7459f813b17c1027e0d38277267d022e351870f24190216091845b0d461b243878657121501de091864f0c9a004c04280770116430439f87190e361c5c39a85f5255e04e400a86350b5e141405d804d24fe059406980d7180e077409388e1173a38e4182845b03c6027c180819a813f025c1d589508117193c03b80150c6a027a03bc0850c9e193426089010be651fc95c80d105d203545f38077002a004c13c85af247a0e7c17982ef032a1084057808b019208742178cb50526365a06ac5f30bd6034439d879b09ce0144391868d0c9a51fc042864f120213040098279024603540ca8015012e16bc00982790806022c10e948b03ca1a8c10a832b13aa2654718897681ab0054326947f1dd602fc95640d1810a2f9c32692b90be61cfc38d83b30c9e) (ReplayFast.packedGroup 6 0xc0824161800605820e0c00304bd06f600182508197000c06541bb80063efa090c003024106160018184836f000c14e41b380060d520d3c0030731068e00181b68343000c181419f80061ba20b3c00302cd06760018d508337000c61741998006304a0cac00314f5061e0018a7882df000c0b7417d800651c20bbc003261905ce0018c0682cb000c888415f800644aa0adc0031451055600181c882a3000c5f2413d8006289a09cc00308f504de001827a826b000c6014129800611e2092c00304f10476001899a8233000c57241118006265a07bc003181103ce0018b4681db000c5a540b980062d3205bc0031815017e001812880a7004c523405180262902026c013127900fe001815e807b000c925403b802627ca019c00305c22ffa010c03f00a21884010805f006602dc01d82fd09be1594014403b85d60082019c021017202dc7f6803b0066002419d8021007e0144310804d1cce141c05090210ad240f401e823300a200fc11c822f00a5017e01082eb016e017c010803f00a2188402680151a1e141c05484df1be6519c2a1831702c615946dc40b785ca008202fc0030ad2039c0748021007e014431080151fda017c80a816708f21ccc17580b70152137c6f9946720a610a4233405f807600cc004833b00ca014401f804d00be082c104876d056239fc0da81ab0362343c70f82911e35017e028803f046e08b4029ce7f03623c6a01dc051007e0e8407e81c51e3500ce1698021807e014431080ed004242bc2838be7207e037406b80f68043000c01982bb01e601447b28d0f00760bd40109033050600fc310902b015212a426f82c900be3c6c0d881bd0222014c73f8e1f20be01bc80a40f385e203ca07bc0e72042093404d40f380a200fc0da8e7f037e387c08d8f65008a071478d822b004240cc019828300ca3fb419d80fd092240ac85780a10a0a40fc84184a1044503b601090331eca00cc141803f00a21ccc05b902b01da06d40df81c505e239fc70f8f1b1fda08ac022811b01fa0cec24840ed80061ccc01f8051016e00847b2803305060aec3108d0f05ea02a401d84df0592017c78d811106de014c13d405f8a86343c819902b095215cc02680f700ea1db48b8880300be22d4294903f0d6a298407385910ca203ca010cf6500660a0c15d803f00a2188402680950f7e008439993c701da343c17a80a9034a2c942578f1b1b7228fc0208e1e81db00fc02887bf2056025402681b5037e071404082f11cfe387c78d8fed045603f4124903f0fa23f1434b90150a46180c81e4021807e01443df902b1eca00cc14182bb00423fb417a81b5038a39fc78d822b01fa092481f86f529aa1f4435a901519723f12010c003007e01443df902b0c4201341788d0f01522c9426f8db90a86058c7eb83170eda00848b8805f207d00ce00482df1eca00fc0288621009a343c030873905b23fb41d094ab0eda1dbc401877b01da40ac05482c909be37cc2a18fad1b72023c02b8b250066031c6829033094212cc2b98529023206ec16b828d0631046635a82cb02d60f6c18a949f063103b685787bf025610c481f903305960a5c1ed833f199a39fc11b901480a340ec028811901da343a08cc00300a2430416f800905d63d9408c83bb0a0e14140738167005e063453a411980a20094860811903e240fc1a4900b0a0e039c5f3902105e2026c7f6811d027a36e208ec08f007e0204126411981d2141a04dc0a700f6008a028d03b007e40ac14982771a1e40841788fed02320b7c1758b2500123d948198051013610e4092901506be0d5c81f8fc506321ab4a8a409ba05640ec1498d0f007e0b7c1758f6504ee4084592903300a2039425480090506052c1788fed0776026c78d818d01fa002473f8a7504560d7c124903e813700241418067035a06e473f8a751c3e046c1af8045041e40fc3e0805e80a3000c81d82931a1e430401f8051077604740d6809b14e9047602883bb20760a4c68782f11fda0024860803f1e3604d400180fd0ae60a0c19d80670dee405408e815500be1c0a028c00320760a4c687827720420bc47f6800906760144860803f0872472c0929015026e3c6c07e85fb08b239fc113822f0dee11fc81e8735072a140c0918d04826f06b409ac5fb1cfd0496254833b023a03f478d81ad037239fc0378e1e823b45648e5857308b209141168e7f035a3c6a08cd03b0526343c86082f1211636e47f68067007e0bac7b282db05be002419d8283047a04f4805805f09fa40fc37a86b502320d641af8fc5202a04d42228b2a8233000c1dd800906761bf47138167207a405453a823b035a48142438f1a807f00fc860903b023240ac14982771a1e4084948882d05e236e416f82eb03ba3fb40048f6502a640fa08cc11903e6343a08cc03f207603b61458be72041014e3c38d0f03fe013426f85430442014c6dc404181ee00e403a84df00821dba01fc623000603b470f804d024a40ac01f812301520c7494881191b723c6c103864f026d00fe3059133000604948158f1b007e07fc13882a8807f00fc6878f1b01ee03b470f80390bae013409c8ed3023a4b1a09cc04d1e3603b42eb803f1a1e03dc70f8039282a0c8c73f413784e2250a01fc1252056019c0768e1f02ae4a4417582f10f0e36e416f8f651fda3c6c01f8137001220a4a378283047a)))) (q (q (ReplayFast.packedGroup 6 0x248458043012e03440668f0b1e2a361c779882d02a6077479040d1800e18849488e791ad639bc72d882d02a6077474240cd804215b4003862103e64a440c880cd1fce36cc70c8f5f02a635640ee80d0819b08ac003862103e617c44168e111c0603340ee817328aa091a04bc0071cf6407478b85f10322386a021c065056e39ec78b8db51fd23d84115854b00860cec18f8ef90546283a03ec015000e188401987411bc21bbc661807d004202a414780a10a0e42bc6898d1502ce1d0c156407d800e526c00a86211bc21bbc01987412aee05140ef81c7079e02dc155874302b90116311800680670114abb803300b70af405c4033806603b45608271008a40bc32b80b8808b03b41388033158239ec003860b00fa035411580970c42018c01080ff00b601fc16f82f105d606fc0048fe91ec2386c141833b008a046c085901d02320a24142821a82330cec14182a50445042e6f982c907ea2414250842b2051016e0038621002a072c02d80a880fb001c04b862100662b040e2807d020b16bc0c4407d800e025c31081c500662b0407682711a160dbc03e8733002a150c32881850336067408280a90b7e37cc6da853102c60bd418b9466812f001c31180f300fb01f4019c0ed0066025c0c7826304e2042c5c8827d0042526c0db8f16818716bc0a08020812f03cc003860b012e2e1c1708b74812f03b40198097023209540618261149204ec0994119812e001c30585bd19d2051c08c827d046a00840c98a588233001c3058ca514ca4ca43288c6c812f03b401980070c16005458f8ad10232025c310843e8233098c085c18f04e205ec73d8e4b02ca141a076c0ed0216001c00a8b1b012e18841278b08821703cc0098c77193a33a40a3827d14a6064c0104013821601ec009410b800e182c8818013990209f401085af0ca2004a076c03300fa03b45c540f580f63372076c263031e001c0bd86231c9600fc7418657024501f60198733000e182c34d403380fa001c30580ed02221884019815481db03b4079c64d01e903b6003860b02aa02d409a812704fa008405cc0490b5d02d605a800680fb001c305818f00fa03cc05c80ed04fa2b0413880211cf616bc0db81d50ca2048203ec18f000e05ec0858623158239ec138807d035e0082085c0150232481c0ad93450265040613e8aa081eb001c31085af08420082066d29100020bac17882df1c0638440668008808f0adc73d8db5205e08dc07a8f810ade0b7c3bc80470011038680782b7202102de1888d0680971a3c9cc8d6d0b2a130471e84eb0175001e91e804b000e00848609577079e038405b826d11dd038613880070042526c15f404b800e008486081df0095027e818809b2039012e00380210096526c070809f0202042c941900f1fce121c78a410b820201fc00380212936012c070809f21820054012873f0e36270480781d7086a064c77b918f039d0406003802100960404abb81948203012c070933f004a4c7a070c0e1000e50ca070c007004243040ef80e10202009413690c1202e111c6528c89016632aa080c025170a2e2407bc0b316e50386003802101ee526c138902d027e03660128154811701eca258651027901f613e80f680df0c6c7134007809601bc5f381ed0d02012c0378be703da03fc91e8595218240b4033856d01160bc417582df1fde3d9c003814b00fa36745499017267e3f1c116947a80fb039c2c8818d28b24102037c04b00de408c78e82b7205a028433f904080df073414d901d01b2141a025d23d00de06740c9806f033a0084328802500960b440e690c100de059c00a81f500fa069c80b407d80f602f403e404b84da012a06cc29b203a163433d90248097408c860806f02ce405c07480251be60b34004834700ca0b240b2818f033a15a40738be7031a40b474080e102c208dc158841b0fca08240258457054e4f040e3802081170a6c14a8d1080df4bcc045818f004203640d681b905e20bac16f806f1fde388408085071d0200848608007205a3674549856d202e03847d88fc680df008414d80d905be002404581b9035a063c860806f1b3a2a4c28381f11f8239ec34b8e1a80df0a6c0e680d905be002417582f1011606e40d6807f021648f40c790c1027205f4012921f0a0238648078e791ebe1284037417d83e20d1c0f88e7b2062386c7f483c3046e15c40fc41398272233c0f081a9065e28d40f740d981b234441478295204642cc81640d9839a09d414d8d092166342a045d0c1002a141c9798025036606ec950931f02fa0364120823f017e07a416680e120824484045417d824a05f417b81e2807b05cc01e41f98202092a0f8d0110536405a0f4cdf301760bac16f81f1053e04e40f441f181760bcc01082df0dea07c4003829b203907c637a82b7039a026c84341ed9e3a0a6c78b41e983ae07a482b9063056e41320f4c1e920aa09dc82541e9839a0a6c82341e785a209f451e4195883239c20c3c1871ada065208bc11704ea0a540ea41e38652078c699829b1a81078e13a82952109004e0098a4282df16dc37f83f282db39cc4e9405b80b60b2431d816c814b05bc03d81948007000c05241e18006417a041c003010501de00180768063000c01840af800602ba0efc00305850456001811483af000c0fe4175800605d20e4c00303bd070e00181e0820b) (q (ReplayFast.packedGroup 6 0xa5473d80fb0c42063c1dd902f047200fc01a859b04663b3c1a280cb1f8100d61648df300420a540388007002a00d401c803709ca031c48281031b6a05c4007403f804215c407d8295031e004ca2b901105a60d2c0878f60807b008407d828f002601c40c78735015239e428390af086202842b49027072a40940de823928ae403c169834b021e036a013c023002e00140c7949b0b5e0514abb83cf038e009c173803f0ac600f201fc06b0b5e150c0308071000e045401b80ef1fae1dbc8e3877b013a07fc0c2810d007e39ec8178fe90472030201fc2992562409201ecdb3053236d2013c0070c422702011c007002e188401189c1004d00be70d8f17008236d2013c0230026001c00b8145038e16bc2a18183079e526c0d881ab000a01c4310810d05420a443b6876f10061dec7b68027005e027c80e8db50d6a532caad9028805f0a642b18db2804f15a403585b7021236fa011c007002e06c40d5800500e2004c39a8021051e03ec01180a91c323c54283843101420a442b483df1b0a40948e380090426403a011c005000e005c0108295036206ac00980710c42063c39a8be709be045c0818543052201043b68db51006015c2ad84e5018e341481484a1072a15ac2938503004d001600380170c4200142818cbd0046032402484de8047001400b800700261cd40da8023007e057a011c007002e06d40198012800b004c00380170c4200140ee86f5215e008c689803d036200bc02185b70dfa2a4c85d80a905960bd46f980c500ba04b2021c58511e900be00381b1215e36742c2802e807b42bc95a402380261cd400b8007036a0b7ca238a2507ce05ac0de8d9c800b00141758005002e344c68a82d305ca340c011801300120cec032873514fe3454689857d000e0eec0c181b119ca03f4117820d0402201400687bf17ce1414218949b1a1a34242508395004215142938265080d00160098007002e063c1dd800505e233cc6898d1505b215f4004806505060d2416087c52396438401e81b119ca08bc10480ff01e2008465d85630b5d00f6009873507763354a238a2507ce43d40b5835102ee3382002c013000e005c0c783bb000a34547f990451ed606d40df8e851c4a11843d1915908720522002c007002e004c39a83bb000a344c17a8d030afa0cfc01181b107be0f8467284311a0e03f41178197090e081494a8afe8047001c00b862119aa00f4684809b14fa008a01ecbe70047180c685401f80c6019c73d4005800a007c18b80170102001c0e281b500261cd41dd82df0012511c51283e7069205ac0de85b711f6008495b900b054e09f4876401fa84219448f14005802e001c0e281bf036a004c3108005062e023401e80210046007c11280cb0065008e049808100fe001c0da80130e6a010a002c017000a0cd4011401f802a07d4061801303ce007c59a81470196477a011c0930102001c03f81b500261cd4011803d0087010c3e6837114fe13ea021c0130e6a001c310839505aa34141f583ed0ace11ac34c852f0b9100f60098735028a55dc01e803f872a0b7c1f6403d80261cd40d1948e800b0cb4002802280670b7ca2b40238b5e006c0104005802a0cb400b8007038a06d4009800501d20b2c0a285070012511c010908b0d96010c22d80a6800b005c0408007038a06fc03f81b5002618840118b710066026c00286cd283a05e42978ba28067004c1dd8e791c3236cc3de8f148047005c003862107ea0b1c053824f004500be0108117005e0a5447a402f8cfe40ba013c00f0ca2168200dc2d10201005e017802100261cd400a83f9002e016400d80910032009c015809502ae4a140394031802600540ab8058805f001c0d78622805b04c4009401b800e048c3114017802600546f180588027001c39c8033003600fc01e862103563bdc00b802f0ca2004cabb81450106493c09782c90e4644346e68129005a02dc0528186805b00c405c40138066001c00d803f007a188400a80a905924174ab29191005a004c057402d8066001c00d8621007e00f401080a90592063407380e503624174ab291910dfa045c01680090cfe4b3a017c033000e006c01f8621007a041200bc0470066001c00d803f005a188401e8015005e0bd40c680172aee4d8c0544047800e00cc00d803f007a18840cf805f031a1bfc16480a8805b00cc003801b0256188401e802d031a0394abb8085059900b6003801b0256188401e802d05920b340a280a8805f005414382f48037001c0ac8033031655dc00d8020801f0224007401b80664ab4017818b01ce1404023801b005a039484681c1258249949578ef702ea052c0704047800e00cc956818b0036034c0ec80b0807b00cc01e8006807f1414283802f01ce063201ec1b528dd00ce019803d0e5200fc003860b0cbe044c05a934f170100fe003860b04ae0b8409a403d806600f40aa80070e52182c32f825726462dca01ec0f3000e18840198741002a01f40b2803d0a0e025c01f86ef21c602a201fc021000e18840b28507024a07fc3a0803f03ee06cc06692910f0e03840238f52819b4b4450b87431a29025e0038621036d01f601987410246140c03e86671e3d01f601987410246140c03e86671d0501f60198741000e01f404b836b0246140c0c886571c45025e01080070c4201f40f9929100661d0416f82f105d6) (ReplayFast.packedGroup 5 0x140098735001a316c0088019059237cc26f801715d20f7402481fb2321003e006801908a2001a004c00500261cd40068c5b00220054003804f0012009c00b81a50302037c16c837b01d600842008107044a2cd413e80e2801b004c0068005001e11dc0088be70012009c00c84df002e001c3118023003a01243e380890ac2037c014816e803b005c0048023001a0014009800f029e004400c82c91be61cd4573926105ea06940e5400d800a004c00784770012004400c84df001a18149a3400d801e00143a980110032137c00980490e6a0f6c320879b05be2f9c16480070c4609ac0e5872306160032007c0130022006426f8007002a0f9c16f8623001e072c328816c801f004400c84df000a4644009873506de087a006c009004e001c0e292f3001d002600c8007000a007c311818f0b0600842c880110f96004c2a6846f087a035c01382c909be005c00a800903a6096465888890ca20ad40b683f500ae07840e58335166a0f841b081c9001a0a540174009800a004c00c8007003e188c0c7858300421644008854d08de15a407380d7004e37cc26f8735014600741ed8d85001200b40158651026d00b607f802c803b001400f825d0022006416480130e6a34143cd801d05d900b60328013077600c4016822904563902018c013077639a47618fcb06920aca00fc013000a15342378027002200646f984df268e3d3ca4e8049000a4d1c2c280210a9a039c06b8b33278e15a400880130776001c044882d036a071416f818f003e0e8c004802b01fe00b47e180870c523b0a016c341239900ae00983bb1c963c0c77f8ea8804f004400c82c909be001402481e50ca2522a000c0110002009c68380411b61009e0158e8f004e33ca015c0111a0601046d340279d1e13b465d40019c2e380c0008df509da3842011c0050026001c0da82df01020be200cc0170026001c00a8621017d005e0088007012200640158095019e03742db80c709ca188465b80310a02003a008c011011e025406780dd16e216dc0108ba104fa2432008c0051582004417180230cae005a011c011017202a200bd2c3000d004600b8011000e06d400280130e6a01fc04082df029e511c51283ed278e12fc0cc4017800e00440028013222642bc00b80a9036a00ca00bc005232255dc02d4011805a0114048802b012a037465b815702461404036400580260eec0038017031e18840028023004e008414a80fb007a2f9c26f8e7b0a8600dc818806f0dea40bc01a86b50ade08e403a82330eda0cdc8bd88030dfa05fc2c580110a5240a201bc007002e00143108023004e00f426f8be7071a00842b88013000e))) (q (q (ReplayFast.packedGroup 4 0x2ca038020805700a40098001009600740148003002e0044010802b271600b402880ad154d00b695480208057007495481548053002c00b8011002600a400e802104aa00240e1940704fa1944013c01d0012009a014c01d001202cc0aa827d213e1a2c131807712a602b4013c4df0b5e076c83a400b804204fc0054025816606848e7400b803a0024012800b1385009600e8edf04aa513c00e8255002e0044004800b0f5e007c0568532804738c45b64021803a00244b180130046070c0108b1c804700740048963049e00ec58680218ca209f426f85af1dfa00740a6401f809a0076009802480071b6400180070026009407b8b848007007400a874107761b64001401d8dca1b6437380230042111c00e8065003e3752010c01301b2008436c807b00520a0401340298bca050c013c0090239008e99e80218db2008409a401f8916007c2444021870a1b640048447222e275200fc22b00d100761c284470e4e0f2a000c2f30001006639d8000802f0ba400040138e7a0002008c2ef0001003e16e8000801b27fc18393210b7d002620c8000800f100c000400580021cf405d4001802e003c0088015000e003402780270032137c2a182c9000a004c39a800905ea0f7c1f08d05232225fc02b9531031e2cd40008ef31b0e01e418f8f0a802f) (ReplayFast.packedGroup 3 0x38547038cd101f23832001c01d0046007c00580170022006401080050006055404581348007000c006933d01ea007402980ad1555003600e8c7b09063292002c01d0042008c00f8005255231ea002c01d003e1a3c002815524560542002c021267a0012001c0032601001600e801309be002c00f849d004600040088019000e00242d782631dfa001479991d703d6006c0dd816518d200340e84023803a007c00580170022004c00480211386275403d8fd9289625744a380ad0842009a00fc01f004600a43a080070012009200fc01d004600244de801f023e35b2011c029004200ac016801d02aa001c05e8022805b)) (q (ReplayFast.packedGroup 2 0x4eb45c0400380120084000807b000602644bc40038006001402a8020800700240108001193e000c4ee400d803a26fa005c01d1901001600e81550002008400492a90221000e0a182810155000600e80070012008400980010022003c00b800b003e008c0018b8516e61a3c0a1807b24563f645b3865102d2) (ReplayFast.packedGroup 1 0x150002000c002800b04fa002400682731b45000e002800100061ccc004824f09062742001c00700120084000800313a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41519 : (runProg 6 (evenMask 217) (s41519,get4 s41519 0) p41519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h64 h84 h94 h107 h110 h112 h116 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s41519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7713,(R u1 Z4 1)⟩,⟨Z653,Z4953,Z653,Z653⟩,⟨(R u84 Z1428 84),(R Z5639 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2204 43),Z7079,(R u43 Z2204 43),(R u43 Z2204 43)⟩⟩,⟨⟨(R u84 Z184 84),Z4256,Z7824,(R u84 Z184 84)⟩,⟨Z811,(R Z5235 u100 100),Z811,Z811⟩,⟨Z1604,(R (R Z5780 u115 115) u120 120),Z1604,Z1604⟩,⟨(R u48 Z2472 48),(R Z7253 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u7 Z344 7),Z4516,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,(R Z5370 u120 120),Z1049,Z1049⟩,⟨(R (R Z1813 u100 100) u107 107),Z6823,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2888,Z7418,Z2888,Z2888⟩⟩,⟨⟨Z522,(R Z4814 u100 100),Z522,Z522⟩,⟨(R Z1232 u120 120),(R (R Z5494 u114 114) u115 115),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2010 71),Z6927,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3378,Z7553,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7743 u28 28),(R u65 Z25 65)⟩,⟨(R u110 Z693 110),(R Z4985 u114 114),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5666 u100 100) u114 114),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u124 Z2284 124),(R Z7133 u28 28),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z271,(R Z4303 u120 120),Z271,Z271⟩,⟨Z864,(R Z5265 u120 120),Z864,Z864⟩,⟨Z1659,(R (R Z5857 u114 114) u120 120),Z1659,Z1659⟩,⟨(R (R Z2556 u114 114) u115 115),Z7282,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u1 Z401 1),Z4586,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5409 u115 115) u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7452 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z561,(R Z4839 u100 100),Z561,Z561⟩,⟨Z1288,(R Z5522 u100 100),Z1288,Z1288⟩,⟨(R u48 Z2038 48),Z6975,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R Z7763 u28 28),(R u1 Z41 1)⟩,⟨(R u71 Z739 71),(R Z5015 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1557,(R (R Z5701 u100 100) u115 115),Z1557,Z1557⟩,⟨Z2334,(R Z7178 u28 28),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z308 7),Z4392,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z938 u20 20),Z5309,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,⟨Z2757,Z7327,Z2757,Z2757⟩⟩,⟨⟨Z453,(R Z4745 u114 114),Z453,Z453⟩,⟨(R u7 Z1141 7),Z5433,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1923,Z6878,Z1923,Z1923⟩,⟨Z3211,Z7479,Z3211,Z3211⟩⟩,⟨⟨Z588,Z4864,Z588,Z588⟩,⟨Z1355,(R Z5563 u120 120),Z1355,Z1355⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7002,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3500,(R Z7645 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u100 100),Z7784,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u48 Z774 48),(R Z5051 u120 120),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1584,(R Z5742 u114 114),Z1584,Z1584⟩,⟨(R u48 Z2409 48),(R Z7217 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1007 84),Z5348,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1760 u100 100),(R Z6769 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2834,Z7371,Z2834,Z2834⟩⟩,⟨⟨Z485,(R Z4787 u100 100),Z485,Z485⟩,⟨Z1182,(R Z5458 u114 114),Z1182,Z1182⟩,⟨Z1963,Z6900,Z1963,Z1963⟩,⟨Z3318,(R Z7524 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z620,Z4900,Z620,Z620⟩,⟨Z1384,(R Z5603 u115 115),Z1384,Z1384⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7043 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3606,Z7675,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,Z7720,(R u1 Z9 1)⟩,⟨(R (R Z674 u46 46) u142 142),(R Z4961 u115 115),(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,⟨Z1432,(R (R Z5644 u115 115) u120 120),Z1432,Z1432⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z7097 u28 28),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4266 u100 100),Z7831,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z825 1),(R Z5247 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5787 u120 120),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z7259,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4535 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1064,(R Z5377 u115 115),Z1064,Z1064⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6840 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7429,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z543 u107 107),Z4822,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1245 57),(R (R Z5500 u115 115) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2018 71),Z6937,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3915,(R Z7748 u28 28),(R u65 Z29 65)⟩,⟨(R u7 Z707 7),Z4990,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,(R Z5671 u100 100),Z1484,Z1484⟩,⟨Z2310,Z7145,Z2310,Z2310⟩⟩,⟨⟨Z290,(R Z4322 u100 100),Z290,Z290⟩,⟨Z883,Z5273,Z883,Z883⟩,⟨(R u1 Z1672 1),(R Z5865 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7297 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4640 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,(R Z5416 u120 120),Z1108,Z1108⟩,⟨Z1894,Z6859,Z1894,Z1894⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7456,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z575,(R Z4845 u100 100),Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5528 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u48 Z2047 48),Z6985,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3445,Z7606,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,Z7770,(R u1 Z45 1)⟩,⟨(R u71 Z746 71),Z5020,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,Z5709,Z1563,Z1563⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7191,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4419,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z945 84),(R Z5321 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1717,Z6740,Z1717,Z1717⟩,⟨(R (R Z2766 u118 118) u125 125),Z7347,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z461,Z4750,Z461,Z461⟩,⟨(R u7 Z1148 7),Z5439,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7494,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z592,(R Z4878 u115 115),Z592,Z592⟩,⟨Z1361,(R (R Z5578 u115 115) u120 120),Z1361,Z1361⟩,⟨(R u57 Z2102 57),Z7006,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3506,(R Z7649 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,Z7791,(R u71 (R u65 Z115 65) 71)⟩,⟨Z787,Z5200,Z787,Z787⟩,⟨Z1589,(R Z5747 u120 120),Z1589,Z1589⟩,⟨Z2415,(R Z7228 u28 28),Z2415,Z2415⟩⟩,⟨⟨(R u71 Z332 71),(R Z4483 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5353 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6787,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2848,Z7384,Z2848,Z2848⟩⟩,⟨⟨Z489,Z4795,Z489,Z489⟩,⟨Z1202,Z5463,Z1202,Z1202⟩,⟨Z1977,Z6906,Z1977,Z1977⟩,⟨Z3325,(R Z7528 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z628,Z4929,Z628,Z628⟩,⟨Z1389,Z5609,Z1389,Z1389⟩,⟨Z2166,(R Z7058 u28 28),Z2166,Z2166⟩,⟨Z3611,(R Z7690 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z7734 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4967 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u124 Z1436 124),(R Z5653 u100 100),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u43 Z2246 43),(R Z7118 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4272,Z7843,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z845 65),(R (R Z5253 u100 100) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,(R Z5827 u114 114),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z7267,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4565 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1073,(R Z5391 u114 114),Z1073,Z1073⟩,⟨Z1823,(R Z6844 u28 28),Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z7441,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,Z4828,Z547,Z547⟩,⟨(R u121 Z1270 121),(R Z5507 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6942,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3412,Z7582,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3976,(R Z7753 u28 28),(R u65 Z33 65)⟩,⟨(R u7 Z716 7),(R (R Z4996 u100 100) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1494 u94 94),(R (R Z5684 u100 100) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7153,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z295,Z4332,Z295,Z295⟩,⟨(R u84 Z892 84),(R Z5287 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z6715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7302,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4699 u115 115) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5421,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1902,Z6865,Z1902,Z1902⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7463,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z579,Z4851,Z579,Z579⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5536 u114 114),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6992 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3469,Z7618,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,Z7775,(R u65 Z65 65)⟩,⟨Z754,Z5035,Z754,Z754⟩,⟨Z1574,(R Z5714 u120 120),Z1574,Z1574⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7197,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4427,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z998 84),Z5326,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,Z6744,Z1724,Z1724⟩,⟨(R Z2771 u125 125),(R Z7356 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z472,Z4773,Z472,Z472⟩,⟨(R u71 Z1163 71),(R Z5444 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6891 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3256,Z7506,Z3256,Z3256⟩⟩,⟨⟨Z596,(R (R Z4889 u114 114) u115 115),Z596,Z596⟩,⟨Z1370,(R Z5590 u100 100),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z7017,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3522,Z7656,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z4120,Z7798,Z141⟩,⟨Z798,Z5214,Z798,Z798⟩,⟨Z1594,(R Z5763 u115 115),Z1594,Z1594⟩,⟨(R (R Z2449 u107 107) u112 112),Z7241,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4491 u100 100) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5359 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u43 Z1770 43),Z6795,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2865,Z7400,Z2865,Z2865⟩⟩,⟨⟨Z493,Z4800,Z493,Z493⟩,⟨(R Z1207 u20 20),Z5469,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6911,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,Z7534,Z3353,Z3353⟩⟩,⟨⟨Z641,(R Z4940 u100 100),Z641,Z641⟩,⟨Z1393,(R Z5614 u120 120),Z1393,Z1393⟩,⟨Z2177,Z7063,Z2177,Z2177⟩,⟨Z3635,(R Z7694 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R Z7738 u28 28),(R u65 Z20 65)⟩,⟨Z683,(R Z4979 u100 100),Z683,Z683⟩,⟨(R u124 (R u84 Z1440 84) 124),(R Z5659 u100 100),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨(R u48 Z2253 48),(R Z7129 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z267,Z4283,Z267,Z267⟩,⟨(R u65 Z853 65),Z5258,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5836 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2524 57),Z7274,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z387,Z4576,Z387,Z387⟩,⟨Z1077,Z5396,Z1077,Z1077⟩,⟨Z1831,Z6849,Z1831,Z1831⟩,⟨(R u121 Z2956 121),(R Z7447 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z553,Z4834,Z553,Z553⟩,⟨(R u121 Z1277 121),Z5513,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2032 48),(R Z6961 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3420,(R Z7591 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R Z7758 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z723 7),(R Z5001 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5695 u100 100) u114 114) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2325 110),Z7160,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u7 Z302 7),Z4368,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z915 u114 114),(R Z5302 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7315,Z2735,Z2735⟩⟩,⟨⟨Z440,Z4738,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5427,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z6871,Z1914,Z1914⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7470,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z583,Z4858,Z583,Z583⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5546 u115 115),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6996 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3473,(R Z7633 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,Z7779,(R u65 Z69 65)⟩,⟨(R u48 Z768 48),(R Z5046 u114 114),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1580,Z5731,Z1580,Z1580⟩,⟨(R u48 Z2403 48),Z7204,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u71 Z324 71),Z4468,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5337 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1734,Z6758,Z1734,Z1734⟩,⟨Z2830,Z7364,Z2830,Z2830⟩⟩,⟨⟨Z479,(R Z4779 u115 115),Z479,Z479⟩,⟨(R u71 Z1171 71),(R Z5450 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u110 Z1955 110),Z6895,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7516,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z602,(R Z4894 u115 115),Z602,Z602⟩,⟨Z1377,(R (R Z5595 u100 100) u120 120),Z1377,Z1377⟩,⟨Z2145,Z7024,Z2145,Z2145⟩,⟨Z3546,Z7667,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4212,Z7812,(R Z164 u20 20)⟩,⟨(R Z807 u112 112),Z5221,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1600,(R Z5775 u114 114),Z1600,Z1600⟩,⟨(R Z2453 u107 107),(R Z7249 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4496 u100 100) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,Z5365,Z1032,Z1032⟩,⟨Z1777,(R Z6808 u28 28),Z1777,Z1777⟩,⟨(R (R Z2874 u115 115) u120 120),Z7411,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4808 u115 115),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u84 Z1219 84),(R Z5483 u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1995 7),(R Z6922 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,Z7540,Z3372,Z3372⟩⟩,⟨⟨Z649,(R Z4947 u115 115),Z649,Z649⟩,⟨(R u124 Z1424 124),Z5628,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u43 Z2196 43),Z7075,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3644,Z7705,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7714,(R u1 Z5 1)⟩,⟨Z654,(R Z4954 u100 100),Z654,Z654⟩,⟨(R u124 (R u84 Z1429 84) 124),(R (R Z5640 u114 114) u120 120),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R u43 Z2207 43),(R Z7085 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩⟩,⟨⟨(R Z189 u100 100),Z4258,Z7826,(R Z189 u100 100)⟩,⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,(R Z5782 u115 115),Z1605,Z1605⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7254 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z361 71),Z4523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,Z5372,Z1051,Z1051⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6829 u28 28),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7424 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z525,Z4816,Z525,Z525⟩,⟨Z1235,(R Z5495 u114 114),Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z6928,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3380,Z7554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7744 u28 28),(R u65 Z26 65)⟩,⟨(R u110 Z696 110),(R Z4986 u115 115),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5667 u100 100) u115 115),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),(R Z7134 u28 28),(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩⟩,⟨⟨Z287,Z4311,Z287,Z287⟩,⟨Z869,Z5267,Z869,Z869⟩,⟨(R u1 Z1663 1),(R Z5859 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7283,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z405 1),Z4587,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5411 u115 115),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z6856,Z1879,Z1879⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7453,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z564,(R Z4841 u100 100),Z564,Z564⟩,⟨Z1296,(R Z5524 u100 100),Z1296,Z1296⟩,⟨(R u48 Z2041 48),Z6976,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3428,Z7598,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R Z7765 u28 28),(R u1 Z42 1)⟩,⟨(R u71 Z740 71),(R Z5016 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,(R (R Z5702 u100 100) u120 120),Z1558,Z1558⟩,⟨Z2336,Z7181,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z309 7),(R Z4403 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z940 u20 20),(R Z5315 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1713,Z6732,Z1713,Z1713⟩,⟨Z2758,(R Z7333 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z456,(R Z4746 u115 115),Z456,Z456⟩,⟨(R u7 Z1143 7),Z5435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,Z6884,Z1924,Z1924⟩,⟨Z3231,Z7480,Z3231,Z3231⟩⟩,⟨⟨Z589,(R Z4865 u120 120),Z589,Z589⟩,⟨Z1358,(R (R Z5572 u114 114) u115 115),Z1358,Z1358⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7003,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,Z7787,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u48 Z777 48),Z5053,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1585,(R Z5743 u115 115),Z1585,Z1585⟩,⟨(R u48 Z2411 48),Z7220,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4475 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1008 84),(R Z5349 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6773,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2836,Z7377,Z2836,Z2836⟩⟩,⟨⟨Z486,Z4789,Z486,Z486⟩,⟨Z1184,(R Z5459 u115 115),Z1184,Z1184⟩,⟨(R u110 Z1965 110),Z6903,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3319,(R Z7525 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,(R Z4902 u120 120),Z621,Z621⟩,⟨Z1386,Z5604,Z1386,Z1386⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7047,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3608,Z7677,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7722,(R u1 Z13 1)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4963 u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u124 Z1433 124),(R Z5646 u115 115),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2242,Z7101,Z2242,Z2242⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4267 u100 100),Z7834,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z827 1),(R Z5248 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5823 u114 114) u115 115),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7261,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z365 71),Z4540,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1067,Z5378,Z1067,Z1067⟩,⟨Z1819,(R Z6841 u28 28),Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7434 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4823 u120 120),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1248 57),(R Z5502 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z6939,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3927 u100 100),(R Z7749 u28 28),(R u65 Z30 65)⟩,⟨(R u7 Z710 7),(R Z4991 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R (R Z5681 u100 100) u114 114),Z1485,Z1485⟩,⟨Z2313,Z7146,Z2313,Z2313⟩⟩,⟨⟨Z292,(R Z4324 u100 100),Z292,Z292⟩,⟨(R Z885 u20 20),(R Z5274 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1680 u161 161),(R (R Z5867 u115 115) u120 120),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2629,Z7298,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z422 65),Z4647,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z5418,Z1114,Z1114⟩,⟨Z1895,Z6860,Z1895,Z1895⟩,⟨(R u57 Z3031 57),Z7457,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z576,(R (R Z4846 u100 100) u120 120),Z576,Z576⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5529 u100 100) u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2048 48),Z6986,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3446,Z7612,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u115 115),Z7771,(R u65 Z62 65)⟩,⟨(R u71 Z748 71),(R Z5030 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1564,(R Z5711 u114 114),Z1564,Z1564⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7192 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4420,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z948 84),(R Z5322 u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1718,Z6741,Z1718,Z1718⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7353 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z462,Z4769,Z462,Z462⟩,⟨(R u7 Z1149 7),(R Z5440 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7495,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z593,Z4879,Z593,Z593⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5580 u115 115),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),Z7008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,(R Z7651 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,Z7793,(R u71 (R u65 Z125 65) 71)⟩,⟨Z790,Z5208,Z790,Z790⟩,⟨Z1590,Z5749,Z1590,Z1590⟩,⟨(R u43 Z2418 43),Z7232,(R u43 Z2418 43),(R u43 Z2418 43)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4484 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5355 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨Z2849,Z7385,Z2849,Z2849⟩⟩,⟨⟨Z490,(R Z4796 u120 120),Z490,Z490⟩,⟨(R Z1203 u20 20),Z5465,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6907 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7530 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z631,(R Z4932 u115 115),Z631,Z631⟩,⟨Z1390,(R Z5611 u114 114),Z1390,Z1390⟩,⟨(R u110 Z2167 110),Z7059,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3613,(R Z7691 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R Z7735 u28 28),(R u1 Z17 1)⟩,⟨Z679,Z4971,Z679,Z679⟩,⟨(R u84 Z1437 84),(R Z5655 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7122,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4275,Z7850,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z847 65),(R Z5254 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,(R (R Z5829 u115 115) u120 120),Z1640,Z1640⟩,⟨(R u57 Z2515 57),Z7268,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4566 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1074,(R Z5392 u115 115),Z1074,Z1074⟩,⟨Z1825,(R Z6845 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z7444 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z548,Z4830,Z548,Z548⟩,⟨(R u121 Z1271 121),(R Z5509 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2024,(R Z6949 u28 28),Z2024,Z2024⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3988,(R Z7754 u28 28),(R u65 Z34 65)⟩,⟨(R u7 Z719 7),(R (R Z4997 u100 100) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5686 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7154,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z296,Z4339,Z296,Z296⟩,⟨(R u84 Z901 84),Z5288,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6716,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7303,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4707 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5423,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1903,Z6866,Z1903,Z1903⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7464,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z580,(R Z4853 u114 114),Z580,Z580⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5537 u115 115),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6993 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3470,Z7619,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,Z7776,(R u65 Z66 65)⟩,⟨Z758,(R (R Z5042 u114 114) u115 115),Z758,Z758⟩,⟨Z1577,Z5716,Z1577,Z1577⟩,⟨(R (R u110 Z2396 110) u112 112),Z7198,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩⟩,⟨⟨(R u71 Z320 71),Z4439,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5328 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1725,Z6749,Z1725,Z1725⟩,⟨Z2825,(R Z7357 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z476,Z4774,Z476,Z476⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1951,Z6892,Z1951,Z1951⟩,⟨Z3257,Z7508,Z3257,Z3257⟩⟩,⟨⟨Z597,(R Z4890 u114 114),Z597,Z597⟩,⟨Z1372,(R (R Z5592 u100 100) u114 114),Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z7018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3524,Z7657,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z4200,Z7799,Z156⟩,⟨Z801,(R Z5217 u115 115),Z801,Z801⟩,⟨Z1595,(R Z5765 u120 120),Z1595,Z1595⟩,⟨(R (R Z2450 u107 107) u112 112),Z7242,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4492 u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5360 u100 100) u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1771,(R Z6796 u28 28),Z1771,Z1771⟩,⟨Z2866,(R Z7401 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z496,(R Z4801 u100 100),Z496,Z496⟩,⟨(R u84 Z1209 84),(R Z5470 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),Z6912,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z7535,Z3355,Z3355⟩⟩,⟨⟨Z644,Z4942,Z644,Z644⟩,⟨Z1421,Z5616,Z1421,Z1421⟩,⟨(R u110 Z2180 110),Z7064,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3637,(R Z7696 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7740 u28 28),(R u65 Z21 65)⟩,⟨(R u110 Z685 110),Z4980,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1447,(R (R Z5660 u100 100) u120 120),Z1447,Z1447⟩,⟨(R u48 Z2255 48),(R Z7130 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z268,(R Z4295 u115 115),Z268,Z268⟩,⟨(R u65 Z854 65),(R Z5262 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5853 u114 114) u115 115),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2525 57),Z7278,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4578 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1079,(R (R Z5403 u114 114) u115 115),Z1079,Z1079⟩,⟨Z1833,Z6850,Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R Z7448 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z555,(R Z4835 u120 120),Z555,Z555⟩,⟨(R u121 Z1279 121),(R Z5515 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z6964,Z2033,Z2033⟩,⟨Z3422,(R Z7592 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R Z7759 u28 28),(R u1 Z38 1)⟩,⟨(R u7 Z725 7),(R Z5007 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R (R Z5697 u100 100) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2326 110),Z7162,(R u110 Z2326 110),(R u110 Z2326 110)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4374 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,(R Z5303 u115 115),Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z6721 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7322 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z441,(R Z4739 u100 100),Z441,Z441⟩,⟨(R u7 Z1135 7),(R Z5428 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z6873,Z1919,Z1919⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7474,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z584,Z4860,Z584,Z584⟩,⟨Z1341,(R Z5548 u120 120),Z1341,Z1341⟩,⟨Z2083,(R Z6997 u28 28),Z2083,Z2083⟩,⟨Z3489,Z7636,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,Z7781,(R u65 Z70 65)⟩,⟨Z770,(R Z5047 u115 115),Z770,Z770⟩,⟨Z1581,(R (R Z5738 u114 114) u115 115),Z1581,Z1581⟩,⟨(R u48 Z2404 48),(R Z7205 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4470 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1004 84),(R Z5340 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1735,Z6760,Z1735,Z1735⟩,⟨Z2831,Z7365,Z2831,Z2831⟩⟩,⟨⟨Z480,Z4780,Z480,Z480⟩,⟨(R u71 Z1172 71),(R (R Z5451 u100 100) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,Z6896,Z1957,Z1957⟩,⟨(R (R Z3261 u125 125) u128 128),Z7518,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4895 u115 115) u120 120),Z609,Z609⟩,⟨Z1378,(R Z5597 u100 100),Z1378,Z1378⟩,⟨Z2151,Z7026,Z2151,Z2151⟩,⟨Z3547,Z7668,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4216,Z7818,(R Z165 u20 20)⟩,⟨(R Z808 u112 112),Z5222,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1601,(R (R Z5776 u114 114) u120 120),Z1601,Z1601⟩,⟨(R u48 Z2459 48),(R Z7250 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4502 u100 100) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1044,(R Z5367 u114 114),Z1044,Z1044⟩,⟨(R u43 Z1779 43),Z6811,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2875 u120 120),(R Z7413 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4810 u120 120),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u84 Z1220 84),Z5484,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z6923,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z7546,Z3373,Z3373⟩⟩,⟨⟨Z650,Z4948,Z650,Z650⟩,⟨(R u84 Z1425 84),(R Z5629 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u43 Z2198 43),Z7076,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3645,Z7706,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7718,(R u1 Z6 1)⟩,⟨Z657,Z4956,Z657,Z657⟩,⟨(R u124 Z1430 124),(R Z5642 u114 114),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u43 Z2209 43),Z7089,(R u43 Z2209 43),(R u43 Z2209 43)⟩⟩,⟨⟨Z194,Z4259,Z7827,Z194⟩,⟨(R u1 Z817 1),Z5243,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R Z5783 u120 120),Z1606,Z1606⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7256 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z362 71),Z4524,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,Z5374,Z1053,Z1053⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6833,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7427,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z540,Z4818,Z540,Z540⟩,⟨(R u57 Z1239 57),(R (R Z5496 u114 114) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),Z6933,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3895,(R Z7745 u28 28),(R u65 Z27 65)⟩,⟨(R Z699 u94 94),Z4987,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5668 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2295,(R Z7136 u28 28),Z2295,Z2295⟩⟩,⟨⟨Z288,Z4318,Z288,Z288⟩,⟨Z873,Z5269,Z873,Z873⟩,⟨(R u1 Z1666 1),(R (R Z5861 u114 114) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7284,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4628 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,(R Z5412 u120 120),Z1103,Z1103⟩,⟨Z1883,Z6857,Z1883,Z1883⟩,⟨Z3018,Z7454,Z3018,Z3018⟩⟩,⟨⟨Z573,(R (R Z4843 u100 100) u114 114),Z573,Z573⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5526 u100 100) u114 114),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2042,Z6978,Z2042,Z2042⟩,⟨Z3441,Z7599,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R Z7767 u28 28),(R u1 Z43 1)⟩,⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R Z5704 u100 100),Z1559,Z1559⟩,⟨(R Z2347 u125 125),Z7182,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4411 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z942 u20 20),Z5317,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1714,Z6733,Z1714,Z1714⟩,⟨Z2761,Z7337,Z2761,Z2761⟩⟩,⟨⟨Z457,Z4747,Z457,Z457⟩,⟨(R u7 Z1145 7),(R Z5437 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,Z6885,Z1925,Z1925⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7482,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z590,Z4867,Z590,Z590⟩,⟨Z1359,(R (R Z5574 u114 114) u120 120),Z1359,Z1359⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7004,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3503,(R Z7647 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,Z7788,(R u7 (R u1 Z100 1) 7)⟩,⟨Z779,(R Z5055 u120 120),Z779,Z779⟩,⟨Z1586,(R (R Z5744 u115 115) u120 120),Z1586,Z1586⟩,⟨(R u43 Z2412 43),Z7221,(R u43 Z2412 43),(R u43 Z2412 43)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4476 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5351,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6783 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2842,Z7378,Z2842,Z2842⟩⟩,⟨⟨Z487,(R Z4793 u114 114),Z487,Z487⟩,⟨Z1191,Z5460,Z1191,Z1191⟩,⟨(R u110 Z1968 110),Z6904,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3321,(R Z7526 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z623,(R Z4925 u100 100),Z623,Z623⟩,⟨Z1387,(R Z5605 u120 120),Z1387,Z1387⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7048,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3609,(R Z7688 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7723,(R u1 Z14 1)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4965,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1434 84),(R Z5647 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7103,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4268 u100 100),Z7837,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z830 1),(R Z5250 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5824 u114 114),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7264,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z366 71),(R Z4544 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1070,(R Z5379 u120 120),Z1070,Z1070⟩,⟨Z1820,(R Z6842 u28 28),Z1820,Z1820⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4825,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1265 121),(R Z5503 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),Z6940,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,(R Z7750 u28 28),(R u65 Z31 65)⟩,⟨(R u7 Z713 7),(R Z4992 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,(R (R Z5682 u100 100) u115 115),Z1487,Z1487⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7148,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z293,Z4328,Z293,Z293⟩,⟨(R Z887 u20 20),Z5276,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5870 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7300,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z4648,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),(R Z5419 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1897,Z6863,Z1897,Z1897⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7458,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z577,(R Z4848 u100 100),Z577,Z577⟩,⟨Z1322,(R Z5531 u100 100),Z1322,Z1322⟩,⟨Z2053,Z6987,Z2053,Z2053⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4031 u115 115),Z7772,(R u65 Z63 65)⟩,⟨(R u71 Z749 71),(R Z5031 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R Z5712 u115 115),Z1566,Z1566⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7195,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4421 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z969 u115 115),Z5323,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1720,Z6742,Z1720,Z1720⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7354 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z465,Z4770,Z465,Z465⟩,⟨(R u71 Z1158 71),Z5442,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6889,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3254,(R Z7502 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z594,(R Z4880 u120 120),Z594,Z594⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5587 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2117 121),Z7010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,Z7654,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,Z7795,(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,Z5209,Z795,Z795⟩,⟨Z1591,(R Z5751 u120 120),Z1591,Z1591⟩,⟨Z2441,Z7235,Z2441,Z2441⟩⟩,⟨⟨Z334,(R (R Z4489 u100 100) u114 114),Z334,Z334⟩,⟨(R u84 Z1013 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1766,Z6789,Z1766,Z1766⟩,⟨Z2850,Z7389,Z2850,Z2850⟩⟩,⟨⟨Z491,Z4798,Z491,Z491⟩,⟨(R Z1205 u20 20),(R Z5467 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z6909,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7532,Z3351,Z3351⟩⟩,⟨⟨Z632,(R Z4934 u120 120),Z632,Z632⟩,⟨Z1391,(R Z5612 u115 115),Z1391,Z1391⟩,⟨(R u110 Z2173 110),Z7061,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3632,(R Z7692 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z7736 u28 28),(R u1 Z18 1)⟩,⟨Z680,(R Z4976 u120 120),Z680,Z680⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R Z5657 u100 100) u114 114),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7124,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4276,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5255 u100 100) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5831 u115 115),Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z7272,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4568 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1075,Z5393,Z1075,Z1075⟩,⟨Z1827,(R Z6847 u28 28),Z1827,Z1827⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7445 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z550,(R Z4832 u114 114),Z550,Z550⟩,⟨(R u121 Z1274 121),Z5510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6953,Z2030,Z2030⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3990,(R Z7755 u28 28),Z35⟩,⟨(R u7 Z720 7),(R Z4998 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5693 u100 100) u114 114) u115 115),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2322 110),Z7158,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨Z297,Z4340,Z297,Z297⟩,⟨(R u84 Z902 84),Z5291,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z7313,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z4734,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5425 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1909,Z6869,Z1909,Z1909⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7468,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z581,(R Z4854 u115 115),Z581,Z581⟩,⟨(R Z1338 u122 122),(R Z5539 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6994 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3471,Z7620,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,Z7777,(R u65 Z67 65)⟩,⟨Z761,(R Z5043 u114 114),Z761,Z761⟩,⟨Z1578,(R Z5726 u114 114),Z1578,Z1578⟩,⟨Z2401,Z7199,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z321 71),(R Z4451 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),Z5332,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1726,(R Z6754 u28 28),Z1726,Z1726⟩,⟨Z2826,(R Z7359 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z477,Z4776,Z477,Z477⟩,⟨(R u71 Z1167 71),(R (R Z5448 u100 100) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z1952 110),Z6893,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7512 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z598,(R (R Z4891 u114 114) u120 120),Z598,Z598⟩,⟨Z1373,(R (R Z5593 u100 100) u115 115),Z1373,Z1373⟩,⟨(R Z2131 u107 107),Z7022,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3525,Z7659,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4205 u100 100),Z7808,(R Z162 u20 20)⟩,⟨Z805,Z5218,Z805,Z805⟩,⟨Z1597,Z5767,Z1597,Z1597⟩,⟨(R Z2451 u112 112),Z7244,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4494 u100 100) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),(R Z5362 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u43 Z1773 43),Z6798,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2872 u115 115) u120 120),Z7404,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩⟩,⟨⟨(R u43 Z497 43),Z4805,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1210,Z5472,Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6916,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨Z646,Z4944,Z646,Z646⟩,⟨(R u84 Z1422 84),(R Z5626 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2186 u122 122),(R Z7072 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3641,Z7698,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7741 u28 28),(R u65 Z22 65)⟩,⟨Z689,Z4981,Z689,Z689⟩,⟨Z1461,(R Z5662 u100 100),Z1461,Z1461⟩,⟨Z2257,(R Z7131 u28 28),Z2257,Z2257⟩⟩,⟨⟨Z269,Z4298,Z269,Z269⟩,⟨(R u65 Z856 65),(R Z5263 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z7279,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4579 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,(R (R Z5405 u114 114) u120 120),Z1082,Z1082⟩,⟨Z1836,Z6851,Z1836,Z1836⟩,⟨(R u121 Z2961 121),(R Z7449 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4837,Z557,Z557⟩,⟨(R u121 Z1280 121),(R Z5516 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2035 48),Z6965,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3424,(R Z7593 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u100 100),(R Z7760 u28 28),(R u1 Z39 1)⟩,⟨(R u71 Z733 71),(R Z5009 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z5698 u100 100) u115 115),Z1553,Z1553⟩,⟨(R u110 Z2330 110),Z7163,(R u110 Z2330 110),(R u110 Z2330 110)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4376 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z932,(R (R Z5304 u115 115) u120 120),Z932,Z932⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7325,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,Z4741,Z446,Z446⟩,⟨(R u7 Z1137 7),(R Z5431 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1920,Z6874,Z1920,Z1920⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7476,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z585,(R Z4862 u114 114),Z585,Z585⟩,⟨Z1352,Z5550,Z1352,Z1352⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6998 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3491,Z7637,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u100 100),Z7782,(R u65 Z71 65)⟩,⟨(R u48 Z771 48),(R (R Z5048 u115 115) u120 120),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1582,(R Z5739 u114 114),Z1582,Z1582⟩,⟨(R u48 (R u43 Z2406 43) 48),Z7208,(R u48 (R u43 Z2406 43) 48),(R u48 (R u43 Z2406 43) 48)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4472 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5341,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1743,Z6761,Z1743,Z1743⟩,⟨Z2832,Z7367,Z2832,Z2832⟩⟩,⟨⟨Z482,(R Z4781 u120 120),Z482,Z482⟩,⟨(R u71 Z1174 71),(R Z5453 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z1959 110),Z6897,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3263 u125 125),(R Z7522 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z611,(R Z4897 u115 115),Z611,Z611⟩,⟨Z1379,Z5598,Z1379,Z1379⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7028,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3550,Z7673,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4224,Z7820,(R Z166 u20 20)⟩,⟨(R Z809 u112 112),(R Z5223 u100 100),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1602,(R Z5778 u114 114),Z1602,Z1602⟩,⟨(R u48 Z2461 48),(R Z7251 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4504 u100 100) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1046,(R Z5368 u115 115),Z1046,Z1046⟩,⟨(R u43 Z1782 43),Z6812,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R Z2876 u115 115) u120 120),Z7416,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u43 Z512 43),Z4812,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1222,(R Z5485 u120 120),Z1222,Z1222⟩,⟨(R u7 Z1997 7),Z6925,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,Z7547,Z3375,Z3375⟩⟩,⟨⟨Z651,(R Z4949 u120 120),Z651,Z651⟩,⟨Z1426,Z5631,Z1426,Z1426⟩,⟨(R u43 Z2200 43),Z7077,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3647,Z7708,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7719,(R u1 Z7 1)⟩,⟨Z663,Z4958,Z663,Z663⟩,⟨(R u84 Z1431 84),(R Z5643 u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R u43 Z2210 43) u171 171),Z7091,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4262,Z7829,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z823 1),Z5246,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5785,Z1614,Z1614⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7258,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4530 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,(R Z5376 u114 114),Z1058,Z1058⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z6839 u28 28),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7428,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4821 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1242 57),(R Z5498 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z6936 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,Z7557,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3898,(R Z7747 u28 28),(R u65 Z28 65)⟩,⟨Z705,(R Z4988 u120 120),Z705,Z705⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5669 u100 100) u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2308,Z7139,Z2308,Z2308⟩⟩,⟨⟨Z289,Z4320,Z289,Z289⟩,⟨Z882,(R Z5271 u114 114),Z882,Z882⟩,⟨(R u1 Z1669 1),(R (R Z5863 u115 115) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7291,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4631 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z1893,Z6858,Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7455,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z574,(R (R Z4844 u100 100) u115 115),Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5527 u100 100) u115 115),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2044 48),(R Z6982 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,Z7769,(R u1 Z44 1)⟩,⟨(R u71 Z745 71),(R Z5018 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1560,(R (R Z5706 u100 100) u120 120),Z1560,Z1560⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7183,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4412 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,Z5319,Z943,Z943⟩,⟨Z1715,(R Z6738 u28 28),Z1715,Z1715⟩,⟨Z2764,Z7346,Z2764,Z2764⟩⟩,⟨⟨Z459,(R Z4748 u120 120),Z459,Z459⟩,⟨(R u7 Z1146 7),(R Z5438 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z6886,Z1928,Z1928⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7491 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z591,(R Z4877 u114 114),Z591,Z591⟩,⟨Z1360,(R Z5576 u114 114),Z1360,Z1360⟩,⟨(R u57 Z2100 57),Z7005,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3505,(R Z7648 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,Z7790,(R u7 (R u1 Z101 1) 7)⟩,⟨Z785,(R Z5196 u100 100),Z785,Z785⟩,⟨Z1588,(R Z5746 u115 115),Z1588,Z1588⟩,⟨(R u43 Z2413 43),Z7227,(R u43 Z2413 43),(R u43 Z2413 43)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4482 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1010 84),(R Z5352 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1763 u114 114),Z6786,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2843,Z7383,Z2843,Z2843⟩⟩,⟨⟨Z488,(R Z4794 u115 115),Z488,Z488⟩,⟨Z1197,(R Z5461 u120 120),Z1197,Z1197⟩,⟨(R Z1973 u118 118),Z6905,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3323,(R Z7527 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z625,Z4926,Z625,Z625⟩,⟨Z1388,Z5607,Z1388,Z1388⟩,⟨Z2164,Z7049,Z2164,Z2164⟩,⟨Z3610,(R Z7689 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7733 u28 28),(R u1 Z15 1)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4966,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z5649,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R u43 Z2244 43),Z7112,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4271,Z7841,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z5252 u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R (R Z5825 u114 114) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z7265,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4559,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,Z5381,Z1072,Z1072⟩,⟨Z1822,(R Z6843 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7438,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z546,(R Z4826 u100 100),Z546,Z546⟩,⟨(R u121 Z1268 121),Z5505,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6941,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,Z7581,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R Z7751 u28 28),(R u65 Z32 65)⟩,⟨(R u7 Z714 7),(R Z4994 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,(R Z5683 u100 100),Z1490,Z1490⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7152,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z294,Z4331,Z294,Z294⟩,⟨(R u84 Z891 84),(R Z5286 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z7301,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4674 u114 114) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5420,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1900,Z6864,Z1900,Z1900⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z578,Z4849,Z578,Z578⟩,⟨Z1328,Z5532,Z1328,Z1328⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6988,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4038 u120 120),Z7773,(R u65 Z64 65)⟩,⟨(R u71 Z751 71),(R Z5033 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1569,Z5713,Z1569,Z1569⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7196,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z997 84),(R Z5324 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1723,Z6743,Z1723,Z1723⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7355 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z469,(R Z4772 u100 100),Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5443 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6890,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3255,Z7505,Z3255,Z3255⟩⟩,⟨⟨Z595,Z4882,Z595,Z595⟩,⟨Z1368,(R Z5588 u100 100),Z1368,Z1368⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,Z7655,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4103 u115 115),Z7797,(R u71 (R u65 Z127 65) 71)⟩,⟨Z796,(R Z5210 u100 100),Z796,Z796⟩,⟨Z1592,(R Z5762 u114 114),Z1592,Z1592⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7238 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4490 u100 100) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5358 u100 100) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1768,Z6794,Z1768,Z1768⟩,⟨Z2851,Z7398,Z2851,Z2851⟩⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨Z1206,(R Z5468 u115 115),Z1206,Z1206⟩,⟨(R u7 Z1986 7),Z6910,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩,⟨⟨Z635,Z4936,Z635,Z635⟩,⟨Z1392,Z5613,Z1392,Z1392⟩,⟨(R u110 Z2175 110),Z7062,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3633,(R Z7693 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7737 u28 28),(R u65 Z19 65)⟩,⟨(R u110 Z682 110),Z4978,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u124 Z1439 124),(R (R Z5658 u100 100) u115 115),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u43 Z2251 43),(R Z7128 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z247,Z4282,Z247,Z247⟩,⟨(R u65 Z851 65),(R Z5257 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1653 u94 94),Z5834,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2521 57),Z7273,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z386,(R Z4571 u115 115),Z386,Z386⟩,⟨Z1076,(R Z5394 u120 120),Z1076,Z1076⟩,⟨Z1829,Z6848,Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R Z7446 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z551,(R Z4833 u115 115),Z551,Z551⟩,⟨(R u121 Z1276 121),Z5511,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,Z6955,Z2031,Z2031⟩,⟨Z3417,(R Z7590 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3992,(R Z7756 u28 28),(R u1 Z36 1)⟩,⟨(R u7 Z722 7),(R (R Z4999 u100 100) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5694 u100 100) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2323 110),Z7159,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨Z298,(R Z4358 u120 120),Z298,Z298⟩,⟨(R u84 Z904 84),(R (R Z5300 u114 114) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1700 65),Z6719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,Z7314,Z2731,Z2731⟩⟩,⟨⟨Z436,Z4737,Z436,Z436⟩,⟨Z1129,(R Z5426 u115 115),Z1129,Z1129⟩,⟨Z1911,Z6870,Z1911,Z1911⟩,⟨(R u121 Z3057 121),Z7469,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z582,(R Z4856 u120 120),Z582,Z582⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5545 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6995 u28 28),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3472,Z7623,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,Z7778,(R u65 Z68 65)⟩,⟨(R u48 Z762 48),(R (R Z5044 u114 114) u120 120),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1579,(R Z5729 u120 120),Z1579,Z1579⟩,⟨(R u48 (R u43 Z2402 43) 48),Z7203,(R u48 (R u43 Z2402 43) 48),(R u48 (R u43 Z2402 43) 48)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4459 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1002 84),Z5336,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1729,Z6757,Z1729,Z1729⟩,⟨Z2827,(R Z7361 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z478,(R Z4778 u114 114),Z478,Z478⟩,⟨(R u71 Z1169 71),(R (R Z5449 u100 100) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,Z6894,Z1954,Z1954⟩,⟨(R (R Z3259 u125 125) u128 128),Z7515,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4893 u114 114),Z599,Z599⟩,⟨Z1375,(R Z5594 u100 100),Z1375,Z1375⟩,⟨Z2136,Z7023,Z2136,Z2136⟩,⟨Z3545,Z7661,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,(R Z4208 u100 100),Z7809,Z163⟩,⟨(R Z806 u112 112),(R Z5219 u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1598,(R (R Z5774 u114 114) u115 115),Z1598,Z1598⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7248 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4495 u100 100) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨(R u43 Z1776 43),Z6800,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R Z2873 u115 115) u120 120),Z7405,(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩⟩,⟨⟨Z499,(R Z4807 u114 114),Z499,Z499⟩,⟨(R u84 Z1213 84),(R Z5482 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,Z7538,Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z4946 u114 114),Z647,Z647⟩,⟨Z1423,(R Z5627 u115 115),Z1423,Z1423⟩,⟨(R u43 Z2194 43),Z7073,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3642,Z7699,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R u110 Z691 110),Z4983,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1464,(R Z5664 u100 100),Z1464,Z1464⟩,⟨(R u48 Z2260 48),(R Z7132 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z270,Z4300,Z270,Z270⟩,⟨Z859,Z5264,Z859,Z859⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5856 u114 114) u115 115),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z7280,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4580 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,(R Z5407 u114 114),Z1088,Z1088⟩,⟨(R (R Z1839 u52 52) u164 164),Z6852,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2962 121),(R Z7450 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z559,(R Z4838 u100 100),Z559,Z559⟩,⟨Z1282,(R Z5521 u100 100),Z1282,Z1282⟩,⟨Z2036,(R Z6972 u28 28),Z2036,Z2036⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u100 100),(R Z7762 u28 28),(R u1 Z40 1)⟩,⟨(R u71 Z736 71),Z5011,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R (R (R Z5699 u100 100) u115 115) u120 120),Z1554,Z1554⟩,⟨Z2332,Z7164,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z306 7),Z4391,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z935,(R Z5306 u115 115),Z935,Z935⟩,⟨Z1706,Z6727,Z1706,Z1706⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7326,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z452,Z4743,Z452,Z452⟩,⟨(R u7 Z1139 7),Z5432,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1921,Z6875,Z1921,Z1921⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7478,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨Z587,(R Z4863 u115 115),Z587,Z587⟩,⟨Z1353,(R Z5560 u114 114),Z1353,Z1353⟩,⟨(R u57 Z2089 57),(R Z7000 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,(R Z4075 u100 100),Z7783,Z88⟩,⟨(R u48 Z773 48),(R Z5050 u115 115),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1583,(R (R Z5740 u114 114) u120 120),Z1583,Z1583⟩,⟨(R u48 (R u43 Z2407 43) 48),Z7209,(R u48 (R u43 Z2407 43) 48),(R u48 (R u43 Z2407 43) 48)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4473 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5344,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6764,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2833,Z7370,Z2833,Z2833⟩⟩,⟨⟨Z483,Z4783,Z483,Z483⟩,⟨(R u71 Z1175 71),Z5454,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z1961 110),Z6898,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3317,(R Z7523 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4898 u120 120),Z615,Z615⟩,⟨Z1381,(R Z5602 u114 114),Z1381,Z1381⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7038,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3551,Z7674,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4255,Z7823,(R u84 Z181 84)⟩,⟨(R Z810 u112 112),Z5234,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1603,(R Z5779 u115 115),Z1603,Z1603⟩,⟨(R u48 Z2463 48),(R Z7252 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4510 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1047,Z5369,Z1047,Z1047⟩,⟨Z1788,Z6818,Z1788,Z1788⟩,⟨(R Z2877 u115 115),Z7417,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z514,Z4813,Z514,Z514⟩,⟨(R u84 Z1225 84),Z5487,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2007 71),Z6926,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3376,Z7552,Z3376,Z3376⟩⟩,⟨⟨Z652,Z4952,Z652,Z652⟩,⟨(R u124 Z1427 124),(R (R Z5638 u114 114) u115 115),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u43 Z2202 43),Z7078,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3649,Z7712,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41519 ok41519)
