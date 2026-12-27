import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 7674638242969750470664) (lf 57349)) (node (lf 1008911880453079184) (lf 1035933474257109020) (lf 999906875724578884) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 900822188511789114) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 1103478675124649996) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 106507) (lf 116557292929052) (lf 909804096448970764) (lf 106507)) (node (lf 1908873) (lf 100067101884470) (lf 1908873) (lf 1908873)) (node (lf 981897982089117834) (lf 8486484164185122619456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 663601) (lf 1130507970812559392) (lf 663601) (lf 663601))) (node (node (lf 1204243) (lf 900825487650652224) (lf 82469278236694) (lf 1204243)) (node (lf 3557187619) (lf 7379562419573154644020) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 123158993551456) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 1103489672657010736) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 123154363039840) (lf 8781397866791225835556) (lf 50029725442067)) (node (lf 12685058221) (lf 8043645207327418089526) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 136354072559706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 138004682096728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335429) (lf 3375457) (lf 936823494653034504) (lf 1335429)) (node (lf 8338730055520019054755) (lf 963886874261880860) (lf 127550328864838) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 963872583295090746) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1103478675661520916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 105564659515403) (lf 6125039689778361270292) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 15302492332) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1103475378200330276) (lf 2023603) (lf 2023603))) (node (node (lf 3557007381) (lf 1008916276754251848) (lf 8560009910810986151962) (lf 3557007381)) (node (lf 169328347856916) (lf 13691682868) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 963886876946251860) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 134702925660222) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 1138814) (lf 8781532975879558823974) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 13691699254) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451415) (lf 136354743697528) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 6124985639985762959368) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 5903624713299868942348) (lf 4630585349)) (node (lf 125905692565637) (lf 1035947767908483100) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 136351925076026) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 1103478675795738646) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302667) (lf 963869285364187188) (lf 936830091722801172) (lf 1302667)) (node (lf 3288719399) (lf 1117012565899018330) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 963880279876485192) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 1103475378334548006) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 13691314302) (lf 7674593220167616217120) (lf 3691241495)) (node (lf 12819292311) (lf 1026940573888233524) (lf 12819292311) (lf 12819292311)) (node (lf 48934106603593) (lf 1035944470984310868) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1008905279020367900) (lf 1044928579018358826) (lf 4228112411)) (node (lf 17248559265) (lf 119858981978166) (lf 17248559265) (lf 17248559265)) (node (lf 1008928926708973726) (lf 1103473177297993736) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359035) (lf 7453160220494521352200) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3506559) (lf 693631313126834188) (lf 1105927)) (node (lf 1368229) (lf 16643981340) (lf 1368229) (lf 1368229)) (node (lf 1044949476249731208) (lf 1117004870659801152) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438291535) (lf 1130500273828397082) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 12214255627) (lf 8560009908611962896406) (lf 3288473609)) (node (lf 12819226791) (lf 8043600170231632674868) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 1117002667207360584) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264484952) (lf 1103509463195516966) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214780937) (lf 1117010364392734806) (lf 882793493800976416) (lf 2214780937)) (node (lf 32439015923739) (lf 7084387493895012302902) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288969) (lf 9150621006130030886998) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 134703731114058) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 900822184887795740) (lf 882809986475393086) (lf 1318945)) (node (lf 11953868501719538221060) (lf 918839889582620730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345490593) (lf 137997836812296) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178821) (lf 8560009900915381501960) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 7231979435594699227144) (lf 548869)) (node (lf 2885984291) (lf 981894675969933340) (lf 999906875724726340) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1117004870257147962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099005867797004484) (lf 134699570216972) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1155211) (lf 229383) (lf 5682272796012252938260) (lf 1155211)) (node (lf 10994520702000933650442) (lf 981886984891613242) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 1026943873228472384) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 137999447277600) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1008911876090232839) (lf 909809594007109654) (lf 10403094675)) (node (lf 12550840499) (lf 8265006135112823734324) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 15302492286) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 1103492971191943216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707987) (lf 1867915) (lf 8781532974780047196196) (lf 50031738707987)) (node (lf 69823350956091) (lf 105565330604086) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 15302656096) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 1130534363252768862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1071931485487415304) (lf 1335431)) (node (lf 160531180961796) (lf 1035944469373550620) (lf 999910174259609674) (lf 160531180961796)) (node (lf 44535120453701) (lf 119859250413626) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 1103496267847827476) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 117659288002646) (lf 7674566191972782178324) (lf 253969)) (node (lf 103915460059277) (lf 963886880033259604) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1117004871196672072) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1103486373316771876) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 13422362635) (lf 792718202718519322) (lf 46732801187861)) (node (lf 99517816152213) (lf 8043735278220454035508) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 9150566961834990714964) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 1130517868430622782) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 109962706092060) (lf 1071947978161831974) (lf 10477894764999764770828)) (node (lf 864796144030826654) (lf 8486457137089800208438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 16644030584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 666607516339306504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 6493920523659648335884) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 125359358738460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 7822320312737077985344) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 134700241305622) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 12080021515) (lf 909808494495481876) (lf 1433735)) (node (lf 4228243499) (lf 1867948) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1026943873765343304) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 765699903489130528) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 981883683269722164) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1026940576169934934) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 138002265882694) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 1116991671687872540) (lf 882802289893998640) (lf 6375858207)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 8559964864919107715080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 136348502523915) (lf 7231844329804901122060) (lf 581639)) (node (lf 15637815463) (lf 112162267037748) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1130517866014703642) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 981886982408585274) (lf 747680006213517334) (lf 5436219409)) (node (lf 1450033) (lf 819754096684089396) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 14228750420) (lf 6107619411) (lf 6107619411)) (node (lf 17249018103) (lf 1130500274902138922) (lf 17249018103) (lf 17249018103))) (node (node (lf 5972959253) (lf 1008926172627337306) (lf 87966836375584) (lf 5972959253)) (node (lf 1414162721943142426) (lf 7896044233139708969014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1117010363788755030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 1130531063375659082) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 1008908577555300380) (lf 1044939574134489150) (lf 4362346525)) (node (lf 125907571876035) (lf 8265006138411358617658) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976714698912) (lf 1130531058946473992) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 7674584199774221926408) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8191210127429340741640) (lf 548875)) (node (lf 6644097059) (lf 1117002666804314140) (lf 111056580591686) (lf 6644097059)) (node (lf 56629748359235) (lf 8265096210403906191418) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099005867796758692) (lf 1130517865075179532) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1155085) (lf 8455946251) (lf 675621313871790100) (lf 1155085)) (node (lf 102816082665643) (lf 1008911881190768704) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 1008911878103760960) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 134700912541728) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 12885426187) (lf 999881586957287446) (lf 12013723795)) (node (lf 12282388643) (lf 9150449850652492824628) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 16644669560) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884026638398) (lf 138000521166896) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 102815008776339) (lf 15436177510) (lf 999889283538681892) (lf 102815008776339)) (node (lf 34638576148527) (lf 1026930678417653814) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 136354475212896) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 5534653800828964536328) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8560226073697495678984) (lf 1597579)) (node (lf 125905692565667) (lf 981902372551442460) (lf 1044949469739286608) (lf 125905692565667)) (node (lf 48933703852103) (lf 123157785346106) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071984270166999206) (lf 1130531059751780372) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647199) (lf 1409035) (lf 747678907909849108) (lf 647199)) (node (lf 103915460010125) (lf 1117009267364134996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 116561655005256) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 1103492970386636836) (lf 2040053) (lf 2040053))) (node (node (lf 116558232961156) (lf 117661435486294) (lf 909811793030365210) (lf 116558232961156)) (node (lf 30239992635415) (lf 116560312827956) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 9150593983432754987092) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 1103509464806129726) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 136350985551900) (lf 1044926379995103270) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 8043744286519220420662) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1130484879457419272) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 8191020976244990836744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7453151215494289850380) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 123153758814236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877768) (lf 1026930679088742464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016101) (lf 134700241453078) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695919) (lf 98965375664180) (lf 1044916484390453268) (lf 1695919)) (node (lf 7449600047) (lf 1117019162968784998) (lf 7449600047) (lf 7449600047)) (node (lf 114912724066449) (lf 1035953272043389000) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130775) (lf 137999849930790) (lf 16712130775) (lf 16712130775))) (node (node (lf 819742003734659206) (lf 116556688949259) (lf 8560081971703559094304) (lf 819742003734659206)) (node (lf 16711688375) (lf 1008905281033994292) (lf 16711688375) (lf 16711688375)) (node (lf 8120901719) (lf 123159664394326) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 16845045830) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 954863182198259740) (lf 1071953475719970864) (lf 14966595743)) (node (lf 13624713411) (lf 125356540411958) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1130511267736879112) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 8559982879317617229832) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 98965106622492) (lf 8560009903114404757516) (lf 1122313)) (node (lf 1450149) (lf 1116991675178090548) (lf 1450149) (lf 1450149)) (node (lf 1486237360290619402) (lf 954868682575216704) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 909417) (lf 1130534358689366042) (lf 909417) (lf 909417))) (node (node (lf 14026940557) (lf 12483354682) (lf 855766397270605846) (lf 14026940557)) (node (lf 11879702701) (lf 7822257255745224917044) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 14362968150) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 1130514568553513002) (lf 2056411) (lf 2056411))) (node (node (lf 1261056276323024916) (lf 119855223881739) (lf 8560199065293870940192) (lf 1261056276323024916)) (node (lf 9224227824150619963546) (lf 8486340043499488362550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 9150593986731289870426) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 1103509466014089296) (lf 3195163) (lf 3195163))) (node (node (lf 6510092321) (lf 102263037575196) (lf 8191291221909447508030) (lf 6510092321)) (node (lf 117111747322053) (lf 9150449853951027707962) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214430625952) (lf 1130484879725854732) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342663) (lf 747672309632122888) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 882780299661443080) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 15302492188) (lf 114355115524166) (lf 15235063971)) (node (lf 56630687883331) (lf 8043744288718243676218) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 1130534357749841932) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 100067101958198) (lf 693635711173345300) (lf 112711552868493)) (node (lf 837765199746654346) (lf 954873083708735560) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989720716) (lf 125357211500608) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 1130531060557086752) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 105561572507659) (lf 8781695096670051434518) (lf 1220629)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1026938377012428884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303889002688) (lf 1103512762401538096) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590588432522) (lf 16643981323) (lf 855775194571587622) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 954875283403079734) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 1117019166726881382) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 5534689829625983565832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8560289124092278980616) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 1117010363385823260) (lf 1071978764487606360) (lf 15369412773)) (node (lf 48933166964745) (lf 1117018064396681274) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1130491477466808342) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 819754097288069172) (lf 855765298966937620) (lf 1187975)) (node (lf 846771849111306380) (lf 14362706006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 8265105225299742343240) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1130525563267301412) (lf 2023543) (lf 2023543))) (node (node (lf 116560313360516) (lf 126457528508518) (lf 7674584212968361459744) (lf 116560313360516)) (node (lf 11437512784544503578646) (lf 1026938374864945204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254360342678) (lf 1117018066141511764) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178761) (lf 138001863196740) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 900818886352863260) (lf 8781695105466144456742) (lf 2214846487)) (node (lf 12953575585) (lf 963870384271835190) (lf 12953575585) (lf 12953575585)) (node (lf 122610245099727) (lf 1103469878763061256) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 6493929528659879837704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8559955859918876213260) (lf 13221601413)) (node (lf 15503581351) (lf 15301853212) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 954875284074168384) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1008906378532012043) (lf 7010483406417541988374) (lf 2214731789)) (node (lf 16040468655) (lf 6863008549512073887796) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 126457259802696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577650871) (lf 134701315194918) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 125358687969366) (lf 855771896036704288) (lf 7896026205551422750854)) (node (lf 2040001) (lf 126455917625396) (lf 2040001) (lf 2040001)) (node (lf 66526426865737) (lf 15302574166) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 138004279394374) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 12214255644) (lf 1044931877553242160) (lf 12819095703)) (node (lf 15235375299) (lf 136351656640566) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 1130514566271811592) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440961) (lf 7453205256490795139080) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490004101) (lf 105562176487452) (lf 855760900920426508) (lf 13490004101)) (node (lf 15637717129) (lf 125356540788790) (lf 15637717129) (lf 15637717129)) (node (lf 8043708269824413548682) (lf 9150548936441364922432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449944113) (lf 1130494776672829472) (lf 7449944113) (lf 7449944113))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 8781505945485701529622) (lf 11879587985)) (node (lf 864788446912544912) (lf 8486340042399976734772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 1117012568046501978) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 1103509463463952426) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 999887084515426336) (lf 1269787)) (node (lf 12685107381) (lf 7379562420672666271798) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1117018066544164954) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 138003608223832) (lf 3326235) (lf 3326235))) (node (node (lf 105563922088080) (lf 963875879145439260) (lf 8560289153779092930622) (lf 105563922088080)) (node (lf 125907571875973) (lf 8043681238323460374586) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1103472078054785036) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 8781397851398063046664) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 792708307113869320) (lf 90117)) (node (lf 123158188531856) (lf 12885426204) (lf 1044942872669372484) (lf 123158188531856)) (node (lf 8412670172896167502018) (lf 954875283671515194) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425509) (lf 1130500272888872972) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 221195) (lf 116557561364508) (lf 936825694213242892) (lf 221195)) (node (lf 1044931881714614408) (lf 864793394579767354) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 119859653066816) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 1103489671583268896) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812111379) (lf 112163072041024) (lf 999881586957139990) (lf 1812111379)) (node (lf 3557187603) (lf 918839889179967540) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257522516036) (lf 126459139686502) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 1130511270421233712) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 123153758814219) (lf 8781442902787499622436) (lf 50031738724379)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 14630764634) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 1103509466953613406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597573) (lf 3408225) (lf 74772696842248) (lf 1597573)) (node (lf 1351717) (lf 981901273039798300) (lf 130849266401350) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8265123232001670463546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1130500273425743892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891648401546) (lf 13691617415) (lf 7010483405318030360596) (lf 918828891648401546)) (node (lf 97318390292621) (lf 1671340) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 12885934144) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130496975964553252) (lf 2056419) (lf 2056419))) (node (node (lf 5704491029) (lf 125357748445256) (lf 738675007189975066) (lf 5704491029)) (node (lf 1387137825643986964) (lf 1117004869854494772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 138001460543550) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 136348502573176) (lf 936839987327451174) (lf 18143888236557)) (node (lf 864796144299327662) (lf 112162400878646) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 136354877866086) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 6493920521460625080328) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 6051198665889813790732) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 14630469660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 12483280954) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835916005) (lf 1130500273559961622) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 125356406267956) (lf 81369766608916) (lf 1433739)) (node (lf 4228259887) (lf 119858311184474) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 8265123239698251857992) (lf 6510223433) (lf 6510223433)) (node (lf 8523800679) (lf 1130496976098770982) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838725143) (lf 963886877550231636) (lf 747685504979615776) (lf 5838725143)) (node (lf 12282290327) (lf 8486484157588052852788) (lf 12282290327) (lf 12282290327)) (node (lf 66526426882133) (lf 136353669906516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 1103509465208782916) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 125356405587996) (lf 855780692129726512) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 9150566945342316298294) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1008928926708908190) (lf 1130494775062216712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 7674521149379438624776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3539327) (lf 7453178237092054122508) (lf 73735)) (node (lf 15637733541) (lf 1032220) (lf 15637733541) (lf 15637733541)) (node (lf 127556839309448) (lf 112163071967296) (lf 127556839309448) (lf 127556839309448)) (node (lf 13503584176538181550126) (lf 1130507970409906202) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 8781370837496880168982) (lf 5435957257)) (node (lf 16040452263) (lf 8486322028001467220020) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 981901280690258004) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1130531060959739942) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972959255) (lf 117656804900950) (lf 8560172043696106668064) (lf 5972959255)) (node (lf 1414164371814629418) (lf 7379535399074901999670) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967257) (lf 1035945570495938646) (lf 8120967257) (lf 8120967257)) (node (lf 3293463) (lf 138002265997386) (lf 3293463) (lf 3293463))) (node (node (lf 2214846493) (lf 112162668757020) (lf 936853181466984510) (lf 2214846493)) (node (lf 1459205866317692932) (lf 7822284280641524072506) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123709890896033) (lf 1103503963624030216) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195205) (lf 8781370829800298774536) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3359063) (lf 855758700689211400) (lf 286727)) (node (lf 6644080675) (lf 1008916274136809500) (lf 1044942872669519940) (lf 6644080675)) (node (lf 8412670172895966150788) (lf 112162669314106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099005867797004452) (lf 137998105100300) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1269899) (lf 229387) (lf 5903633724897170210836) (lf 1269899)) (node (lf 1342097980609806346) (lf 12483657786) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510062301381) (lf 8486511185782886891584) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 1103492970118201376) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 936831191771381782) (lf 12013707411)) (node (lf 12148170915) (lf 1026926280236859444) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 15436709990) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640414) (lf 1130514568956166192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85231410240267290920763402) (lf 136354743771256) (lf 936838887815823396) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 9150449851752004452406) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1117018066946818144) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 1103512766159634536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3539297) (lf 8560199052099731406856) (lf 1597575)) (node (lf 160532187619332) (lf 14227767324) (lf 1044946171204403274) (lf 160532187619332)) (node (lf 48933166964805) (lf 9150566947541339553850) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 134700107235348) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 117659288035414) (lf 720657310145576980) (lf 385041)) (node (lf 103915728511141) (lf 981901278542774356) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 7896161336625625464904) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130507971080994852) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 13422911560) (lf 855768597501820954) (lf 117110136283283)) (node (lf 12685058197) (lf 8265096207105371308084) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151174) (lf 981901275455766612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 134702925807678) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 119858310889500) (lf 909818390100131878) (lf 10477894764999764770828)) (node (lf 860289795624386718) (lf 116560447045686) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658228184424664121374) (lf 1103458883646619656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 7453151213295266594824) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 7010429357724455305228) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1035951066443415580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 7896107289032050409536) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016103) (lf 137998776188950) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 936830092259754004) (lf 1695879)) (node (lf 7449468971) (lf 136354744074360) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 123158724870216) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 1103489671985922086) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 14227767307) (lf 792721500045443104) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1026943872423166004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 119861129461846) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 134704133701702) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 98964502642716) (lf 936845484885590064) (lf 10805829787)) (node (lf 5033746499) (lf 1008906380545622070) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 1103486371437723656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 8781325793804024987656) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 9060728843) (lf 720652910891106316) (lf 1122439)) (node (lf 1368201) (lf 981883686356729908) (lf 1368201) (lf 1368201)) (node (lf 50033081278531) (lf 1026937276158607424) (lf 50033081278531) (lf 50033081278531)) (node (lf 16040706222) (lf 1130525562596212762) (lf 16040706222) (lf 16040706222))) (node (node (lf 9731940489) (lf 125356808953914) (lf 747680007421476886) (lf 9731940489)) (node (lf 4362477615) (lf 7084387492795500675124) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1117009269511618644) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 1130507971483648042) (lf 16712130793) (lf 16712130793))) (node (node (lf 5972860937) (lf 14630469643) (lf 999887084515278880) (lf 5972860937)) (node (lf 105015911211163) (lf 8043618185729653817398) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1026943874973302874) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 1130534361910591562) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 125356808290332) (lf 1071961172301365310) (lf 6509830173)) (node (lf 117111747289283) (lf 1026926280639512634) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 1103512759717183496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227975) (lf 738665111585325064) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8560145008904202862600) (lf 286739)) (node (lf 11208532131) (lf 109959619084316) (lf 999910174259494982) (lf 11208532131)) (node (lf 47834058006599) (lf 1026937275755954234) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 134699570364428) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 9329164316) (lf 8191029990041315360788) (lf 9887580933094851559428)) (node (lf 102815948431523) (lf 125357211877440) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769924) (lf 1035953271506518080) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056437) (lf 137999447425056) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 12886040640) (lf 1044917583902081046) (lf 14161207443)) (node (lf 12282388627) (lf 864790092957876276) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1671294) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018081) (lf 1130525564072607792) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073901723) (lf 1117019160485757030) (lf 1071946878650351652) (lf 120409073901723)) (node (lf 69823216705591) (lf 109963377180726) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 15033417824) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 5682227753418909384712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3309935) (lf 999873890375893000) (lf 1335443)) (node (lf 12148121765) (lf 1008923970718318620) (lf 1071971067906162768) (lf 12148121765)) (node (lf 57729796874311) (lf 9150593969139103825978) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185963174) (lf 1103512760522489876) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 647215) (lf 1409163) (lf 765693306419363860) (lf 647215)) (node (lf 846773498580123812) (lf 116559776301140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 9150539933640156676168) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 1130514568150859812) (lf 2007269) (lf 2007269))) (node (node (lf 116560313360530) (lf 123158993625184) (lf 936833390794637338) (lf 116560313360530)) (node (lf 34638307581975) (lf 9150539922645040398388) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830145746) (lf 1008922873220038740) (lf 135254830145746) (lf 135254830145746)) (node (lf 3514795) (lf 1130531062570352702) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 819754091852234780) (lf 1071947978161979430) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 1026938374999162934) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 1103464381204840456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 8559955857719852957704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 7674512144379207122956) (lf 13221568645)) (node (lf 12282290339) (lf 126459138850844) (lf 12282290339) (lf 12282290339)) (node (lf 99135754527527676485861384) (lf 109964048269376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 137998776336406) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574581133446) (lf 900819990092513334) (lf 1071938082557329428) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 16644407416) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 15302459464) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 1103492970520854566) (lf 16712130743) (lf 16712130743))) (node (node (lf 963857191810515078) (lf 981902375571374166) (lf 8781442900588476366880) (lf 963857191810515078)) (node (lf 2039991) (lf 1035953270701211700) (lf 2039991) (lf 2039991)) (node (lf 53332287332425) (lf 9150593984532266614870) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 134705073340486) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 963870381587218460) (lf 909823887658270768) (lf 10671579287)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 134699301781512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7010483398720960593928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020805) (lf 98965375057948) (lf 738667310608580620) (lf 4899020805)) (node (lf 11879620745) (lf 837769597792239670) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 8043744292016778559552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909393) (lf 1103472079396962336) (lf 909393) (lf 909393))) (node (node (lf 10805715081) (lf 12482723851) (lf 855766398478565398) (lf 10805715081)) (node (lf 12953460909) (lf 8043618184630142189620) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 117661435412566) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 1130517867088445482) (lf 2056379) (lf 2056379))) (node (node (lf 1261056275651919880) (lf 119856096591962) (lf 936836689329520672) (lf 1261056275651919880)) (node (lf 9224218816401005428890) (lf 102266795671606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 1008926171754922074) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 1130531063778312272) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 900825483422728220) (lf 999903577189843006) (lf 53330676293649)) (node (lf 125907840344261) (lf 864793391492759610) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 7674593206973476683784) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8191237149027105013768) (lf 1106053)) (node (lf 11476983971) (lf 1671196) (lf 999913472794427462) (lf 11476983971)) (node (lf 56630687948871) (lf 8265105217603160948794) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 1130485979774369812) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 100067101294603) (lf 693635712381304852) (lf 112711552835717)) (node (lf 837764100167843978) (lf 125357748748360) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 126456722931776) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130534359092019232) (lf 2056439) (lf 2056439))) (node (node (lf 1946329107) (lf 112163608911944) (lf 7231844337501482516506) (lf 1946329107)) (node (lf 29140480991253) (lf 9150485879449511854132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 8486466160781729382484) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 1130534360165761072) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952621706) (lf 16644137080) (lf 8560145025396877279270) (lf 981886983952621706)) (node (lf 106115691405495) (lf 963882482657837110) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701911) (lf 126459139047526) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 5682263782215928414216) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3359091) (lf 8781695088973470040072) (lf 1089541)) (node (lf 15369281669) (lf 117656200593436) (lf 1071984262045827160) (lf 15369281669)) (node (lf 57729259986953) (lf 125356808847418) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 1130493676490096662) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 900818890580885556) (lf 8191210134026410508308) (lf 1302673)) (node (lf 846773498580074636) (lf 117659287928918) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 1026938376207122504) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 1103509463061299236) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1671179) (lf 738678305724858400) (lf 1237015)) (node (lf 11437512780695877238806) (lf 117659824472116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830145686) (lf 125358553677908) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211529) (lf 1130517868833275972) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 112162266054684) (lf 882798991359115306) (lf 4228128799)) (node (lf 106115691323553) (lf 8265123229802647207990) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099679) (lf 1130491476527284232) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 7010438362724686807048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 8781316788803793485836) (lf 11074183301)) (node (lf 15503646887) (lf 15435874332) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035209) (lf 1008918479602712640) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735143) (lf 1130491477735243802) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 125356540485686) (lf 720658408449245206) (lf 3288473613)) (node (lf 11745452199) (lf 7379517383576880857140) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 1035937873914544200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1117028512710705334) (lf 137999850078246) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214780949) (lf 1035945571099918422) (lf 8191210140623480274976) (lf 2214780949)) (node (lf 136352328237236) (lf 136351522422836) (lf 136352328237236) (lf 136352328237236)) (node (lf 5973385289) (lf 1117018066275729494) (lf 5973385289) (lf 5973385289)) (node (lf 3162391) (lf 134706147213382) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1116992771199516700) (lf 1071953475720118320) (lf 14966579351)) (node (lf 1017928978064244931) (lf 12214845494) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212113) (lf 1103496267042521096) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 7674566185375712411656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490069641) (lf 105562444922908) (lf 882782498684698636) (lf 13490069641)) (node (lf 1450121) (lf 1035927981396901942) (lf 1450121) (lf 1450121)) (node (lf 927853687049044106) (lf 963875881829974080) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449747505) (lf 1130496975696117792) (lf 7449747505) (lf 7449747505))) (node (node (lf 14027071633) (lf 102263037575175) (lf 882787995034877974) (lf 14027071633)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 119860458668122) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 1130531061228175402) (lf 2105589) (lf 2105589))) (node (node (lf 32437673631771) (lf 15033491552) (lf 1044923081460219936) (lf 32437673631771)) (node (lf 12685107373) (lf 918839889314185270) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 125358956331098) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 134705744511064) (lf 3375389) (lf 3375389))) (node (node (lf 123156108132496) (lf 981890277923356700) (lf 8781695118660283990078) (lf 123156108132496)) (node (lf 125908377247941) (lf 8265042167208377647162) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1130493675819008012) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 765686709349597192) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 8560081958509419560968) (lf 155653)) (node (lf 1335331) (lf 1116998268757737500) (lf 936856480538820676) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1008918479200059450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 1103486371706159116) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 117656804573212) (lf 999876089399148556) (lf 352267)) (node (lf 1400875) (lf 900822191598796858) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 9150566950839874437184) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657385142991847472) (lf 1130511269347491872) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 1044917583901933590) (lf 1812127763)) (node (lf 3959873587) (lf 7822284277342989189172) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 1867980) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1810621) (lf 134701986136112) (lf 1810621) (lf 1810621))) (node (node (lf 50029859659795) (lf 126459139121254) (lf 8781505953182282924068) (lf 50029859659795)) (node (lf 35738356244535) (lf 1026926280371077174) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1117012562812010586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 1130531064717836382) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138823) (lf 3440993) (lf 999873890375745544) (lf 1138823)) (node (lf 1315079680977813508) (lf 1008922871206674460) (lf 1044957166320730182) (lf 1315079680977813508)) (node (lf 98531217821735768159698950) (lf 1026940574290886714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 134700107087892) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 139275) (lf 116559776374868) (lf 7231844334202947633172) (lf 139275)) (node (lf 103915460059301) (lf 136353133461624) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1116998269160849472) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1103478676735262756) (lf 2056403) (lf 2056403))) (node (node (lf 3556941829) (lf 1035937874518523976) (lf 747682206444732442) (lf 3556941829)) (node (lf 169328347742228) (lf 112162266660916) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470535) (lf 1026940576035717204) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 1103492972131467326) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 102266124582940) (lf 91265371258918) (lf 15944730714125)) (node (lf 864796144299327646) (lf 8043735279319965663286) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451359) (lf 15436071014) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 7010429355525432049672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 6124985642184786214924) (lf 2483134469)) (node (lf 1368103) (lf 1117012562409111580) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1116994970625966138) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608659657) (lf 1130507970141470742) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 1035926879402246196) (lf 999880487445512212) (lf 1695883)) (node (lf 7449485359) (lf 125359359361120) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 8486484168583169130568) (lf 5436416017) (lf 5436416017)) (node (lf 8523800663) (lf 1103478676869480486) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838921751) (lf 1008922873824018516) (lf 8191102054232423186464) (lf 5838921751)) (node (lf 16577388695) (lf 119858847760436) (lf 16577388695) (lf 16577388695)) (node (lf 5973401685) (lf 14228111444) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 1103512763743715396) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1035926877187244060) (lf 8781505959779352690736) (lf 4228112407)) (node (lf 1597507) (lf 981884782781349942) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1130496974085505032) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440955) (lf 675614716802023432) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 105562176487435) (lf 693631314334793740) (lf 188423)) (node (lf 1450151) (lf 136347898544156) (lf 1450151) (lf 1450151)) (node (lf 127557309112456) (lf 7896161332227578953792) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040902862) (lf 137999044624410) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 100064618856502) (lf 738672808166719510) (lf 3288604689)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1008922878454530132) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 1103512761730449446) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972877321) (lf 117656200593419) (lf 909815090625691680) (lf 5972877321)) (node (lf 1414164371814629402) (lf 918836590779252790) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901705) (lf 136353804124246) (lf 8120901705) (lf 8120901705)) (node (lf 3326231) (lf 1130525565817438282) (lf 3326231) (lf 3326231))) (node (node (lf 4362346527) (lf 954865381221548060) (lf 104459510792254) (lf 4362346527)) (node (lf 112713432342723) (lf 7896071256936496496698) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345375905) (lf 1130525561388253192) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 7231862342004387381256) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 7674701293364533772296) (lf 155659)) (node (lf 2886000675) (lf 125357747929116) (lf 1071964470836396100) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 7896161328929044070458) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003056068993060733092) (lf 1103492968776024076) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 136348502523932) (lf 7010438369321756573716) (lf 1400971)) (node (lf 1342104577880973322) (lf 102266125140026) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724033677) (lf 123158187999296) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1130514567882424352) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1008911878976176192) (lf 8191291199919214952470) (lf 14161191059)) (node (lf 12148170899) (lf 8486367063997741006900) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785989) (lf 1117019165116268646) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563640382) (lf 1130517867491098672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590831888008332066826) (lf 15301927038) (lf 90165859631140) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 864791192469504054) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 125359358984288) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1130534363923857512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3424615) (lf 936823495189987336) (lf 1204363)) (node (lf 11611185315) (lf 1117009263874179100) (lf 1071967769371279434) (lf 11611185315)) (node (lf 57729259987013) (lf 981886981804605498) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996386) (lf 1130525562193559572) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 647185) (lf 119858311290970) (lf 8560009907512451268628) (lf 647185)) (node (lf 97318390243469) (lf 125358554054740) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8265096218100487585864) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1103489671851704356) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 1117002667811340360) (lf 84668301492250) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1026937275353301044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1026943874570649684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 138001460691006) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635348) (lf 123156845821980) (lf 936839987864404006) (lf 1279039888305635348)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 1130480481410842632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 7674512142180183867400) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 7231790286609372577804) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 15033171996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 8043681241621995257920) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1130514567211335702) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433759) (lf 98965107228724) (lf 8560226080294565445652) (lf 1433759)) (node (lf 4228243495) (lf 15302230142) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 9150593976835685220424) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 1130511269750145062) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 7674638256163890004000) (lf 118209782145171)) (node (lf 1499317) (lf 123157382692916) (lf 1499317) (lf 1499317)) (node (lf 66526426882121) (lf 981902374967394390) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 138002668585030) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 837769590141796380) (lf 96762929397808) (lf 10805829783)) (node (lf 5570617411) (lf 1035953270835429430) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018337) (lf 1130507969201946632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 5903651732698609958920) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 11542953995) (lf 7674566187574735667212) (lf 1237127)) (node (lf 1908903) (lf 125356406571060) (lf 1908903) (lf 1908903)) (node (lf 12175256455500754599946) (lf 116561118134336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407076245678) (lf 1103509462390210586) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 1035930177937129530) (lf 8191102048734865047574) (lf 10805715085)) (node (lf 4362477585) (lf 7379535397975390371892) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 116561923784788) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 1130511270018580522) (lf 17249018089) (lf 17249018089))) (node (node (lf 5972959241) (lf 119855223881735) (lf 1044923081460072480) (lf 5972959241)) (node (lf 9224227824150620029098) (lf 8264979114614571089974) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 8486511200076538052698) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522841) (lf 138002668650576) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 12482723868) (lf 909831584239665214) (lf 53330676293661)) (node (lf 125907840311491) (lf 8486367067296275890234) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005126304) (lf 1130534357481406472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260743) (lf 8781388844198808289288) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 882780298453483528) (lf 548883)) (node (lf 11476967587) (lf 116561923440668) (lf 1044946171204288582) (lf 11476967587)) (node (lf 56630151028807) (lf 9150539925943575281722) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273482279) (lf 1130525561656688652) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 9887580933094851559428) (lf 98967589650443) (lf 7010456383720266088468) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 12886310976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 15302393920) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 1130525562998865952) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 1071939182068957206) (lf 14161240211)) (node (lf 12550824099) (lf 1026930678283436084) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 136353133084792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018049) (lf 1103509463866605616) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 8781442903887011250214) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9150485880549023481910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1117015861346893920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 5903588682303826657288) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1044909887320686600) (lf 1597587)) (node (lf 11611185285) (lf 125358687567900) (lf 8781695128555888640080) (lf 11611185285)) (node (lf 44535120453641) (lf 1008908579568877626) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 1130534358286712852) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81605370723245044590002182) (lf 136350985674872) (lf 7674638249566820237332) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 125358688272470) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 954873080621727816) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 134701180977188) (lf 2007253) (lf 2007253))) (node (node (lf 954862087049461892) (lf 123158993305611) (lf 1044919782925336602) (lf 954862087049461892)) (node (lf 65424633159703) (lf 954862085505450036) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060220809366) (lf 1035953272848695380) (lf 122060220809366) (lf 122060220809366)) (node (lf 3547567) (lf 1130534361105285182) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 837768490630152220) (lf 8560289140584953397286) (lf 1302559)) (node (lf 175926222913568) (lf 8486466144289054965814) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025162959) (lf 1130485978969063432) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 5682272789415183171592) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 666609716570521612) (lf 10000375941)) (node (lf 15503515811) (lf 1867804) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 1130525562327777302) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187857) (lf 112162400952374) (lf 693636810684973078) (lf 1187857)) (node (lf 11879702695) (lf 1409150) (lf 11879702695) (lf 11879702695)) (node (lf 123709085524113) (lf 1117018065336205384) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 1130514568285077542) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 1008923973335646294) (lf 855771894828744736) (lf 963870385950048390)) (node (lf 1581237) (lf 15302295604) (lf 1581237) (lf 1581237)) (node (lf 66526963769429) (lf 1008923972731666518) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 138003608223814) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 981884780365135900) (lf 936845485422542896) (lf 12819095707)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 137997836664840) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375425) (lf 7231844327605877866504) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899086345) (lf 100064886702108) (lf 747674509863337996) (lf 4899086345)) (node (lf 1351817) (lf 112162401255478) (lf 1351817) (lf 1351817)) (node (lf 113813212455107) (lf 1026938375670251584) (lf 113813212455107) (lf 113813212455107)) (node (lf 909361) (lf 1130493677161185312) (lf 909361) (lf 909361))) (node (node (lf 11879456905) (lf 12483387450) (lf 8191210135125922136086) (lf 11879456905)) (node (lf 11879686289) (lf 8264979113515059462196) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 125358956970074) (lf 14430134467) (lf 14430134467)) (node (lf 2105595) (lf 138000118513706) (lf 2105595) (lf 2105595))) (node (node (lf 1261056276323024904) (lf 125359359058016) (lf 8560226086891635212320) (lf 1261056276323024904)) (node (lf 9224227823600260169882) (lf 9150422830154240180278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 1035953273251348570) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 1130534362313244752) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 112163071459356) (lf 1044939574134636606) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 7822320309438543102010) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1103469879031496716) (lf 15504023779) (lf 15504023779)) (node (lf 3539273) (lf 747672310840082440) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560172030501967134728) (lf 1138821)) (node (lf 12013887651) (lf 136353133035548) (lf 1044949469739221062) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1026938375267598394) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 1130488178797658132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774698310208405636) (lf 100067101990966) (lf 8559982885914686996500) (lf 774698310208405636)) (node (lf 837765199679471754) (lf 13423181896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1103473179177041956) (lf 2023651) (lf 2023651))) (node (node (lf 3556941843) (lf 954873081225707592) (lf 720660607472500762) (lf 3556941843)) (node (lf 1387137825643986964) (lf 981896881033134132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1103489673596534846) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 1106046) (lf 8781505954281794551846) (lf 981886983751221386)) (node (lf 105015911309487) (lf 981896881167351862) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 16644866168) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 5903624711100845686792) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3391859) (lf 5534689831825006821388) (lf 872488965)) (node (lf 99517413499013) (lf 1008926169741606940) (lf 8781695136252470034526) (lf 99517413499013)) (node (lf 48933703852101) (lf 126456320278586) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 1130494776001740822) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433745) (lf 954862086109429812) (lf 882786895523250196) (lf 1433745)) (node (lf 1433647) (lf 125358956707930) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200842) (lf 117661166649416) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147495) (lf 1103512761596231716) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 1671307) (lf 8560027928508030550048) (lf 3691175955)) (node (lf 12282388631) (lf 9150548929844295155764) (lf 12282388631) (lf 12282388631)) (node (lf 1108007568553951382) (lf 126458065109076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 134703328460868) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 954862082686615580) (lf 93464394514474) (lf 6375612447)) (node (lf 12953559201) (lf 1026940574022451254) (lf 12953559201) (lf 12953559201)) (node (lf 1008928926708973774) (lf 1103472077786349576) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424567) (lf 7231799291609604079624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 675616915825278988) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1117019159478976540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557309112516) (lf 125358017347648) (lf 127557309112516) (lf 127557309112516)) (node (lf 8523735119) (lf 1130494776270176282) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 1035927978913873974) (lf 720658409657204758) (lf 5435957261)) (node (lf 12819226795) (lf 918834391621746740) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 136352864600136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 1103503965637296166) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 14362001419) (lf 8560145022098342395936) (lf 1543675913)) (node (lf 1531963) (lf 12080627764) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 125358687895638) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 138004682096710) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 100064014286876) (lf 8781695110963702595632) (lf 14966841503)) (node (lf 1613893) (lf 1116992771602710582) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 1130517864806744072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 720650713075810312) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900799099506311300) (lf 109960223064092) (lf 76971720097804) (lf 900799099506311300)) (node (lf 1908913) (lf 12215222326) (lf 1908913) (lf 1908913)) (node (lf 981897982156300426) (lf 8265123235300205346880) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860241) (lf 1103478676466827296) (lf 860241) (lf 860241))) (node (node (lf 14027202705) (lf 102263642112058) (lf 882787996242837526) (lf 14027202705)) (node (lf 3691421747) (lf 9150422829054728552500) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 15034056800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105565) (lf 1130534359763107882) (lf 2105565) (lf 2105565))) (node (node (lf 50029859676187) (lf 15033171979) (lf 1071944679627096096) (lf 50029859676187)) (node (lf 12953559221) (lf 7822284278442500816950) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956933029675210) (lf 126458467762266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 138004279394392) (lf 3391773) (lf 3391773))) (node (node (lf 123158188531870) (lf 1008911876090232860) (lf 936856480001867844) (lf 123158188531870)) (node (lf 117111747289221) (lf 1026930678686089274) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1130494775330652172) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 7231916385199915925512) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 8781442887394336833544) (lf 286725)) (node (lf 2617548835) (lf 105561572507676) (lf 8560226106682844512324) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 13691732026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1130507969470382092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 15301926940) (lf 1044912086343942156) (lf 614411)) (node (lf 32438747488291) (lf 112162669690938) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082829) (lf 981890280339488832) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 134700912394272) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 981890277923356679) (lf 1071939182068809750) (lf 10134659219)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 136354744336504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153058959936684220) (lf 138000521019440) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50031738740763) (lf 1867787) (lf 882795692824231972) (lf 50031738740763)) (node (lf 35738356244511) (lf 8486367065097252634678) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 1035953273654001760) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 1103512765488545886) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3490145) (lf 1044909887320539144) (lf 1204359)) (node (lf 160532187619362) (lf 125358553333788) (lf 1071978764487606342) (lf 160532187619362)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1130514567077117972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139271) (lf 116559776407636) (lf 720657308937617428) (lf 139271)) (node (lf 95119232770189) (lf 13691617406) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 13691846728) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130500274499485732) (lf 2056371) (lf 2056371))) (node (node (lf 5704687637) (lf 13422878792) (lf 765696604954247194) (lf 5704687637)) (node (lf 12148170901) (lf 7896161325630509187124) (lf 12148170901) (lf 12148170901)) (node (lf 47834326425623) (lf 119860995244116) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 1130514569895690302) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 105564659515420) (lf 999890383050162214) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1026937275487518774) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364418639) (lf 1117019159881777254) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 7231790284410349322248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 6272559594774731063308) (lf 4630618117)) (node (lf 56628540203047) (lf 119855223881756) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 918844288031850560) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257893) (lf 1130511268676403222) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 12080021511) (lf 1044916484390305812) (lf 1302663)) (node (lf 3154468903) (lf 15033794656) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 981894678385999944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 125358553751636) (lf 8560036935707285307424) (lf 47832447049751)) (node (lf 105015642742935) (lf 9150566944242804670516) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1117009264277127252) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 1130534361507938372) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 12080021532) (lf 882802288686039088) (lf 6375596055)) (node (lf 4765294659) (lf 1026943872557383734) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 1103478674856214536) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506491) (lf 8191029983444245594120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 117656804573195) (lf 8559982881516640485388) (lf 319495)) (node (lf 11879637129) (lf 900818893063913524) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249731208) (lf 8043735284817523802176) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040902830) (lf 1130514567479771162) (lf 16040902830) (lf 16040902830))) (node (node (lf 5436088337) (lf 100064014286859) (lf 7010510428015306260502) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 9150404814656219037748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 125358554316884) (lf 6107603027) (lf 6107603027)) (node (lf 206716307046488) (lf 1130534359494672422) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214764553) (lf 1008926169741606923) (lf 936836688792567840) (lf 2214764553)) (node (lf 1414164371814563866) (lf 7822257256844736544822) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 14362329174) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 1103509465611436106) (lf 3408153) (lf 3408153))) (node (node (lf 2214830097) (lf 981886979388424220) (lf 999903577189695550) (lf 2214830097)) (node (lf 117111478853827) (lf 8043645209526441345082) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 1103509461182251016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 738665110377365512) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 855758701897170952) (lf 286731)) (node (lf 3422871587) (lf 13422362652) (lf 8781695121958818873412) (lf 3422871587)) (node (lf 47833655337027) (lf 8043735281518988918842) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 9060728860) (lf 675621312663830548) (lf 1663115)) (node (lf 10994520702000933650442) (lf 112163072344128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 9150593972437638709312) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 1130517866417356832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 125357211574336) (lf 8560226081394077073430) (lf 10403111059)) (node (lf 12550856883) (lf 105565196386356) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 126457528434790) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 134701986283568) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 936838888352776228) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 8043681236124437119030) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 126458870415456) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3457383) (lf 8191291192222633558024) (lf 1335435)) (node (lf 15369281699) (lf 116556688949276) (lf 999913472794493008) (lf 15369281699)) (node (lf 40136939708425) (lf 1026943872825819194) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 1103509461987557396) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 123156846174304) (lf 738671708655091732) (lf 385055)) (node (lf 103915728511117) (lf 14228488276) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1026937276695478344) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 134701180829732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 98966046916740) (lf 109960223506504) (lf 1044919782925189146) (lf 98966046916740)) (node (lf 1499191) (lf 8486457135990288580660) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 123159530176596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 1130525565012131902) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 1409052) (lf 999890383050309670) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 954863185017077814) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195735) (lf 1103463281693196296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 666607517547266056) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 666609715362562060) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 1117015860944044060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 8265042170506912530496) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 1130517865746268182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 98964502642699) (lf 999880487445659668) (lf 1695903)) (node (lf 7449468967) (lf 15436447846) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1008916276150272072) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 134701315047462) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 116557293273172) (lf 792721501253402656) (lf 118209782210711)) (node (lf 1581239) (lf 9150593965840568942644) (lf 1581239) (lf 1581239)) (node (lf 5973401673) (lf 1026943874704867414) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 16442392646) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 864791188308672540) (lf 999895880608301104) (lf 12819112095)) (node (lf 6644359235) (lf 15302311990) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 1103489669972656136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 693629115311538184) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 11543863324) (lf 720652912099065868) (lf 1368199)) (node (lf 15637733513) (lf 12081004596) (lf 15637733513) (lf 15637733513)) (node (lf 1486230763019452426) (lf 9150539929242110165056) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 131407076245678) (lf 1130531060154433562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 12482723847) (lf 792716003695263766) (lf 11879456909)) (node (lf 1369129474381430800) (lf 918836590645035060) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 1008923977966157910) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284712) (lf 138000118366250) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1261025489326342152) (lf 119855828156506) (lf 909815091565248544) (lf 1261025489326342152)) (node (lf 9224227824150620029082) (lf 1026922981836144694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 123159932829786) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 1130525566220091472) (lf 3162395) (lf 3162395))) (node (node (lf 4362346513) (lf 1116994970222805020) (lf 936853182003937342) (lf 4362346513)) (node (lf 125908377182403) (lf 105565599039546) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 1103463281961631756) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293511) (lf 7231871349203642138632) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 7674728314962298044424) (lf 548899)) (node (lf 12013838499) (lf 123158993305628) (lf 1071967769371164742) (lf 12013838499)) (node (lf 56630687899719) (lf 954865384040333370) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 1103509461450686476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1206973497100812292) (lf 98967590363188) (lf 7231817312605183361044) (lf 1206973497100812292)) (node (lf 783720904639398026) (lf 1116998272247857216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 1117018064799334464) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 1103509462792863776) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 105562176995392) (lf 8560289131788860375062) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8486403092794760036404) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 8265105231896812109908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 1130531061630828592) (lf 17248821441) (lf 17248821441))) (node (node (lf 837756402512576650) (lf 16643981319) (lf 855775193363628070) (lf 837756402512576650)) (node (lf 96114251527134608588390430) (lf 900819989488533558) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 15436906598) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 630578720528236552) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457393) (lf 1071931485487562760) (lf 1597603)) (node (lf 15369347237) (lf 14362001436) (lf 1044957166320730200) (lf 15369347237)) (node (lf 57730333745223) (lf 15302344762) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 1130488178931875862) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 136350985707640) (lf 792714904183635988) (lf 1187979)) (node (lf 846773498580123788) (lf 1035945573582946390) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 8043744296414825070664) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 1103503965503078436) (lf 2007221) (lf 2007221))) (node (node (lf 954862087049461892) (lf 15302492295) (lf 1071941381092212762) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 8043744285419708792884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 15302557780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 134703328313412) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 864790088797028380) (lf 8781650069469870669862) (lf 2214846491)) (node (lf 12953575601) (lf 117659958689846) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162911) (lf 1130488177992351752) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 5903633718300100444168) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 8191020978444014092300) (lf 11074117765)) (node (lf 12282355879) (lf 136354743648284) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 900825487046672448) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 1103509462121775126) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 693636811892932630) (lf 1140957193)) (node (lf 12819243183) (lf 136350985601144) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322191048) (lf 125357748371528) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 1130517866820010022) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419851398) (lf 1008923970718318603) (lf 7674701306558673305632) (lf 963870386419851398)) (node (lf 2039989) (lf 125356406194228) (lf 2039989) (lf 2039989)) (node (lf 6510288981) (lf 1035953272982913110) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 134705744511046) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1035927976698888220) (lf 999895880608448560) (lf 14966579355)) (node (lf 14161633475) (lf 1035927978309894198) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 1103492968507588616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408193) (lf 720650711867850760) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 102258473926663) (lf 792710506137124876) (lf 9740205138888510980100)) (node (lf 1908901) (lf 981884785868357686) (lf 1908901) (lf 1908901)) (node (lf 120410282221763) (lf 117660629778496) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449944145) (lf 1103473178908606496) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026940553) (lf 1116994970222804999) (lf 8560145016600784257046) (lf 14026940553)) (node (lf 106114751766673) (lf 1026922981701926964) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 14631403610) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 1130525563669954602) (lf 2056413) (lf 2056413))) (node (node (lf 1261056276323008520) (lf 125359358738443) (lf 8781587015776552484896) (lf 1261056276323008520)) (node (lf 12953559227) (lf 837769594705231926) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 15302606938) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 134705073340504) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454623) (lf 954868679756480540) (lf 1071961172301512766) (lf 123708011454623)) (node (lf 117111478853765) (lf 7896107285733515526202) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1130491476795719692) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 8191102041038283653128) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 8781532959386884407304) (lf 1204357)) (node (lf 15235113123) (lf 13691240476) (lf 122052099637318) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 1130496974890811412) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 918813498284261508) (lf 102266125246522) (lf 6051252713483388846100) (lf 918813498284261508)) (node (lf 97318390292645) (lf 1117002670294368328) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1035933475868033088) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130494776941264932) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 963880280480464968) (lf 720660608680460314) (lf 29139004465171)) (node (lf 169328347856932) (lf 125358017249332) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1130511271360757822) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1032203) (lf 882796792335859750) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 125358017265718) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909938767) (lf 1867902) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 6051198663690790535176) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3539315) (lf 5682263784414951669772) (lf 2483101701)) (node (lf 125906229502117) (lf 125358956036124) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1035930177333149754) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 1130496975025029142) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 954862086377865268) (lf 882786896731209748) (lf 1695889)) (node (lf 3288719403) (lf 14631141466) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 9150548940839411433544) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1130534359360454692) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 136353133158520) (lf 7010510433512864399392) (lf 5838659603)) (node (lf 12819292327) (lf 8265123228703135580212) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348821) (lf 9150621005030519259220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 138001863344196) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 981883680853491740) (lf 909820589123387434) (lf 2080595991)) (node (lf 12953460897) (lf 8486484158687564480566) (lf 12953460897) (lf 12953460897)) (node (lf 8265145767599913156766) (lf 1130493675550572552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522871) (lf 675614715594063880) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 7231817308207136849932) (lf 13221798021)) (node (lf 11879637157) (lf 126452293746716) (lf 11879637157) (lf 11879637157)) (node (lf 114362699776136) (lf 13691781184) (lf 114362699776136) (lf 114362699776136)) (node (lf 8523735087) (lf 1130496975293464602) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731785) (lf 12214919222) (lf 8191075027137100775446) (lf 2214731785)) (node (lf 16040452267) (lf 7822239241346715402292) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 13422805064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528440295513) (lf 1130525563401519142) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972877333) (lf 14362435670) (lf 882793492593016864) (lf 5972877333)) (node (lf 34638576050203) (lf 1116991672091082804) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 126458199326806) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 1130517869235929162) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 864793387331960860) (lf 882809985267433534) (lf 8191210140627843104918)) (node (lf 46734143692867) (lf 7379562422871689527354) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025113761) (lf 134699301928968) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 8191075019440519381000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 116553869918215) (lf 1044912086343794700) (lf 1138699)) (node (lf 15637815433) (lf 1116992774689718326) (lf 15637815433) (lf 15637815433)) (node (lf 981896882577490058) (lf 1026940574693539904) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 860209) (lf 1130500274231050272) (lf 860209) (lf 860209))) (node (node (lf 7674638256168252833928) (lf 102263910547514) (lf 936831191234428950) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 837768495193604148) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1117015866581385312) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 1130507971886301232) (lf 2105533) (lf 2105533))) (node (node (lf 32437539397651) (lf 1117015861950873696) (lf 8781695102167609573408) (lf 32437539397651)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 1035947769519194202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 134706147213400) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079184) (lf 125357210992668) (lf 107758045675588) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 9150485882748046737466) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1130496974353940492) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 792708305905909768) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c404182f7265a03949868e9a85ef1bcc16e827301120a7401482f709364b9406981dd1f114cb616080670de602d49758753075a1c941d18793065e0922393c2730c121bcc15382ad1dfa3c6c04282bf0e4e06d40ee81d9039e3e2472c8e9b25ca019407280b50ea61c943c9932d1dce4bac55b83ad065e0e8a996c727036a09cc30482a71dfa02141568f1b057e07747c492e503b2396403281cf1d36039405a874f0e3a1e9417786f3075a4c1e19f83a2a6070cfc1d552f7a60e1e3a71ac6f125d24bac7ba92e525ed1c9e3938e9b05ee07e498187278e4e09d46f64727a64e032471a81610e4d4cae177928504914ca6428878ea64f1bcc98fc3ab069e0e9a139c27301824c9a139c609106e4c3c74d86f9263e0ae499381d91cb2058413953278c1220dc992c2d70de64c8a139c2731bd94c8e1db83a6a643214c3b8531f9c32182441b930f1d36036497682d701021bcc378829f053a3afc0198037008a4c2c73881a301261d0c38e876f263e0e9c06781dd03b212047c48e591ed604142b4818ca63f18241db88378df21bcc15b82bb011a0b7498d42f78c121be437980b7017602f41d382f7106e0adc98ec2bb2637085414e48378c121bcc05d80bd074e0bdc78d83ad106e02fc05b86f1013203c407680eb08fa3dd474d8ded1ed64bb419f8063010e3b9c16092e8a6331bc424484871eba3d1c7ba8069093e0f1c21493151f1212dc2e185c70b921474934531790a21f9a98ac49f00d2070c05a874f0ea61c7439288010fd6131c2ca841ca6271dc4988c8530ea14c3e0e786f305ae0eec1d347fd8eea20c43fe52ffa5fe1d5a986c6f3039e0ee41d3530b83aa4b7a984c057013938d60b381611c6a39643cac10702a11d863b088310f294c1e4288738a60b14cc0ab530387723a6a97cc6f3011a4be2980c48708f949e60479278a5ff092497ec72b0f2d18263048ac8a5f71e5c05a872b0ead067e37986f1033d4be616e8298a5ef49847c452f58de60d04979c3b907454bc637986f125df022c0cd52ed836a1bcc37881b7037239c472c808b033d2ade10682488e4f0d0472c46098de61bc455b83a3075a20dc30480c3019a034415e82e105ae0b747738f1b1dfa019c10680850e4e02a417787a50e3a1e6c14492e31ce2061c0bd89aaa5c71bcc378819a833f043c0cf4727875a1bc43938e9b25d23dd49308f8925ca4bac06d80e11c3237b4971809ca5d70bbc05a87a510a21d3a974c0e905de1e9438e874f016a127c7ae47278de61bc407282ef0f4a1eac38e87270e9e1e1c05a92e51f12170c2e481f525d2066c7384609956e20dc37986f10d461a4c1d580c1019e07740ea81cf1f124bac7b5848107a2182413b860ea5d739c474d92e90de215a44d552e98342068c71a8e1925cf015404e52e589563d7241bc6f3017602f41d547318e6220da971c6a30d260144029860ea5c31aec386924fa49e1b8255bc6f50d361a4c7c08ab725c24b8c3778f8d153e10dc7ae52e3956e194456952e1a5c2193c56952e18dea1a6c34986ef15a52ade1a08ab6a5bf1bcc37892538116067a55bc33f1f021a94351869b070639649298f8d0c5e14e455b85231eb92ade31d8ab6a4a718e456a83a58d76494a1d1c3a5019a0e8a94ac55f0986190494a47bf8d6a0fc42c885128e6b1cd43df52dd8d62192437752db8be618da18ec11904460c72965c505100e1b94399c73310994ad69658856902307ac2ea4737a56a1cdc3e0881125b30d94346856ca5af060c0d652d5900e0bfc39987b506414b4e35d870ea5a30c84967c845259b21543d852cb8e6e210c37252c989ca1412963c6c9082e14aa962c68d06414b0e35d86e4a5831cdc3ea52bf900a141295ec8270e661f6c1d952bb89ce15b295cc6c70e1d4ade0f883b2a56b1f541d952b387660ce43ea87b990b21ee23d9c4e90ad91cbe3d983b30e5e1f62958c85710b21eba957c2fd06414ab60a28338a5571dfc402c84910094aa640888590ef51dae399876aa54f216440852a58e5e1ef419c480b90b2202a951c77f254321243d9529f806600d42ff529d843e0b7c14b529b8d9a152c0a2852c852b0b7414a529985b60a5a94bc69d0d2a1c4c37752958dc24a4e2e984e1908e212441244d789ae02fc27052918d661822947c6c707160cda946c4e50a050ca6194810b025d4a2e083812ea513341c31d8d02a50f4a1c816843320454a1e93f9031086e4082942c78f250721443d243738de60dca940c37f0e0d49fe2248431204d49f603580f300f949ee3f688310ec1086606280cb0071085e10b82190d5d49e625b8480a4ef03cc0e681f8a4eb12ec06944fd821a13f2939c58f0929431634e86a90a6d424e86790930a464312938c58f0931080e05c80c703fd07f610180bb03f92a5e54b837b17e149be2ef926d8966137a935c6f3188549a620e84c70fce2144400453b8a761a7c29a52678bca178c38352658bba176c38352639bb215a46f2525d8d6e08e430845c1811e0f4492e45bd8b82033c2de526183a2177c25985c2a4bf01ac07b845700f9497624184b108f1496e36085630dc94966352869724af163c3835255899a135406952538dc64946386924f9086493642c8856a4971afc2a886e4a49304540cc52478d821b92922c4ef09e200e2921c305070a0d8a920c21b05b6097291fc4c319fd) (ReplayFast.packedGroup 6 0x4ef4993c1d5264d4f0e362859b0e1d4f0617f831ea77f0f0c0cdc1cb03354cc60e99330a77b0b949ddc2d701494ee6182839306c938ee0768e3aa76f0b949dac4b50cd5215e42c885725a5498e9318db68b4b126c25c84b50976169497580e91ede3d7c2b48e688b4b061c2d28e6aa76712ec33553b1896a034a9d7c2bf05823b0a9d6d34f1d863bbc12782490c36081c77d82791d454eae3098666a7530f2c00c53a789563b429d2c6f303b20d041d553a381d64d8a9cfd39f05ca4c9c9d0c0cf0cd54e7603681d927394e7e17480a4a73b0d040a8537ba6f638dc0db8e38a7370a2c05a93110f394e66428879aa65b023416e86f3053a08149965397841a18741285395816a4e4e99e8ab6a72321043c9473d90821cf29c7c4ad1da14cfe03280b5267e05229c6c0e901694e2e42c87c0a71319ec33c8f729eb3186430e8f58a70f02f40fc538588723d8a9abc20d26ad4e0e378808f08fa382c2438f4ca70303940708dbaa6ff196c651537da59e1b8a74cc2811d314dee0dc81bf1cb54de62908d4aa4fb013c93e52d1a5a21b8a9bbced50c3a3d229a1d343012d4dd64298744a6e73b5c3958dfca6e30cbc55b40a584e619d4052536f90a61e7299ed33d0f254db603380a6a6d706dc0d19369816a02549b3c74f10a21d0a9b2c4391de94d8e044804d01393c0e3798c3c8e5712c47814727895212b47a4471d8f1e1e5c38e872b0e721fbc39347258e4a4d863a980b4a6bf19ec779535d816a1d3c3a9871d0e4a1ce43f587278e4e01da9adc8410fd54d661538298a6ab1e5c40e87eea6a719ec76b534f80ce01a47684e998cf23a6298fc24b25eb081414e4837a5ea3a52053c20d049502960058273014e029441b53018a3e3c4297cc4b32696019c3788f031e164bc62e3851d1e0e1c8630e83cb0849029676381d9263e3ba410680a5059e019c9a987210f224d52781c0890de24c0241bc0a701aa20dc7818dc901be39fc1dc81f89e07002c1398ec70d461a6c349828104ea18bc78b860b0c32365a41bce43014e0354052883704e64d2c0058ec7059e033406781dd03aa073c7898e611cfe041407380df1e1a372497c82751e2e1864026808900ce1be43798ea7040e092c3c887970e421cac38f87ef25e200dc1e2829d00320acc02580a1091a3c0a978c6f109023c2c783819f879614a421240a7906e0224139934b00163b1c16780670de6029c06681b503b207540e78e61010602d43a987250f264be478b861904960814106829d1dd1029e41b808900163b1c139934f263e3ba499380d1033e029c978419f841a0b3c033819f26ab092c9a8c61d1e0d4b9e32d8d82833f4cc4730934b059e019c37887930f2e1c9439587530fde02d40cf81c31cfe3c4c93092e71e194c7e37982dd263d4d3e3798083010a398477492df05ba00cc14e52f1a6960b3c03386f3016a1d4c392879325e60cbc97883ab05ba3ba4106824b0c323c5c97cc281269d4bce03386f304922adc1028ee905ba0a72978c6f3065e4bca41bc2732696002c76382cf00ce1bcc41b8e0325f20204774935926b64d549a880b50756030c0cf8e7f014e083416780670de24cc47308f0703861874789824b24c24bc4786419f836e06e4730819f1c854d561068081059e4d543a8535ba6b21bcc1d18e0301b20ee473f535980163b1c41b92f91dd20834701808104e60b3c033832f26af09243c893558e424d4e3ce828aa6a302040da81cf016a036473f534b895a3c1a998c08b033d4bc6033808109460b3c3c987250ea6037405a81b50f2e1cac3f787910e421fe497384b71e163c1c1e5846ea5cf128c03386f10b8e14747888f070862187421140a7a5e24b9a005c6f305c2002c0da931e801709cc99880a705c24c3441b92f905c21bcc19f826b07460eac1d681dd03b24d2c9a7800b1bee37cc0b08daca69f39fc6e4934d82c2390a005c08501b6002a9a5c4af269312b47aa5331814e20dc97c933104e54d1e37884a3095e3bcc9308ef6a68b024c17793438e8a1e9e42987a6a683023c25880d2814f0984053475f90821d7a99fc75f267b21043a9533b8cf637723d6c72b0f594ce633d8e68a66f06fc0e18e548e4f002420f400b858a0bbc97587a50016019438e87271c7d4cd604180851cbd4cce07480e11bb9029e17086f3014e4c0a973ce61037e390a71dc08925cd1d6e428875a814f07640e780a71c7639d40b0826b1b7d029e0e781d9014e39fc721816104d63722053c27305c20224304933104120b2c04281cf03aa07740da80cf0df20acc37980a7067e0e8c1d682ef0f4a1c74393c79b0515029e04486f1014e039407487271d1e4c0474653319dd209b433c8efaa65f20c43ba47278596021437884a9157e0a2c3ce87210ea202d40728e5b0ad23a52304c6f3266109ce37c86f30c1209cc044872705ee0b8499782b32663086c14e532fa5da0bda983c61308494bb637983b7260d0bde3938ebf1dce081c03386090df21bcc17b80a9015e06d49768e9b261e3c6c15982dd07560e9c19783ad26554a1694282ee85ef3b9c37982f71e360b5c99793230c1209cc1518efd058e021403386f303ba3e2497280b50ea61c943c98ab7065e4c2a997c2f71e364c3c74d80df04f637b2985c3b707450bde3938ebf1dce081c13980890c121be437982e905660b7414e80332616)) (q (ReplayFast.packedGroup 6 0x3b4429e80370a520a74761835f16d20e2c61054078de21bcca038385071630b2a0ec0cd019e507ca0e54218de21bcc5c08c8707262f9aa0fc1611cf2074476f80cd02764c3476486a70d360d2ca008e5d0de61a94384941f1d860d7c5bb81450a7a3082a0fc1611cf2074476f80cd261a3b2438482d1274e500472e8083036a033c06080630de21bcc14e803709023b542b48c87077e3b1c07092eaa83b19ac773439586be0e52304c0cd01821bcc102820d0c11506e28e85c90b79505e01e9416a833184c33754178346024aa0acefd053e3afaa09c2c9057e3bfaa08c2d11df94c1e06780cd018e03043788f2709023c8c01b83c50a524c1c12e540f885e107aa06c0cd01821bcc55b824925ea39eaa05c4af25c94cf699e824ea81319ac74d54078de21bcc5e2838916d5501605a839728071d5441887cea80305e40cd53ff8cd639629fec2a31be54fee2558e4aa7f3129c05a53f79dfe0ccc72153f58ebe1dca988c019016a4c4438f47a3903a1e8a98dc6f31d4e3ba4046931aa7e70d0473453eda7da39c214fc215053d4fc606884dea7df1fac20e53ed86be3bf23f2c8410fc94fae1698ec2a7d31f4c3f842a381121bcc1518298a7cf0b643355367a6ce02d29f2c75101694c4e05a931303154f8e774835f1dfd4f8604693389d274d5c1da429f8de6023414f829a9ca73a4c72953df8d461a6c31953dd8e7a1d1a9ebc35f05114f5627485950ad94f4e37981d505ae0e9a9e7c08505114f161c483b0a77f0b4c14e53398de64ce29cfc85b0f8721543e1474d8fa61d32984c81d0e950ab604480ef055a4c229abc8470fb14ce610d82db05394c9e9858b310246271a985c121024e28aa971c7a300321ca640e8728a59739543848e58a58320c43aa4e939d2638e40b68db49d2705940b18dba9ca7394c74981611bc14a0e273855d25951cce399880689c313842ea4e698de64c2a70ec6bb0dc5268642d881390aa204a423c849108d23c63ab80b4901f203c41488609007215440145a582b60c8212bc2ff0641066e960939f0b4a4cc412b8eff1c8a066c74088f1019a033c0b08dcd0cd60a0479a88f58cf23cca478c8f125c5237e33c826d1e651e6e1408f32833723c437886f30335182614e8eea84af4cc447886f90de21bd4379879b04ae4efc3e0425791e21be4353869b0696095c3048261069e0acc46f479b91e21be4353869b075a237c330834b04ae4f4a330c3ad0de61e6a2d2d39f0de6398c33085a5075a1e6e9ea93cf24d516969cf8e630cc223d49608e6105861be42d28e5f266a26841598e5d04ea08346db828b01c21e6c4ced28305dd169637a86f925824e7c73186610f820f0c1aa85a5019a032473086f70d261a9416d82df1cba39c44ce8b5d17b60ccc71b8151020e39a470e499d8de24c9a3e0c6f3133919862d292c11cc24e7c73182c3065e095c72e8067069e0d34330828505be39c43e08e5b03760ebc072891125d612b473247c19ce2398437893390f824c9c65153399ce23984378926b264f1c24735926126711f0637b86930d4a0e245ae82ff06d21f0442c87af06420464734c1270a2a351246fc6f315162b541c48a948cc3019c72f933526ad16969cf8e6325821be437a8e691cba19842d283c3069e237a734ce6311e21bcc30489a11cd22a2c56a8389069e2a52734c6f9264d268673186f9264e23d24ced3d517dd23d637993d71515169696088f1273e1be437a82450cc20eb41e1834f0b4923c637c808d01120adc45948df8de207340e881f71c6e39ac1998bdb178216645e445a580ce4b04730939f1cc60b0c37888f111ea237c5ed88e117824f6c3c788510f4a0bbc06a80e901a639a42d292611ce21c2473548f591e24b049cf8e630df21bcc1c9833315aa267471b815100660a7415982371b3d23c6960939f1cc61be43798a8b11e22dcc1998e3702a200cc14e82b3046e30da330ce5d258239849cf8e6305861be437993c50cc2396c4d0926b151623d44798bef07164f6c3c988410f3e0a3472f829d042a0aec9ecc0ed03f126863308e5b278a4e7c9ec806d1cba4b047308e63134203540fc49a1a7aa0cbc03382c327ba0e241c389a127b61e5c40e875727be267c05a53df8936034c33580fb1ce2128c73453db80ce1bcc9ed53dd80ce1bcc48982ef0f5221043c993db956e092497a8e5e8cc34e7c72e80672582398473182c30de606ec1d780e517de244465182ef25d60e4c3d4849b10821e4c127866b0cc239c29e2d39f27b24f140e68e5aa7b3397473186a70d361bcc71b834b06664f545b953c5836a397403392c11cc24e7c73182c30de21a9c34d86f3075e03945f789111906328c9ea92eb0696168c0ed8e6aa73f4b049e2939f1cc14f4e304932784c20aca960d2c1277a4c9c9e8d2c1076e4b049878e5b277a1bcc1d381d91c6e09ec0b08db6a5834f449608e6327a60e2434986a304e209f43058d9ea5834f44353869b266209941a592c127aa0bcc9ebcad5072629f29ead3d5070a0e4c65153d597b60e245c452c18d461a4c138827d0c164cc4353869b04ca0d2c9e98bcf27a20ba418292c106c94f4e351869304e209f430593d319294b061d892c10f814f4e1798ac8a7a31a4c35186f304e209f43058c36a79f0e2c5b953cda59e0c7a9e5c28f0f3e21043c993c9814e4f1e3098664a78b) (q (ReplayFast.packedGroup 6 0x4d1c983540fa61212bca075347a66a06d40cd8661065e505c73d9347039a074471f8ef7020a4cfca0ec5291ddd505e0da835f24d61c24146879d10a61d4405a9309281f12b40e88f54a81b02d43a888530f3a0a32983d3e1266a06d4a168e811cc63bac79781cd03ee391405a81050ea2214c3ce87f9260e15a4239801705154c1e0da81f7016a1d4c42087eb260e0cbc79188df8a524cfa32ec1df019e0334335800b0cba0ebc46f8f348cbb077c06780cd0cd6002c37a86f903c20f0c9f093db28021bcca06865d27da2fba32ed40103be4f8499a81b500c61972a06d40103be4f8499a81b500c63cd432ed2eb0cba328a393c7271eba12947b554098e9e02d29ffc72b1e4d4ff6003807695070ebc1af8a82a7b7504c1618eea83bf033c066866b03bd4f5e1068e1aa6930d7c61141f789563c8a0efc1df03b207dc71ace35059e0b447644e359dce0b3479a41f783be07340fb874b9d3605b47c04609816a1d44429879d055907de3a581df03b207dca0086091dbe3cbc7358e351dee0d7c9a48e351dee0834a008e6b010606d49bfc0631cb702d4729c75110a61e741474e35a80239ac04181b5019e033406080630de21bcc14e8037040a12047b284a91c3618747aa46098e96077c0e681d9036a018c37c86f10dea12bc9eb83c31c6a396c04180b50ea621043f58e530c1239e47648ed51d8e1c249ed4609a6fe1bd437c81d9039a0f0c06680c10de21bcc10282070c120a7498d87091cf63bc49edc3af0ad2321a9bfc4af036a018c04180b50ea621043c986f50df207640e683c31c36092430e832f1e461c249ed937f1d1a15a4a0353db8e124dfc1d793db280d4dfe04184af0de2321c9bf93db8ad23c2a72dc6f50df2077c0ec81cd078612bca0081b5019a03043798e5d1cc6396c7308e5f0e120ebc14e8919040a4dfa71ac6f50df2077c0ec81cd27ae0f0c2579401036a021471a8e5d1cc6396c730820d075e4dfa9ebc19b095e1d2c0ef81cd03b206d406680c70182018c3798083016a1d4c3aa884110621fac3c9881b1c6a394c9eb8e791d023a3473d87090ad20a742d68033281a14741978154a7af12bc3a581b500c6020c05a875310821fac71a8e530eaa20c440d874f10a21d0c0ef81d9019a4f6c38493d70ad23bc415194171c1d4f6e04180cd1dd60a8ca0b8e06a7af06d42d586f103d6291a751c6f11dd63bc438485691afd394e06780cd0182018c37886f3090200dc1e283d1053a3bb47618e371ddd38d6257874b036a018c04180b50ea2214c3ce81df03b238d2723c61d014d38de30e940e9c6b020c3f08ec90c120a2a3f0c6f30e120d7c62143978de21bcc1cb8e808e97077c0e681d903ee500406686f10de6037c07080d701c6396c7408e951cfe37dc74782a30e5639ec1cbce8d06be15a461441df83ee077ca0081b5019a018c71b8e3d1caa020c1cb93fb0fc238fca188e59059e1d2c70d80e101ae4ff47214e1ba5f6092a3f0c1df019e03349ff81df1c7a0b1c0fb8e5527f60e5ca008e37010606d406680630de21f8472685691b061c24722930d1c72037c9cd47e1872e500471b8083019e030403186f10902392c01a8023078a0f4430e8e47008210bc20f87e70fd2214442987e10e3e0f8400c84ff020604c470d41f783be076c0ee8e450d4e1a6c1a5866103be076c71e839703ba391416680cf019a018c0fb824b0c2619bc72c874b8c3a392a1cbc0cd01821bcc102820d053a38fa0fbc1df03b6077472281d10d4e1a6c1a586f90dea07dc1e187c083ef076c0ef94011c6e020c71e81dd1c8a0b343cb881d0f2621043cf874b03ee38fc156c20d27ad07dea0081db1c6e020c0e88e3901be033415194171be5077e353869b02760584a0e942728560e0c199834b27b638d4a0480d7284a0ccc1c1813b2802077c729810506660b3406680c100c61bcca0f835f03ee09241028207053a4c6c75182ad1bfd07de0da86f10f2e1e4c40e88410ec61f340a483970b361684a1081f71775502619993db020a020c1668383027650040da80632812077c7299433040e09243cb8793103a21043ab87630f9a02d40a485a7072d50260da8333059a4f6c04180cf019a018c0e8940d0f2e20743ab80b528124c262568e889ca70e0ca0086f303be3c4c1df942126122d8271ac161283a509ca15833302761a9c34d838306964f6c03180e1286238d4a128f8901060b343798e531dee50161af8b729ca706d406780cd01821bc4379829d006e120497584a91ec938d603182cd06660384a1893db010606d47298e350e1212bca025403a80602d29edc2cd280206d406780cd0182508c9ed879310821f341cb87090cd639c2a19c0cd283e0d7c98d83bf2842060c4e7541f8de21bcca0f8b6aa6ff0b3c03180e1016a1d4c420879326fe092aa18c0cf019a19aaa17c659014950b60e881dd1d01509ea13942ba85650b241ec855107a1a3aa16c1651e5950ae066930d1ca704ec0388e52a8534c3474a542782761a9c34d838306961982984c083059a033406080630de60d7c0c18ef7053a0a8c1028e150492035c01e809326121e5aa12c13b00e2074472954239cd6074472d541f8b2604ec34d86f30d4a2ddc2d0853716d150760b0813b2802033c06680c10de21a9c34d86f30d4a397473c930d03a20d2c7648edf283a501c2b48ed50902) (ReplayFast.packedGroup 6 0x306c15f85ed261e3c2a3a2c569038619ac04180ab0de6031424d84b91e4e3d7c77883a701c64ce414c8ed5265a0bcc78541f7a76a07da143c6f3011a0a74014874483ef51540c482c90ad2070c012808300c63d7c07184a1016a1d3c3a8885110a61ce43ce8f5f01c60a1a0c4c5690386020c378818903ee023c25c802b090139867858ef107061be437a86f301f603c474683c3056e2a0a3a2c6f90de6023414c829d01a60854a2542879e9210d414382888cbb14740a9428780c64ff20fbc5690386020c0c494491dde3a1432e41899ebe12841cb8f48804b061c0c48287004a07dc17287451e5d07de72a87451e5e0584a1440258306061c0418063004a398425f93a9057a0b9497181f701ae00f49b453078056034a730c02501061bdc3788e61011e12e423e8481078a0f4424c809127520af417292e3260e3c8a9d4d4551cc300942b48287286a3c9c1728161261a3a32012c5690de21bcc1af94450052009401580c901960a7473042878312061c1438745289e3cba9cacf6f010612749d48ef7058e4e529d4cf6f093a020c379808d05324cb41798f128e8b020c379835f1dee023499c82df28920a7476f8f65040a08541668eb9007e1d149da8f6e8e8b018c071849d016a1d44429871f27523d52143c06d288a0a1c79182e528ad0a1e03694450ad206240c181870106018c37884ab289a516425f84b5276e4b8c79380d7007a023c24083c5012a1d1c3a2884110a61c8c3a88019050e02d2a2cc56900da511437b86f128a6023c25c847d09020f141e884990122515c15e82e5262a4b8aa2bc56928a6515625c866aa8a7513c79352ffa5fe02d2a28c2e50cd55136a2694491dd6513e17293a4a89b3bc479382dd274951162b4835f288a3bbca248f48a89703c415d54498de6023416f829d006e1bc425c8480a88f184c70d544586be15a40c18187010602ac03184ab0cba3a1425f80fb096a50747788e75011e035c01e80d3012a0af49b34e85895615a404180ab0dee1bc41cb808f097211f42408037078a0f4424c8e8501da4c5406982df1de50e5e03186f31de23d7c046933905be038c1cb465d8956020c031865d097e12d4a0e8e7b1cea037c01e936b28470af4335541d896a4de616f866a8cbb12ac2b4808301561bdc37886f30cba023c25c847d090200dc1e283d10932024474293151cea0b7c14e531581064c1e071843526293a1637982bd0586034c14e80ef1dd1197603186f31d1a3bc47af80df011a4ce416f8397853a10d476a8215059a3acc0efc0b5007e508a055c19b0de21bcc1cb81cf03a202ac0ef865d28763cba32ec0ab0de21bcc61481df01560e5c0e881cf039a1bc434d86a506be391429b93791e59077e06680cf03be19ac055839703a2073c0e693e10de23bac71f8ef71dfa1c2432e941d1a9919761cb81d1039a1a6c35285368157197406b80e3019e02ac9c1839703a2073c0e681df27c2033434d86f30d4a3c8c7778e8506be19ac7ae93071eca1c2429b8f630a423082983c39703a2197406b80e3039a3a142b481651ef102ae1cb81d1039e07340ef93e10de21bcca1880ab051e50ec983542b9f1214a472c53078d4a1a6c29e86f11e5e50ac722428f8d4a1a6c29e86f11dd638fc77b8efd0a521c246a640aba8621a941cb81d10d36073429e81cf0cba038c06b80e103be4f8473a8e8525c60d7c983828f0ad202ac7895307a7fe4c1ca21ce150e563dba983c6f3260d4ffe70c872b1ee90a3e7b58f650e12505a055c1df27c2197406b80e3072e074473a81cf25c60d7c0e68e85020a02aca009335079615a4147825f1d714b8e7978f291c0e15a49ff4e85a86a37cc3958e4e9ceb3bdc6ff8ef30ad21cac77843978cba038406f81df1cfe4bb432e80df01ae37dc0718e8f0e563a340ef93e11cf61bcc740839706be0f24742848d180d0e5e32e80df01ae37dc0718e8f0e56077c9f08e7b01c239fc0559401266a3a041cb835f1d2a076c71c8105051e097c73a428f80c600fc10492e3051d360e3848d82a8833d7474487270946068c9c1543f9e4650f637886f328770d7c61447598eb202d2a1cc0b50ea2214c3ce9436a4d71c24935543786be0a32a1ace550ad23932a19c8410e4550b6a088eeb05963cd2a15c5291a954b2e99a86f10de650ac616818f020a4b2aa15d3ed06be38fc77b87090a5216b2a13c7090731509605a94238e9e214439c80769c3f39ec0d08e1ea83f0d7c0c780130511505e35285930d3614f437886f3185a30842b485291c9950461649410a81f1d3c428873900c64d36020842f00ed19760ef82650cb939862408ef08cbb19747308eff039e07649a68e7e9cc3197406780cd1cc24d2c3358f1aa81b068c4f04e6183be4f8432e8ee905925004730835f266a06d4031940ca6bb0b241af9347802e0a3a983c5290e12308232ec0cf019a19ac32e52e588762676031935c8cbb4c1c0ef93e100164f6c32e92e5281e50040ef93e1266a002c9ed81b500c602d4983899ca5cb50040ef93e1266a06d40318e9b03a23e2497292ea933b26743a7530783be4f8400593db0cba500499a81b5019e030403186f1260e4d1c7388e9b27da07340e88e591f12041497280b50ea21d4c42988410ee21fac0c785691ed612047ae83c507a214a420e842f1e8d4d1e031940103be197400593e127b6)))) (q (q (ReplayFast.packedGroup 6 0x1f3c06a80e101ae038c06993ff09621c24786926b01c602ac047806f01aa034c2588f4d01c23c349b9c6171ee709a47b9526b8d461a6c3798c3f04d218b23e7c2c90f9e3c7e935940b0592018c05a874f10a21d0c78d8f1f0d0609b47c64f1fa7964ffa3e7d26b01564c1ca058063016a1d5441887cf0e9e2144400873900de3d747ba93d7086a0e641978f1f0c2609741098ebf007e01da78fc435133938de3f08185004a4dfc9b98e3701c2035c07192e305ae50a271bc025030a1f849bf9373011e1bc4068848107a20f1415e940b0386020c03180b50ea621043f593bb004a09cc0318f231d9238dc78f5373811e1bc4068848107a20f1415e869b0d4618dc142940b0386020c03186f307060d7c173940f016a035c071938327fe1c2461f861d26e5503e379944b0ea621043f5869b0d4618dca0580631dce3d747a3940f085e168420e537f830a02ac9bf944d01be038406b80e325c650a4a27d307261e3a3aa26c7e1004a4dfca26944f2816020c0e182730596018c05a875310821e4c72380a51d91513e0528f22a89b0094a05808303861f849bf82730596018c05a875310821e4c3a788511002061405586f3260e513ca298c430106070c1658063016a060ca269456a8a702ac37993d726463c8aa27d44f1e9951363a788510f0a02aca298f23289a4c3c2e78e88a8af02ac37993231d91514e3ab881d10660b2c30e8662a60f023c3789306a89f0b2c05580630de63b5c794820d0c3a0eac1978250a89b1bcc79183a7261e0eb40fa8e88a6ff00940c287e10386020c379835f26fe512e3848c42a6ff4dfc06b80e327fd4dfe773820d0592502c9bf5307896203f49838480a7af10d49eb540f8de630fc30d827d1f194f5e2cc84c68fc3009405586f30fc24f5c9f08eeb05c20eac0058347261e38fc0b08e7aa7af00943f082730d361a8c31b93d71e6b196c7818c1b8306296a139c2731e691f860c2808f004a502c0e1808300c61bc43f080d1057a12041e88c1b27c20b547778eed1dd2010421780e12849306e0c287e101a20af460d82d3281e511607080e328534ea43958f0ca81f00943788185011e12041e8940b0386020c03180b50e9e214439c934d0e124f5e37993d6a69b018c7ae934d1e8d306e0128c1b1df91f860c280252816070c04180630de24ff43f093e11dde504405a94290b82503c7765429a7c23bcca0580830386018ca0880b50eae20744198efd0e12198c30b8efb04d2505e33d8ee8a7fb023c05586f301aa038406b80e31cea0a7401480d309623c341518e108fc300941c18e35030a502c0e1808300c61bcc05a874f10a21d0c3f0870927af298c0c18c42a79700f404b53198c3a267260dc709004a1a6c35186371dde3b0c30e8da48fc3023c04180ab0de21bcc77e829d006e085423f8ebf263200fc04b8e18830b15a43f093cb0ad2306c778802503094e5628e8156983700943f0856905a63c2c33a8f6a8fc300942b48f6b18363bc4165940b0386020c0319395016a037c0708e8d1e164c3c3f08f26a72b00942b48f6b18363bc416580ab0de61d4c4208793030a3c9c1d5832f03123b549ca800aa74b3dac351869b0de64e9260dc0250ad23daca0581c30106306c07080d71e160a8c70753cba77a3c9a9d2c63726ee30fa9cac347261e50d40b08e8ca6d319ec7854c1b80c61bcc0469339053a3b5410282cf26ee386a0c4c063156d06163f08f6a804b020c03186f1004a06240c2808f097251242408f551dee0f447a08041085e306c7b7872b1c2a035ca2a82bd05c63b7c1069315851201dc39e879e9837020c03180e3093e19ac15e82e51e5e0704a124185831200940418063030a12d498a82bd05c60b7c76f8c1b1ded4c569da81848e8b038425292e4830b06247b2808300c63dbc071849d030a034415e82e305ca0b7c76f8f2f1dee08340e08744830b06143354725893a018c1e587249d0b018c392c435083d06160c48f651ede03147aa83cb086a3a1479781851dee1c949d293369d732adc9d5871c8e4b1bcc05583ab086a06247b283cb093a018c3928f65093a038c04180630fd621043a980b5057e0b1c7898edf261e0d1c74a81612869061605586f307560cbc1d38f6f01c6020c0319339053a3b7c10282151d7200fc03b873910a21c6c00c818527293a160c48f55086a0f2c062849d01c6020c03181c103ee3bdc16480b50ea621043f58725a756107a0fbc0630de64ce414e8edf042a0b340ef8eb88313062425f81f705be0b8c16c82bd01a2030c2b481c3004a020c3788e8508fa1cac2418481078a4c549d480630cca184c3928c1b1da11c9603184ab0e4a4da29d4c0e101ae380a9b4c0630fd61e4c20f842f014e3b3298ac1c30106018c73a8eef1dda035c01e84ab26d13a1616f82e3057a03440318ef11daa306e10693ca831307dc17282bd01a2030c2b486f103123c8c7938f2909020f1498a418983ee0b8c16c82bd01a2030c2b481c301061bc40c48c1b09020f141e893c71d094da621794249d0b070c0418e851e1a3d3479d80e1095610bc4ce4e858386020c03180e309424c549eb8ed09837018c7af8ed501c612841068745a78e386a0fbd3b50cd600940fb87450ad2070c04180ab0dee1a6c37a86f30d4a126c25c8f491e4e514c7af83ab0a7a50d4a0b80e3065e04142948599267e) (q (ReplayFast.packedGroup 6 0x3cd44f84a85a8360094a2a84b703020d7c256849f1e8e4ff43c7c08f0de212dc24083d1078a00d401580ab0b8611f41af82850df21bcc9f3878f0e56133c15b8f3f15091e3e16480830156018c76b8f3b041a010421780770e72214438d878f00322adc082832f02a2393a7a3c08f0de2009425b848107a202ac2e1847d0de63d1c9ff8f75085e4984267940d1d35516e04786f109020f44015847d05aa4c1c06980ef24e151667a8844b098d3cfe21c842f1e7d5156012941b288e3d2401281812836511c1af849d0936514c9f38726a8a70e0c37c86f10dea1bcc7a68f0724c23a241e1944f875e2fbaa23c6f1094a127c7af92611d1a05b47b154458cca510e03194468fc3070404187e0a873018ca1bc00900ed506e0c082c9010607040319438a8231d44429828d8f3a0d7c164808305194d9625d93fca68712cc25d8f749c6f018c3788435083a506c26341818382009404186f10de6060404784b7090200dc1e88e371d9a512414e82d326ca3d747838f39094601049c19343289d4d96256849f1e8e4ffc9a6804127ba025a766c08f0de212dc24083d10156170c23e83830df21bd47778eed095a127c2178efd1de61caca2a9261099e37fc16c8e7b0786068c77483af13e538de37880ab096e171c28e808f09020f441e280370706018c3798e372672512414e8e3505a602d43a7875310a2210439c87eb269a514c031841d084a10bc30e8ecc9c6f1bc425b808f09020f140318eef26ca1fac4208753016a0af4a2a94108303009471b8727286e0b440e080250106018c05a875310821fac0c093e11de23bbc9f083cb26ca12cca219417a82e3bca9b2c0ab00c61bc42e3851d26ca1072a21d3e109663bcc392861704d23bea0c0d43705a2070401294430302511401281c101060b4403180b528a71d3c42887a51e0e513e16886f105de0ebc33d944d9d1249847a65445811a0b4404181c100c602d43a988410f261fac05586f31bf63b549bb824b049e081400b832f06660a742128e4d01924e526fdc08300c602d43a988410fd602ac37883cb1bf6512c06885c70a3a511420e544b811a1d3c428873900c61bcc14e82151d3e00fc03b944588723b6a6fdc3cb011a018c05a875310821fac05586f10de61874212851d0b8e034414e82051c350606046808300c602d437982d3053e0a8c14e820503021d3c428874301064f2c70541818106018c05a875110a61c7c3a788510e8637ec01f8eb31daa37f41e581809d67018c70a4dfb8ea2214c38f874f10a21d0c04180631d6637ec1e5803d03030604049544385a2020c0e08063016a1d4c42087eb1de23b0c77780ab00c61bc41e5861d084a1c9428e8ef30966171aa1bc0251c6e3dac3938efd011a4ce41c18e350382020c03180b50e9e1d4c42888410e721fac9ac8f5ca853147499f535987964d64a0ac4391f014d6604680ab00c61bc4379841d00ee147401e803f0b8e386475f80d126b1503e3a988410f263bf404693391dce0e0c71a80ab00c61bcca0a82d3040e0a74124802900660cbc19981511cb138de25d8e3727fb0b8c3354e37906e4c7c71b93d7a68e3d24777849d283a3d329a3c4a5093e3bc4a0e8f5ea63f0b0c1668ec69c6f12ec0e0808300c602d43a988410fd61e4c71b8eef1e824bb616f94189e83018c3798ed11dde023416f931e9c6f1bc405584bb0b8e147403188ed0796109420e8613087219bc16f8ef491db3bc4a0e8396906f12ec9f347e1820a0616199933e804b00940c287e11eaa38dc47687cf1e5e3d0499b81b7106d3d067c492ed059612b40418063041a385630e8e1a8f9f23b404181c106be1f3a476c0d701c6510a3e7cf8905963d542568063016a1d3c428874311da3c4c33d8f6f0e561f3a476ce151f123d5425682cb00c602d43a988410fd61e4c476875110a61e7405582d5260e3dbc7a08e850c2e09a47c24f4185964d1a476cf8905963d5425680ab00c61a8c34d86f31dbe18dc106861d04a223b4211832f066614740ab8e549c6f00940c28f890fc23d54256808f01063bdc99c8edf059e18749eb8e371e5e07047a053d7830a3bdc3f080e127fa0b4c7894f419c2a26747aa4e158de23d5421784351e8217047b747e1804a06147c486a30d361bcc3f080df01c2035c74a8f131c2a4c3c79782a31dee0d7c7aa827d0c5a3e149ddc61718794dfe76f8f890d461a6c3798f55264b18dc971c61d18790a8e16982a28fc306147b287e125c63cba976cedf25da002a971c025014a49ae05593249e3f0b5c9914e37810602ac03186f3011a4ce416e8edf053a0eac1d382cf040a0cbc1d682490f2e1e3c40e88510eae1e9405a82ef036e3c4c9878e948fc300940c28f890952020c03181c105a202d43a888530f3a1f849f094371ded1f8601281851f1212a404181c100c60b4405a875110a61e7476f87e1055a3bda3f0c185004a3e2425480830382018c16880b50fc219d478947e18e9e21443a1818501060b4c15187cfa79638520c0c1810031061601280ab030a1f8471b87cf1e3e037c06b80e325c60b84a27800a9e3f1f8401281851c6e1f3c13982cb2816070c0418063016a1d3c42887431e3e002c77f867b27964b8a78fc0250fc2061471b87cf04e602ac16a93070ce64bb479447cf8386020c1af87cf05aa51143e782d51e3d1f3e037808f0156) (ReplayFast.packedGroup 6 0x1ce434d84bb0d4618dc25b80cb004a0f147a4943908d90f1604181c100c602d43a988410fd61d444298771004a02ac37886f3078a0d7c0c78c2702020054082861d083a197472c43c58106070403180b52632503a0fbc1f71e460f140fb802527ce12029ffc063016a1d3c428873900ee001c70d43c583ee3c8c0fb802500c60f147c0535d8e1216b27c0c02509031bc47aa8d831eb90f160e0849b010612e47a48ed1059a02d43a7875110a2214c3a1879d0ff211b4004935d1dde0a8c04b8e0a83ef009437886a30d3607dc9f38637078a10667648e1f04e50f160fb93e71c6a10d424f8025010605e405580630de2070405a87510ea61d54429884110621dc43f5881b135214741e280f90832023c240802b006a034c1698153259510663a988410fd61d4442987f90d361a8c31b849f004a020c20c8e85281a3e029a4cec3054637f27c0cf890a3e3e0220cc6f1079610647b28f6b0e1235fa1e2c063093e10d49f3875310821fac4d4875110a61fe43b881c10d361a8c31b80250de24d249ff808f09020f149738e84a7ff12fc37a86f70bda127c012808327fe3a14a06c47326ed4d2625f86f50dee17b401286f10de63e2474d940f0b9e4d229ffc02501061bc400a83cb0832063474681eb1ad926a620e8423078a0f2ca2d93771ed507de01286f10d461a6c0fb8ec913523c7e1398f038c6e387e30e8d7c9353034424f8025010612e479383cb0e9a1fc69d587248e9b1fa442987f908d9131e70382a31dd507de21a849f010602ac03181c10e9a38d405a874f0ea2214442988010ee2387c28e81f713521fc42e484c69353032c01280ab1352054a0fbc0830382018c05a87551062206c3a888530ee20344062802502f21bcc965942b03ee0a7429482051d6638f270fc75310821fac3a888530ee21d3c4288801038202fc21a849f004a020c0558063083a108c00a818f031a0d7c263940f0b9207ac30e81fb1cf11d360e0849f0106018c3a68e1f016a0b3476f8edb8a3e3b6a3f8c0bf077e08023a6c4b9038210d424f808300c63c0c05a82c9059a23b476183cb054610746fe87f10e9a4f2a781c0630ea21d4c42988410ee21fac056841c9c3f12e4068849f0ea21d4c42988410ee21fac05693ab1d0926a60e080d1018a020c37980330202041c14e818f031a0d7c70f40ad8382009404180150796063c1af88ec804b02ac3798025015a26a406f80e101c6513478f8f7293533c0c4d4942f24d626a2781d40d015a09cca2889a9935202b479149a9804a50340568f0327fe26a49fe800b1e5a05b4a2649a9a7fe3c0ca0680ad004a020c03189a904e612b493493830fd621043a980b5036e0294a26c6f1289926a6a0680ad28ba503478193ff2846515425280250de202ac2e180ad0df219ac06182e505be3ca4793872b24c211f470382b71d02133c0d189a8a8ab5034056945528bb10e4a288f2ca8ab4ffc01286f1015650342e3851d0106018ca2a9437816a1d3c3a9885110821ce43f594370839515605680250de206dc33582e5289b3ca49308e80a7ff3c0ca0680ad27fe4ff4a268272a7ff10d424f8f030de20094055940d0b8617242e3851d015a020c031945304e64e0c9ff818728aa02d29ffc69b0d4618dc9ff5453886a127c031866b057a0b9416f8eeb1d9208349c2841d078a0f2ca2d8f26a70b1fbc40e8797278e092a781c2651e054c561a383aa9e0702b4a0693e704e612b404180ab1e06514c031802524d21fac4208753016a061c0db9314a4d312b437880ab0b8e14740319269078a0f2ca2d9377270a108aa2dc6f128af023c24054538de60af49918e34a4d312b437880ab0b8e1474031841d084a10e430e8eda9e0702b4a0693e704e612b437880250156170c2e4808300c610d493494551e061874a2b8ec905964c3c05a81b71cf13c0e031940d004a1bc405585c30b9202b49f38273086a5154256869b0d4618dc04194531e05515e37886f326ee187404784811d8600dc9df5455895a51543a75269886a02b4a0693e704e612b437880250156170c2e485c70a3a018c1e59268a8ab214440084c6a8a7061c05a82bd059e515aa06c0ad004a12ec259940d1e52029405580d10de602b401284b3281a4c8c794544d8016506e33d8efea6d31d4c42087eb26d21c92a06c0ad004a12ec3398272a7ff3c0c9b4c61d0cf63b1a6fdd3831bf64da29c1c2c5059e3b1a0c0d3771e0502b601286f10302037c07180ad28994dce1998b729c2312cc7a640ad804a060406f80d701c6384404480e11ee63d1c1af80d5015602b498a932580de0b5406940ad804a12dc0564e118de238449308df6a62b1bc4351869b0de64f9c31b89a524c23a6c9718e78934b26947ba4f738de239fc9308f0c9e8f1bc479d92611cf60a8c6fb4f3b9c220a8c7794a859dfa0a8c70c40ad8302038c06b80e1015a009403184b309764d0c7af8f0d1c220f2c1518ef306be269414688530fd22a149b9841e950b03840718f0d08763dca4d2c6a30d361bcc9928ed68303009405586f103020b241af9455096e170ca0d8a85134a516ca298f3589464ff47ae49a5811e1bc401284b709020f4479c828501061be43798ed11e6a4f9c79d93831e9a024493082b71d12068c4d24f3b841a0104031844126293cd637884b70d461a6c3798f5d0c6e128c7a692612882))) (q (ReplayFast.packedGroup 6 0x7dc01286f10d461a6c0c080af00160bdc31b867b1c3e3b1a057c1f70302009405793e10fce37ec0c080af27c200940fb8188815f07dc0c080af004a020c0318e3508e202d40e0941b04e511c671a843501561bc43a7875310a2210439c87eb0f2611c428e85c71c8619eca15806d0a3a02ac0318ee7285601dc0038249065e055a721c69b0d4618dc3788eff1d8e3c6c78987f18e1218746bf4181815e514405793fd01561bc40c081c11e3e171c28e9452830302bc21a81f7010602ac0318181282602d43a787510ea6214442988410e721dc43f587930fe20d7c76493ff156e01dc309832f001219bc20e80c90a3a05140ab8e448cbb020c03181f7282602d43a988410fd61d444298771050a009405586f10de64f8c474818f02020054082841d0cba390a0c0c1f703023a1498f82c11d913a1605784350106018c05a839728920b7ca0c8e84872f020c76193c727fd06060fb8eff1dd251241cb40af83ee009405793e10302002c3f38eb31bf707046fd4eb3804a07dc05793e10302002c0c4c7e7285a10d40418063016a1d3c3a8885110a61ce43b881890fe20d7c6fdc67b04e51fc6012808300c63d423f3c6f10de6077e9f18c2883133ba433d8efc830302bc06880ab0de612ec0c08f1f262a4cda0c0c0af01a202ac3799303097203440fb808300c6510425c80af27c203440fb808300c63bac77482c31e0502be21a81f7015e077c0c081c104e619ec77f80631d8e4bcc30e871c830307dc05780a503ee02bc0ef8189050a020c03180b50d361a8c31b84350fe21f9c76f8ec91dce12dc1af936903011fc614281f703be00943f38ec9285e3b9a3f3c08300c602d43a888530ee21d3c4288739004a05e49ff80770c3a001413993ed031d12f677f942f1e35077e71a938305ed062637c81f701a2031437984bf015e077c14c829d042a0aec01b808300c602d43a7875310a2210439c87eb03121f9c25e8dfb26b23daa3f3c6f108fe122433d934c83bf505c77e41899d8e4c6c78d82071d6502be068843503ee02ac03186f30976062405781c31e3e3b7c78983a707560eb419781df1d723bda0efc0d1018a1bcc14e82052655062625d81f70106077c0c48edf1e260b04a0a418983ee1f9c1428189275e0b1c76341898fce02ac06886f303be0eac19784b90106018c05a875310821e4c3f881891da91fc60418063016a1d4c42087eb0fe11f9e37980d103be12e4062843503ee020c031940d053a0854a0a930105823b5474f803f00ee1ce442887e70fe14c0606881f700c63c2c98d83cb007e01dc39c88510fce4c0420e541581a21bcc05583a7075a018c05a875310821e4c97592f38156034437983ab065e03149798ec6a81b3ba476182c12829077e25c80d1018a10d40fb808300c61bcca2a9439053a08541cb8ec91dfe3aac16081de872f12fc0fb80250106018c98f940d072d515625c80d103ee020c0319441a8263c0e78180b4a87303440fb80831dd23bac76182c3282b4eac9ff533d8de23bf47758ef30e1203f44b980d29c23384477794151e464cf4a17c6f10de60d7c3848c2ca82b3d74a07c4b51e99503605a8f6d1e921d429f5c4bb096a3dba99ec6f10de650ec77b47cf804a020c77b87cf1eda3d9260cc6f10de630b4611859b18314bd60e08f229edb0f2c2364f51831e001403b4f399e4650ec7774f1f8382070c7974f03a7563a120fbc26503ed3a163a988410fd61d4442987710e4a3a140568f269353173c6b741f7a4d607da3a6d33d01690f161638ab683ef0f1401281f727ce12067918273281a3b220fbc1f7078a3ca476480250de21a8c34d84b51e3e3c8a1e2c1f7004a0f1424d848127ce1d34400c6f1093602ac2e180250e4e3d34047847d0b8249842678f3928823d442228a088e9b1bc424d80ab0b8600940bc86f3095a1c9c7ba808f08fa4c1c2e084cf05a63cfc9f68bf889031d34a058f89095a12023a6c49b27cd0f161e281f70e9a0704041806327ce38d405a875310821fac40092690de23d349308e8902da3d42400c6f10156171c28e80631eba50544d4474d804a1bc4351869b096612ec9a18e111e063b5a1e2c1f7004a02ac37886f3078a4f9c3a68edf1dae3b9c38480fd185a25bc4b980d306be4faa3a6c1c10106018c1e293e71c6a02d401286f10d461a6c31b84811c3e1d321e2c3c51c6a3e040e0808300c602d43aa883110360094351869b0c6e200476f8ee71db73b6c9ae48018382020c03180b50ea621043c980d1018a009437886f3100218746138d7f06be0e4c3848ef725ea0942400c1c10106018c05a874d804a1bc4379943b281d0f1606881c103ee020c03184b9096a3d7c76b8f4d07960b3405a875310821fac9d5841f08723db20fbc801078a3b240fb80250e9a4f9c1398f23281b1bc4351869b1e051d360128083097612dc79182731e4e18741e5874d0e494c663f48f4990a61fe21e2c3c51003126c24f84a327ce3d721e2c1f7078a4f9c71a86f10156171c28e93e70106070403180b50ea621043f584710e9e214440085c30b92516271bc08f08f911c6031843513510f160e081f70106018c25d84b71c6a02d43a7875310a2210440087eb078a3b4476a83cb1c6d0f1604181c100c602d43a888530ff212dc01283c5086a11c47a443c58106070403180b50ea2214c3fc874f10a2) (q (ReplayFast.packedGroup 6 0x29c06f86f101563dcc77f81811e3502ae05580250016038406b80e3014e02b406f86a30d362a147a384c703ee01bc9f082d51dee4c1c99e8e1104d23bec31686171d4507de00580d72692037c0718f47014e2a1401280a70d461a6c31b8f810c3a1bc46be40ad8de21bcc7868f2928763cea053c00b01c6038406a802501561bc437980a7096a4f9c05693a91dfe02241af88e901a60b8c76381f716d64fdc0a881071e2205ac711428fa6421fa20fbc0ab014e12d49f3800b01c2035406f8e7f069e07e2053c00b01c6035c07080251e1a3ca479d835f04ca0b6437886a30d361bcc9d58c2704fa18ca005c1f70016029400580a709365142005c0250de21bcc147943b0015077e1d78be68017029c0ef940b001609cc2368f2e83bf029c0ef82e3093619aa0efc47d1e4611f425181df051e07dc01286f90de21bd4379835f0b3a49841e18be7075e3a222cec59d0de61bc4012828f06be23a425181df01563b7c3a58b6b066639540a881071ef205ac716474b86be1bcc01286f101560d3c5f383af1d2a03ec0fc459d804a07dc14784a306be167414286f90de21bcc3a5459d851e0d7c37980250de230b4053859d1846129c9d3859311d20a140fb80ab1cc21d5c5b5847106660d549fd89e715e6054409081071c4d1d5e05586f70dea0d3c395c1f90bd511f6251828f014e126c005802501561bc425284ab0eae3cbc79385c3289a023c39585c108fa133c7038f3f034628223abc0a70956129400581f7004a0d7c3ab878f288d1d5e14286f90de21bcc7b2874b8e560adc54444a3851e002c7948f4d014e126c9fe800b094a12ac7af878f1edd11c6a039420851f029c005828f281611c425184ad10023d5232ec3af2841128e3788f8924c21d2a238c0a72816002c7ba8f6f08db12b44004397a6963c6a147c0a7050e3bac77784ab268e3b3477b428789364de2056cf0d1dd20b7c14340a783ee02b405280ad05ca002c05586f30756029c14782bf072e4ed419780831dae0d1c9fe8e4f281e4fac08281bf11bd0e5e053828f057e02ac05686f305ca0eac197800b0106018c55b8797103a1d5c05a81c327d619aa147c0a7001602b417293b701561bcc1d5832f074e0eb40318ef3011a4ce414e8ed7040a0b0499540ad804a0a3ca1f800b072e020c03180a703ee02b49f093db016a1d4442987f90e9e21443a1802508da3ca47b68f270e564f2c703446d815e0a3e05693e11dde11c405693e100163bcc775846d1dfa0e5c0418063014e07dc9ed80b50eaa20c440d875110a61fe43b8806f004a05e405586f90de21bd4147940728420f0c93092cb0f9e4e549ae428fa7c2020c378832f06860a3c71f85c7020a50a2238c0ad27c2002c77983970106018c05381f727b602d43a888530ff200942588f6d1de111b600583970106018c05381f7015a4f849ed80b50ea2214c3ce877105c611b42388f29096a19bc30986271e464b947994471804a020ca0f446d85c64f8477984b50cde184c3138eef25ca3bea057c025287902b60578f23015e3b44057800b072e020c03180ad1c6a029c01286f108324b9c7ae4419816a1d3c42887a50e9a0cbca0382ee815f002c1cb808300c602b471a80b50ea621043c980af08320d7c7648e4704e5106601286f10de630a2057c69b015a1a8c31b80250de21064012800b015a0e5c04180631c6a02d43aa883110361d4c42087eb015e3b9c761846d24d23b6c76f446d81a2512a057c00b015a0e5c71a869b0d4618dc01286f11c3e009400580af0106018c05a875110a61fe43a788510e721bc49a685c11eda3daa057c69b0d4618dc3788ed71c3e3dd2056c00b072e07dc04180ad281e11b4a098471015e3b22238c08300c602d43a888530f3a1dc4012941e88db002c1cb80ad281e4de47774397838206dca268f1e815b02b41cb81f7282600940418063016a1d4442987710f3a11b4a0f8ec888db1d4c4208793096a018c9e4439783ee504c053800b1dae3ca410681c108e102b6012808300c61bc425184b5283a508c77581c1016a0e5c3a8842f10a63bb43b887f90b8202b423688ec8947029c00586f31dae3bcc79482cd011a0b7c14e81c1040a11c2053c1f7014e0294053800b03ee4edc78640a783ee029c78342f78c5e35fa053c1f71dfe0704041806303be3c6c16880b50ea621043f5800b004a0bdc9f080a685ef3c6c7868e43096649a20efc00b03ee3c3425a80250de21bcc9bc81de814f3ba432e84391e21002e005849b093e128c7ae8f3528a2029a0c4c35f06662daa053c49f09463d7424d866b05be3bbc33280250de21a8c34d86f31e4618cc1af84c10c9a2fe2005c189014e002c17b44718106018c05a875310821e4c01292eb04920cbca0342f78cf63d720c4c1f700163c1a0c0cd831e25029e00580ab0de6029c17283ab067e07dc783945101561bcc17283ab065e020c03184bb1da23d5416081c3265a02d49c98eee814f002c01286f10de6029c9f08f38814f002c97a800b0302029c04181891d924de416080af1dd5062604180630016060416180b50ea2214c3b880a7004a19940c4835f031e004ca218ed08313002c05386650c26020c03180b50ea621043c98f40814f020c03180d109763c7c7688f23059a02d43a988410f264eac7688063014e3d020c0c1f71e0d02be10694448017) (ReplayFast.packedGroup 6 0x1d54400c04d00fa116c47447558de2498477b80fb010637fc06d80b50eaa20c440d81fb0b9216a477a851f1ddd0f6e01286f90dea1bcc1e183db1d863b1c73c847d86be513a1edc6f50df200941e18481263e020c37980670e961e3c1ed835f041a11f44eb8a0905121e7c420879304920e2c4008a8c93af002c379944f1b7511f6012848100ce1d2c98f86f50df20f0c3c783db06be39fc4eb847d03de28263798bee93af1294783447d841a0d7c03381c10106396a1edc6f1096a170c2e485c70dea1be41e1931f00161bcc6e28ee91cf60ebc07283db13ae2fba1edc04d00d6022435386a30d361a94238834b029a497c1ed827508f9275e0e08083030607d43c388310eaa4f5c05a478f8df21bcc15b878f1dd237fc73d81a3075e280a476c75501691d2e03386f50df200941e186f303be128c3a5835f11da1dc42b4944f1d291dc602686930de21a8c379877091db013434986f10d461bcc78985690ee3497c13a860f18491d2e04886f50df20f0c25f931f0382020c7748e7b1dee39d4072865d094e02d4197875310821e4c9d644a38df21bcc15b84a306be1d2c3b8856915063a523b8c6f10de62a223a5c6f10de639fc7018f13034615a44f344a38de23ba46ff8e7b1dee068c1d7856913f5077e00586f10de637146e48dbb24c60d7c0ef4481804a1be4251874b1d860d7c240877111bf200447647718df21bdc37982b70eaf125454344818e963b0c1af80251d8e1be437b86f10dea1bcc1e18e79075e2f9c2b484811dbd1d2e01284a30e961d5c3b888df11d926a624e938c91db03cc9b148e98c66199246fc6f9100309d4159477180ce1be437982b70ee21e3e1af8a8a8ee312ec37885c70a3a4c7c0e080831dd237fc7798ef501b6127405a87531dde21041e5843127dd1d5e033931f03821d5c1af820d0f1e3dbc24e87708f1f1bdc34d86f50d4a15a429985e718311dc60418f1301d2396a3abcee91de60a043418efa8e97009498f86f90dee1bc437a83c309021c9e03381c1010616741af820d1ca618263048f0d1d1e3dbc07293f88c13127405a80e901ce39fa2cec6f50dee17b43788ee91cf63bdc77984c7875e15a42e78c7c89474c7c0e080830016370c6ee8dc51b92019c074849d0c11120625d85f10b850096012819a88fb088401c40ad8ad250bc3b8402589461a6c01280cf27ce1a8c31b86a7015a3b547b593770b3a033c9f38f6b26ee1a6c35186370de2076c7b28709274a35fc0c18a5e815b009406793e71c6a1a6c35186370e4e4d3c04181b5019a030435386f308fa0d2c24081d10e9602b4142829f05460a7410284c70eae3b4471e8e7926923a7c1e581050346011406c801911d2024a3abc3331c9638e46f9861d01b2386a263c00b098e1d5c7688dc30c2e09fc7714757898e1d5c13f8f58898f1bc437984c68eaf002c6ea8dad1b7618740d189d6815b1a6c35186370de61d5c056827f0f1e3b447618ee306be4eea3a5c69b0d4618dc00586f10de637b47738e591eba09fc1998f8d0c36131e5b88bbf0306275a240c6a70d3611f41a58025019e4f9c06680c10de6131c053874b04fe120414c447d804a033c9f381db08f916761a5859d1c991e3e199878f06be38fa056c6f3280a02b23abc00b1b8a0d7c3ab474b8e963bda012d3d1004a128a2cec33317a5009604181c100491206240880111d9120634d86a30c6e1bc42408ee71da23b7c77185690c2e2efa240c6a50d3614f43788481177e2ec47ac942b1eb912062b48f891eb22f4a012c0250e4e4d3c3798481011a0b4c14e802905460a7c2ce88df134b03f43f8c4b301a51676012847d84f6029e34d86a30c6e002c3788dc31bda375493187f11bc90096005859d001611f40418025014e1204151829f050a4d3c9eb88df84f6237a476c2f308e123a6a19874691bf002c6e18ddd1b7e36b4166804501ba20de9b38096804b237c73188370049237e41b8f1e900315a4a1a83331dbd07de378869b0d4a07da3fcc9cd0716277a3c7c6f30666392c9718e588eaf002c3798dc326e636d2263c78f031102b6351869b1dde18dc0568bd283131a9c34d834b00161bc43798dc31b6a3734931818889031d5c263848103351f3e7978e810dee1bc437a85ed13523ca23b8cf890dee1bd43e744818d361a8c31b87710de612041af869b0d4618dc379827f0ff230f47ac8ed10c2e3b8a3fcc69b0d4618dc3798ee71eba3e3430d8c3c8f1f0d7c379878f18861c249bf478f8d361a8c31b8f5d1f1215a413f878e8f9f17b43e78f7489033b2479182730c3a120460d8c3c8fcf26947a647cf8de21bcc1af942f1846173c74d478f8de21bcc1af942f184e3b9c30d8f8c8ee3002c351869b0de6370c6e68ded06be18dc9718dd4855b1e740058dc3055a37323abc00b04f637123a5cefd0d461a6c7778637015a3a8a2cec27b1b6d131e16c827d097b4f7c33344a3801611f613d8dcc88db0edc9e941f78a72171a0c0d385083902be042933e8017002c0cd40ad9dfa187476140aba62e1ce2053c4b527cd00960e281c91caa4cc4735400b8016037c0708025014e39fc05282e52619029e93580258016038c07080df004a029c05580ad1ee612f478940ad804a029c37886a30d3602bc05682731e4609a4799862d0c2e35f2057c025014e1204056c0af0157009400580e101c6))))) (q (q (q (ReplayFast.packedGroup 6 0x37340c481d1289a3cb40c082751d55060637884bb0b8e147424e82c100ce081c79183cb086206020c4cf2f0ad2002c6e686930d4609d40c482150c1e507437c86f105662af210ac05324bd06267948eff00163734341879a815b029c0128f27015a02d60058dcd050209cc47a8efe815b3bfc7408ec9015a02d42528f22816b002c6e682751d56081c25d80e5036e0b0403380831c364bb477580e5036e0b040338083016a1d4c420879309760622056ce81036e020c79784a7015a507425a8eff01ca019c16080b50ea621043c98eeb03130b0403393c8815b3cbc2b487ce814f00943788189015a029c93082151e163dac33d8f5e842b00940c480ad0de2029c930821503a20a241464287a4c20a1a146c00b1bda03cc0fc42158de2498498f81c101060854144c289050e0a049c4428983c2002c6e48f73050219dc78b428780164cea10ac3ad0de2498478d8f75093a03a414640a7831200940058287014e02b40c4802500160a6c10a82891bca0a0414c42a780163714931942f1bc90a6e00586a70d3637b47c4856908e249dc1a540a78312009400580a7050f37647858f6b050219e47b440a7804a02b40c48287042a029c1408289053319e47c242898de215a46c1428780161a4c37886a31bda3b9c7c482750ad20a041a7860b177a0ccc72c81cd001637b4035869b0d4a4c1210acf1b1e2615a4384800b1b923c6c76386f10d461a6c140935105ed02b60c48025263e1be4353869b0dea0f0c05682151daa3c2c7468067075e03941438f6503b6120210ac0ad0dea1be401283c30d4e1a6c10a81db05110a3623e8ee685130d2c33087c0842b1bd437c80250786062414c8ec71cfe0e5c78d8f1300ce0852056c6f50df200941e18189263e0704041800b0dee1bc40568dd91daa3c2c7468067075e0394156808d050e3d941448419093611f2144ce8d051a383a143ce8d1ed6070404186f10de6502c38480b5190e2fcc3a7818310a21e140fa85cd1ec502b637a86f9004a0f0c0c4931f0de202b41448299050e0a6c73c8e9b054e128c2e3851d05da0f6a251c4b30cf63a3a240c34b0f810a9e74d8e790d461a6c31b82a71d110f6e03393090382020c1ed429b811a4c7c00586f70de21bd414d8dc308323b9c2599352853703941d781c101060a6c254847d80ce4baa14dc3af011a0704041800b0dee1bc437a8ded053610662e185f101d60134035809f099e01f214dc06725d24d0a143d31f0382020c378828701a2171c28e829b1cf23a6c9848df700ce036c1edc0b50ea621043f587211d110a6e1d780e505360a346fe429b8382020c0338a030346386425480b50ea6382c42083cb0c3a1fac21242998dea1be401283c303121bc414c83db075e0a6c773938f1dbe15a4483821487b73a6474d429b8dea1be41e1829b00ce12a437a86f9078608541d786a30d3618dc7aa82a78c3a326a14dc0e500ce4c7c0e080831f12502c2b480b50cba1d4c19788410f2609d412482071d7d0a6600586f11bda36ec9318de5075e1c24643428d8346280a144c6f50df20f0c98f81c101061bdc3788ec71cfe0e5c78d8067042a3c4c144828d0b8617c414c8f070c3a4be49aa824a853302343798205040e0a6c1538ea68497019c125428d80ce39fc04686f301a212cc14e8f0d1e0e08140738e148513019c0e080830de2380c06c80b50ea621043f5828701a24bc2143c08d0df21bcc98e8298842b4c7c0e080830de215a43848c8703e207bc2d580b52582206a056c6f50df200941e18189263e070404182e7042a02b40ef806b050e022407580d309664d3c144835f0fce50444d44289a6be3bf2143c6f50df200941e1878e83bf002c3798dc508fa36ea056c02503121bd437c83c30512077c251835f015a1d2c1ed40ada63e1c9c0568ede842b4c7c3798ec71dd24f8c78d88ef18862fbc1c5828d10a61e449cb8f06831308540c482df2741085637c80250312023416f86f305320a7410a82bb090203b4014931f0382020c14380d3096a12ec9a784bd098e0a0416f800b1b86498c99993ab0831131e00582811b9112060c48025263e070404184811daa3c2c7468067075e039414392ea890300940c482df27421be404682df0de60a6414e821505760814014931f0382020c0058287090212ec06980eb0b3a3722240c6f50df20f0c98f81c101061bdc37884810b3a03ac06984b50bda4d3c3048ed71cf2131c76f46098106070498f86090ea621043c993ab049516760058dc31b764e0403383af25d5120600586f70de21bd43798dc91cfe3c4c075856901a612d42f68f0d0b9e31f461183891ae50626a18818887b73b7c2b4877085131bd437c802507863b0c3a5859c8313009498f81c10106002c37c81891bb23b547788067041a0d7c15688df1de23c2c37c86f70de21bcc15b8e0f01b62a241448a8d0f3a214c3a880b50b463d949308756855b3bc41af8f0b0df21bd437983c3289e3a320c4c0250d461a6c24084b507b603ec3aa89d7031201ac40041898de24984012931f0106002c6e1818924c6019c10682ad10a61e443e5877526e211c23bac06d06be070404183ad072a0cbc0a88101031e1dd441887a10511275e1af80250df21bcc15b8a8a91d30acc544475581f61bc493084b5263e070400586a30d3637147748ec31dee01ac03384a70ad2) (ReplayFast.packedGroup 6 0x183a723c7c52542095a722c3f52521390e2fc80389c7f16642b74e3da57e205271cc2dd074d38de0f885d89c5b38b41904e358bf217dc01c4e2d8d121b92713c67d0bb1388e276857c9c3f1acc3834e1b86f61c1a70cd3570765385609481b09c234e2c3bd436985fe0da2707c083010207b40d74e0ba7aa2054703c8470dc9380e27385709bff019c3f7935b25fa4d84007824a9bfb022407680d29bf71c142494df780b2027a6f9ce3728ae0f449384ded81f620c26f4c3cb0876379620f80ab815601da6f0c1d101f61fc26eec0650a52067c93d81488eb71d6c3a14047808e1f826ecc42f087247226eac04d013d3746087846c9b9b074c08781969b9315e439445ef8bde1bf42f44dc58212072c0cb4dc38e7201da6dfd26703f936ee0418067059a070497f4db7839a0eec1004dad841a0b1c1af93cf0f3e4e446d64db58bfe1aba6d8c0f903f136b619983c49b0703340fc4d7da6da0d7c64dcc190f2130a616b82f8984f4fa420e4c1b810a0b241af8e5a98334dbc9e74b6b89d6144a55bc73b15171d541144a8980da07640694a8783b60542542c3b70741062603681889507034426c4a5f8b221c1a504c2d703ba269246fc1dd11bd275e27587be93530f1c20e4907820e056247ac81d081123be25d883291d30cbc12748df85ca49d2143c2870e8d21662c8851490ab0c7c96687d707611fce07687f290a702f405d83a690a300dc20348498a520522420c32f267d20fe1069329273209249e7832f10770d741d04839842e090a41bc6b70d620d6a419c2e50cd920c62ef81fe905f04343df405780ae03b4158809c905b181c204482981f607ea413c4ab0a3e10721cbc209072e0a2a40fc79d076520761ea83d30d5d206e0e781f8902f1ee43d745d38f2a174a403c0db008a1f8a400c0db0582081c12493290f4a0bbc1d692768fff1cfc3d682f68fef4ca43d282f68fe7499c26f47eb849e1f9e9aa841e86c307241b047e381024d123f0c081106d1f7e0338e1a8e9b019c3a647dd81b24daa3a2c0870e891c76034871c8fa7021c7b647d1895e4d723e7c2cd0fc1067e253819e8f9b18e494347c981024f2a3e0c00b24c51ef6225927e80ef018c03b418b8106062a124c0670491025e040809685170214145418d810606320c7c083031d10860348420883f01a420f446f810e11ba20ec069083910960348424884701a4211424d80ce0932128c06704a1093e033824e829301940a4409581020252239c08708e50f6e35883da8f6f212441647b190921ef23b4c8490ed11df642a877c8e472104391478d90821e323d3c85128111c6e428871a8f4321443fb479d8fbe1f723cdc7df0f911e5e3ef87b68f071f7c3c1476d8fbe1db23cac829104d1e4e41488168f1f20a4403478190521e023c5c839105d1e1e41c87f28e5b216439647858fa6207a3bac81d10651dc6418881a8edf20c43c3471f90a61c7a3abc8530fc51d56429878a8d1f20fc347472d90761a3a00cc72d00311c8e39180188e3f1c7c00c471b8e3600621e2c06707891d4e36792dc8ea3023494e474f811a4a6214ac08d05290ca602d83288e9703ec9374479811e11e2050c0890141182e359860a865b1adc196447b811e11ea23fc08f08fd0976037825c853b023414e4297811a0a5a1b7c6f306dd1bbe35886ee8a2b1ad428a457f8de215fa2c0c6f10b01160e37885828afb1bc42be415180da05420abc06d02ad0566036815880fb01ac03e409f8112027a04ec0890139028e04480a282ab01b40aa415380da054a308c6b30c211836359860c8c1f1acc307451b8d6a146a28bc6b50a2d144e35a85128a331ad428c43758de60dd21b8c6f306e10db6379836c8e53022c9244199811606620cbc08b032d0676045819c8b0b1bc42c2409388d2024a056c08d01591c9e03792408e43002c6f2469380163782330c00b1bb119760058dd48c13002c6e845ed801637222d5c00b1b8516960058dbe8b3f002c6dd459d801636d2263c00b1b6112f60058db68947002c6e64481801637a223ec1cd08e301b43ca446d80da07340a8441987020aca1edc6d10ddd0e5e143879e85ef0b0c07282f6872b1e9c3ce436186c24cfc0a485a30ec60a7c1cc43618b42167ca01839885ef0ebc17742ad8ebe1f32153c5c30b8a13cc2c142a381f6136a14fc81d0fa10a6e166806703820e5455b879310821f32049c02508da00940498e688533196c6be428d8fa61ffa049c025261e0b5c04386f3076e4fcc1d3937b03ba0a34049827b03360a3401286f305ae0edc1d381dd261e0ba41c1800b0de236ec9318dc5190630a41b083b10fae21543d8834d0b4a2d12049c29f054609ec0058db71b76498c6df8dad020a01140d180d9012606343a188510edd0a3601293f3001609ec6da42898102036c0228092850f21043c6822884e70064394879683bf00d420540b58116075c4d240ad8de64efa053c10900710096a00800b004a029c1358db6814f009400580b5004a09ac0ef835f014e02b401293e104e60a1c13086f90de21bcc474428780164d949314273801637243788ded050e0a9a0efc02527c2002c1358dc4831307340694181806e102a056c0ad004a002c05ac26b1b9902b601280a70dea1be41e1826b27c2002c0ef8dc8814f0994012c19b004a029c79380ad016a07847648eff0016)) (q (ReplayFast.packedGroup 6 0x1584261933926994d3e2169016a69b109c06580b900d64d2e26f902ca69317d430547dd808a1f729a3c6a90d3a14e29a2c88d03da245209ec2c100c223c497e813d04914d0e13e91d4a6734ce421c84c3084e032c05c84df00da442c06380b902c207ec8b953398ac24ce299ec65b0e154ce6261842726714cee36a92f8a673032c05c933789be486231ad2cd064918c631a869d0c614cce2c88e4ca663109c952482d8056006c416506b80221092830d061223a06948355061834e0684830452b8d1a1a24295532d82c24242995c6bb0e154c7e27685bea63b0ee41004fe58cae09f413b86131ffa3f9498dc20725314c661c492d2a62b031c01381989f273e4c7ce8f8f03463e6a7c9cf931f2a06947e64f93834e06847c9530f8e5e095a6f2c017000e379209ec141027a4c42984c06d086a4c1e880930582c245a2981c65508c9215617e88549243248429f8553123d2486490854112a94bce03590370c3a408a876d2f321d94bc606580c700da171497885c2a6030e0c1a552ffa5fe25542b0891ea5ff152c2a78920a5f301b410f50ed86b24be4036911121da4bd406380b9040205848bc52f9a1da4be41ac92f500da031c05c820102da437a97cd0ed02ca4bd6036806b20663f1c2919024a1db01b429d806b12aa43b497a90332022241406380b900d607c41008fdea02301b40358fc706a2235c0b1901107723f7a97ac35900da14ec4aa890525ea031c05c806d03e2080486f52f580da14ec4828955018e02e410081f102ca45e2876c06d00de01ac8d78ff702ca43b2886c06d0a76032c05c84df245e443490d84390a46247a979c0cb018e01b42e285c30da24bc62798538a47b009c00d8130a36f09443b08148a36b031c05c81faa02301b40358fc7066640428d3d23d236a469c30b91b6a47b48f49128619244d48f630d861d24794bb63358634a5d31c3c2e9c5d310c14b9e1c592b925c70ec4965c79d10c54afe17e8127257d4b069668320a57f0c84959d2a110494ab603792a98bea18ca952c0cb0172137a94ec1271d3d4a6616087de8e3b1c7412552878d521ab41105281853a0a5c93fc30f24eb0dec1b7526f878e10ac20e526b859e092a934c41f0166092a026c04d01d601f2931c023005600c401b92450a2d1f963f287faa4bf0b8498a5253817e02f433745798af2494a92dc569031d49260e482d1284d49060df81050291422603281c711e13e3605c80b707a2017401c4f89858e09427c2c05d08ca101a7c0ce190dcd3de62f38edf24a922f607d85ea910322040908127144d22064e18123165921c645e8871024e220245ec123024222f27bac06d02a600b406941afa55206ba7b9c6bd0dc13dbe2758f6d8db21aba7b5c71725013ce634386891e71371627685df0afe371473a4f69839e3b0a7aec6bb0dc122ae2fa88aa9e530c34095832c87d30fa41fc803883bf007c0ef4f1b87160eca78bc089011a08fc15c48af901614b2456c1231e7d22ae3229290914f0f2c988489f818a02dc04780891e35227626785f0912f1934231486f83c206b215bcf1706b23ca444f82b7113a0d5444b83050d8221bc453855d024e3d92437c883115a0d5444b8305011621bc7ae812103060c848448797028a213c455925b1ea222ba7b2c32111d71e5c42786e4913f0224046889f05e623ac7b1c23705693d7e17e812106413d76016801d06aa04ba7acc4eb1eab1b5429c4f518b1a39327a6c845259a4f02797c557117f139c2824883811e022c2c48f2e90e721cc0918121117d21ce439812711053d1e844903d0346422a7a0c6cd25593cfe27285450a093cee2738557024e3ce62828f3586423cce3cb88089e5f13b42c14f2d8112023415c4f2787023c9a794c8b7056f0dfc044808d056d37a62528de8856f0bcc15b4f2784660ae2791d0b9034a41e278fd2a510b90df635b837c9e37137c24a4f17805a03040a84f138b3215b2788c4f30b053c36360830506420ce640b83389e171b04182838525653c1e0d2906e843f13ac29c421d843a087c3574f03810a0afc4784eff8b8a02ec26e4efd894a0f2c2128efba63211ca77bc067040e1c6a77ac4a90796187421244238c3a108a779c2cd03924d82778c0db01ca3e52777c5cd0ba240ba112c20704493bb6361870c9dd703e40e780d29dd303e4773c1d101a50146028807c90af215c4214ee3a47646c430e92209dbf01b429d4edb9c32491a76bd05502ca40f24d0c9a10ad9006614680189dab03ec07690529da34414883861921d13b3624f84350156108a764c7130e0d3b1e1dc81cf270e0ea20c5c1bf020a062a761c08d05ba034a75fc05f00713ae62fd83958dae1aba177c2bf05de0e549e7428b857e08241454eb3895a185c20f4eab83a6043c0ac429586d60a52753d2a10fb13a8e926870a9d3f139429f85049d3716342894e9989e615fa09cc109032d04ce09c801f02653a5628986a925213a3e27687be9d1b0b741d44e8989da144a742c0f109b93a063289290881b194437744038806008c20640a181e2028273fc05909120f442024e7b8dde1a743054e798b32175273ac58909da1452735c30906e515ce2d085729cd313b428c436787120d9a731c23f0659398636c853c9cb70fd472cc4eb0a2d39561fa851a9ca70bf4727c38b06713936275851486fb0df43834e4b87f6) (q (ReplayFast.packedGroup 6 0x24ce13b8974898f024c0fb85931dbe109c06580b900de01b40358061098e3e8c7d48daf1f323e847d784ab038e14a4160843708563ecc7d3882d120a136c24682ed1f1e1f8413b80451f3d20b606580b909be177638b8707077a17aa049c06b012617747d48faf086e09f47d945dd8126177421d843904fa43422eed0c3089e09f486343cd8bba0f3441645dd80d64d347d440938656024c2ee43cf80d60cc43e683cf086240c2049c1f70126109c06580b900da09f426f87130bca24cc900843b08723d4a900c1f70b263b7c036806b239e3f1481a852921f5473e036806b086e3f840b18fc89267164c76f806d00d624cc8118fbf204e148487dc64112c124ce0368933089e4c1a3eec7dd23fe113c90147dd888a111c91040938fba024a777c42f087610e4905409381261c1a198c439066121ae2c98edf00da01ac7ee902d1f8a173c29489548bc3164c76f806d00d63f5c8118eef1f7e14844aa45dd85d201ac13e85dd0f7a178443590208bc310dc21c90308bbb0f3c198886a879f01ac3e69034866310d421d923083ef109c19883cf03ee178421a842f087243ec2ee51cb804e006c1c0812ea1f74cec90485db24093fde10687de9ea745ec434c1612225177619883cf03ee17841958427085e10e47a585dd10d13d2e4bc8f3c90d3002c38345e186620f3c0fb85dd0016109c2f08f53088a112c8fe8f4b10d13d4e005842724323d3c22091ff10d34cec9a545e186620f3c0fb85e100da177c43493069bb70b1c9b64933a2da01b40b0910490d307dc22283cf066217842ef886922be01b40b090fa90d3109c1e7833103ee17842ed85dd001625e4383832b066117862ee800b084e487c7a984450896480490d8933269517762f0886910d6177490f91cf089e09f4912486b9f5609f48e5844b239921a621a843b087221a42ee9343246121a691b827d23ad178621380cb017201bc036806101c221a421a842f087610e443585e1241248bc888923704ee179426d919122f2123401f81b9263e42122f0c06d0bc21774475d17302c2442a435d1af0bba46b2434c86b02c221a2435c06d2202440c22585dd21fd21a60b2921f0bc245a2432c3af074907de1e78331084e01b403588eb03ee3fdc432902320423efc21e901510d21784932486980d64cec6e9934a90cb01ac3e688eb03ee109c6ed8ddf205a40d4214849f20324cec13b8feb269601bc0358ff5040e40d40368fc50192031c03087170e26178413e8fdd200606e407382c110ca403c1d4832f04924e449b0886910d619ec9704865858206e40308333075e092443292fa9bb701ac47581f7084e01b4218842b1f86405c6ed85e102c63f6a9a9c8571c39376e99d806b1bb64d2e1958706a67700ac00d85112673163c202533780d64096813842b20393fde1e7833111d607dc013801b204a44347fb531f8582081c3f08097082a1d1c9c8824aa4cb058c7eb510d80d6377c817cdd30856373a812c331079e23ac213897903ee4994195c32b203507de06580c700da07da80dc027003604ba808c06b012617b27fbd265065604ba7d8c6c11d474df4957497f804e006c09b49798056006c35a86b3081123ae21380cb017201ac81990251dbe4bd42188437085640bc81c901b04ee24cc47586ff04fa136c4bac48d057622a2499c02b0036122c288840491d701ac81992f51dbe01bc7fb80c7017217ac2b28961202207e23eec02700361adc35a81348127032c035802b28b6024c330461f91d6095a1e7c9332672109c06580c7079e1f7421a843b0872187c4bc933b0b8a443230fc42700de187c95291ac8fbb0f3c99c90ed12fe01ac4ba8ea312f218fc3ee90349d4743b44bf8427019602e4035933b12aa153481a84df0f9925d61e789332672032c063806f00d618e43ee90331fea187c4bc933b0b89187e876897f0c3e187437088431d4626021e7c933267243b44bf8427019602e403589450ab225d41e7901908524d2a1e7d33921da25fc4a2855900d625d421383dd254a1f341e74975a67243b44bf89450ab224cc217843b128a0f3e1e786e692674ce4876897f084e032c05c806b126625d44a28559204647fc220933692eb01ac4ba87dd204525d649984270196031c05c87dd243e47fc220921909b2164428984eb263d24ce99c89331f624d4c1fd8974a6a712fc876897f084e032c064806b0056006c4a284090ab2408c7d5864704fa473433d866d24453ec699c90ed26623ec23eed33921da1f729a8c845262b4b349574fb192fe159490c4fab9f56112c22692209f574864227921c905b430422590c2879f211419ac8030a150cc603583311f5201b4847816521850cc61988427066a4a941e6c439086a432a19ac331087210d486790cb00da177c848816121550cc60358fb1066a0f3487686d10e263ebc377843108560cc47d683cf1f4d0f3699c806b1f620cd403583cd086210dc2158fad1f663e9c19883cf0fbb15944bf43cf80d6109c030802b003616bc7a893510b8220b42028f9d1f563e7c2469315010e12947c787dd1f350f360358fae866b01ac7d88427066a4bfc7d7433580d601b47cc93511f3a058c7d7433180d601bc7d082c104fa3e8a108c211041e1cb200ac61d059e4d849ad8425002a0f3c1e6933f066a0cc4370872d10854d462ef934d9f5e10c47d653398b92) (ReplayFast.packedGroup 6 0xeaa2bcc1d70af13c5e1c08f169b93075c6e452658c3a1c72927c4bb05be034a91ec61d0c6e263a917c7332495486e041808709c613b42b889669e7f049c79f475186de0dd41bd87509bcb379412652018d5618ca8e7c0e10e3946d6184837906dd46c61e38420a30f03c4051510d89720b7c334471d9bca1c72885c1dd0b853e261068f889f4f150c272852e9e473c8c8954f079f4e3c1c88f50ff8b1a1452364c6c90d7e1b146d350fd8c7a19046cc50fb886a37627d5ccdf0cb633623e6c3310f991ef619890310f7a40d2657cb15195e04a4506433186623eaa668ccd50c7633422bcc1150af142f610382cd049137560758dd4a11f013c0838130a11313b42bf4fc783ae04e27e1c6af103a3f062fe80389f7b1aec927870a9c930eac1d4837706e525e607b845b00f91d3e10d874e92ab041c4a2c33d02a1199e109825c8ccb1994068866690d715142a585511a61219e0fd8f6b03f120b641689450a92250a416c5550a8625521e0c61d24d5002e0368427001621ac1e0882d087210d488592a500da0f04435800b105a10e421a910b10ce44442ef88ea90cf01b4416843910ce23ae0b390dc90cf109c416843900da10bc87e88671ca201ac2ce85930bba25e2416c06d00d6167408c8427018e02e46d98fc5086210ac7e18fbd1c923f04998886721123b7c4168fc70a3e23ac4b087130e5523ae036806b1f8a031c013855911d6254c2b481991f694226036806b1f8a177c7dbc1691f6d41ee2c885188a07139c2814fefa56a1c2a7f2c79104913ece2b385be9e0715ec0cc47a3a79e1e8c7814fa98d663daa1e0c00b02ba0f027d3c1a7034241927d1c06d0a76032c0638e750b850f06005815f07813d2e1da85d90f2a1f6a1e0c06b10d6002c06380b902b63f741e09019085240b40fc8119236a178c28d8f4a878301ac005815b1fba031c05c83c103f53e8634f86ad06950f06213800b00d6056c7ee8ddf0d26219c7d083c1077a1c1a7d0c06b0016056c4bc8fdc9ea70ccc46b4e498056006c24185c11cea1012435c86b1c92002a7a5c35510e13926036816b02ba44026eccdd90882111c90e4dd9a3fa11349014979818e02e40fc4933888e3cda04ac1a701b20252490cedf12c123ae0368e75128614ec2c985af21da25142af894c90d7002c035806d1f7e057c81148678056006c2c693388fe74a44304c6a90a3117a630d82c101ca37fc2128011002e4a622f0c59109d61462263c06f08231b5431943cf88664d3a1e6c5930196031c036806b0056009c352869b0de21674a2d92df0a7a14a43e08952865717d494842ed865e1d320fbc2070491024e32d862080c3196c1c58eec802b3d4426f400b8016109c0158027003600542c7858d080a01840988092827b1afc3724061804e006c098806b00c23ea422290bc80c310e42158fa6802b005400581f70b263b7c21380cb01721364245806125fe024e0358faf218610bc85f40618016109c00a80cb017213642c8923c802b002c0fb85931dbe0f3400a91b500c2178404993092431024e213806d1242111422591fd21fe1444290894280c3164c00a91b51dbe109c0358061124210e4218851f0856250c288901680c301b4435843511d50056013801b0b1a04c2005c1f70b263b7c037806d00d6024c0058015027a12ac1e78061200640b47e28ff501d20b04294886704ee42247f592fd040e09241978333201e0cac17685e68657031c05c931d10d5018609e83cf0b263b7c213851f25fe3b7c030413d80d61f342c98edf00da40848118fbf204e172c290895500c33d4c2f3401580da0054030844b02ca43fa030c59300da440403091b52609018606380b90bce17a438b81f8802b164c76f806f00da12ac1988439086a46b488591d504ee071c29480e1231e219c03982072532104409e400b812607dc21380cb017201b4030801500164cc4263842f087610e47a586090fe6424487790fd22260cac070827724ce439426d90dd007e12340de931f20b91fce213801500164cc4263842f087610e47a587f321a20cac933816122f51fce0fb84c7084e024c00a800b266210bc21d84390c123d2c2c980c701721fcc0b085dd03f242aa3f9c529038e109c21c842f1e96002c2c98edf019602e4030832b09b624cc6ec80e100e6058413b9161230e1fcc98f907a8c13164c76f80cb017201bc03690b121d6467c8d8832b0a521822263c0152662002c03684c71c924404847832b24ce05b486d46099266136a263c0152662002c0b2816121863d3c8b4832b24cd0bb606480c70e2e0ea200ad331098e024c0fb859300da01ac19586092006408c7e284ab038e14a44bc8edf00d6377c349863910ce01bc7fa806d1f8a408c03087070bba499c37689051fba25844b182ed075e0054970497980d618248118ddf0d26131c195870724ce1c4c900460983ee164c263832b01263b7c213806b0c123e844bc8fa3086e120493391ce9f47109c7d0897900da01ac32e8fbf204e1c1c290871321f53e8603593371f3f10dc22190148c13164c1958edf00da01ac304865d1ba63efc29087071ea71bb42b289608c1302e421380cb09b6164c1958edf00de01b403584ab0a3e10ac4338933221a3ff430486ed0e2e17944b089051faa1564176894304ee3a6c7de8fef03723f944bac6a90c1d182603586090e0d)))) (q (q (ReplayFast.packedGroup 6 0x353aa52c5491a3113860f084e09f831b5435785fb8bf63f02a37c5fd28dd4c06405924d09d21684296870f02764c02a51c3eb0a31528636281451082203c29653518d764d42457c8af1085382e2a48e0aa93f1b5c12d85fb0c65527695392baa9371e843a147a3857e1e8aa3cd4790f5d511619094450a59526636284e90b422684387549785fa049c19046498c920f6aa4acea70765524e95b8ea79d4e0c82a48d2cd0ecd134626484d0a91f19541ed548d8b2a175279ac1271e69522e17e8f3a995715842a58caaa913156c2a28cb8a90f02fc2e25251a4a21b92a42c5611965382e35f8e0aa907033c26c54818c9e0f6aa3fc11302a951f607d820128f7033c26e4e078b321aec2aa8e07102a217478992d302f20e0c8da5479a54e15b2a3bc2610c653a361b98e8d06dd501e0939406a8eb12dc23d53e38bea4f8aa39d24d265551c60938f2ea8df095431954138aba504aa36c6d70c6551ae0f883b4a5274a4c3724405804200dc20243958d6617d41ca4f1389ce3c4aa33c23b0c2151962ab855b199934ce2b18d3288fb11f429a536998d2157c62450fba8ce43ec9b49464a8d30c541b65467a8d651a4a33546b9a2e34c42a68caca8d3150c2ac8cb8a8cf33342a08d52a8cb347c2a38cb2a8c71aec36086bd17ad5186319862d04b219aa8f8c6411631455e1b78371011a0c522e8c08b011a0dc22e7c5510aca32e22e5c5cb23e217448ad45cb8b9a172c8ab4317a2b247bc2e791f2862b0c5418b8038a7974f2c24b545f85a60a5aa2ec3d108f5516635d8f64a8ab1a1c2b852c5a58a15b22e9c59b0a92174c99554538d3e1bba971d2e30e19513e31c8e94a89b166c2a48fbca8970fd44554fc38de600e418a8fc29d13162474454478b362042a22d2cd1019510e1e8847ea88313ac9b7543f8c82334aa1ec84f248d50ee0f685d4a8733d7c53e543583d606b29ddc599277550ce09081e926e550be36b85fd0d5d50a60f89428a85b0dcc1b782dd052d11262248443086e47f2a15c5a11a9d50a627086e4a84f0f44a11c05d080d50862fc822f0c15343e35d86bd1a1d507e36a86aea83b039498d541b83da3c6aa0cd2931eb921561c58854a82f049c282541583c217baa09c127270550460f69372a81f1a4434a862c8c6b21140908634a81b3cd4285463f882e18fc2a686e510961e2c310540b85fa1b2c3964e438c22182c1ff8e42a7df1b5c9f753cda79a491a437c78110dd502604881b2a80f3cd479f540590121db40b8540385fa0c7a9ffc1790afd4ff62a185551a9d0e6e1bb830f07360dba9fdc55502524e0a9fcc2e905654fde2aa9382a7e712c42f353ef84b618ca9c1cf3927054dce1c59372a7db0f642ff53eb82524f9e96285089b17362c29f8d5aa7c71b543165385a70a2d7240fc81f10c54f7e11b82b2a79b0bf49e653db8b22120c258851309de13b4a2b4e1b8de6386a9ebc4b109bd4f5612b832105fa2dba9e9c6d50c6d4d361bf934c8f9b1f3437253d18efa06ca9e5d457096212629e4c1eb13fd33262b1856519914f1e06783a8a77f1a1c38740a7811e144c28a83d1014d4eee2cd8d488f8b1f1435d8e06a76f042409753b5898617629d7c00b1259240600589009db70e2c76d49278016249a9d6c51902324a929d5c1d5074d4ea601a80230269134626880d2a5071aec9414ec98d623b2227ac4f500713a4e74986e4a507049c94153a78d8e0e2c38653a58daa14ca967c257259e38729d0c63b267a4cc6998885ca72f18ec7b9539587e64bfa9c9c6a90d3a14ca9c7c6410dc14e361f988aaa7130f7494852e18cb618ec970538783a6043c0cc538587162b929c1c6e526ff21147d3d2cd10063e9a9bdc0fb09bd4dde33f83b0a6e71cbc95753718ca24bfa195c64306554b7e17992dea67b1b0c99e536f8da214ca9b6c27b05754dae32d8d3ca6d315242af8caa8f9b18d442247bd8f9a1ef29b2d3651b214d9e75383b4a6cb16646c04821a54e20829b1c12325054d7e3488706a6bb1554285535987121c329aac84d109e1e543ce85d90d020ed29a8c8570dc94d3e1c48c38a69b0bcc15d534b899e179a9a1d24d1dd94cee323860aa6734d44923533787fe4cd6120860ea663211c70e4eed8cb63bb298fc1cb01a54c7630d8fbca61b08dc3075309801622ea97fc2370c214bee11b860aa5bf08dc15d52b5801621f248ec00b12394a960f681aca5331934318526b8ca6184292fc21b05b60a7292dc12903da42aa91ec0bd01760a740198196a1f7154c2aa853f197d404617a82ba9f4f4b142824c1b8382306a3f1c0db0fc5024e36180929de7019c7794eff89663bfa766c0e31d9937760e38ddc8ea31aac3a84fa38d7e3e9a7b7c4bf21f536de07c8db69ddf011404b43cf88760f3a3eeceef0fb93c0e0e1925a9b8b16346e24ef18d6a3dba112c03f0449108e25684229dd70b5c775457389d215ca738c4a50fa51f460e487d0833f01a40cf4e6783ae3c0a732cf511f45025602180949cbf07340a94e5d83b2497a6f6c0e11de121061c592b88f9303c404f472183a237b2330c0d70f91167604180871cce39940428e5f27c23974a248e710d461a6c91e43cd8de600a4064829d004e031c96f933500da01ac2ce84bd020a197401586f10196515c33084a5202201bc2d582c1079a1c842e3851d037e009498693811082) (q (ReplayFast.packedGroup 6 0x245a447c88f03e225ea447c6b912f64d543724879909a1e5434085d88fcf03a41da45278ca6236a168c97b09c21ae406580c7017201bc03582010a4e002c3f388790db224142e282d090f31384416c6dd06b52046482838b11ad1f9e29380c709c202e410086b912f61b9442687951022002c06580c70a3a1714037806b10f20b469a88fef05a207c48a2916b1fbe3a4c256931d239d14b625682070fcd149e270897b0d7250a448b44e18d7225ec270892d0a4e2314416888f1172258c4b784e92496382c4228843109a05e4966880b0f2a4a6c29685d511ca056c1cd825711f922e646a888f89c224c4496482d92f624b4270888f0a92157c4168e891172247a447c4e1118a25ec49688d512c6492c42687951022223a46ad1030196138406385c5118a24b41a7800b26a21a7c9ff88d30f7e23529ffc06f00da46bc1999110a22f1f0c49751038196138406385c5118a01b40358027003604d474fd11120660574867493192f61524498494182524aba498c00b123e1a7c41687bf126124be17f836491730fc4498488591722212462c97b09c223144a985930a4e24b435c869f110a0d3caa382fd11724abc7b287b5105a17343c0858927fe06b2462c92d12f6152409e884510061384005892f0b36254c293869f111e231474f894f0f7e2502462c119025239d44a748b98252046473a8942915f194c461452792f6138446080cb018e01b42e288cd0b36149c8818145069e22e2293c97b09c22304466859b0196031c2e2892d0a9201bc8d786b900de4c7446286d7117222bc29391170c7218c432c8feea22f01b488b864d26114c7630e931c915f4d4419988af027943e635c870f0e160ccc30e88e30dae264a4c0c42f240d254e4bd89810b3616644a9492d86b224b2497c91f0b3624ba496c4e1069e24b2873c06f00da43e4873861d21e124b64b0897b0a96002c49686b900de268caa486db0c9a18c432c870b10c21e54408888caa93268c2cd8960aa8f235c2cd88e492371b449d789d7127d138634f84e12a8e246c4bfc5910a25246e270800b12fe246aaa3c00b12fe246c00583fb124525fe06580c713ae3b7c2e18e8907ea24da270c97b12fe3b7c2c986b900da01ac013801b0ac604d437284e129d925fe06386d112f602e4036806b129a25fc2ab81fb29d955160368538aa87056c1d9554185fe1cb26e1c03f1dee370aa9fc305070a0cda940c2df043a4a02139c20704e642f296fc37f25bd4d2e2c7934aa93f1934a4f4eef81b63bbaa82c5872a09397e0838e5e86c301941b0483f858e20fa3f3c61d0fce0f029b3d36704ad54f62c685f09e6b3cfc17f8f34aa7707a495555398242095aa9bc04f00f954d632586eeaa674a44a1083e8aa6304a412b552f87021c1aa96c0fb276154ae96b9529a546095a70cce190dc5549e17f952582423d92955c4e70246141495592d6aa470b647744ea79d4e538a42bc8571eb95486044808f092d547e045808f0b0553863ee901929c240d2a8ec14d268d546e0a68538aa3309841a55517894e1f4e2b487d2aa2b1a7c3508116aa271dcc3af9240aa2317d49f7550f8bee0fbc948550d84ca0d2a129c5f9045e094c110550b8c561abaa84c5930bd5541e0ee83a6a9cb17e4118860a9ac7017409a4ce5a9ca3292364c6c91ac531962b18ce4989731942a18559189554162d78e98aa0716bc2f5550187de13bc28c54ff8d121c3aa7ec5930e2153ee0ee836e94e70e2c1c48a72a9f30e241b254f789661712a7ac38515d13db634f86328b0313cc7b642a7854e1602a41c0bb290553ce0e98152a9e3074c0878150a9bb53745fd8559182153762aa94dca9df11fc2fb83d10c1d53b6475932da1564cb47d748eba9d623ac7e254eb82b605747ee54e985ba0a72a2dd45b00491cbe397831ea95302eca5454e7a2520ebc88f4869a2f621a481a4e538d8e394aa72cc45070a2f72a71c389076511de23b8492a9c310b481154dfa8ea160a40bd403102e394a432d17d10ca476aa65d4cb2171532636b94d90d5d2e2ea648b8a96c70e245b145cf8ac6173aa6ec55f17e9536e08986ae861b0c2c1868038a9b30c441898038a90b15742b18caca4a31aec92851c1a38247d41af91349fdf1aec7f74b8b97e20e4c5c55465a8ca521469854d79e520cb41858038930326044b7859512c553564a7853f12c5534e1f494d18db213dc18986aea99f13a42d092c6a99b0e241c58b68a6d34da462a8c6f0aa6323a9b4d3690ab215546274bf78ab22fdaa65d0f302ba403a655c55719552df65f1839316f953261c5838916e9531e0a78e60a98b32142cc8c8ea987042c08686aea9830bfc17e8b6c9e9b3d3470e5343a6861eba998c3891dd9358e35e8d62a6574cc499554bfa982156ca5f54c19a42153c65a54bf8a8a33026f9c01b005601ac20584629a3b157468e4cb39966156c2a28cbe88eb49cc6f9847524f152f62c984cf0bdd2a662ae8565153152ee2ae8565196134762a88d1ca97352e42ac8543197952e6658854d1a393196624854d18c90c6e18d85089967347c2a78cb2a96f14e4543853282e710bc0b954b58d3e144aa59c0bd01760ea2980c6c5260152c62c98840a95f0e2c1d854ada5961c32a55c38b103e4e9a96ec6cf0e264b724d0c6c50b4213a44d0870aa95302fc2e354a789a6132c0694d4f8aa2) (ReplayFast.packedGroup 6 0xd5c43a48b78d421aac316487586ee02240468f27116d0dde1bb887513350ce636681450671224e17f8ea690f718e421d8dd890eb0d6406080b703f200b40608875213201c40b588ea90eb0074016812f018603041ac8f47112621ec1a9815110ea0ea41c58f629e8f0304044802d011642740b28f4721330d4c0a84f63a146058484648a7894a229a724c17b02fe4c421bbc37706a6266a1bbc9890c723d8c84c85f525f65594ab185f5018a030c060808d011639241bb5565856e17d497d9563818602dc17c50999ec609ecab18990a0c3418484c4e499c921a84a304f6393123d8c459556381860314337802f04ba558c30d95649ec702240468f62a3a3465430d91d0a4031a8490055678b0e160aab2c0c3018a19b4061802f04ba3fe430b89909cd71bf41ed4377811a022c1bb4371811a022c1bd837086ef0ddc1b8428f811a022c1bc8e6a833f067c1478f02aac740a430c8ff08c1316441fd86091c9555861bd9561052651a2ab0c039032a455a99ac401266903be15c80ef013d557e2fc82311c9555761c082330565556e1c494ad29c5047e181811f064123161c488c529c555660798050863f18dc32b420f840e083c18f424d840e09329bec6c126fa500a400cf151d76385c4008ee0aaaf1acc35a86b71101555634886970b76053c29b4f798e021bec7bc80d2aaa73d0c2158f56aaa30b3c1608f18aa9f081caa6c2c10495552e244840aa7f3118c23293f92a9312346fb554783ba17aa70cc6c11c31551635986b10d6a34e27bcc5b51ef1548e2ae94d4a9f728b409389c8a9e70acc56454d58d661ad431d8d34a8eb1a4434b853309661192a14c6910d2e55129fcc0f101d611928c5c6d7069515de1c2924307620a149fc43d787ae15dca2b4fe99fd210e48c5485180422142a12c1191c994ffe2c883fb0a254fce25d9522a6ab075ca7d534586020c8299dc3af0586201a3f2c3c908de1f941f14c1b86be12a460d81ef17dd4c762758e4d0a26017494552659ea21634890c05d0a252a2e54587908143121c02a80a09ac30424086857e9a7f35842a28d3e8fd7186c16687ea993f327c5f68393170d446e2569264a14f035c03b50a585be0a72834c5910a35417e9658f1a917b22f42f341a5a0be06940d09068a0bf417c0d3911aa1334264827509da0aa426c0d190aaa12f425c0d190a4a133429c0d190988f5742b482c81a321391dbe0d381a522410a1e02282871ddd07d60fa876f0f553ee67dc816d02c243ba7dccfb902c6400a98ac069082a1e9a989c033025d4bd6a61812ea5470df4097529d8b1a17aa937cf510b1a076c28a84f102a543562b381989f9f49bc7e7816121ad3ed67da90d70872435225ed40109794a6e1e584a5083d49be0b681631f6947de05d80cf09b5473e0898158a33312c4a2e50f9803e43e28a2c30506c9445e3388feea207076c0ab42ef84120bba87cc035080d36b6825903d207e41146d69046a1db120c26d4a4b879612942374a01949607c450045cb8e2617c218bc5cb062d437e2fa86430c15424e08794f2a113055c0aa80bb003e01f280dcdff083e3d4e00887df802e1f7a78fc1f103d627e274fce9f192207ac5034e9f83e207a45284e8587a251d2733c5f52675198e25786629c17041c0aa49a383b2055a4c9c127258125be2d893f30af9090e02f824292c31c4c1ed495b8cfe4b9a4a9c37906590f66354857f0b060f64a3a494d8d5a1a8429b49318b22126242fc78b10bd24b627b85389243121c74240058e261bba000c0830002001498948178d8e205a48dc2c1239d245e3638f1f257124560e58197004e37f2482c06328492396255926e8fe303dc03581dd0fe1238e04682db01a5235625283cb0839063608181b70319232e0878e669093071c424447981e212c4243809f004611e2462d1170fad22362c49088910b038403b48118d8a3c7c9e14351a036032c06385c512f601b440888c5111a0d44462901b0196031c2e288c11196254c73a8943110a4e0a465c06d00d63a7a462c3510ac625ea1a8c97b06a2152c1a8897b2036258487689531cea155c4a143519022406c06580c70b8a01b403588c51182258487689531cea250c093909129da031c05c806f0402049c1dc835121723d4c85848c592f601b4446c59b25ea44440ae90929023406c466896312f6031c05c806d00d6152ca7681e104020d644d1813d108a21344018795253a253c73a89530ba9138698a885a85a34a8c0d64203911a032406384e10da60ea436890ed12a60b444bd85cd0406406c73a94d510e2152c40890a2911b25ec168856309c225ec9a2888c911f4ac412b488d9196138444782d1111a080c462896112f6032c063806d2a92171486f852322d5231636c88e313464dcc48d8129129922e696594e285a3231427082d11172032c28e80c70b8a43b44d1897b111e01bc036921f235e444487c88610f2a50ec44648c589c20b4444788b921da032c06480c700de258436c86d511c6264c4d183a9071647948cc861d0cda47da45cc4e105a2223c4bd80c9018e01bc2c988b912421b4c36786d10752551c4ad8963071647948cc86eb0c3647d245cc2d112f61474aa484e105a2223c369897b0b36239406380b900da08040f8814521b9223e4bd891521da1b4445c42d189c2223c168859312f63b7c45cc9050b36))) (q (ReplayFast.packedGroup 6 0xb46f88def0c26189c82c8433083e1fa499082c906ba0c547818629022a40fa164c2cb0c2612e482884bb20ae413c16382bd020200cc009829d208e0b2482583ab1cba0cbc6ee903c85970b1c15e8027005a00cc00980d30ef20a7482386690596565a3bcc02d057a009c1638035003e37c46f783150ef219a4314c6292a151de601a835d057a0404009811309f6045427b903d28ae40fc828866f0c26413c0cf85c720ad0b1e15e9045059e416c335904505824124166904b057a004c99182cf20b612e4828904f079612ec82b82c7208e0b3482580b302020d741b5903f0ad23c0c3bc828d08e556d60e48ec70682412aad9c4ad209d56c61649046ab5f1a0c82c55ad8c3656a61409058ab3f0b649d8558b8cb209f4318552da5fa3e22127c25103a741040b1905481cf038c073958a8027413c009903d03b2412c1279053093e074a009d055049e414c24f959f208a148c0b190410026072c0e78f8f207e412c07187ce849f093c824952d2b4b09ec7c7424fab4a4164a968f8f04a24104acf9045036a0b0407295a9084e115c82a904f209a186c1e3901b049e12ac3cc905727d2076c2108523207956ae19990bcab5302ecacf90450582569482c952d1f1e01f4028803b2086081cad38a8b0495569e30d904eab4b54b41408f8eab47087414e424f8166567c822861b0956093c82b81db03ba40f4199904aab433b5c7c7559faa5a46daacec4832905564e07280e12b1741041288f8e83a74154a968f8f036a09448208163207a074c135827b207e4114824808300ce0b341d780e525d51fb63b887ecaa5b415476b816d039a41028dbc26b1f1d379633c90589b5b0994824483184da41623f5c1d902b10a6e21d861b1bc9099e133867b209109461358013a0aa004c822828120b20ddc079806b04a2413422191b720a612d482783c70536411c7b482df209637840c49057207a12ac19987ea853741141409059209e186c00991b720a60944826844306ee03cc0358dad019a0b94825952d1bb640f43cc93e92362147428f81572126415c197903f10620eb414d552d86660f143cc93e90a4646c26d6c285096a36b4a9651b78502562c82c4dad8312073c0e58dac84a30a0482c82152b16414a009d05b0502416433c9588801f19ec82d400d838a0194199800d26c24cfc9c8801304a10036006800f236d3b3615e82d505ae4114825820d066609443b092408c5740f41a3904a8597189c82c80bf017602f405b82cb1f1e03dcaca958d20a50b2e827862720b2035401f843b00ee1ce49cc82cb05164122165c0fd20a6564c07c904101fa414c06a80bb007e184c0428df11bde413c766851d2b3a0b24165904b20b618a4315959f02c240f2acfc34702b2536e08894daab3b018c0b087a7207a06dc0dd903f20960d1c75552f7a5ee01daacdc1612b33054481e55918a3a14a4ac85315a62a3e3aacbc2612085565603580f501a5564e24f904e9d7f207475f4dd183b6054a6ddc2070582127c03480e9097612e482b9051010e36ec82081bd26c24d6cac295929b77021c24f80692b0a36ec3f7935b25fa4d8412481c703860cbc81e8dd1207d36ee1e58dbb083e186c82c5315ab0a4124074803f00ee1ce498b931520b612ec25c905720a2564eac188d4ab23056481e47f189561fc482b4dbb8796129446a841f1b76416c30e826f208936ee28e95911eea40f40e68dba9eeb148c82a4dbb81e6054c84981571eea007c81f832f05b20b9416f82e312f241248259047208a414c074820d1b75564625d958320ad563e0718076ab1b1a0c824558b8d06562613d9048ab0f186c125558588624152ac1c51f20a90f5e25b83d69fef02147fb557baafa55eaac0c61d095a4d6c9c8841f2aff005c1e0557d81d20b3c21a911aa333120c8cc47f1894a127c8289053011e1fc2abdc2751f1d232e477904b0382071481f88cb20794c5682493150cee416298ac2c501d210d488d826d208910de0ec8151003e41542188439086e414c7c7897920b11e9698a87a4aaf33e3ca42c43920a93b1ea42904108da043c81f81c11d8e412aa42c1b729e240fa9fac3c1209d40b630e83c7095a1092723ce47125d07d617b83af037607d20c5d24127ea062a80cd02d203210d4902502d885210bc8165465a8ca1594a42557794b234ec61d92ab1af54d3e2ae85631a59327e9a78c96987f327c61f838517ad55d65e88c99070a30ea5b8cb71170a0e4c5f54b7187160e245b74a8d993e0e2c1c48b7094e729cc5408385151933965c58ce4aae72e0c1c98be8a11705940b5816d211555c66e383af1b9555be6378a0502522c42ab6cf8b1eae1874770556b80aa04daaa5c0590d661ad41e8954a83031acc35a8021030155a6ab486190c363d6aab4cee50c2e3b3a4e2ca29024e27122bac1d70aea4bbaab2c1270246272a71ec4e71c7a15aa5b6c38907162db2062c5c3018a034aab1c0f72a6d2d8e1c58b6298e32ebc60b838518e1428e6108bb9070a31ea80ec4350852407284ec43f243142660108037081126460f692d686ef262445982371cce0ddc31d8990a0bf08e47334f6389ca150c2824f27811202347934f079e0e42727a3c59107f65482753c3f516d539562c68e549bb3417c42042a7811e022424a40c58de20314060808f01160a9a43ac089011a1bfc15c437786ee) (q (ReplayFast.packedGroup 6 0x1dd4069959501f204523bac19f20b6037c81e81bf0106413c03280b3093612e425d84b50eb2414482b905327d21de23b0c19f20b6037c81e81bf0106413c03280b32092564c3ba875927d21d8425c84bb096a414482b90530ef30f2c294958508391d86009819f20b64124089802d004e1d823bad0490226067c82d8027005a004c24d8761a4a6034a331c8ef20ad18b608995930cc6413c06f903d004e00b4009862c886f3b5408a4113ab26067c82d84cd208a037c0bc9515207a06fc82780b30202004c06882e505be412c823833306be044c331818f0956159c82b892d0b8d067e266904501be40f40df904f01661874256819f0ec24124ac98775066610dc8254761833e413c26690450c3a037c81e82d3208e3dd4766419fa09e1334822861d01be40f40808027005a004c3b0877901aa039cac9858501a6414c8248333096612c4825905720a20edc41d819e8ef3413c25684cd208a187406f903d037e020c03280b311e21d6497e93e90eea0f0400b814508491dd682784ad01be40f40df80b301061334822861d0e991d8682784ad099a411430e80df207a06fc04180b3065e1d342c2d04f01be40f40808027005a004c06a80e701a6414c25984b120ae377482844cda09e037c81e8101004e00b40198013099a161406a80e72b26414c82482d5264a567c4d2825d0962416c82b832f04d2414482c86171bb916160bc84cd0ec2037c81e81bf0106413c059858520b609b413590591f1e185c97245858106037c81e81bf016605e42668761209e040401982e304ba0cbc2c24761a09e037c013802d0066004c24d84ad0956416c82b82e304ba034c189811709f61c2627b94a8899b13344184663a09e037c81e8083037e040405985859eea4cfa266c179209e037c81e8027005a004c31c84cd05c61614316c49b093e0b1c069458581be05e431c84cd05c618a430980df207a06fc041904f016609ac9728f8e899b545445b862d0d52045a21bc2d705ba412482395931fed0d1e06f903d004e00b40098a0901fa412c992833320890bb60598727208e0214482424f849e40f2133c26700ed0a364428267800e0922127c24f2b41079e3b08f888387099482241138ee64e44106810f8666092206fd04f01be044c82d82e3208a070c16f9047041a02cc16c90490496186c82c82e520960f14197810f207e0d7cac9811106ea09dc82182b514e60bba0e1c0df0226416c1719045021e40fc172904b05be411c1af820d0166326a089c1c30f22037c089904905aa41141699047041a4fd20e1c10f207e037c089904905ae412c169904706be0b54822820d01663062089c113208a043c81f80df05c2412c16d904706be02f400981c3075a0ebc0fc90408387564c1778679068d044ead99593003e044c7c786790cf641644bc90528227044c033810f207e020c0599361209e5214ac0411381be02f4087903f0166009c01680a9038606dc0e090572082412c46f825105c2416c7c79045209e521488d40dfa09e079c82d802d004e004c06f80d301aa0bb48258267208a043c81f80b30c3a12b41469041036e044a146c0d504a23b5413fd58522363e3a0f3c0df0cd5044e041874d20360cbc21b40df851a0bb48258267208a043c81f811301ce18a4829905b096612c482790570b0a414430e856903ce3e3c07080df2092410482a84392b1633142668db683cf40fc07390530962414425990570ad2416c128904101ca41240f3827f0c61079e1289041208a413c30e81e714810a36176904b051a0d04763428d8936099c8228067021e40fc04180b311e24d843ac92fd26b60a34331905b0e1212c482790530c3a55fc24d9585083d1c26087903f04ce4114828849b010602cc0338759051a413c1e5846e8cc7126c25d84b9209e415c3e9905085db099c8228067021e40fc04180b303820bb43148663093612ec25c8759209e415c828828d0fa5198e087903f0706099c82281110066198c30987090592411a384c0b3041a35f2331c66d05d918a6013802d0026035407380d3096a414a176c10f207e099c8228027005a004c82d82ed01aa039c0699053096612c4827905720a215a4ac18ef50fda1f42176d05b021e40fc0e08267208a019c04180b32b664d849ad82ed0a3a413c30e83498fbe1092176c10f207e020c05981c104ce411403395b311e21dd417690570692187482743498e1202cc33142edab66413c8818267208a1874087903f010602cc0e082ec85930a7493a829684cf0d0c8278def1be2044c088803304ba18a482d8613021e40fc059826704d63e3c16484ad01ce03848299049096212cc134905120ae41641e5856908763bec20f42c984d60b247c742679bde37c4089811100660974314905b004e00b400980d306923e3c13380f720a50d2601680270026034c06a8113022200cc12e810f207e02cc1644347a0b20b2e1319042859337bc6f8862920b612b430980830026055c36a86af0c4a416421d8ec713390b1e8298ed501ee045682081611f1d02ce16380b320b60b146d640b3858e0af40808033059612d425d84b920a6413c82b9051016609741979585022a40f4294884924f6235208ac033058e0af4059825d1be237bc087811306920d1c82592812b6102ce165904f097241441e584bb20ae12d482982c70166040401a801f004e) (ReplayFast.packedGroup 6 0x6240e39598833f00440898f8f00260ddc06984b520b6185c162819f0e89070e00882e904da563482c419fab6a071c81e40118022412205ac4352b1d004600880b481cf1e8423740b3840e00fc55b958e8023070cad38010815f093401f92f6802300440898f8f00da3b5a008c1c30022416c1bb81131f1e004c16780af01a602cc82784ad01cd02be16781131f1e034424d80af209e039e21d871c815f044c7c7800d00263b5c05787ef25fa23a40a8401186ee044c7c7801300220b6482980d301ce126c25c84bb209e414482b8725010e1fbc9ad92fd1bd200fc821825f208a044c7c7800d00263bcc14d904b065e566c1d483bb2081044eac4811320a603dc140905906ee0944820806b0026413c0cf81d320b612d406982e305be0b94822904720961fdc6ed41d3850237920cfc0f7050241641bb806b0026186c30b904520b60b8c9d84113850256ba007d04f208a044c821819f001d044e160806901ce126c00680132af6416c25c84bb20a2415c04383cb2b0a044c80d88f10f4e4d8430d92fd0e724d6c82c841d2b220cbc13382788227003400981bd038e410481e82512b063e3c46a87ef27d24bf43a0811304cd067e1748dbb262906260e381c90c55061601f80d500ed0506160800d00261cf49c8828d1dae044e197815081fb00fc1629593223601dc822873900de4e6400982c50516446c82388e32089037e886808720a1005682c80b52092005482082811f1e00ee0b69054802b415407d9593096a03f400a90470e724e6408980df208900561288f8f01f612d400680131be237bc0a080771dae00ec020803f08da054c8269043068a0cf422a8607002a23d20a0c439209d044e006801326520f14197846d207a0ccc82582e5077220fa07ec2511f1e03ec25a808d05be062476b40df802601bc4718263208e0a2c82140b584fa4162059cf8f2b264124006801305b20b54169905b208a411c30c8ddb0f324fa4827843b084614740a98ed6815f004c06a80e720a60ddcac990492b3e416c069904f096202a41e59050815310ec759401181fa567a006c0df207a413c089903f001a12ac252849f20ae4144829857b24c2074a006c0df207a009c01680130022415c00680a920b612ec06982c7001a004482b81e7055a067c822904f01be40f405980af208206e40b081152b5a3e3a057c00d0152416c1a4801120ae079c156819f208a413c06f903d00ca02cc013802d04a24fccac28f8f209250dc05787ef27d24bf43a08141051902be827819f208a561401680270152416c008905727e641241288f8f1236184c06f903d01660194156800d03ce0d24a1b88d511964142054c00d0022415c0138113207e02a482480b520a6413c0cf90450c3a079c15680df207a02cc08a81b92082094413f40a9a09e067c822861d0022415c00681e7055a037c81e80b3004e00b408a81b9208209446f08f8f2afa414a006c2ad033e411482780df207a02cc0c280a9015e416c30e800d20960b5c16e9049208e19ec6ed90530f324fa477a902d20a2170482640a981a20ab40cf90450022415c82780df207a040405480e72b26414c824834705b20b4c0a4905b208e1d8c30e952c815f0ab40cf904501be40f4059810105ca0b7c8259047038a0ccc0574185855a067c822801120ae044c81f80df207a02cc080857b20a2021c176835d20b60b9482581c503090d76089903f0022415c2bd90510ace0ab40cf9045209e187477e42ed81a20ab4008905701be40f408080a901ce564c8299049068e05243ae8f4905d909e613c8f8e833f037c81e819f208205848db42ed822640fc82785670af639c4828419f84a2067c7c742ada09e037c7ba903c83cf009c016801301aa039c06984b320a50046176904f0202037c81e88490eca4fa40f39045038e14a40598265055a412420e959300224cfa176c1e7208a037c81e81c7209e14a4059832f04ca4124ac9826b04c20ab47c79043007e01dc3a082ed120a4fa4309906a855b09b4135905908763e3a0f3c1e7086e41020f3c4252092413c266905b0c3a079c06f903d00260ab42f48585065e0ccc542904a83cf413c06f903d02020b4c16b904720960ccc0f38848855b133482d84252092413c06f903d02020d741db82d720960ccc92482ad10910ede212904901f2413c266905b0c3a037c81e80130bd21614199904b076e07e22f4d04f099a416c30e80df207a071c29480b302291336212904901be40f40e3904f0a5202cc080801305b218a41a4933f086e0ccc820904b077636c21a4c113207e00d40198085010e411c1a49050886f109482480df207a0584ad2442581be40f40e3904f0a52067c7c78251208217a4ad443ab8c3a04521a4c4b9053a0654a2b419f81be3b5a08acdff1ea61092089d04f01be40f403280b3010606fc2669045022a41243b095930c26044c82b852909561d649f483488227067c825802d022a412408980270026564c3ba80d301be413c81e83ab093e1fc421b43ab833e412c01681152092044c01380132b261dd406980df207a06fc041817900ca02cc0808035003e4f94990862d065e0eac1ae8315031e045c2b387088c5b020c266904501be40f40df81152092564c3b0861301661d320cfc1152092133482280df207a0ccc3164115833e416c06f903d004e00b400982d90c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c7a4878524ea05e441f85a90a06380c1ef846e907f00545ac928d082e0f7441f45e596aa066c5ae871316b617949c684cf16b219940d3865b0ca648d22f2c8650bca2cc2432ca6f16aa217e11b87319c961aa49ff45e583361c4c5ad91f1163229bc5aa8b5d0d761c5c5878559271e212c398801516b2199432d92330d0a17941748864907f005411b8b590c1e17cc04947ed83d2538a0cdc83f161e066c5aa86b314de1fb47b5483f96ba20fc42f86390fde2d6c37786d30d9e2b945ac865b29551fbe3f781a690bf20fc5ae886b16b61aec371884f0f3a538c42f48a78d66495a435c86b0d9e54d2435c83f16ba2d6432d86c32ab6217e57d8b5514de2c8435988498b1e386a41fc1e9138d20f68f881a710774e345aa48319d12466471148218c960f6a3fdc58d0bcd1fde5ae8b590cca196c86941ab8246141445f850b09c62d141ee857f093205e404881aa8fe32d643f7cb55002a29ba3f6c58f16411fa6091922f1ec50b1e11782c68337271c37986f103362bec0c18b448fbf4d5ca7141c3838648623e9c37f05e64f7a3e8c8bd09b6179a3e4c7090e4e0db23d3c12903591e7e6c2818314c91e6632d8da28ef31e443bad3751ddd17f62fe829c8ecb1574690476399565224656854f1a2d1d86042939a8e9b0d34099447d88fa17aa3a2c539020e52da311c65b1dda217c3114741828a0cea392c14506390c8e17f83228e130b8412e43d5830607a41c292d71c2245120a8c4eb1c9a144c02e8407006a0f541e885330a72076c9ce815112aa0094778431b90060c6c41e417580ca018c0ba46638ac64b0a316c91710b6218c966879d04ae056ca71462b87124f0a314c16102c63e5a306c121024e27da2f4d3c1064a1616090812713c915ee12785ff253e0084097456b87e61842298d2d310b61f0c40992d889eb065c0ce81d70af9133602e93a9081112e60108033026110de05e8d82884b00cc01b84051c861022211c9c50246048459740a381da028a210c3850726315a177c0e5075e0d7c177441d885e02ae05588d4878b021c45343bb821a13d21dbd2910bee4f2a1d5ce35047e183a1aec381047e535a1a4c0550f910d1e076833380aa027a18ec12102e2524495742ed8d6e0c34a2d86ae85bf53345bf42d38baa20842b542cba1fa3342163ce350c190ab61c281e91c310a6ea9994211c6a0fa4a33428da8064ac49d3428b87fa41ea13fc1e902424d9a13cc1e91f0109ce12d929884cf1b9c0b8876b1099097e35d8d7b0d761af46bf86c1178a096c35c8647255109461c08e62849f00d4011812e849b048c09389c0847b08f45118121165108f60918127137d071e43581c70aba158c68b41e7811e12dc77341c790d6071c6a941d3899e49c20e3c86b0aae347a0e1d0190882408a0d3c63b16b1067e17e9524830b13ac9ff414182524b5428541158d6e54ba089c68b0be60fec725831d20f503fe37993bd074d03f61f8906881bf1a7472240b5a5624ae2058c1dd0b8900ee11e812d0659005611b8e6680271224a214011834e4cea007c33304e5003618489528007000c1274009a6520922001c00f02263e3c00180f900764102001d04f2092037c82282c1016214740018739262e4ca4004800d002a092c00b8420801b02c428e80030e724c5c004904901be41141608113001e4ca4006905301fe127c20e801704920cbc2364009822655e2001c00d002605440898f8f2092037c82280b10a3a003c06a80b9016e00346f88def065e1b6400190570a62415421c818500ee410c0208011042e3afc82640038582044c7c7800f0956000c0de90411daa561405a828d0012309c3cc4003801e03540898f8f00c6045400a9053086a000a06fc00d00260d0c0a84003a86e000c05a40b1801a004c0a9400f801e413a008c00d00262512007c00d0026003c058824f01be14740a9400f81fa41140079053002a004416081131f1e564ca42871c802b187400a40df849e01b40a084a501be41420a0c00f20a6004407e90450582564c08a83ab002b186c00a905a81bf003c82981131f1e004c9a09485001e414c00880fd208a0b040898f8f2b26446c82d801505be186c8238ddb0f324ca49f4873908420024442400f802203f482282c102263e3cac980132afa003c21a849f20b61c743098141208e023416f80d300da40f40cf80df00c64d8448294372722001c0a28248833f07140e3904a828303f482281131f1e0044160849f2b2610d438e86132afa416c007820d033e412c17281c3038e40f4544808b011e40fc82883cb02821e7c3fd93cf030e11ca0e3c1c70cc5070e07e9045041a021424f81131f1e10d400882c12b26018c006801326c250dc9c8851d049205140e1419f81fa41141068085093e044c7c7843500220b04ac98063001a004c0cf9361286e4e4428e82490666070e0a9903c833f127c0898f8f086a004407e90450582003400981c5207a067c124879926521ce4442800902a61474613419f838a40f41978ec6831300fc03b873927320a2a07ec0fd05c6416c008826d1bc903f603780130386414c9a09051209e070c829806f0026062482b84b301a60ddc00a905b20b212cc00881131f1e521407e82ca8313044c7c79485094a021c0e1905300de0044ac981131f1e067c82c801520b60b140c48905007e0b2a0c4c00d0026) (ReplayFast.packedGroup 6 0x2dc2166c37b016a1b642798b5c831b0dfc1bd8381161e02d45ad859300860d4c2d79465012a07f409986d909e62d74783409593c627d44dd8a1f143a0bfc592404396b616bc1c08b0f016a010c00a83531339010e382837b16b616bc1c080b5138a16ec2dc8a4d06fe07f458781330b261b64279951f0ace1c0c29c8dcd029a3c441a9833d06820d0ca32858100863c1c1548099013630bc0628e3505ce196404a8e9f1fde306458d4095995e42aa021d465012a30bc0214095942627cc5088ab70fbe2782021c1fd026602548559169223e453c8ac906f084601a420a82c30382010c06d87e0812b07f45008095216e42c485c909b2186039417b82cd0376020c3d24095812a0634895912920ca539c16180430fc502563bb932f0f5a1d2404a907905ee41da617c04d090e39fc0e14b258d7629bc7b28c030252278a577caef14de2c9260ccc191882095c613c1291a8530663da87951b2250ec6504b23943a28266758b2302522822609c7df17df340450f93fb19d9215e5818aef164a2c8c1c4885696ff1c141ec860e8f8b1f144bc4b719102341c6739383163d2d6e05a84f306f61c1474c8dcd1cc11f7e3ef92c296b354a43d349ed8ca24bea316c9f1182e4fec622440d83e207a44f443358b0a4e0a05acb0f07020dec1bf840d016a2fbc3828b71066a14d62c281a6866b30c45ad81a7282227b205ac40d06f60dfc3828b0f070218b465183350726316458189f50a6a04a42c980b504ad0cd6206837f0c5a328c1c9830509e60cd434e9347182614ca19acb59098a2c3c1bd837f0e0a2d64316840d0702328c1c98b71060a13cc60c9369046e4bec307863907ba2dfc95c885710b655bc19a8c6e98331b4429985391827164c09d89168c5b0dec1c08b0f0e0a10345ee85350b2618b42d78b5a8c5b0e14182862d10812f761c081a696ff164c29a440d8702069c1bd8b0f16b22dfc37f8bdd16ce27349fd840d16e92f761bd8b0f16b22dfc37f8c13175e27749fd840d17b9304e1bf8b8906f62c3c5bf8c1313b204a45d54c13912607b44ec4b7f8e0a2f245b8c5af0a692d66587838106f60dfc38286ff16b12d766e6853896b7069c6c98a6318862f6c6a282fd03da04a41c2949496b3367c64a8b55179e30dc52a8d370252224ca0881e12a0636224f5cc13128227aa587c4f30e0a0e045908b0e969b30dc64a93c51b3d2c3e5878381168b0dfc1ad4b3b813604ba598c29d056909a6134925f05692c3e1c08b0e96431b4458cd31d0a712c3e73a84f30db214e408387f094132c8c50e8c0918c233fc5048d1495f700fc1cb4ae5a47a0ad2087c2070ef2043a526c2f105ea03121c7c38f191a07a45264ab793e607c4505453589e63a646e68534881b1b44206488f911e4c62542c1a129c529ce1ee814094df0e249a84a0983da224a4e3cb712ae9271610192f0933b29540d38d891b3a4fec69b4979871224ba4b7caf7182630bc4f593fb187113d627a858292ab1b0435d8bb89063162441841ab83e206aa087c2cd021d254e219901c928b161c4b7492d8d523db201dc381007524862c894a292375354aa24907807a429a47ac4b11241239628f88e4831b06840c646c98dba1b22474c4eb24c9238e078954891bf163428d463f8d7e18fa46ac0e11bd1232e0af94ea88ef162c23b45818de21602364c6bb0d91231ea5c8cb2913b163c44e48b7862250ba3fbccb7198e166c66147f1825e04cc02e8e888e2b01641e88489080d198e25890ec8387070c80c8439086210ac80b41c38386198c222843d2041198e8fe844b2029070e0e191fe8a7f163438985e6871f07ac0f88a028357538c9ab8662834f1fc41c78b4d03562c3c3fb838f169a06ac587853f16b6069c59885550e2a3dcc42687950bb21af43408e928fdf07b47a547158a7e1fbc5ad41a78a7e2d6c38a81a723e2512c5aa47158e2a2cec590818516a91c5629f8b5b0d7e0e3c5a685490dc221143be884d0f2a271c1c78b4d0a7e2d6c2a481ab161e07b4a1d85d9291a164c2618b45111a2c8458c84ed0b1205e41f893ac8a7f2d545378715002a2d64332863d16ba196c29f865124751d661c28758866f1ec419b483d8b36204a29fc53f16760e3c5a685610aae22dc58c453f8a7e2c823fbc1ed138d14fe1c78b4d0a7e2cc42a38b1907e21efc3548e8116a906ae1c78b4d03562cec41e85490fed20f61c78b4d03562cec5ae859b06b22d6c590883d1f7a20ee339941884cf051413341ab8356231c58c883b116f2cc44eb8b20907706ac1c7855716991c5645b8b188357271c5ae81ab0e2a1fde1ac8b5a8e2b209442387ef1eb906ae1c78b4d03d617542ec85930b3212fc2618b4516322c842c589d7166204cc091871516b61aec41d88450efa200c0d547158e2a19243fb48c98b324ba2463c38f0ac22d3245bcb550ca629bc9ca8b2090d719ec1da4865a4da12cc05d85c490774e3c9cb8b1910762d6241fc6592655204e0f68dd88f0b07c42ab85d48eb30c147a045e5a5961c3a2d4d1cf120e145214dc65305350e3e1c78b20898b0fcc260c65325fd0e3e0cd8b5514de179411b838f08df194c2b5438f96aa29bc00a8b590cfa19cc5ae871316b61aec38b8b0f0b92231c4648b1910ca13042628b310ab24e3c9708fbd108a212c1c1838f270a0e241c6880310261e2c57d93e50eb2)) (q (ReplayFast.packedGroup 6 0x426c84890b721a6432404181b7020a0394254933e801f0dec0218a090b6e4bbc2da83810266042c000837f0e0a1c0c37c86ff001e17c40f0886701aa03cc07680f91e46019416ac17f0712048458392ab1609019684d9091216e432c7d7800303820194161803d0fc2127c861400f86f6010c977838102660dfc9308f07011211e415482b1055e238c07882d501a6003c17182ef2156426c85c909121a642bc86490b300ca082460d42ef820606848ac914906be05fa007c2ef001e040e88f815b21ad003e04181a1020643748ac916f227645848a180650792012400742efa156426c85c90af21660bbc85b42d5826601ac438932c82ff04840918af082170dfc38286ff021605ee2f589f5030d042e085800100860e041bd837f0e0a1bfc2db92ef05aa17c41c6817f02f50e1e2758e9a82ff07a40908c870306426c09984eb1d3623a410a812f020e3f3a0bdc38d0e0a1bfc16a85f106f6010c2db92ef0216000428e838106fe447c041818302fe05ec64381212156095c09987b509d63a6c98e876b0b82238c86e817722de41bc06b838704fe127499f832f070a14121c6c7050dfe0b542f8804306f616dc977810b00020e041bf8bf3185a07a4090911f215605f409984eb1d36170410a88e322de3f7483780d7007a0e1c1c645058746456224ec2bd05860e9c8ac438d91fe23f447d8c0b0fc20af4a534387894a45a216ac04306f616dc9778593021600041c0837f0e0a1c0c37c81e1086e177c43383a701aa03cc07680f905aa23ec6168121066a05f41c38f5121963ebc7918003216e305c01e82c31c7a12743f043878002010c1bd86f90e061c141bf8381021616dc43380ed05aa048409984eb11d24a2c1c68797109e0e1c9238b2118890e361bd92af070f062c5bb4335835a1dfc3bd92a1254e4b1216ac5b7086e0e9c2ef81e125de0b546438183024254a40d642d583c20b54090952b1a5605041ee927119f50b560f084eb11d23d4408c928b05aa44ac0c189bb1642361216acf5102320e14a958bc503171b6410f410b8002010c28e838106f60dfc38287030df2042c2c985b70b6a4bbc5898b4911a22bfc46788cd03d24aac0c18b35223e23a47a884370bbe219c097811925163ba41d3913301aa04041ea92d721ae44a4895877b05860e1c953933f093a15ba085c00100860e041bd837f0e0a1be437f87a50bd6061c0f081cd039e25348628b1316922bfc9558183166a44ac778874880030e041bd837f0002272c4da89b70e0a062c4e4810b0bd204ca0c5c7050dfe168a085cf5112c20d4c0854187917a1caa085c9b5136e0e241d190b90ca22202000c04307020dec1bf87611412164c00083830746042c9a8835313dd042e504837f06f60e04021876100020e8c2c9810b14de061c7a883530669061e38286ff141216dc1bf837b0df21c0c1c0800110a607e42f883a705ae032406183a30db238e4099824f09d63a6c47494d911c61abc15a860506a6295a085c37f140500061bd8043141216dc97786ff0e0a0dfc1c08761143a17c400084eb1d3623a47a882150232472c097802d020e042c0c382570f2e4b3442787d72586062c5908a0483170e2416a94e2830f14744ef818722b2447c0c590dc830f061c16ad00f02c243ca0c3c3af07163ee44e689a50db20b541a540018b6e4bbc2c9851d02661f140c389e713be21dc4f2858503ca07bc27385052172426c71e8809071a430c3cb84a506424d1400083030789061e099887f0712061c85c833502ce2584140900e8f8b456485587c50712183250ec37b008628242db92ef0b261be4381870506fe0e043b0851d03c2177c43380f9142a04cc3e2887f29c60e243ea91ef2386493433d87108f8b279c4f285850f8a139c282813b2809285638284eb11d23d449458b21043e1b641ad4a098dfe1be43818705117a17ac43389f5839a14ea43fc9fb13ee183442b47c593be161484890b92136062e1c5818a8ec3291c4f882ff0ec228bc4748f51023204bc19081070f2e213c10f86b90da21b945324761aaca215a2f4c4eb1641168e3ef8a6f06c70784a844335948a1d6c516885713dd061e35d86e5108a4b342f48187066a27920c3c6bb0dca213c3ce88450f864b3417f838904ae1f143ef8a6f278a0d8c9288127047a061c0f785a3058a082443f8760938b3114a9d8d8493770ecc3eb87d9259a211c7164857a5aa22fa3f1c9fb13ee281494189b68f4b1c1438186f90dfe22f42f581cb10cd0b4612b81e905a11d6ea7d812302422cca3a4d4f515fd16ee09080948b734a841a04581a6324e7c4bc43e9a9fe53e21a0d56f04ae2c4204bc75b012d0b9e1c4838513b90b364f9855313f906360f694e2816b02d48a6867922ed02d6341867722a502560f48892808702d41a98b5b0b5e164c1bd8b0f07020dfc0c680430b022c8c31c8857059a025462c8c03142a07b460942cd98b60b9c60240958c72215c9fd8094808706340218b5b0b5e164c1bd80b50db22c3c27987052a3e0e041bf82cd29ca0fa41a08581964615746324341812a282468786e5108a2134966879506822f84a9c8b0287d31be44558395255a0c4c1f4434185ce50ec60242e795de29bc5f742cd9a0a06360218b5b0b5e2c3c1c084c51339010e1c080b516b616bc587870500860d4ca32818d05620b347888e7f16fe) (q (ReplayFast.packedGroup 6 0x3540bd838102323d44081838b0d8e046c0f1870d074a218c3ce867f295d078e1c581e30b264b9c33c935282372bf408d89ee83c71c1437f85eb03c2066e3388e1882f70abc1c081c10086000406a817b06f62dca0bdcbdb071205ec2c981e30336223c4ed8bc3030618144bc419b8712078c08c8f510335078e57089b303c62b9a0cdc19b02520af45d681a10b01066e4ed855d13a105ee1c486ff0e0a17ac0f0817b02323d440cd82bd13b6127435d86712ab50af60948ba5030623120cdc1191ea21bfc5738adf0ab22b6c9a58adc82f7224c0cd40d58382010c1c0837b06fe1c1437f835f02f62ddc5e289dd15d2060c06a8257057a1ed443785ea81ab04647a880d4857b164c57482ff13ba2f140c182570f5e4a9c9c5856d06ca138c2738b2118e105ee1af8961055e0004021838106f60dfc38286ff08ea19440bd85930b6e4bbc15e8a59070a11e43eb81e907650af64e58b4907aa048c08c82bc88f30c1496687c30642451408c81831ea211e223ac35f12c20dec3288c3a86bf0dfc38286ff06be0fa62c9817a86bf1b441c0870506be0dec0e0837f07460abc000838108ea0fa2395c163122d11d66ec838b12c20a04099816902da3e921f4c96103820abc000837b07d20e245b386550ab62d8a1f4c37b03820abc021838107d204cc23a43e982161cac57089b315be060c273856d10321e4c3cd886107d11cae17f812713a22e940c194f90c0b1f1c3cd879310c64efc2b6447586f607045b982af03820e043028475136518161bd81c106fe0e8c02190bb0b6e4bbc84a82af0702060c04a8ae08b4716dca6342bd9ea20af22c2cfa502ca4232298c1631f31141604482b4857b0af459a449f830634a40948b46893b0ecc9ab8e1c88f334ac0948b48871b28bc2ac8a1285df0e2444983b30fae1f543be924d25a60ac65a392d71391070617782af0002010c1c0837f0e0a1bfc1a983c5071a11e40e082b1030d07062c981c1145e157453241c183d207042ae8d8505ce2d7a0e0cb35038234aa23cc381074f5594517812116690e361c082af05de0d4c1e2838d0eb60e9c2c9838925a6218c3ce93c50cfe4d4a1d3c3810db20dfc38286ff0bd6061c0a781cf129a43141a5826d25f622021c6c2ef055e0e241c0837f008600041a983c502661b6438286ff071a164c2f58187029e073c4a6908d069609ac0b28fa4871b11e41c6855d074e26f21c6cb47139207a41c64479871211d612b87af259a49343eb87110cea4f121e2c6d911d23d44097821f820e087a1d3c38903d20e345a388b925a50e361c4818325ae1dec926938b07d10cd6016812e857b34ac517818305790bbe1a987050db20e041af837b00021c1437f82ef0be20e3460a855b066a2ffa1c6c37b00021c1437f85f1071a159419a8bf4871b15740004335899e0e9a177c37f066a1c84000804307020dec17780ed071a11d41d34117829a045a1d3cc030aba30221c6c6d90e0a0d7e2758b1885df0bbc1bf81f8866b0bbc1bf87050dfe061a177c5b70563053c29d42af8df20dfc1bd82b105de0cd41af86ff0e061c141c080430bd23d4408c88e9055e0c843d787972716213c1c683c5074e28121e2c3210f2e213c3da87810f5e4a9c70e8a07190e4b5c0c181e10bd6164c2b6868725a10e365f98e1d152d0d7e17d82fd05fe3bc45b042af86fe0dec157835f17d50abe1bf837b00860ac47a881190df21c0c38283810bd20bbc19a88e904ae1ebc9c582af071a0e9e6428ca5030624bc5c594d1025d0e36158837f00020d7c1c689d718b90e362b28c5086bf18e419a92fa855f18e41bf82ae8683097c9684335866a0ac41bf83811ea223a4489857b0d3a4be471a8107268d0cd61bf85f519290bbe1c0837f05622c0c0c28b0a85af17ac0e6818685630dfc15882d685cf060c0948b5885af1c1437f817a85630004021838106f60dfc37f85930b6e4bbc1588c670aba156c642948f18990ac609986ff05622f8c58289f70306048415e8c6f0aca0cd462481e1113a316215ec12112c20cd40b682811f350ac637f82b1140e156c3f1948f13e50ac637f82b1057a15742ad8a9705ab523c5ef42bd89ce060c2b688150f264a8443082bd0aba0d0215ed5310ab62c04324933d16190ac6273956517e62c4c0c1947904ad0abe97d89fe845b18e423241e3830614c20e0c183066905fe11b8d04823704a460a410b95b227340948b6682072bfc4f88129182d035657489dd02522eba032c00f0ff1012611682350071003e1738a070726273a000c37f07022854085800100860e041bd87050dfe04cc50485b70b6a4bbc007806d0092426c861808300d201942f88f07215611e415482b1055e238c0db90c9216642bc85b90bf094a0f2c15f82090096039472487a280cb01a41bd92ef213601b41bf87050e061be421b85df10ce49dc6fe83a72196035407c8faf1e46000c24f90b7007a070416187e080930dec977838102660dfc0bf823d030644b402481e1086e37f416a83a71e450126034837b070205fc11e818310e64bbc09987050dfe17c4783847905520ac415780f101a60af488f91312252449c89180e5009208240f1811b0789003e1bd8043141216dc97783810266000428e837f0e0a1bfc00783a310a60e9c16b832f03f20af417285f11e0e11e4032817f0206060c11e4065a156) (ReplayFast.packedGroup 6 0x361208dc979254a365206ac001008e010c12680d907020dec382811902520bbc0f680d50236127c1b1c8c51a8d0bbe7268d30857b095c3da878103d24b5a0cdc2ff1a462e941c2949281b3011c02186ff01b2208452240d9808e066c1a980d883572794a718a2e81b31bfc1bf837b0702000402380d903560af44e489b5136619241c281f113720ecc2b087db0f2a4ed215ec6ff06fe0dec000804703561c1406c824d13de276c17f83852916524ca128a2c849b1bfc41041ab8daa54d4527419b802a295a06cc8211409011e02381ab049a066c00080d9057a4b3c6c942bd8c82011a06cc2570f2e213c2af86410dcd011e0d5824d0336010c382804701b20af417783631d4e0e921b1c257259a1f5c95b838914250bbe12b92cd0fae1ed43c0818d1322331c3828ea71af50af60d5819b049a036412b87b50f02011c02182ef13220af2177c19b0356011c9fb8a2a857b4fdc12b92cd0fae288c0c68d2a81b3011c0d5819b06fe03649fb8c5118d6275c1bf8c5c81b30dfc02381ab03361c1406c84eb1d4e4ffc62340d9a7ee31b2023c1ab049a0bfc0cd800100860dfc3828363057a313c63e89fd12123a9c0c18c6909ce0bbc5c1825705ce1ebc3da92a727161e043c78e030ada0d940d88509094e07241c880d9008d0bbe1bf8001049a24344bd81ab03360bbc64586bd05fe18ec96842bd86c600044bd81ab049a0bfc0cd8043071a0edc0c18cc312d2097c9688f65057a2eec177863b1ad90ede0d5819b049a095c3da878f06c600040218705141628f47538a2509ce14241ee84c0871b06ac0cd824d04ae1ebc9c5800112f20edc1c68a50876f06ac0cd824d05fe0d8c00080430e0a330c12f8ea71eca1574691438d8356066c12682570f5e4e2c4bc87b50f020d8c00081b10122333c0d5819b049a095c3d7938b05fe25e4953800100861c147538bef0e0a0fcc1db84970c7211a4a2a92d086c706ac126819b0002010c1bf8c89149235ac0c182570f5e4e2c4bc8d8c849b0dec0008c31071a0dec1b1819b03560004126855529ba1b741c0896f098a300a126c37b270627940f6824c871b0d8c1bd81ab03360dfc9fb8be286c70dec0d5819b06fe0d8c1c683d526722d821eac37b033606ac1bf8363071a277c28e832f07aa2fb435e87cd0dca2114426877d0ed60fa63ca809783d605dc0b881ad03661764071803f012e49021eac37f06f60d8c00a8bea871b157c5ef89d717c10d8e021837b000206ac0cd8363071a157c4f089d713c50e364f3840d07190e964eb8d04871b0e347b286bb13e10e3634486e5109a1e5473c89f086c706ac0cd81ed0ac6093612683b51d261f5c157c6892581093633f81ed10f21b9a0f1cb63180106ae1c0837f0002010c1bd81ab15ea2bac579840d0ac6093441281e2849b0dec000838103562bd42b1837f15d610340218af30336211c3b488050dca05c479786bd02762bc47ac8af883570934000804307020dfc0cd81ab16122cfc0f492d70f021f6ca718b5083570934021838106fe066c1578b0703562d22157c1eb0ac64b5c3bf8783108e20ac71386e6849b00041c08705138209342af8555137226f475389c2849b09341c0837b136a0dfc4db87df139509361c0800113820dfc0f889b683370354021838103360abc11e419b870200041b180d5049a066c1bf8b0503562cd2157c3630702000406a824d0aae066c1bf8123136e0abc4e5424d849a2caa0d0c76f20e2068483343638e0a0464726930a863719149a442ef8c8a1c0c37c94e5115617d4a6942b18bea183a157c59914dd066e08c87051c9a066a0f1ce7915fd066e1c0837b0a6905ee2f9860e820704644ef8aeb025239345f140d58e0a5092000c0430702000415780d502f6040c15882ef06360e1438286ff033607842f5859303c5066e36083850336556a18dc6ff0e0a04647a882ef034e1b041c2830506c6291c1c68a2f09ce14041d285f103c238641d9872f0c721f5c111831b0be6182c52c43a5899e287a1b1c121034d0bbe08c8f510eb50ac60bd82af02060e1418286ff0e0a000406a804307020bbc15883210f5e1ee49c591450f3e224c0b18e5285632d7c5a389c903064ee43e3879b0f02218c158836310810bbe0bd82af0206010c37f8705000203541c082bd074a0f541f481e105de3c2c2c9813b0a750fa61c283050bd6164c39582ee87ab0e144e58b49030645143e187d726ed0e9636083851c321b8c0f08845108617ac3e1924d0b26451498c89cb03062d2215ec385060a3c3419092cd0fae07060b183b2820705ec1bd86ff0e0a070406a82af0702040c1ea86c1057a0e9457f82fd25a20fa43208c0087d33a9c61d43a59ea213ac23e859307164b4c9a9885b259a19041d28ea727aa2bda1d2d2af15d90af6157817b0dfe1c141bd838101aa0dfc0e0810307aa010c1d282bc83c74d4c33881e287ab311457e835fa6e64abc0f087af0bd64934a5842bd857a0e041bd810302f61b0450485930ce24d4c7518afe857b03541c0837b02060abc37f870506fe05ec1af83e905790e96360838b0e9231c461682fd09ce4abc96887af0f6a18e4396878f0be614249c489c686bf311457e84e1274d0af61c0837b0086040c157817b0d82078c6168aff182e0bf495784e725a21ebc39686390be64bec61d41e392b64caa081c37b055e)))) (q (q (ReplayFast.packedGroup 6 0x80635e863b0dc62114401806b08c6142410083f1126d0806035846307ba11944a38df3099e0802284c06b08c60fcc31d88a300d6118c1fa86130196032403692fb0cd24d1c2a985088403157406380b900da01ac4bd820111d64d7229dc06f00d64bcc7fa44fb80da4cac27d851f0a42441a191c32321e9080e101806d06a24bc429d45798cb60a322bac4cf127d154e2ae8551128514d609e87331ec514260378ee289fb2404035890f0ca6118c1f9890289f701b491184f98a524452270c32321e5131e03784c727a618e441f449f89da1ca223cc4792062260490e449d82fa47ea23ccf6f12a6409a23ac3fb0b221fca235c64f07ea1bbc37e8e9488d3048c7b142138bf2084c305440d8cee1a0c8ed43e9a3b248c433d923a87ab022c98f43b787aa4ccc1db43d5a69210221dbd349080d0e5e216909c8723482c910842924610e36040808720c50d961bd836c86c71afc4aa4361a48a1462191c3230a5214848f24323a3ce148c8f9431b8de21abc27d84f900710bfe0428087237d0b5e2c3871309e61b442d782d70a6d0bbe2f881d10bcd0b9e28784fc85ab0b54802867b20610b5633b867920010b4e0b2917c85a3023492740658176033c26f400f80ca003c4f842cda856363215ec5990b2a3302126c6b514bd091e029840a835748cc33c91d4833714742e7854b199905f63cc8da88237207c77641038b9e32fc2b08d5281ab15e47e385750a29025e28f852121e1011e74d851b008713c4097400181aa011c5308001008e010c06a809717ba0dec0818c330e0a046c15e811905dd046e6b88183025254c43d787b527161e0408d41038206011c06a80431b01040e0be8103012e07b402380d506f6060c0cd8803104606ac5ff8553276906ae06a804706f6302406a804706f6131461c419b81aa011c1bd817d0306040c2738bdd025222fc284855307ba2ffc2608c3882fb2f74081812909fe025c0f68047008603541bd87a70efe1dec9508805254e05f4789862d071a0c8a0bed5311855040e04b81ed008e010c06a837b020634a460a818306f6011c06a8097182a0d8c5ee41038206025c023804301aa2f740f68121048e0f52081c04306f603540238c2b012e2f7428e870503361a3417e8301060605f42b0810317fd05f609081ed049a0c940be82cd0fb505f609081ed049a0c9447b88f9256e0ed416181ab104620943be8769035a06cc0b8817d01b60114920933f06c21d74169846b0e3d06ae0f681aa859b1dac3c083e8849b1ed43ca81ab9cf231120cdc12111ee07b419094930f6a4b343b587810f2a1f5c0d681b3076a05f406d82c302062ffc2b0943b02ee165c03987e082073a9c61c40d5812e2f74000838106f60dfc38285e90206066c06a83530356091c5b39433182d091e0908390835704cc0fe855724b503560cd81030e0a0dec1c080d50bd2025c5ee824d05fa07c479d8a2913ca1b2c1c281ab256e524c39787c30fb2049492187b12a7e091c1cb424d849a0d4c4e8424d9e760bfc1a989cc835707c43eb81aa8337025c08180430e0a0dec1c085e917ba066c4f382ff1446049ca49838506a627520cdc70506f60e042f4809717ba0004021824d181e0d4c11e819a849b2f740948103012e1bfc1bd8043291e09345fc82ff29260e141a98b8e849b0e0438285e902662f740948103012e07b41bf800103fa154c85541038086000437f870506f60e042f4809717ba093451e8d231846523c661855b020635aa126c6ff0e0a17a412689e9182204a4a47835317f653042ad80d90641093636886ff049a289409386ef10ae156c32a8a0a849b060c09082d0812f2f74023800100860e041bd837f0e0a025c5f48c7d13fa323c0c185e918d254c409484e70f5e1ed495387810f1e380c70a850908d202441ee849718b5025e021837f012e31fc04b804306fe1bfc382837b0702011c64285e918ce2f9c4fd8bdd290231342a9810394e64dc204bc37f008e328404b837f0e0a0e042f48c6c812f00041bf8bdd06f61bfc04b855302061b4437782d5049a1954166424d83060b9ca9885cd293a1eba081c4ff008e0004021838106fe2a5c5028183076e4aec2dc8814812f0dfc1bd838117ba1c1404b812710ad025e28e8103117e2024401876d1046522ca3888090f061e5c0938257064a025c4ef40d99e6622fa06ac0470002010c1c0824d01aa2d3c5a380d90b322d7a06cc381008e09341bd80d515fa03640218b4703060dfc5888001169e07b439b8afd16220e245af40d58002011c021824d01b20e041bf80d5152e32140c183652ade31bc1db92bb102a4a844028323117e088c9b4831b192d0edea628ca486cb0dfc023824d01aa325c0c28c6081ab0004023824d01b20dec06a83b718660d945ba941118890d96021837b049a011c1db8c2b01b2000461981ed06ca035437c8c45081a1ed43ca8e790ac22ffc4eb8c08881b13ac19082fb072a30e21dbc0d50002011c021824d01b20af40f683b707ab224c6c243b781b2010c0008047049a035415e8391aa52264215ec2bd1ae10d9606a8001008e010c12680d906f60d921c6c4e7117e4aec70185090aa6165c02587e486cb0d946198c2b182a07b42ab838d104639e44e2438d89ce200c45f85090aa60f745ff88ab18710d9612b87af0f6a4b349c587810fae046c0c18d71031a) (q (ReplayFast.packedGroup 6 0x4d436e82cb05b2324c6cd86bb0eba0bee0f4855d0c0909fe13f943e85b318ec5298641141a09fe09a86d906ee18e412d949f27de09cca37951d272600e49d9807905b2118c02f8282825704ac01c41358c7604d46ab8a53069e1afc31d8c930aa207a43024135869e04d209ecb571a76165c61d41358dae04d451a8c751aba096c35d81e9069a2ce40908893183a2ad409e8383076619c4a56413d861e09fc1a541358dae04f412d864118a21b7466b81350be60c3c3a4838306962a6c13fd09324e904f61ec813d193231fc2a885a1222d04f61a684ff04fe04f4596427f869a13fc12d86d705f604f62a8827f293e096c36b83770c7204f4427879d0a6a0e0c3b090ff1d360fdc1df928b06951d86354946c8a6b1d241d981e914b10f6612d86d704fe0d3427f83d9165a0bec63543d98b0e1bc435a8e8f1cea1fc408483d929850bee4408a271a7607a42a8924b28b21d2442682fb07061dac1a5813b02e113fe27f8543110214d23aecd3513ae4a223a4d2c3109e1e7492887378cf20ec230fc09b093109fe1a6834f04fe1b7438c86f31592267430f8d0484ff29541a6834f186e19fc5aa827f19291cce0838f068e5b19f433885d28e570eeca0f4729821204c223ec4eb0b1a11f47a847258b1e17c233bc7f70b32168465c45978aba165a182c145060a0e4c33b8f408d97051440846778f76245c3e18593228a05e444644218b1e04520f1c1e316f2078c2108bde83c7078c1c28b63172d19a6879900f02c2456218ec1e9063906be0d785708c9307ac2a587248bbb13ac2ee464783961452316cd610fe104d62f981348c3f0dec12646058cfe3a4a09acbfd19aa31445068cbb249607a4302884f0f3a0ecc1c281348c0b33545068cbb162a1afca9345fb817e033c0fc45f399aa154465d45798d9a15e22f4c255250d179e25c832c86c307a4392400b80160d82168c00b05a10f5600583d48637002c18d4049801601221aec00b06b90eae00583aa83cf002c0f34425801610921ddc00b0775178e00585fa8bbb002c7e042ed80160bb22edc00b268116e60058ebe8aeb002c7bc455380165582296c00b2991149e0058e34818b002c06244d1801651a214dc00b05350c36005830c879b002ca5343bf801653621dec00b09a10c56005831486fb002c8ab435180163f0a1a3c00b1c85029e00580a685f3002c7b442c780163ba2133c00b1d85090e0058eea845b002c6fe420380163782069c00b01a5080600592548073002c01c41cb801649120cdc1e902424c3a09ac34d1721040e08c800c8197066c08140c7a57a176205cc00b058d01be0e581f88057002c044956b00724914014c3eb12fd009e1a3812f105e04ca00dd4db02a5002e0638359018e0d5400d8027025e00a400580c705e622d4015855d1cca2292014c00b018e0bcc013801b0b7204bc01488a90aa200aa036c3c70a5901ae2a882668057031c036806b077e53b2014c00b018e0bcc45a400b8052002c2dc822d0aea080a014c201001616e4116802b01720d44a14806b08c601bc14180cb09ba00a41f9848b048500ae035846300da00ac013801b099e0df409a840b0d660be42ed85e31dbe154ca7642f990e2006c0138135018e1c5c1e6806d00d61c1c2ee83bd0b264cb417c855286fb01ac231806f050600a435a83f50b1a090e2f98242801708042dc80c700de01ac013801b0506088c1a7800b275e4c2446985e7279a18140978e6484030df410093ae86fb149c2dc822d06fa194c2f345278c7216e406385e910e2179c1a785271186031c1a786e3108a4b3495788da8bd316e4116837d804e006c0978e6506a216341be84550a3508fe11f82ba845b08b42dcc355018d149e36086bd0c9a2372116c5b9045a01ac4578464845b16e411680c7069e17a4037806b0a4e0a0c11b88da8bd3031c1a78898845b17a411685b88be7031c1e68f6b040508b6360822d108a4b347af806b08ca194c443422d80d608b437145e9931616e4035865308c20fcc49f45b98bd217cc30f93af06fb3d442c6837d0c0a031c0059309123e16e41a788d28b731afc2dc437d818e1c5c1e6837c8c3f17a42f9858d018e1c5c1e6802700364a8a302c5650aa2247a2f9c97b275e002c063834f11a61b042b183552612067c43e45e9a75e179e063800b123a0d3c1aa88d31176157436085b9833e4ad22cbc1270c3d0326064832c8b031ab428a42f98aba253c9d082f9129115e60a282fd288914ee2c48e6889fb001434f90fe898f4ca439c88848403194c4c540c98d5a1462063c00b018e032410089230016031c06482010c9a261217cc06d1dbe4d1c2c984c68403191c329892481930804064806f0c62032c3354201818e002c035892508ca08042678938840301ac005892508ca118c06580b909ba0fcc4c240c784020be430984fd01960324063866d131a0d4c46d83a90716046c873816302c214ea100c2f90402262a17cc20105f2194c32893ae85f30804035892708c60fcc49f892700d6119423183f30172032c26e80050da61a744b084fd07ea0324037835725f60be414182230af222942a285808af323044b1857911ad160603580b908c60fd401383571ac6031c03681f929d9142617e940689f747ec8ce861b23d5080649382010ca618ec30980cb0192263433693a10cb613ec2c98edf12b1) (ReplayFast.packedGroup 6 0x4b699c81190c12067c50d40c9827a08dc11086dd055a03240fe873109ae0e3c096403b87023ca4193860f0d5600ea096d13b22e609b414091431fba02cc21a9168819308dc1568f170d6a163436d80c907de1004300835d061a1d2417386af05021a4a064c3811e520c9c09680c8855b3c5ca8794e50c2210043dd413d8dba0d6c0358bce820704f40f493c9191101ae119804714aa32546ac82ad03d230dc081806a832300b40c84371805e0dc220ec64527c50d1628783448833193c06f42e787a60b9a1ddc5f70f3d0e36041838c857313bc49040ad8df20aec05682b882a31b440a843ab808210721aecf1706b9067e360819e86e3008421241f581ca07d2196c7931a7d0b3e167911a864f3c5c1d542dd86e2154a147c5d109a10886095882c827b27fc0f88a48826350e44d7409981324042095c5b7070208cc09585e70bd20b740068355069a005436e813d0262163c2c58d891a6e367c7038d7682631b54184828f0de60e0435b81150e32088409882558046026c02e93ca82631bcc098872b0212041c12a42218de613cc2d795050d5e53c4862413d801a046402383630dc62114401889d10ee34da095c5b70bd208cc16e800d06120a3c1c08f29025a04f42f18221005204aa185ca1b17420bb60f48f1a85bb0d54233864d0b6e0d341198381002a17a4793830b0d4a09f420c82bb0bce0a74852809b019a034416e83270daa18dc196847102620eec01a934705d918de36a86ab0c6d177604d84f585760ae4178829c864f011c36e88c7069a0d8c19386e0861716dc2f4846709ea0d341d184eb0daa0e041198f291e4e1adc352827d0616106401d85e30bb913d62db834d002a011c1b186e3064f210c427924d0f3a2d3433a89c70e1a367a185c6ad064e0c2a25bc4f508f6033c09c84b68bbb1abc2ee863688cf0d542db834d04660e04352846724021b5419686330d521d12233c5b708ce0d3400a8d1d0c7519f602e840a88cf0d542db8467002a19f466946a58466497c13284188cfb0d3400a85650c770e8c02389c723e9119e1aa85b70dba17a423387190b22045435287be8bd321fc2dbd05f159116d608c8179035110362068cc10a8632d2206c54d0ab234821d2c047071609e44d7430b92420c2c095828b061906ae20681aa84ab43142db8e8c844309541104047907e18e431d85e9008e04d45e742fb8ac6353a023c04705f61d4441f83a50b6a1d4433e83550fdd16d631c883f05f61d442da42fb808e1d443608d3714aa0bec1aa8c948ea318ec41f86390bd317a49c693490dbf08dc55145e9903e342a2e9c1451ca516d66828467899e0fc422e446182aa382c27890fe87cb3a2474784ed128a215c1f3847a848f1b94749884505d21df4a0482ba808f011c0d3407b9a0a2264564404788c220fc03d86390fca16342338825008e0fc468242218526088209ec5e9039501ee03d863b282634f203dc83f00f64e343f9407b9102174c09a888108c21f9441f83770c721b7c3cc845d08ca1b5412383e500a601eca37803909ee4e9429c85930b6a16bc2db938728c2034c12c86310cb251443a893d5027a51cc3d745d3a70634da123c1df08ca1b5443d824688c321cc31d87e5107e22942e984611a1522962e9883f289621ca2e9c83f10e634144eb8d890cfa19c42e94873834e18ec45488a5107e4e3443948a58c76229468548a99a7a296c9fd8d8e914b34143f9c015154511861fa86390b22126423084c527451f96452883f11524e343f287f291531f9455148a58fca2b22451c1090fe122765138f631469174e6cf85d31ab1223e0f585d88fdf19fc6c48c9514aa35642a487ee8fcb1f9441f84cf113220fc26288868fcb1f94447883f10fe22661f885910f7e03f474784ef09e22cec9e545e9852617a2447c015107e223c2678d04911f0054443c6dd133921fe00a8d0490fb0fd4308487b87a652da0c8c37b006a007c268837d052206440694879951a30fa43bc4691ab117969fe85e490e734dc6c493fb14a9218635e886090e34664231486f8aba34ea433cc63070a302a2f3c30b0bcd218635f86c1176920fe320883f0c76336242bc4f51ce91776a248024887f1ad42ee43cf90f60f3c80a843f2041027e07888e312fe027a429cd7b0b2a357241fd43f002a190454e433f867e0a0a417c4f70f4917f61f785fc904b0fd42c6944e9043130455148119d36184427787e389e208ea09ac8110c76342c3f1863b026a207e2628ace902304d431c95108ff3096c95447f38c762b3a3f2c63b1a151f8e31d864119b108ee11d822f00711f161f984cf08b90d160868d62829717dc2fc812a80370d140a5801a89bb02f406884dc8bfb17d420085fc8f7704ac1ae4733a1261cca3d2c6d92a351e8e0f48a008f3f0fb494843478c220fb41a341ff817e033c0ff47998aa2157468c47938aba154468d476fa53e53423b4c5870e0d0b361668d6a896f223425b84f48ecb15ec97a44f589da162427a81090b051d8605d94868ebb1ad435786f70a291d2635a86f109da1aba302c4ff007117f635a81cb0a59119e1fb8467009e146a2f9c3dd25191796a528d2c8b2f0b742fe4535873a0e7c06940a789fe029a095c12d0255075e2e281d70b0513fe890851487b31aec2cc929285b315443b2419d8212067213fc5e5076504d61a7863b04fe))) (q (ReplayFast.packedGroup 6 0x17a411c803b06aa0d5c0358da9063217a41aa800d074608e41ab806b19ca1a94332817d230a07540038789265201e429e8eed10b6218c3e1879d05da18f48fd827d04da4714aae919d05d60a140fb924318810756035836d097201e60358ca08077194c2b58d10801b0d5403583571b5217a411c803b0ca621f401d80790bd2194c3228239001a0c241bc835706aa07641fc823e80f317a43298239001a0c241bc8355002a512c0ea8078807719142f48239001a0c241bc835500d60d5c352803b00ba07641fd8d108a7b01ac2f192cb0a790bb65ca82ed142114f65ea82ed14b90766035872906de0e0c0ec8eed10c61e745ec82ed14c107660358da280770d5403583570bd208e40ec803b15a507660ec823fa4ba17a20ecc5e9047200341bc835500d60d5c352817d0cca0c240ec827d050216d4307823f0d521a7402a87291d1a0dbc29e81cf118e1ab68be903702c24452352d05f0bd119161aa806b06ae328225ccad1097226c22f4c35506ae17a225cca7f071607a408d41d9a9e23a340ec836e86e7017402a81d286db01ac56b4079897250b439480790506517c322836c84b309640b681631f7509667e9816521b1075612c874f06da0ea41b681d506e519de26784648c8b52cc614463b82c243da31bc92d0a290c361868f968be7014c03e45a9839a16a22a9c2ef03f217c2224c5f30892154a2f9d1df201210e48f04449888a10ac805439388920e4c1c58be088932d941c48b7a83ff07fc9bd443da7ae125a1cbc0d1278d08ae9b58d44844f186430b9196800f089c003822a870b30d4648838517950b7e16f90a2866f1b1c386833710b90b7e16f8393299a2f921c8c391089210f4903843124050e461c88397240a10cc8ff443d887a10ac90e45e980d63672077c0ef0565127632b82cb0939179e6388b7d07120e2c5b345e380d605f46d38c9d274e2f522e8d23f1951173e8fa91c30d0647ba2dbc1eb03d2323a2dac06b15a515de378876881eb03d415d453d9d1a4d5429e4553a01e10bc8f242cd859a4eec429452fa8c61b8a296c0e107550c3618690828a1715a4815435da9c21f747cf835c89a32a642ad8ab088f3400c8ea8435239911de82e862920dd0c36225843520f9032e06585cf061911c62c68f6a88d33fac8c784352319119e02e8408884b42c40ae90ea87d3499c41443d787ae3fcc2188ff087af10e422591a2876b0ed47fa43cf9fea469421a91ac876b467c21791a483f702f406681fa857b19dc3fb82bd199d0e961e7847886bb1f748124327896617aa16ac2d520750c362b0854f1aa50c2e1fd84d685d3081c3bc954c835706ac1f442c99aa607ac51c42ad8ca60fd440842798a4e0efc778425185de4f620a5c3f10295092e75c85e30a5909064bc8a8504ad027671d809d09a617c2005c60907f6557c120800a848f0fec834423397ea1534606423189d2502a0b9c4ed29be2232035c06b02e615442b2855d176e2e4c5d589d7174108969d38675295d05ce03580470aba05cc6368a2b03d238641c58d4482e7089403585650d82011c11886e3109e1e740b98a0f05da337a0b9c6c1008e1b8c427879d13ae05ca118cc5313ae317a112c06b0aa21b040238c770dc6213c3ce8a3703d23c6c6b342118462183a09ec3ed08ed04ae0f58a9080d7011c36e806b02562e2437388451086213c3be924d0f3a27640f48279076a0e0c53e82e9000204f411b801505762f4c048835b17b64cc45b9800d0b6a46d209ecbcf025704f409583a515a904ae09e80470d821b84427879d1086493442287c300d60004416812b046615dc10880470d821b84421924d0002213c3ce800d02320894030824714c5089652d82ed1b4908466218061187904f654a80470d821b8442292cd14063d7c0d3880300d608cc64a813d18da4d8c0918c830a1613cc1ee860f0d561a743a28250827b08cc09e8c5e82e70c2c689412d814a0092035c06b025a2eac5db87e913b104b6186812b10c2011c3708843249a0894108830d06ba011c09588610dc22114401806b155e0c9c272804710c21b84426876b1086202c3dc8845100605147d1824b153a105c0b981190259092e1568aa284230c34023812b10c21b84421924d042208966af8c7700c2359a108c06b061a04ac02388610dc2210c926835d04720f5c4228803084a139402386e11086202c18c81451f4604c413e828104da55741648fc521ca43bc87580e1007e0b0410882250f121d54994873b0496105c03b44258be613021ebcc6d1a7a01846a2435d9ab201ac186812b008e21843708d37108a200c2348a54864f11a4501430d834e01ac186941317550c3602386e7108a4b340d3806b26164aba173c1730a5d0b260aa81571d56268c0888033019a0b22156c653047215aa123c1e9048d0886164837482e705cc2834131a226055c7059089039a0326868903502ce45ea035c06b019204c41fa84c114f9052e2678e9b0dfe37ec1eb87fa82632f3c035c0c900d601ee32983f508c609d4308406b959201ac03d80c8825b04b400682391b2d04b66af875918790326064812d0442218402386e1108a4b3409881a6827b392c7a3813c825b0324096823911662a8c725813d82961822096cac90193032409e82370442218402386e110961e2c0d3812d172627645e98bb7082e54945ed868b0125) (q (ReplayFast.packedGroup 6 0x430c85f804b0031000e2628237002a004c35993371c96183c1f6827d0a0a2334000837f06f6000c1548489091a006c03583bf04a600e408080e90eaa09b400382810e9a20e43a440e98c72199436486e310864934074840d18964d6411940e985fe48cc8ed9193244648b4140826d01d20f2c81b91b3086a370a00dc2370c1e000c359801304fa23341548e4b098a00541ee865100360004463401b94c2368c1bd8001000e337400d8417239a46348de82bf05022bec811401b8282347a001c27d0ca2000c00d4141983e050459e401b800e1acc00982370c1e2d144664003846e09f435980130c1e23340008e4b0ca2131446382370c1e14141f68e4b266e001c359828104da1d3400d93270006233c857401b840a00e400d8425040e3fac872815d215d10962128ff4919f0a1c85b4749a15e432c8618faf0e9242c2466c70709220aea009c6a30de21be400a823725f6199430780a5004a004c35240a584fa0292465c23709e9198e6cc8d0d15a2265445744e1890617043318851080643e47c68e74812f025c27048c583c61612396c54f258d15262cd872d0a91230e42d93a69183001c5ab48bb80424c4a45cc007034d0f5e1eb88b91fb610c47ee48b9886a10e48b943d7a2ce3f5c2259168879f0f5c1e748b58ace16f23ddc7bb14e122ce0ee8266915f557c41293fe915719444b048a98bea190c36794768c5722e431541eb824207aca9548a58a3e14a4889446988d23fa422584311fcd2276325800486af00741ab42418f3a1e5c3cd824090ff1b8c70e887e9133338462a838917fd21fe35e8cda90fb469429090e890f701a404384a526c107de16081f690ef0efc1a546698e0a4db2134ca0104d207ac645436d80be0db232ec16302ca3f82298c65d085a111c7eb4485890a1c1a191d4ed21160c8c4658fb68647422c2988f9c84b309643344097812e0c8a439cffb237a10bc8dd465da2be10ec7ea44a38de60e8c25186d50cb921868b09169085e3f720afc3a302be153c16f4585a996057e2c2816b02be3eea210c7130841214e2fd82a2907f02f4541477985821de225ac591154111be25a866c812711bc049483b87f61842304c60901251de63bc81f690730e9c32d8422816b02d48ba917f0cf64542416c211104a3a6a414c22d0575177629386030bb90bb61768a0a842317e410848258d524cd40e54821849e498a2a4d44d0a9220ea40fc0490569188e3618622822f0c4c08b480f901e4cf2408c17d0cca434a3f1c0290e621f8c9ff47f98da6190c3fc47f783d228ca3f2ca590fca2d5a3f9c3ed07fe0efa3f7c65b1b3d1f960948d3a8fbb309c53047bb956204a44d8443d887a135a15cc24f05711e961798aca86e71c3c622404381fa0dcc02147a390b2101c28b4409843a03ba08bc4f7022d00c600e803108125482282c08d0a09010e3df804301f91e7e02984088f274f74483478b8aba34ca3b4d4f10a6d1d4634d935e8e5747a430e919a8b5f16bc2b14729969629247af8bc68dc3001c58f463f8cb618fa316c3271a0917f6926933c88d7145427f851321f204ba0b9c58902e502e601080b8805313bc0144419883211aa2dfc007107100ae02a802a84d30eb43d1402780aa009a05cc02f0171098e13182688ac716243168e748a9b06d42df45438ab21b6a1bcd4131a6d0d362b18378864f1fcc04942338466150c5fb418d8d661bc444184ed1d1222dc2fe417b9cbe37442f5412d864e17c2049c751025a024c1a68728825b024c3a8812d000e0f140bd8cf10a9a329a049c75101260fd4410409381261b8402387510d66344c55186dd0e321b9c427879d031a1cac2c48e1a8e5733f465383d919ed024e3a8809302f70fd44ba8e9a8127344c003812d0ea20f1437080470dce213c3ce88431016212c3c588450f864b340d38d0b1546317c50d8cf1194e1da41208417180e024c0bd84ed06f6163420083ef0e5603bc1b582dc831b317c50d8cfd031a301a3b4cca71a1633dca678cf08eb313a4aa047518ea2001c0238ce9034e1b6c50d4755845615647d547518aba33a23a7c40107de09e225bc8571cea3a241e884b68e9310d4059472baace3a142bf472789d6393427f87a5025d1b861a7812c87b3130c1ec46db82523ce49bf86e0825b01ac551934d0fa600541798dd50e4e0a0c329812d2976001c02386da825b01ac551934d1baa0bcc00a87d30e4e0a0c329812d008e001c36d8729994e157c67e46db8dce211496686da825b0bcc00a837f0d6611c42bb94ef0cca04b236dc1a714363d7c5d046d585be078c20b88788d4b09f415d46458e0a0aea1e0c2070ef20f022bbc7170aed17a62a594468bc702eca3d45b7903a15aa2aacacb158a155455643bd877a11922dac59101fa227c0e540a38146461c2f8456b842e36d200cc3cb003239c229ec2010be112e66c58d3887f31634a80438583f60f0a1bcc5511aa10db602c84f48593105c1644357816e01f21a6c3f524d508e62c682390ff50c2664f8da085db130c50b41a5834a425c00142eb90a220742ff4285a756541c2bf423f88b2144a11cd4a90aa507660f881d8800f0d3400341ad83d206b20ecc1e9135907561c28b6d2ae501e62db807903e2293a063cfdd229e45f48a1916922c237b421782ce80f316dc502403b87e224c2006c1f1018d001e1aa806b06ae) (ReplayFast.packedGroup 6 0x1222199c3331bee237a1eac3d5122a03e4572434d9a0a24f42208aa285a70d342688d1d0aca0b4c2a8895f08822ae2268c5511ab10b4e2a88cbc84af095c61841d989d61d12095cfe305a6438a071c1d90256269a06ec4d101c603747ca44d19fb6035c83644c786aa069a254c007165d129e1d188c4893b44d4915923724423c0c3fe9516848f0fec123873100b612221adc00706b5124690885292211123e09a86e28917011c3714489821a146a23bc731064d112616f8449197911ce02e824f025e508c30094c288e313a42d0880f0e591036298840c81b30364957444187ea20b21f1c6b508e1024e733809280173d1c00543739e8e1f8a05cc03301710cee332849c82f716d442c409d80aa0272083c10702f50c1621384d084930484a1a40b38d961a34a5040179cd63932004cb9319a60d4c0048cdd002e2a7400a83fb07ba04d443f884510064b3465893eb141d005e54e8237064e3372004ccd3172609242fa83531f5619940048611016609b400b82811fda407c7fc81f700961e443ab83e3078e40a200bc0e1002e46848c0804b00ee1cec3ab83e3078e46a200bc2c1041e462402080171109083e01f84c703ed02ce31c8cd30bea09f4140826d2306401c8ca80b3106a211c43f8cdc816702cc34240098bea19947d58353046e180c004827104c2477409a91d11b4500263328fab04ea098454f813510fe483c81d91b9108a010444282c1259a1ce410780088493334c30782772521005e39c873b26521d5c124801707c50b2611181191cce1822156c23700060c9a13fc1351c39078e3ef8c3080171644005419b8c824df20c6ceef031e06a20b7c1a7059205bc1ad819b09da3a6c0c6889907ea0c220c6c63d0cc60634184419b834e0b240b785af033612240f183b317e23294362847283c71f5c3ea92cd249a0c8412b868906e5066e60f8c79112635a20b7c639110639d416b80050ac61ae436986cf1c16164c182816f03364abc3d7924d25724cf443c419b833609fc5b08b872686095a0cdc8790336095c2fe87ae833718f40f182ad16dd05be31c80050d9e1b4c35c816f17ae2e345bb863d0336078c1568bd082df4abc3da876b0f5e1ee417e844110f20b7c0a28171067605bc2a7861b00e2078c86d85df2605110617e8f411842066c63d4305801e0c144ee8a3b05fa0ce495743058882273c4ef830513f111066ec889313990b2631c84ed0b0e07841648e7505ae00142208e9b0b961b4c705821511c60e8c23b800f04b111de0f08fcf034611dc314816d1f210b260d382c914ca27bc502825707121ebc966924d27161f5c4bc93c502f219e4a7e888c8593069c0f48bf1194a16bc16486c508e612262c9856288e7095c3d7924d0ce21c2a220c8a31ce9109631e8a528847379c7ab842f1e8510368b69163085e3f821ddd34d0e310ed6367889c870b0fd42c68e5500b604321bcc379094e12bc90b4379a42612a4913436b8d864b8a1a3c5f70c1d0cae882916d02c2409a18dc0290c09048e091812115bd07ce0f987e70bb10bfe418853e859307a463c42bf800e0de40d3418981c2062215ec5930a6d0aa6809863b22b909a60c193b884c70daca744253a93611ca0ebc1d70b7908ee2b394568467159c2e0410d826604bc08685128427001c097420d9c6238bc38340678c86019a102c007165907d611b832682831ebc95740e9877608ec1a340678da61ac4378832b0bea0ffc3f986af0636084c496401b8d9e1bba001c007002a08dc262800325f61a7400d86ef107604cc00088c701964c9c8684019846e000c30884c5003600043598013003220ec00380668197011c6d1863d19b9019e0998763264e07f41c790aa80371acc00982370006184400c83ff25f61aac41d94e5098a00540038707114e0264466848b092213d4099807d00360d4ca32932704ca1d2200dc0070f92006c09981fd084609a484f90a921423e74856844d0165006e09981fd264e0e3c856909f215242847ce863d016500661bf82f31199000e2628015000e004c328801900060dfc453801a8007194400c80030c02131411b80130d66019c92b87310002001c099875b19ba231c85f90c3050210bc7d74067800e194400a80191b46000c30086a9098a07f403387050002032c28981330eb6337485582c92185019e00c8651098a0054003801300370934099875b28ca204200cc0030bf208dc00980190002229c796801b0bba019c417806a80cf17e417987d329d20e1414e401b846e00640008013049a229c3598707000618042fc8651098a0054003801b25be1f4c247829105020d3c12e813328ca4c9c85890af1f5e432c85f84410165006e00c8001046e3cb4001806b04fa0aec04d882f0a4d006611b8731002a131400186010ca2004c35980190cca006c1bf92df0e0e229c2c5848f21f616f4919920d244648e421482bc8037199403580070e9a231c99390d2803309f400a8003098a1d547d586590c0217e434e86ab046e001c00c82b505764b7c382837b00d6125c24c826329d20a74258834b017a033421b82810e9a137c41c81530e66031c22485c903ea42da00cc2370a0a005400184c50eaa08ac7d586010c72001c00986b30136149c08082810386123c243870706fe0aa403582ff10e61b9c422826d0e9a200c1da8839117e019c10690af2192))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec9c5836711e5062e07f891082a303fc033899901ea020c0408085111623cc488897d06ce0e2416b87c70f3625743c088630d8a1c3c2c9893b0842069c70a82ff1295019e49d80ff122226642c580f506f63b2403384f312fa25742cd86c50315019e03381510b2626642c580f506f63b240c541519332162c07a837b1d920544033818b911625f40f68e0f0ef61e0c3c0924d10561f6c385886b0bad019e36186c7131e266403f88e100ce261a0a8c58b133203d41bd8ec912fa166c9b7895c829b1634a9e88df21fe238c2e085eb1b920e3208bc1271a5d03fe1ac899881eb50042ce40ef803a0cd206ec461220102be3258ba8814b095c0d3408980460d6a000c001049a016c70f815080f309dc231405b80b6275c2608d0480b7275c1fa8d04804713ac36c808904f2008c02d805f00f21a8c11c875c80f300b404482790046016c1f3805f0db213ac35a82170b6e3d540a685b90432030c335827280b72dac72c86f700b63bc405284eb050a3d52016c34f0d6a13ac36c808904f2008c016835300f216dc1c38ef1042e4fb413a81fd0a3a09c413b82cb071e45c47f0916322da14b48a84079800e0f140fe827504ee167c057813500f102be13a8480805b008c11a808901ba02bc016824a815f03740578591011210fc44f82131ea1037601186a30db2098413b86328047008c4eb80af84f23412052c0070af5008e1a7818b00460d4c2f0862d1a21008e05280230c2602240c58f5106a60cbc27586b501de1bdc2c88eb903fa18b41db807900b2014c12d84d70ba203748b991751fb644e48a0844f015d03be275818b0a2902960c58279000213ac07786f70a321a9419780f50e2a009407f9431014903d61d682f305660aec9f0804d0e2a16ac2d285ed004a07dc16083b927024a12077c00101de09f415940ef80023cb401180891de2189427586b5116e09e41a9818b01de10fc145822c81df1b640a6811704c60d2a011c27906a6195c01184eb03162162011c0010112062c7a8827906a61b6427586b5053a146429d862d0dee334c778876f043a06ac011883f29060fa407a80ef0332568c1cd807908190a760c5827906a6022415082cb05390a8636c86b505d63bc214ec00109d61bdc240851900a603d20d5c27901121b6435a8ef105d6022477882790db2000427586b5074a03d4011821c831706ac0c5424b89d61ad4417824a835706ac13c83531d120a14116859104a90a160a6821284f3004c1a9800109d608dc13c840111d20a1470f851900aa0eea142c3530dfa16441568d1084f3000411b8f2d0112004c77885f7105e09e211cc007105e04ba10ec5ff0ad6008420440898d560224986821c845b18b46ce421d860e0c3c18883130112341410e812f0bc102261168311062608e4044803907d61a9c3a78d0484730c1c1e28311062608e46828311061e0004465423989d6275c2c8889f063508b6188830f00020db210ec00109d6026c145805b09e903d602680f500f906ae00381330a221c9a0cec869024719740914187a8262aba0b7c51b009e12220b2cdc909fe4edc28a415f817a4fc20aed0db02da3efa091cfc902da438208ac5610986223a01ac4eb296e00d429c41118246274409389b2806b044427b8035003e045472c414b83b204ca08ac75d0c021e8a07cc145082e153c8808e0b218503b62a092c880af30ec3ac8b56809303b437f837f03fa1c1402b90ff09de13c407c8553016e012207cc37f03fa1bfc38285df030e0304024405781f203b437f837f086e17ec0fe87050002397c02b85df030e073c0a586ff0df21c1408a824f28ae0dec0ce86ff0e0a1be408a805b091208dc1bf8187068a0ca4127837b054a000435a943102ba0ed41a9856b0cce09dc19d415d84ee016c097810106120984318414b82960d3202bc6ff0e0a1be408a80ed00b612241bf85fb01f2093ca2b805703fa49cc1a686ff0e0a1be408a824f28ae49cc11b942281f303b415586ff06fe10dc2fd81fd06f61c1400084ed07ca371414284b71cea3a24aac83fb1cbe0ca407c86dd00d60b4ca8c86d70cde195c0d540f98dfe1c1437c81151cea0dec08c83e506fe0aac13082770f7a05bc33586311f5606ac16a8165223103b637f86f906fe10dc2fd81fd06f61c1408a83d501da220c44685b3058e08b415a8e75053a00cc3f840ed82be057407686ff0df20dfc21b81fd06f61c1408a8553091203e40108b3082bf057437f86f906fe07f438281150bbe122446f818704aa0d348fb415d81da1bfc1bd837f0bf610dc1ea81fd0e0a08e42ef8187039a073c298837b0b8214a437f86f90e0a0dfc0c382a10182000410a81150d6a47dc15c83fb07fa0ccc1ad83b504fa1bac15a829d043a0d14253815f0b0a0b7c43c84172202408c0ae90c282bf057c2534333877e462c1a9865685431bfc37c870506fe061c0608001042a0dec08a8333054247dc15c83fb07fa0cec377887706b50cee34f86a121fe04bc080833b06a61344293433b86b6462c184c2cb06120b4c8e0849c86130c2419d453186f6497c13282b48a530fd40a58d048a4f003c04b8a3489a3271c04b8bb316723574a198c7486670ad492f828284730dfc37f81fd000208e2076c37f03fa1344076833289a31bfc1bf84370bf608b40e881fd0136134447187fa89a31bfc37c8705022a) (q (ReplayFast.packedGroup 6 0x3d9c6f38f151dc23e2caa884a50796038430e822b0e3a109c2ac82110806211424688031c2e140c129866081631c0437d82e503ba14f405842ad8c36368a03cc07904ee002421182ad0012111c15c42ad84ee00246e782ad1e790b5635986b507a2120c20542c985a605f2163c4391ef50ae62218dde855b113c2228f42854f3cf42238f7a8083010401f8eac851b0a344998dd2851b10b421d8dce84cb179425c40d384fa034a0c5c6b30d623672069c0d30d661ac46ce82d3008e3dea069c0d30d2a1a4413e82650c65034e13e80d2829f1acc35a934e81a71acc358828d0f4a0a3406986b10cca05f47c540d3906e0ab417882f5054e062c34886990d2e0ae4069814f2aaa531c885950c85731acc35882cb04f651d2156c6b30d620a3456542a7851a062c35986b10d2e0a9c16588370b460aac17a82f10ae90aae35986b115950a9e38087030df60a74aab820c853b1ad435b8132851b011c3328f8b0d66365c35987ee83171acc4c4400999a6002414e828d000e062c58b429d851a1fe414e428d853a0d646298cdf17260a9c14e82ab1536437c111828d000e299a146c28d0cea2152155c2a7002a334a153ccd9001300241ac829c801322e40048a9d054e4b3414e8ca719a62e4c507937112820fec65842a790b6002466f8b9300c2314a004c32f001222e2152d3310482218a14eccdd053a2a7445c8cd3194e004c0c5806a85434df41648fb0853b2a746698cdd000e24ac6658ca7141e0a744578cb0837b01840de41159ebe4acc08a429da7f6069a142c2750502182a085c9eb0215021e003808714d108e62ac82388063163c01884cf054d09fe91592370ad244d213cc64d082109ce3168223163e4f345cf4271808e18b4111937d179d098e28f84f884af025c6af8227844e13ea108c21d0a5d06f69d38841095e0e2c17e879d0f2e1cd41d883b328064a3c07281bd0421089e113872a849747e42e6915c8027163c0098fa8843b04d410e82d30dcd087610e8023026a3874566821d030a087401181351c3a2a9a11cc55f1a5d087610e848f0d7a04d43738e1d047235042ac8cdb0256366a11cc1350dce08e470e886e8473005410e422d800e2cd210ec1351c3a2b520f9c1f31fc9086634a86b3063d0006000941c842f0004988421380022412108c001263507ee0008ef683e7000438f41b180021c6a0d7c00111d906ae000936083330004391418d80024baa058c4bb0161062e197800882c7349451f8129068105466b78a4327f6349a095c2370125044e6ba92dd1ad5037607f8d8501ba331c08984191af5044e07f8d8501ba331c6bd864f02261f1467d411381fe36146b98d2b1af6001c5a48113178a0bf40938557281a0f749b88abe822703fc6c281631af600040038b4901fe3614369832f01ba331c4b6864f083200146958d73024e155c0f8814d0ece1f5c411817128d60ecc0f985d90baa071416184a111e223b414f877107323cd42d640ff81fe2b0c02381131a56291c2ae86da822735ec67d80dd198e25cc1fa8211104a1efa06ec0071692044c06e8d850256321c52381510dce21149668f5f069e2f120a8c0dd0c823612095c007169203746c2811304be1b94422884d109e1df4966876b0f3a291c7af81e90242047ca938e9302e20ecc3e681c505860e643e5932126ea063206ec12b1a9a03740a8416386b2321a0a8c007169234ac09384e502260d4c5e282fd0d9a0514a4b89930f6a1d9c406878f05cd03760038b490256353406e8d7306a62f143248a4681bb04ac1da83531a9a35fc20b8113178a051406e412b825635ea0a6c1271f4d04ae1ac8c870ca225846b981f1000e2d240898353178a130c67d83731a564afc2ec41139af615942b0854f1b0a35cc4558d4c81ff001c5a440f5a7b611ea043d3cd14e902163cc8d5a810704ac0b1816d1f9502060fd820280ff105420d8cbc8003000404083ad00d601fc0418085130e267c13f88450efa4b343e1836711e61bcc18780871162001c0d380f51116252c70780232abe25f44ae882508820e5408989290c7e263a043c001130e0c9c11b88b081030204000848b00021aec360808711cd02064c388b1117221143be80830102222c70a81b10232252c005893a81eb020c3be8081034e38544454087869e2442033c1330d6a4bd2000c0ff00ce000445040678002019c003889480cf019c0008999010602040f4812103521dfc9508f5f06a6226a033c86d0003019c07f8083010e02040c5897111222464000819912a100064cc81510316260c389889100ce25c407a8083010e02042c6800112ca13a42b881af103207843c181b1023205320c5c15100ce266407f8083010e222c0c5890b12ce06ac69782130efe1dec3d892a70ae615bc2b8921b12ae164c343868d0da2008c29b88d90276393a109c1510316222c041808100ce06c408c81ab1a5e25dc00589348357259c07f890b0106021c040819989ce07a40d7418b93321c4c033818b0106021c4b58e030ae615bc4a5895d0b26008c23e418b930e20643cd89990e2603d407f8083010a24441b388f306f6229c49d4151911603fc03389990106021c040815112e2246470781ed0ef606bc95384e709d215bc4a889650b2651020a8c0670106021c0c58e0f0ef64a9c71f896a80cf267c03381511116020c042818b1c1e) (ReplayFast.packedGroup 6 0x1e4040c62d055501de03c80771bae552c241808080ef0044036863927f201dc03c808181a61c0c15d86b30d6a077c35886b71ac618b43dd8dae80ef374c1e584a500f236f40698dc7091a36ac77780e70e8501b600886b300121ad435b828d099a2204712843b1b5d018e171846e80831ac435980d30e060b6c1598047159500c6008863900f20632008c011016e1acc2648d04802306ec05b8427002201e40188f7b1d6a115479e82e9059200fc0698f0f110a1ce498b8f4f078e1cf407080630d221a5c160820f00da07ec1978f7f020223bc7bb853309561fac0d589a9028e3942018c1bb016e109c0088079010201dc22a804102da00c409180e501a64c5c99480b1011e553c0c48ec081633a746ed8ea08063109c069814f0e724c5c99480311d4a3abc74e80c501c20b3c1728ebc8063109c0698031011f3c147628f01078e0b9a018c4272a9e00c476583c7253646c4472841f1da6147476e84ad011e02c4772416d80f202dc00881bb010209b403b414f81a605b44428e7c824703ec17c40e58e72109c44282ea818b109c7578ead078e4a6c8d888e5083e3ac428e8eb7095a023c10180b11d7901de21380d31e2a3aec070803f00ee1ce439d932926ea553c77080c505c23aec0698f150e06086c07280fb01e23a5c15d8e17052a0a240d18e6c81cb023454482f9033902060dd80b7084e01e406987010e061bec0408f151d76118c7ab80e1007e039428e9557015608347b3805d05a9039605b808100f2184c008846301a60cfc141870905c200bc0198181077a1fac0e78122810302040a7818a810301e400880b70c26072426a808103ba099c35980d30e0653ca040c0b70376004403c80d30e021a4437d86b10d2e14cc2f58081039e080417080e505a603840be8f188393184c41941bb8376374c6ef86910d621a5c2598de30a660b4c28f8d64837702dc6f3845500f20044213864d106637ac1368260816f01e400480b71bbe40bc6ef80d300121acc38186b10d6a0ae205bc6b30d6201e405b86570c2602dc00480d30d661ad412982c705ad02de6f382c71ef500c60698f052a9e3b3a008c03100f206ec008864d1d7500460dd8031002219346f34011837600c4008864d1ead004601f803103760ba4213861301a61a5434881c908aa3c547988633281e0384161801105c601dc05b80fb0e723e0c98b81e725363d9a0e4c031112e06ea05bc1c9016d0bae21380d30d6e01dc0b680d71cfa05ac0138e2085d3109c30980d31ef6377c7878f4f08aa00fc0708f3d00ee0f1c39c93172652107c2568f7f0c4e3b64173c20724d106ee018861300f2034c35986b50012094c0dd8f7b1bbe0b5e7878f4f085e3cf4201848d1c260ba4164c26d1db106ee004807901a61acc35a82c71b8e372c6e982c300d210ac6e78403090612346eb8dab094a011406d87e1037607246dc874b1bc50b1e00480d30d661c0c35886b5088a10e479b82b98806123415d830484a736f475784391d6903160c48ef8816f10e42558212806300c43598d04806301e406986b30e061ac406282bb091a0ae434880310cca01e40698697084e0b1c29980b704da039407082531e310b1e0698de71e2a3aec7988f831f16038401f82c3039212bc10942b98012195c21142a78f263bba130cdcf1ba636f40368dc084a7034c7808f051d4a01b476240d781a6038406b8e00831b034c14140e5884e199403c86910d621a5c22a80410a6601dc39c931701ca05f41698f4f059e3b62072cf5b1efe3d147c383c7104d03163598ac8816f19943588ddf059237aa040c0d30d661414564403180f21c0435986b10d6a12cc04080b70182030c06280310c5a266a040c07901a6094c02080811e86379c78a8ebb01c203943a585df084e01dc39d93750eae3bbc70b88f51ece0f241f087010e061bec35b8f7b0a02009c10640e581a6020478a8de700f2038412980411d2e063439f87ad01c9063603b816d054d03960698f1505ee3cc2040c07904a6010435986b10cae109c04082c70572133c07280e100ee1ce439d873f0e7a1e849ba87ad031a3aa417b8e72831b03842598eef031a0b0c17b8e831d0e37d42438e8b075639c443d851d0ace15320c6c4b30e021a5c78e8f211c0a121c79283ab0a3a075a072c6b101a61acc32b84cf00f236e46e58dd31b7a0394ab882c3037609840348dab090e375c252818c857301e402086b30d62195c21382c705ae0ae46e78db91b96374c6de8069078e09b46e0820705ee1ea49c88199217a56ac080832f150e36ca15cc0d30e061bec1e186b305723aa473983af18b90ae635986b10cae109c06987030df60f0c0b6826d1cee0ae410742d79bbe3cac74880e10ffe01da163c0d31b8e3c3c0b68e7c85730cbc41b40418082373c0258dbc8103177c04042618d6a1ac43598657084e034c38180911dde0aec3a3873d120e15546ef42538d661ac412984550cad094e03c80d31bce3c5475d8f311eae038401f80110e96080c2ef842709ba01dc246873b0eea385a008cde7007e034c78a82c30e021acc38186fb0d6a3a5c0dd8253094a3d9caa583d10906385c33e80110419094e6f380d31e2a0384163821280f309dc13086b10d221a5431980791b461994108d5692ad901e603c82610d2209dc34a805f0c660b541ee80d30d661ad402386651eae))) (q (ReplayFast.packedGroup 6 0x1cc03c8d7900f201cc03a8237158101d603c8073011e1cc467c4073948602a4090825f0aca02ac0f487cd13763a4c372819f2a4e549416188451086213418083030efa202c3b5817502ee05c4143807300ea07140d4818f0ee61ddc997875f03320a7c0d78149081e0e642d3852a8157018c64140a9800e01e45a3808f015204645a0800714d6002c0fa40a9800e290c0318b0703d201e45a3825f0aca1b94427879d108a1df40d680a90fda03fa054c179000e2bcc07f8063000e2c1c12f86e5109e1e741d983831db62b8493f8a6a811f290c03c800700c608f40478b07168e2ca40f4825f0aca1fa437280dd108a21343ef8edb0efa1dac0d68171037e0414a89818e811f01e46c085651486011c36d8d26810b504c692407980f228fc03b88ab00f202145208a310a9e105c51f863d0ca24882042c3b500ed01e60478077010a01e40548f51076a02aa054c07900ee023c00383b5015202ae1a9871301560374a198bb1177e153c20b86eb0c7a4882055c1210dde19445de8d4901f235d2054c6d106a6052a03cc077011e048403183b5190201e44b0835318e603e45c0407980c601e2042c08f00ee018c0548353010a2e042848c7300f22582042c08f0242001c09980a90ab60d4c03b81e9010a2584136827704fa194485890af216e081c05582fd177902ae19087b50f020a1c0d94085800e02a404781e902660d4c0558085176102ae2ad814d0ece04840bb807302e205d44568f35280e04fc0a1880906021e0c3d3818f0ee6066420790c28153023c0318c6d06a602145d2408f86a6001c0548007011e2cdc57081450a9e01dc38984270dde04c4367863d168502a63288b40811f001c1a98ae101ba01dc4b08063000e2c1c4df81e90716192c040c11b168500c60318031177901de0408077000e069c521806318fa0216a1980dc8103001c0d380dd00ee290c0408063010a320c17e81ed0716506c39787d50446493486f8299274d021603b8a4300c650cc63f407780ee2f02040c06300ee01ac6c0407780ee0d4c6c040798ca231fa03bcd6f000e2afc0d380dd0a92352c011815080e30044424406d8242049c5114063869e0d646c08007034e01b403181f500e201b4031801302a101c60368063008e217c3168223000e2c749be8b9c80db001c0368a6b28262aaa036c063000e011c53b82a114d5018e5de8abd008e0dfc0038b4105fa03740b1937d1f62088c08c862d0b2239346a485491ad61c5c020d25921fd00c6197806a804f1ebc966924d0fae1cdc38640118d2e1ad435886fb0e061a443808011004e0104018807108b6503c0368031002201c422d806280e30044140803108ba00440188459004e503c02087010d221c0c37d86b10d6a1a5c038806d8a72555c8478e331c4a0834a91806c80e30044018845900c7009ca0780410d621ad4196826b042100c60088063042a009c00886b30d2a1a44358803100ee01c416540778012554c0204063804e004434a86910062018c038c26b0c5d010602080d31e1e009c7bf86791ef501b630b8da28063009c00886910d6200c2031c02701a61acc35882cb1f163c5433d8f70806309bc10c4027804e0044018804104d63b647bd86950d221ac47a7863305590106140801080631ac4013803100221acc34a86b504d634e42a2808504f21992018c027002209d402680d30e060aec155402780620784031802700821ad400880710d661adc09a806d1a762d5c5e8812702ee1db4a1e40418022009c14080630d6a1a4434b8f7b0a660b62013c077008201e403b865924a2004401882750d661ad435b8135106e02040478027110238aa047c0d30e060aec1d680d30d661adc7878e130586201c53c819f14d9020600882751d6901e632c807724a20e0c008803104ea03cc004807d009a007c140826b00f211b432080d31c2e3c5475d8ee1021e395a03cc01101a61a4434c832f026a20041a5407780c601b635986910d6a1a5c299879880c719642c98063008e4caa031c0d30e060044018827501e6074416882b30d662b32018d5570061010600882811ef500c6018800900221c0438186fb053a0a04320820c806300c42c986b50cb2004438087030df60a747158047041a4cac22d85f10f1500c601886910d2e0a7429995570d621ad40e38e2a80631c0437d85ea80230044018829d2aae38a2018c68101a6371c069829d1c4205ac7874011802218e4036846300f2010403180311ec1018e06987032a96120c15d8080806301b421380411bbe034c78780791d6a00fc4428739262e3d3c018801107962354054861300c63dfa020c041002218e49fc806c808302c40c0808f00ee01e4008806d01ae010405b8eaf1bf200f405540b781ae034c38182bb0d661ad40ef86b10d6e00fc0558d630c5a1eec71240ab884e235405586130a8a246a020c079002200c4020806d084e034c7828ea5007e02ac6f485230c2639041a1825c8163023c03b8079002201b40188041084e0ddc31c80d30d661ac435a84cf091a0ef406b81b501623c14752803f0156147413240b181ae02c47578df9094a00f410988d501560b1416186130a3e3af475488ef1d6d02c601f88850e721cec3d093751dde292c704408f80ee01b4213807901a6023c241848d1d623c241538e0c811f0044036863927f201e406987030576) (q (ReplayFast.packedGroup 6 0x441b98001154500465648001800205fc31640018002011c01d80090312159411a8135000e09dc13a8077008e062409a8001007600242b2827504ee40d47be8041066201240084001810e00b401e8001008e0624197803b00121ef4234826d04fa0f3c3bc84788003011c2c8802d00ce000402d8189026a00ec020807d01e617c40818142807b00b40238189026a00ec004803d061a0a04843403d800e011c0338591091200b400080e100b6062401d804102161c5442b814e805b019c0238189043a212c3c38135065e00ec00484bf00e60f74471856508a600b4843907304da09f401f907520ee081c54581f6805b016c01e8989005900f6023803b0012062409a806700e60f7425f821d10961e1c02d856508a619843a3878d007a164400080e10906215c018884d0f2a21143e18041000e040c0fe913b0bb208a4104818e805b011c0c4806700520efc000805b00760024016856500e60854349824d0b22038424188570062238c09a86dd09960124047826d04fa195c15a86d726f24b6c02b408f833a041c0644087808e062401d802d05a501ce058804680cf011c014800100b6062401d802d0012164402080070042007400f83fd013613fc2b2816f0932125c28d80ad06ba12c407e804910c209b413e8103103e134c08385eb11663e8202bcd59043a210c00386bf2602015a000c0470312021c12d86d710ea01cc1fe83eb077e1bfc04c86f5026a00ec0048041000e023c2b28093025e4a2c03381092316206c05582bb11c60002055c27d0339000612d918b0c260acc2cb853508d20f3c23c83d70936044c0004093808e062401d802d10ea01cc1fe83eb077e021c12d808f0dfe026402d859100821e8c31b84f104fa0aec47180932316206c1914093801201046e88153039a0f5c2f78102811f011c03983fd0dfe026401d807c810f011c03983fd0dfe026437a805b007601f4023803b03120ff409a80090dba159432b80090082001c3de801100ef0324945819c80e7011c2c880071d12146c12a810c80d713b4018405b86e6011a020c04700b60d3c020405b80b6011c01d812b1545016e043806b0de6011c1f18087008e0d3c020805b05f601cc03b88c080e7011c0c4862d0446001c039836305f61b94422884d259a1e5439481990301021e1a7808e80d70d3c15b8047008202ac03580470ca6396c06f821f053501ae055806b008e010416980930446062404340ab80d6023e0238189154101ae1a78047011e0624003862d044605da023c007264e061c15f8047002a08ac332812b00121594003813321a5011e0c382bf025600242b2823700d6211440192cd008e22e4093854301560c849a2868d0606141c02583df04521e2444481b0830f061c45c408f8256023a0a7c21d109a1e54081818d00460bec16685d5029d06360818031269e06320ccc5e91431063e0d38c3106d2060c524418daaee39e40a7418b86ba00220c4c03b00810606a018b3882ef011c58f8d091e9a30da0bac53b006105c62be803082db2234018416b865e0e4c4334099813218b20b1c1cf048620a20a8c3910011053e64481e31b19052e6d494991ac905260768008828f082c10b4143850245ea094c1291c8d03762c780dc827f143c233406b843a01aa098c1c308be0022091c4250011044e0dc81b71f69042e12885f0820b03bc07f83cd0e4900460088dbe820300443b240ff802211ca07ec011090903e6008857681cf00442df40e580220d42070c0111c3503760088f6a81af004440e40d380221c1a062ce47186102de366874080ab1954231403b800e0fc42c8803b003e122201dc00701fa16441f8812f00aa00ec9ed84968163164400384888157049c15787cc8153093c1fc408f846e01aa020c08f06e60102047c06b0dbe0102042c7bd0011020626b81c3001101ae020847700d6010419380090102021411c8013155d02160038081034e2eac0cf8a2a8103011c0048559000e069c36d89d926163ec203cc58b006101060358041159101ce5e88bc70a922eca020c4c706aa002402080730c5a088c139855f03362f1a039c041098e0d540048cc900ee4b0c0398845259a1ca203bcbd1033e2962039c3d900624b0c422877d0d76221c2c884ed252a164c2bf817904922952020c71706fe131c1aa804700e62f4417e86c126fa4b4411181190fca010431640738022011c38b837f098e0d5452a827100e249642bb803100e638747d88845259a1f0c134811921fe042a039c011098e29541bf82710aee00c42c78f6b28021c5c038804716de060c25e82811cdd01b631e800880c7158400440438b1e091a018c077000e01cc004806300da010c3168223070a00c451f8b410c6a0872036c063117201b4a098ce280db290c45c806d015601dc031807301ba00240f49413010a50cc5d283f3043a074c422809127a1018e039800900ee018c03c808f010231fc32787c5151d02060408073011e01e40048077016200143698a76810302a40f48073001201dc03c92dd01ba001ca19838b010102c63278abc815326ac047c073001201dc03c808f147e001c031807700e6002496e80dd01522c1c5a181e902360e2c1a98ae08153018c03b80730012023c38980dd0b92044c63f82a5184a01c467a408f8e26193c11b8e7a80f335e4560807319f201d6262800880e7) (ReplayFast.packedGroup 6 0x1b1438785930b4205b2076c09b2441037e03b806b047d02de03580b6815b551c07240ab81ea459a01acfdd1fb6041c7eb40239f5a433406f90c0802f00040558e4d0dfa523c00b86d1004600d2055c6d103b2008e1a98023030a02aa011c023015902ae00383530155035e06b882081571c9c2c880aa81cb17ac0968098811301ac0b6808f1d360224a2e40cba072142c7e840938126459c8ba80df1fb5024e04980f902163f82049cfd701da45b2043c58d0a3617c42f5821524de0c8a025c359000100f631c8027007a1b3c00280cb009600ec682404b81ca12cc09a8639007a009c367800506ee1bbc03284d709c21bf42e2809307d6012c2758017010e04e2072c639007a009c367800501ca0d640ff40e581ca00f41ac8639007a009c36780050205039601e944101ca08540b68233027e050406f91650ad244720a0cfcd0ad23f62072c639007a009c367800509ae019409a80e521aa00cc084817a827f3f7c06f916a81cb18e401e80270d9e0014032849f09c253dc05b4087810e039209ac639007a009c367800507ee0ff426b403d807a0fec0138015015902de03b8170804f009c05b80cb026a0b2a059c54b0b360e2c059413da9660e5c26f40cb87ea0c2a013c027019600ec1fa8353173d032e01380b700da135c1fd83531799009e05b84bf019601b426b83fb07d60ff46c3806d000e2d4c1ac8d9b19261b1c1c58027255e046499987a31abe01ac04d88c8819702dc1fa80ca82570464094c06b00ee1452065c35900761b840658c5c8107020c35640cb8076340c01d863909ba11bc19785e306b20ea417e8d090cb60e2c19b8245044d02de065845707ea04ac05b803b0dc102de09a863909fa04641ac87130b1a04fc0a0863906b21c4c1ed924d016e018499e8c770b261684094929c816f1ee417e832f0c7213f470583591aba04f430a80b6827f324c1af8d9a827b051417e87b9046202dc094861b02ba4402095c0cb07ea04ac1a98135807602aa095c03b173d032e065863912c213f400286d31c16558c94b806d1abe028c0958145179a27b453d412ba202037c7e241298bbe03ec037816c823f12cc7d9400988a2002208ac4530011044e2098008821b10a4004410b88660022083c431001103f6217800881f310d400440f588720022076c44d0011037e21d800881bb111400440c9885a0022062c55b001102c62618008815f10ac00440a988960022051c54f0011027620b80088137151c00440998ace171a049c5670b8502462b3847e806315fc018408f8b0600c2044c5b10061021e0ca803080ef1624018407589e600c2039c6f10061015e057805680cf12c407a405b87a604fa025c5c51e22170a023c09d014501062c8831a807f47d429190f6805b00fc020802d1da1010630b88a4807f098c7688521244500b643e85210c32488200cc40d0011004e22e81508023118c0c5400b818a069a000c0410002004c005808900b5002e0498013011e00b436280190016011c1c4870f10c6090445c400b8002002c2c484ed008200f400980e10e32001c054801127fe05940b940198b260046000800b000e158a005c02d0062000400980410016022402d8073007a1104004801108e20322008c041002a00f2005c0410002004c047802d00ea026404981ed102601dc011805b0c56011c379837b0e32093401f4001808200040188013011e00b4005803f007a1c642c5801901c20e24023400b807e00040188587001601cc0088047061e00f400c838324fe0d940c98291079a04f416e83ff0c3d0066049800b065e021c009808f005a019c04892a1100a1edc00381a70162047c9f38321064a4d141ee868b0d12088c0258611056218e4064809b0c4618841b582c1078e07ca008c8b9005a004c0478389012600fc0008031010e02c4120812911262024431817903c2541402d86c501da1c3ca5e80088017002c0434001807a000400980410e32006401f40018082021c000800b80ee004c047802d071600f404880932542250445c400181ba011c043803f007a22e42c785670026023c01680730016037c000927f073a0e7c1e680912542201419293e704460f7400882b10926032493c941502350246016885d1dda005406440018126163c27385670026023c0bc93870122000206fc00b01260dec2c7830f09ce159c009808f07060dbc0bc938701be016c048c0910ada164c07c877f035903e69508805064a4f9c11183dd218a183a048c567102a206495088050f060c949f38e1504460f7404880112795037e01685a10f66268440a809b100a4e340a440dd8126021c0168013011e0e240c1812911710006000814a819300046d140b180021f72056c001154902ae0008d06813700040be409980024d92049c00114c1023e0008ca0810f00046a1407780022f6203ac0011b2101ce000899a80cf00044cb405b8002359202bc0011759011e0008c40805b00046d44013800201040168d91000200fc0098d9c805b00040238c4100ae1724016404780021bcc020803f01ba3644530805b065e001c0238d9c80b700041a78bd88017000408c800b0fb9015e000835514c20004020837f01f236446888d9d069e011e0008bd9034e045403a404180022b4a01fc0011a2100f60008d9c805b00046c8803114c2001c0f581a680230fb41a34001808e)))) (q (q (ReplayFast.packedGroup 6 0x3a60d085ea81c7364c0c1838b178d02e690f8569225902be00880170b5100b60c2802c815312449144037815e00dc0548107201502be80691e301ea47ba01bd00f01f24792010c0af004203dc01b801301721e7a057c007015e07da016c2570386077c01691a6815f02bc0a59420816302c417640af815e214405f802101ee004401b80eb04761252057c02101ee0a04009403383f602bc0a89002805f068445e4021804205540da4021806603a401b802f0042050456440338296062c01080070066038c202808509ae04bc0e740e381e200bc01980e281e3062c4289099002e021424180bb017e07d400881370b8a02dc01e803302aa056486a80cb04fe03d419540e981d203c40b58085031607d405d803302a606040139098830302140c580b9004f009c0ce416b81e2062c00b8371045e4262078c15501e1054607e91cc81e302ec0fa814b01e2005c0198159000e22ec191413789a606e2078d099026203c405d80bd0302017c00381f5006600840cb813702a2003a06ec16b03ba2e8a057c0af01ba3ffa0fdcffd238e03d48e44035806a02a407c916883f316542d08d9283eb03ec05f81f5002e001c05d816f039202640fbc8bb025107d607d80f30172426409841f3832a06a205cc14b045e02e2074c195009e51ba071c14b01d102ae7ed80ab22e5012e02580e2827b012c09e416b809605aa0f6c04b0da907ae025881a83d3012ca3e4001915200020f3c04b1529078e0258c5c83c3012c54941d5809607520efc04b05bd0776025839283b3012c30641038096040a0e9c04b0bf501be025806e839f13f4000400f8096003a0e6d48f0001072629f8000838f012c21b41c58096271a0e1c04b10f106fe02587208377012c78f41b98b960002002c005000106de4b08000836b012ca5941b3a5ba00020d8d453000106be0258e8c835b4dc400041ab8ea600020d4c6ef00010696376800083431c4c000419f8dd200020cdc6d3000106663688000832b1b3c0004193809632520c7c04b171106360258c768313012c63641878096316a0c2c04b0745060e0258c888303012c1d0417f80960ea20bec04b03f105ee0258b8482ef012c548417380962e32011c023216a05dc00090cb0caa0a040b98fac808b0114545402384fa09ec01141778cfe4332011c465004505ce07a90c080af015c513417180ae27420b7c04b03f9058e0258c9280c703140318d2e82830c54149836481a3033c05f80d1096605020abc639007a0212099c0a300c63552036c04b0bf6074404c405782ae055402b806d009634bc636883d175501b60aa8baf00ae34bc0ab86490459015e025800102aa055c3898057175e001c59a81330caa001434e806d0bce2acc4f680711a1104ce0038b35175e012c28e8c6d297e0d82036c2fd06723d7a02bc007034e000402580570caa001434e8c6d286601b40aa8285174d01b60aa86771731015e00381a700960554003813302ae31b4a1980a3024201b402b809d218501b6003813300362ea404e806d218d006e00087130035057638886730bad055e000815706a62eaa0abc04b18da055c69d94330409055e0258c6d02ae001c59394331a41055e025800118da07a46a2838b28663c6c08d87d50952493432193a712c21964697841d00c60036058800c82ab0d4c00040c9834a418406481a10f5505460d2906101fa3e4a0a7c6550001052e328800081730dc405c4149842a03dc21e4117822e069a0a0c5db016d038e1bd80e281af01e4047405f80be035c80580dd23c9035e05780fd201d017e8f0900901ea477a02ac00106b2038a00ec0111c1651fc28a401180021bf42c8858d003a1bbc34f801100aa0104550405580021bf400e86ef0d3e00442c88055010a1064550405580021bf400e86ef0d3e164434e828500222a8200ec0010caa0004328801c809f192c000401d896a00742c6859109ae016200ec50d003a013a008c01d0022013e00085110b1a005c1ac81fd009e1954328828101ae0c8a027c0010b1a0d4c2888591002e013c10a800106b207f42f181570645013e02784650109013e6ea82750cd10046289851712fe01540278059002237543344059850204c202ac349009e191413d827d0021013e13a827700210106000841909ad0076000801d07ee145c0278054803b13fc2c68021003a007c02080590a2e013c0a0405989fe1634010801d003e010426b84ff00be0164322805304fa02120a1c6eb0001050602e808081af00042c886f7080e43e40aa80070da60cf406b40919862069c51985bb1aa9009600083590b1a1c4c012837b070201242e585eb02ca024409f80e5015a076c0a08259076a0d4c0a18448828300940488001070216341ac80490b9600f438985eb02ca04fc07281db015a0dec0a080050c960d4c12c82df02871b540519101260a408a0a0c00103b61bac0ce413f80d6023c9ff84e112fd024600080250702163438980490bd602260b281410111009600087130b1a0d640128e9b026201ac92c88530281009600083590b1a1c4c003813f048e387c1f7875100e602440028141004a181c21b85fb02c504fe0008359000e04fc00281430c960d4c251414380020014389858d06b2093407f8129028217ec15187d105de02620a0c0010e26172c8fb80e4827f0004389858d0d3e1a6c126846a826b) (q (ReplayFast.packedGroup 6 0x2842ed813d0262019408f805f24a600b40fc80a3021d00b60b7818d02a2031c099838b176500ae0088013000e22ec0a5802d09e2016c0158496805b050c02780070026004400284ff0de6052c0804027800e004c027814b0022050c00286f300d613fc0804021805a3a6c03582810026009c00b801100020094023802f03d601b400b8e9b00d609f40aa801d04ee09b40a5803314b2008451a4033800e069c00b8155003a09dc136827d029600dc01981e0806f2ecc0108a80806750cc566402f802e3a6c035827d0502013c0198155003a0044000812d01ca03343368675010500b600980270232001c008800500020124014812d01d2136c2c9807102ca04fc00b81550296001c0d38ab5014613a42bc8a78804f005c0038011028600143798001017a02ec05f802f013201ac74d80490209008605185a1021d004e00b814b0502004c0128ac88027005c0aa801d050205bc191400b88ea0102002c155000a002c2e4816e8017002c009802d002e002c00285c9004e22d40948e0b030a021c12c80df004100b60058017000a172401388b50252382c00081ab030a06340ef8d5f04b207c406f826b22ba455430d913e804f002c0028185002e00740138317001e0962013c00b002700ec06e400f8022000422d8457296a06a2005c0050b92000400b8011001606a434f81950a2a382c007808504d654dc05e80bf0ec219b4016400f8002002c0d4819500221a7c28980050b92061400b803f007a003c0ef81ed01d9003e12591f48017005c00285c9030a002c0078013116a0c5c0138017003a08541914027801e061400b8e0b05020962009c011000a17240c2801700d604a41408037007e05b405b959d0271003e00b800f0252382c1408026801f0a04002801703be026c2ca85c9116a45e400790cf02ce40ca007c005002e077c04d8e0b050244440b090328017004400285c9030a005c289806b050222d402f81df01361654819920901fa487a002c017000a07540058029002601cc7059563001e009e0ef804f038607b405193070139003e00281d5001600a400980170b1a03a400081a90d3e065474d84ff03da00f48b6809f001e035483f81a3225d004e00281d5001600a40008017029e06a40e7869f1c163a6c01e84570339002e00281d50b1a0004005806f0a261a7c0a781a8801700140ea8001001606a40e7869f00923a6a005c00502960712002c185002600e4005858d015e001407d80270a3617cc2c240278092009a01cc013030a00e40058073004e558c01e8053202647d407a91e8807300a4005c0170016063400380908027005c005803b002600e40148cee80730044000806f0a261a7c02c81a8802706140a780110002005c0d4869f0a2a144c705805d007a115c154400b830a000400b800b002600e400880871c16146c28a84550361021e01d80171dfe025a01cc039001500fe25994f72b3a075a01cc0170026061400e8865012d004e0c28013007200f401f805300e700040434053802e11540c28e0b2ac6096201fc017039e47a4705803e8073061400088df1d361a7c0d4814f004f558c02f40138bbe02bc04b400b830a002c013800580e6073c00980050091009e0058185002e02bc013806f012e00dc3b085f2804f004400b851300d622d404b400b917200a40c28319004e002c01c8d930b4204d48f9915b10b64b340b480a48073005c7558096801700a40b6812902f204640054029800254f2013c017116a164c18c8d930d8a1c3c42d92cd02560292010c2590a9609ec2e74001800200ec03d8d048033040c05a400b862e002a000c6fd034200040268149000209d413d86ff009a0aec1ab826b002e055400e81a50342004c2f98053017a02fc0da87610042072c3358197005a009c00c950f052e0a3a013c6ff0dfa00a424a80a706f900660d280010be600841ab80530396001c37e846a800300640d08027000202ac0d28103012500660138001015606940d0819f28de00e408180188073068437e84d7113e00a400b806529ee06941fe803d090600e432380b70212032a013c01702aa007405581a5010a009c0c54001834a00049a4409d813a028c811407f85fa216c42e8863259a1ec43ce83212a86394a039c14f050200da037c16f000b017400885150d3e053c002405d80ba115c079806f00fe05b40e8817c80bb012401d83e700f6053c7c2803b00ba066c35081bf01f6005c00381810cca01bc72f81c7117607ac12e82210059017600281e8809301241fd927d000e074c151807f010a01cc0a180fe8093060493e8049010a050c003805d015201cc08040a9809201fe00b816f00da0722024c0b924fa005c287805d1cbe00440c080fb091a120c01e81bf00de035c06587c1028606940698049038e07ac0e9827d01ce19b4136807f0152028c55a407f86f2044c03f8d5e8173001c287801108d502a605c810f028215a488491d3235642048f680a901b61f3a0a0d125226e44a489183c120c9043e8c8911123ae47cc842810f235d02e605c9210819709fc06580f5028106060278180832f06549764181832a06a4055c1a102dd00d601a80aa82d701c453c4159807a118a0a8c18d03761fda0a0d215244a15a4897413786f606ba088c14d0fae041e41180f9a8d61a0471b40f19752049c57140eb874e04441c581d9034d) (ReplayFast.packedGroup 5 0x46008801782aa2ee2008c545029a208c3eb80f91b25003e002815502e5002e03a81cd0dfa004a002c001001600140c482fd281a0f740f381ad0325002e0008005031215140628557031a06dc0c18187098a05da002d2af0f5e4b343dc87d7000a003c00280110a8a155c6c981a1036e002a008c005255e1ebc3dc92cd0fae003c0008d44801f394c1c581c0800b4abc96687d70f5e49341128001000a003c95792cd0fae1ed43ca8d21036e03e4697400f80024abc3d787b9028a394c18e8a2e800b4abc3da878f259a1f5c3ca87af249a3cfc00880050342003a008d2af0f5e49343da87950f1e22fc17e940d282e138c1ee87b9065e06640db81a90dfa004400985930f0a36340d68ac6802706643b4803080230664729884102760af2007c225001733cc6ae80031575001607c82251aa90006000801303e6003c010800b0052007474d8215002e00140038013039e03bc01280431591003e010800b002e0014003858d011203a2002c021001600a4009801d1d36085443884d50b1a01ec00b81cf09fe000409680e9000a001c0b2812f011e02b40c88ac880170044007800b003e09ec00c401f803a558c07b821520f6136200cc00b001e09d402680050002006402a864501c10066005800f04ea0134010801f004644e48a6916720da09ac00c4023801e008408586832295007e005800f04ea01340088021002645d48b69151227a41c408691630be609ac05e9147078219b48bf4019a2820b0410380452b0d0046007800b004200740098017017e033c028807d0be654dc0268611003e0a2c0ba815321aa032426b80b10246008c887815b22e9003e005801304f6003c03d80210cca0062005c017000e002c00e801109fe145445a93b70022009c005801d0026144c0428157005a032a013c01308ca009c000801303521a840cd803b00f600142f181371591009e00e80110a2a00ec00581090bc64352005c013004e02dc005846307ce019c232400b804e02dc03b801d0056002c289802d89060104a13400b803a004c28c800b09c100ae0098084804f004c01380d1010a004c23240278042004c00b80270ec217140ed802b005a11940ac819c805b004c26c8084805700140108013007601940258092804f01dc00080050de6034a010c01d0022144c28a806f0091007600980010361004e0a7800702aa004c06180c1011a022c008800502fe0dd4077858080270a0400380050de6004c010801d028603fc040401d804e00840b782810022001400080e1005600741198055006900760008011000a03840a58017004e004c010804f02aa007413b826d04fa0a04098806502be))) (q (ReplayFast.packedGroup 4 0x164c0c684e30025002e0028d9e8013053c0d380c50002001469d8001031200140aa8ba7071601fc03040058296000e00381550002000c1d38001001e069c0018127031204740928121000a002c0db800d02b6059c0f2816903de007c17e807f274e1b1c72992b9102e06f432f84af0f621fd43ec83b10cf219ec0048115002a01a429283c7028e1a3a00ac001144100360008003034e049c0c4800f000a002c0db811b07661f643d8801b0002049c0c480f10ba6357a005c001022e018c00640058002003c0d38003024e062400b8117256e07c43ea87db023649343ca93c302ba164c2cc800b000a357c00a8aa8802f000400781a70006049c0c481b3003e01fc41c93a6801f00040758003800622e2002c00103122e9c0598d188007000c0028155031d000e00280170032000c002815514f9000e0d0801d001e0014001802100e205545cd402182aa2da404a89d280070084002815503423cd45d0858f000603845b74021800a055400fc00102e100760db8017000a00660aa8bc8802f00140008155002e155c0b840178002055400b87d7029a05c200bc00102aa05c4008c14d020d003e0008005002206dc0078155175e2f2c2ab811080230004002801102aa2eba008c00f000a004400b81551746068479a8a8100e22dda00bc005002d) (q (ReplayFast.packedGroup 2 0x6001800d001200040028ce680130014006800b0cb600240d381e3000a05540a688c3173d0036000800500ae069c005865b001200140d2800d02aa05343eb885b00224cc477693a716de05ac071400d800200140aa818902f6049ca4b80d900f200040c4812702aa1ebc3da924d0f1e4cf479f9417117e) (ReplayFast.packedGroup 1 0xe0014001804f001200040d38a5302aa2f34a19800a801300040b1804f0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38835 : (runProg 6 (evenMask 217) (s38835,get4 s38835 0) p38835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s38835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z6834,(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R Z4986 u78 78),(R Z7800 u99 99),(R Z809 u76 76)⟩,⟨Z1758,(R Z5531 u127 127),Z1758,Z1758⟩,⟨Z2589,Z6058,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4082 u78 78),(R Z7023 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5221 u22 22) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1923 u117 117),Z5627,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6316,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z387,Z4422,(R (R Z7274 u99 99) u108 108),Z387⟩,⟨(R u57 Z1244 57),Z5340,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R (R Z5737 u38 38) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z6502,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,(R Z4670 u127 127),Z7500,Z606⟩,⟨(R u126 Z1544 126),Z5435,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2345,(R (R Z5833 u53 53) u117 117),Z2345,Z2345⟩,⟨Z3456,(R Z6700 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3758,(R Z6864 u99 99),(R u65 Z22 65)⟩,⟨Z859,(R Z5012 u78 78),(R (R Z7828 u99 99) u108 108),Z859⟩,⟨Z1789,(R Z5558 u127 127),Z1789,Z1789⟩,⟨Z2634,Z6126,Z2634,Z2634⟩⟩,⟨⟨Z296,(R Z4203 u22 22),Z7069,Z296⟩,⟨Z1104,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1104,Z1104⟩,⟨(R u7 Z1986 7),(R (R Z5648 u53 53) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6354,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4486,Z7305,(R u12 Z452 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5369 u38 38) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5760 u127 127),Z2196,Z2196⟩,⟨Z3320,(R Z6574 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R (R Z4720 u53 53) u117 117) u127 127),Z7611,Z653⟩,⟨Z1600,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1600,Z1600⟩,⟨Z2413,(R (R Z5862 u50 50) u127 127),Z2413,Z2413⟩,⟨Z3522,Z6735,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z6886,(R u1 Z39 1)⟩,⟨Z909,(R Z5031 u78 78),Z909,Z909⟩,⟨Z1831,(R (R Z5582 u53 53) u117 117),Z1831,Z1831⟩,⟨(R u56 Z2683 56),Z6190,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4278,(R Z7153 u99 99),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5290 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2036 56),(R Z5679 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),Z6402,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4550 u38 38) u127 127),Z7418,(R u12 Z499 12)⟩,⟨(R u92 Z1373 92),(R Z5391 u50 50),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2244,(R Z5782 u127 127),Z2244,Z2244⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4945 u78 78),(R Z7683 u108 108),(R u7 Z719 7)⟩,⟨(R u92 Z1651 92),(R (R Z5484 u53 53) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2450 u127 127),Z5978,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3589,Z6758,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z6925 u99 99),Z88⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z5052 u53 53) u78 78) u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1867 u99 99),(R Z5606 u38 38),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2842,Z6252,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4355 u53 53) u117 117),Z7200,(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5319,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),(R Z5707 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6442,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4614,(R Z7464 u108 108),(R u12 Z551 12)⟩,⟨Z1464,Z5418,Z1464,Z1464⟩,⟨(R u12 Z2260 12),Z5809,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3427,(R Z6658 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4967 u78 78),(R Z7772 u108 108),Z758⟩,⟨(R Z1734 u38 38),(R Z5510 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2490,(R Z6016 u108 108),Z2490,Z2490⟩,⟨Z3632,Z6791,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z6848,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4994 u78 78),(R Z7812 u108 108),(R u1 Z817 1)⟩,⟨Z1762,(R Z5540 u38 38),Z1762,Z1762⟩,⟨(R Z2607 u118 118),(R Z6074 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4105 u53 53) u78 78) u117 117),Z7037,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u22 22),(R Z5227 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1957,(R Z5632 u50 50),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6324 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4441,(R Z7279 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5345,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5742 u38 38) u50 50) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z6510,Z3231,Z3231⟩⟩,⟨⟨Z618,(R (R (R Z4680 u50 50) u53 53) u117 117),Z7545,Z618⟩,⟨Z1557,(R (R Z5439 u53 53) u117 117),Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z6708,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R Z6868 u99 99),(R u65 Z26 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5016 u78 78),(R Z7837 u108 108),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1819,(R (R Z5562 u53 53) u117 117),Z1819,Z1819⟩,⟨Z2652,Z6150,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R Z4218 u22 22),Z7077,(R u7 Z304 7)⟩,⟨Z1110,(R Z5268 u22 22),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5661 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6366,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R (R Z4499 u53 53) u117 117),(R Z7349 u108 108),Z459⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨Z2207,Z5766,Z2207,Z2207⟩,⟨Z3325,Z6584,Z3325,Z3325⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4925 u22 22) u78 78),(R Z7617 u99 99),(R Z673 u30 30)⟩,⟨(R Z1604 u127 127),Z5468,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2423,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2423,Z2423⟩,⟨Z3547,(R Z6741 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z6890,(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z5036 u50 50) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1835,Z5588,Z1835,Z1835⟩,⟨Z2700,(R Z6206 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4299 u53 53) u117 117),(R Z7159 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z5687 u50 50),Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4570,(R Z7430 u108 108),Z519⟩,⟨Z1387,(R Z5396 u127 127),Z1387,Z1387⟩,⟨Z2248,(R Z5790 u50 50),Z2248,Z2248⟩,⟨Z3376,(R Z6632 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4950 u78 78),(R Z7708 u108 108),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5490 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3596,Z6762,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,Z6938,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5197 u22 22) u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),Z6276,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4390,(R Z7220 u99 99),(R u7 Z344 7)⟩,⟨Z1182,(R Z5326 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u92 Z3104 92),Z6452,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u12 Z559 12),Z4624,(R (R Z7470 u99 99) u108 108),(R u12 Z559 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5422,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5816 u127 127),Z2310,Z2310⟩,⟨Z3434,Z6668,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z770 12),(R Z4972 u78 78),(R Z7780 u99 99),(R u12 Z770 12)⟩,⟨Z1741,Z5514,Z1741,Z1741⟩,⟨(R Z2502 u108 108),Z6024,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3644,Z6801,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z6853,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z5000 u78 78),(R (R Z7819 u99 99) u108 108),(R u1 Z827 1)⟩,⟨Z1768,Z5544,Z1768,Z1768⟩,⟨(R Z2612 u118 118),Z6084,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z247,(R (R Z4119 u78 78) u127 127),(R Z7049 u108 108),Z247⟩,⟨Z1051,(R Z5240 u22 22),Z1051,Z1051⟩,⟨Z1968,(R Z5637 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z6334 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4455 u53 53) u117 117),(R Z7287 u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R (R (R Z5748 u38 38) u53 53) u117 117),Z2180,Z2180⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6520 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z637,(R (R Z4696 u53 53) u117 117),(R Z7561 u108 108),Z637⟩,⟨Z1564,(R Z5448 u50 50),Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R (R Z5848 u53 53) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,Z6714,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z6876,(R u65 Z30 65)⟩,⟨Z897,(R Z5021 u78 78),(R Z7844 u108 108),Z897⟩,⟨Z1823,(R (R Z5568 u53 53) u117 117),Z1823,Z1823⟩,⟨(R Z2662 u99 99),Z6164,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4239 u22 22) u53 53) u117 117),(R Z7103 u108 108),(R u7 Z315 7)⟩,⟨Z1119,(R Z5275 u22 22),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R (R Z5668 u53 53) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6378,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4518 u38 38),(R Z7384 u108 108),(R (R Z488 u76 76) u78 78)⟩,⟨Z1355,(R (R Z5378 u53 53) u117 117),Z1355,Z1355⟩,⟨Z2228,Z5772,Z2228,Z2228⟩,⟨Z3335,Z6594,Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4935 u22 22) u78 78),(R Z7628 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5473,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z5960,Z2429,Z2429⟩,⟨Z3564,Z6745,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z6895,(R u65 Z64 65)⟩,⟨Z943,(R (R Z5041 u78 78) u127 127),Z943,Z943⟩,⟨Z1843,(R Z5592 u50 50),Z1843,Z1843⟩,⟨(R u84 Z2707 84),(R Z6218 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4312 u127 127),(R Z7168 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5305 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2069,(R Z5693 u50 50),Z2069,Z2069⟩,⟨(R u121 Z3047 121),(R Z6424 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4587 u127 127),Z7442,(R Z540 u76 76)⟩,⟨(R u92 Z1427 92),(R Z5402 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u12 Z2252 12),(R (R Z5798 u53 53) u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R (R Z6640 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R Z4956 u78 78),(R Z7717 u99 99),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R Z5498 u50 50) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6000,Z2472,Z2472⟩,⟨Z3611,Z6777,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,(R Z4058 u78 78),Z6944,Z141⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5206 u22 22),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5616 u127 127),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6292,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4406 u53 53) u117 117),(R Z7258 u99 99),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),Z5330,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6472,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4647 u127 127),Z7477,(R (R u12 Z569 12) u28 28)⟩,⟨Z1497,Z5426,Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),Z5821,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z6682,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4978 u78 78) u127 127),Z7788,(R u12 Z777 12)⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨(R Z2506 u108 108),Z6032,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3651,(R Z6811 u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z6859 u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5006 u38 38) u50 50) u78 78),(R (R Z7823 u99 99) u108 108),(R u65 Z847 65)⟩,⟨Z1779,Z5551,Z1779,Z1779⟩,⟨Z2620,Z6100,Z2620,Z2620⟩⟩,⟨⟨Z289,(R Z4194 u22 22),(R Z7061 u99 99),Z289⟩,⟨(R Z1073 u117 117),(R Z5248 u22 22),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1976 u118 118),(R (R Z5642 u50 50) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),Z6344,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R Z4467 u127 127),Z7292,Z440⟩,⟨Z1288,(R (R Z5359 u53 53) u117 117),Z1288,Z1288⟩,⟨Z2187,(R Z5755 u50 50),Z2187,Z2187⟩,⟨(R (R Z3315 u120 120) u127 127),Z6530,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4715 u53 53) u117 117),(R Z7601 u108 108),(R Z647 u78 78)⟩,⟨Z1579,(R Z5454 u38 38),Z1579,Z1579⟩,⟨Z2404,(R Z5855 u50 50),Z2404,Z2404⟩,⟨Z3506,Z6731,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z6881,(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R Z5027 u78 78),(R Z7850 u108 108),(R u84 Z905 84)⟩,⟨Z1827,(R Z5575 u50 50),Z1827,Z1827⟩,⟨Z2666,Z6176,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),Z4254,(R Z7141 u108 108),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5281 u22 22) u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),Z5673,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6392,Z3018,Z3018⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4534 u38 38),Z7406,(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1364 u28 28),(R Z5384 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5777 u50 50),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3351,(R Z6604 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4940 u78 78),Z7632,(R u7 Z710 7)⟩,⟨(R u92 Z1638 92),(R Z5480 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2438,Z5970,Z2438,Z2438⟩,⟨Z3572,Z6753,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z6899,(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5046 u50 50) u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1860,(R Z5598 u38 38),Z1860,Z1860⟩,⟨Z2825,Z6232,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4343,Z7193,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5313,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,(R (R Z5698 u53 53) u117 117),Z2078,Z2078⟩,⟨(R u121 Z3060 121),(R Z6434 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R Z4598 u50 50),(R Z7457 u108 108),Z545⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5408 u53 53) u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2256,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2256,Z2256⟩,⟨Z3390,(R Z6648 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4962 u53 53) u78 78) u117 117),(R Z7728 u108 108),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5504 u53 53) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6008,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3616,Z6787,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4070 u78 78),(R Z7005 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z1012 84),(R (R Z5216 u22 22) u50 50),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1919,Z5623,Z1919,Z1919⟩,⟨(R u56 Z2885 56),Z6300,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4415,Z7264,(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),Z5335,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),(R Z5730 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z6486,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z4654,(R Z7483 u108 108),Z599⟩,⟨(R u126 Z1533 126),Z5431,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2334,(R Z5826 u50 50),Z2334,Z2334⟩,⟨Z3449,(R Z6692 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4982 u78 78),Z7794,(R (R Z805 u76 76) u78 78)⟩,⟨Z1754,Z5524,Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6817,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z6835 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4987 u53 53) u78 78) u117 117),(R Z7801 u99 99),(R (R Z810 u76 76) u78 78)⟩,⟨Z1759,(R Z5532 u38 38),Z1759,Z1759⟩,⟨Z2590,Z6060,Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4084 u78 78),(R Z7027 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5222 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,(R (R Z5628 u53 53) u117 117),Z1951,Z1951⟩,⟨(R u56 Z2897 56),Z6318,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4426 u38 38),(R Z7275 u99 99),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z5341 u38 38),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5738 u38 38) u50 50),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6504,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R Z4671 u127 127),Z7521,Z609⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2346,(R (R (R Z5834 u53 53) u117 117) u127 127),Z2346,Z2346⟩,⟨Z3458,Z6702,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z6865 u99 99) u108 108),(R u65 Z23 65)⟩,⟨Z864,(R Z5013 u78 78),(R (R Z7829 u99 99) u108 108),Z864⟩,⟨Z1790,Z5559,Z1790,Z1790⟩,⟨Z2635,Z6128,Z2635,Z2635⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4210 u22 22) u38 38),Z7073,(R Z297 u78 78)⟩,⟨Z1105,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6356,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4490 u50 50),(R Z7316 u108 108),(R u12 Z453 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5371 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨Z3321,(R Z6576 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4730 u127 127),(R Z7613 u99 99),Z654⟩,⟨(R Z1601 u127 127),(R (R Z5463 u38 38) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2415,(R (R Z5864 u53 53) u117 117),Z2415,Z2415⟩,⟨Z3524,Z6737,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z6887,(R u1 Z40 1)⟩,⟨Z915,(R (R (R Z5032 u53 53) u78 78) u117 117),Z915,Z915⟩,⟨Z1832,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1832,Z1832⟩,⟨Z2694,Z6192,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),(R Z4290 u50 50),(R (R Z7154 u99 99) u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5291 u22 22) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),Z5680,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3029 57),Z6404,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4554,(R Z7419 u108 108),(R u12 Z500 12)⟩,⟨(R u92 Z1375 92),Z5392,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2245,(R (R Z5784 u53 53) u117 117),Z2245,Z2245⟩,⟨Z3372,Z6622,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4946 u50 50) u78 78),(R Z7701 u108 108),(R u7 Z720 7)⟩,⟨Z1656,Z5486,Z1656,Z1656⟩,⟨(R Z2451 u127 127),Z5980,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,Z6759,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,Z6926,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5607 u38 38) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2851 u53 53),Z6260,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),Z4362,Z7201,(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5322,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5709 u38 38),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6444,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4618 u127 127),Z7466,(R u12 Z553 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5419,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2261 12),(R Z5810 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3428,(R Z6660 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4968 u38 38) u78 78),(R Z7777 u99 99),(R u12 Z759 12)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5511,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2495,Z6018,Z2495,Z2495⟩,⟨Z3633,Z6792,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R Z6849 u99 99),(R u1 Z10 1)⟩,⟨(R u1 Z821 1),(R Z4995 u78 78),(R Z7813 u108 108),(R u1 Z821 1)⟩,⟨Z1763,(R (R Z5541 u38 38) u127 127),Z1763,Z1763⟩,⟨(R Z2608 u118 118),(R Z6076 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4107 u53 53) u78 78) u117 117),Z7038,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5231 u22 22) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1961,Z5633,Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z6326,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R Z7283 u108 108),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5346 u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6512,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4686 u50 50),(R Z7547 u99 99),Z620⟩,⟨Z1560,Z5441,Z1560,Z1560⟩,⟨(R u126 Z2382 126),(R Z5841 u50 50),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z6710,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,Z6872,(R u65 Z27 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z5017 u53 53) u78 78) u117 117),(R Z7838 u108 108),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1820,Z5564,Z1820,Z1820⟩,⟨Z2657,(R Z6154 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),(R Z4220 u22 22),(R Z7078 u108 108),(R u7 Z305 7)⟩,⟨Z1113,(R Z5269 u22 22),Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z5663,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6368,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z476,(R (R Z4500 u53 53) u117 117),(R Z7366 u108 108),Z476⟩,⟨(R u92 Z1326 92),Z5375,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2210,(R Z5767 u127 127),Z2210,Z2210⟩,⟨Z3326,(R Z6586 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4929 u22 22) u78 78),(R Z7619 u108 108),(R Z674 u46 46)⟩,⟨(R Z1605 u127 127),(R (R Z5469 u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2425,Z5954,Z2425,Z2425⟩,⟨Z3548,Z6742,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,Z6892,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z5037 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R u84 Z2701 84),(R Z6208 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R Z7163 u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5301 u22 22) u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R (R Z5689 u53 53) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R (R Z4575 u53 53) u117 117),(R Z7437 u99 99),Z531⟩,⟨Z1393,(R Z5397 u50 50),Z1393,Z1393⟩,⟨(R u12 Z2249 12),(R (R Z5792 u53 53) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,(R Z6634 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4951 u78 78) u127 127),(R Z7713 u99 99),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5493 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z5994,Z2459,Z2459⟩,⟨Z3608,Z6763,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3971 u127 127),(R Z6939 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5200 u22 22),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1882,(R Z5611 u50 50),Z1882,Z1882⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6284,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4400 u50 50),(R Z7223 u108 108),(R u71 Z361 71)⟩,⟨(R u56 Z1191 56),Z5327,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2112 121),(R Z5715 u38 38),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u92 Z3106 92),Z6460,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4635 u53 53) u117 117),(R Z7471 u99 99),(R u12 Z561 12)⟩,⟨Z1487,Z5423,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5817 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,Z6672,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4973 u50 50) u78 78),(R Z7781 u99 99),(R u12 Z771 12)⟩,⟨Z1743,(R Z5515 u50 50),Z1743,Z1743⟩,⟨(R Z2503 u108 108),Z6026,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3645,(R Z6802 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z6854,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z5001 u78 78) u127 127),(R Z7820 u99 99),(R u65 Z840 65)⟩,⟨Z1770,(R Z5545 u50 50),Z1770,Z1770⟩,⟨Z2613,(R Z6086 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4120 u78 78) u127 127),Z7050,(R Z268 u22 22)⟩,⟨Z1054,(R (R Z5241 u22 22) u50 50),Z1054,Z1054⟩,⟨(R Z1971 u118 118),(R Z5638 u50 50),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2950 121),(R Z6336 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4456 u53 53) u117 117),(R Z7288 u108 108),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5351 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3302 126),Z6524,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z641,Z4702,(R Z7563 u108 108),Z641⟩,⟨Z1566,(R (R Z5450 u53 53) u117 117),Z1566,Z1566⟩,⟨Z2401,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3501,Z6715,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R Z6878 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z5022 u78 78),(R Z7845 u108 108),(R u84 Z901 84)⟩,⟨Z1824,Z5570,Z1824,Z1824⟩,⟨(R Z2663 u99 99),Z6166,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7114 u108 108),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R (R Z5276 u22 22) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),Z5670,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6380,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4526 u38 38),(R Z7388 u108 108),(R (R Z489 u76 76) u78 78)⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5773 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3337,Z6596,Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4937 u78 78),(R Z7629 u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5475 u50 50),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5962,Z2431,Z2431⟩,⟨Z3566,Z6746,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z6896,(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R Z5042 u50 50) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1844,(R (R Z5594 u53 53) u117 117),Z1844,Z1844⟩,⟨(R u84 Z2708 84),(R Z6220 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4322,(R Z7169 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R (R (R Z5694 u50 50) u53 53) u117 117),Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z6426,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4590,Z7443,(R Z541 u76 76)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5403 u50 50),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2253,Z5800,Z2253,Z2253⟩,⟨Z3385,(R Z6642 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4957 u78 78),(R Z7719 u108 108),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R Z5499 u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6002 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,Z6784,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4060 u78 78),(R Z6955 u108 108),(R u12 Z156 12)⟩,⟨(R u84 Z1008 84),(R Z5208 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),Z5617,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6294,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4407 u53 53) u117 117),(R Z7261 u108 108),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5332,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),(R (R Z5724 u38 38) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6476,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4648 u127 127),(R Z7479 u108 108),(R (R u12 Z570 12) u28 28)⟩,⟨Z1498,(R (R Z5427 u53 53) u117 117),Z1498,Z1498⟩,⟨(R Z2321 u61 61),(R Z5822 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z6684,Z3445,Z3445⟩⟩,⟨⟨Z778,(R Z4979 u78 78),(R Z7791 u108 108),Z778⟩,⟨Z1750,(R Z5520 u127 127),Z1750,Z1750⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3656,Z6813,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z6860,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),(R Z7824 u99 99),(R u65 Z849 65)⟩,⟨Z1782,Z5552,Z1782,Z1782⟩,⟨Z2623,Z6104,Z2623,Z2623⟩⟩,⟨⟨Z292,(R Z4195 u22 22),(R Z7064 u108 108),Z292⟩,⟨(R Z1074 u117 117),(R (R Z5252 u22 22) u50 50),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R (R Z5643 u53 53) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6348,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z441 12),(R Z4470 u38 38),Z7299,(R u12 Z441 12)⟩,⟨Z1296,Z5361,Z1296,Z1296⟩,⟨(R Z2188 u108 108),Z5756,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4716 u53 53) u117 117),Z7603,(R Z649 u78 78)⟩,⟨Z1580,(R Z5455 u38 38),Z1580,Z1580⟩,⟨Z2407,(R (R Z5856 u50 50) u127 127),Z2407,Z2407⟩,⟨Z3517,Z6732,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z6883,Z35⟩,⟨(R u84 Z906 84),(R (R Z5028 u78 78) u127 127),(R Z7851 u108 108),(R u84 Z906 84)⟩,⟨Z1828,(R (R Z5576 u50 50) u127 127),Z1828,Z1828⟩,⟨(R u56 Z2671 56),Z6180,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4266,Z7142,(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R Z5284 u22 22) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5674 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6394,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z7407 u108 108),Z493⟩,⟨(R Z1365 u28 28),(R (R Z5386 u53 53) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5778 u50 50) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3352,Z6612,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4941 u38 38) u78 78),(R Z7663 u108 108),(R u7 Z713 7)⟩,⟨Z1640,Z5481,Z1640,Z1640⟩,⟨Z2440,Z5972,Z2440,Z2440⟩,⟨Z3574,Z6755,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z6900,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5047 u53 53) u78 78) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1863,(R Z5601 u38 38),Z1863,Z1863⟩,⟨(R u56 Z2830 56),Z6236,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4346 u50 50),(R Z7195 u99 99),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5315,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),(R Z5701 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3069 u127 127),(R Z6436 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z547 12),Z4602,Z7458,(R u12 Z547 12)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R Z5413 u53 53) u117 117),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u12 Z2257 12),(R Z5805 u50 50),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3422,(R Z6650 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R Z4964 u78 78),(R Z7729 u108 108),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),(R (R (R Z5505 u53 53) u117 117) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2482,Z6010,Z2482,Z2482⟩,⟨Z3618,Z6788,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4072 u78 78),(R Z7012 u108 108),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5217 u22 22),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1920 u117 117),(R Z5624 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2888 56),Z6304,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4417 u127 127),(R Z7265 u99 99),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5336 u53 53) u117 117),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z5731 u38 38) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z6488,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z602,(R (R Z4658 u53 53) u117 117),(R Z7484 u108 108),Z602⟩,⟨(R u126 Z1535 126),(R Z5432 u38 38),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R (R Z5827 u50 50) u127 127),Z2336,Z2336⟩,⟨Z3451,(R Z6694 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4983 u78 78),Z7796,(R (R Z806 u76 76) u78 78)⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z6825 u108 108),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z6837,(R u1 Z5 1)⟩,⟨Z811,(R Z4989 u78 78),(R Z7808 u108 108),Z811⟩,⟨Z1760,(R Z5535 u38 38),Z1760,Z1760⟩,⟨Z2596,Z6066,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4086 u78 78),(R Z7031 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5223 u22 22),Z1023,Z1023⟩,⟨Z1952,Z5630,Z1952,Z1952⟩,⟨(R (R u56 Z2903 56) u64 64),Z6320,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R Z7276 u99 99),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5342,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z6506 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z612,(R Z4674 u50 50),Z7538,Z612⟩,⟨Z1554,(R Z5437 u50 50),Z1554,Z1554⟩,⟨Z2347,(R Z5837 u127 127),Z2347,Z2347⟩,⟨Z3469,Z6704,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3760,(R Z6866 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5014 u78 78),(R Z7830 u99 99),(R (R Z885 u20 20) u22 22)⟩,⟨Z1791,(R Z5560 u50 50),Z1791,Z1791⟩,⟨Z2643,(R Z6142 u99 99),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z302 7),(R Z4214 u22 22),Z7074,(R u7 Z302 7)⟩,⟨Z1107,(R (R Z5266 u22 22) u38 38),Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z5652 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6358,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4494,(R Z7328 u108 108),(R u12 Z454 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5372 u38 38) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z5762 u50 50),Z2200,Z2200⟩,⟨Z3322,Z6578,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z4923 u22 22) u78 78),(R (R Z7614 u99 99) u108 108),Z657⟩,⟨(R Z1602 u127 127),Z5465,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2417,(R (R (R Z5865 u53 53) u117 117) u127 127),Z2417,Z2417⟩,⟨Z3545,Z6739,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z6888,(R u1 Z41 1)⟩,⟨Z917,(R Z5034 u78 78),Z917,Z917⟩,⟨Z1833,(R Z5586 u127 127),Z1833,Z1833⟩,⟨Z2695,Z6200,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),Z4294,(R Z7155 u99 99),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5292 u22 22) u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2049 56),Z5682,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3030 57),Z6406,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4562,Z7420,(R u12 Z503 12)⟩,⟨(R u92 Z1377 92),(R (R Z5393 u53 53) u117 117),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u12 Z2246 12),(R (R (R Z5785 u53 53) u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z6626,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4947 u78 78),Z7704,(R u7 Z722 7)⟩,⟨Z1659,(R Z5487 u127 127),Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z5984,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3593,(R Z6760 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R Z6928 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5056 u78 78) u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5608,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6268 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4366 u127 127),(R Z7211 u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5323 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5710 u38 38),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6446,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4619 u127 127),(R Z7468 u99 99),(R u12 Z555 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5420 u38 38),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),(R (R Z5812 u53 53) u117 117),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z764 12),(R Z4969 u78 78),(R (R Z7778 u99 99) u108 108),(R u12 Z764 12)⟩,⟨Z1739,Z5512,Z1739,Z1739⟩,⟨Z2500,Z6020,Z2500,Z2500⟩,⟨Z3635,Z6798,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,Z6851,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4996 u50 50) u78 78),(R Z7814 u108 108),(R u1 Z823 1)⟩,⟨Z1764,Z5542,Z1764,Z1764⟩,⟨Z2610,Z6078,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4114 u78 78),Z7044,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5234 u22 22) u127 127),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1963,(R (R Z5634 u53 53) u117 117),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6328,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4444,Z7284,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5347,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2167,(R Z5745 u38 38),Z2167,Z2167⟩,⟨(R (R Z3233 u61 61) u64 64),Z6516,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4690 u50 50) u127 127),(R (R Z7548 u99 99) u108 108),Z621⟩,⟨Z1562,(R Z5442 u127 127),Z1562,Z1562⟩,⟨(R u126 Z2386 126),(R (R Z5842 u50 50) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6712,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R Z6874 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R Z5019 u78 78),(R Z7839 u108 108),(R u84 Z891 84)⟩,⟨Z1821,(R Z5565 u127 127),Z1821,Z1821⟩,⟨(R Z2660 u99 99),Z6160,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4224 u22 22),Z7080,(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5271 u22 22) u50 50),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5665,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6370,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,Z4506,(R (R Z7379 u99 99) u108 108),Z486⟩,⟨Z1339,(R Z5376 u50 50),Z1339,Z1339⟩,⟨Z2212,(R Z5768 u50 50),Z2212,Z2212⟩,⟨Z3327,(R Z6588 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4930 u22 22) u78 78),(R Z7623 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨Z2427,Z5956,Z2427,Z2427⟩,⟨Z3550,Z6743,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z6893,(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5038 u53 53) u78 78) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,Z5590,Z1837,Z1837⟩,⟨(R u84 Z2702 84),Z6212,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4310 u127 127),Z7165,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z5691,Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z6420,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4582,Z7439,Z535⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5399 u53 53) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2250,(R Z5795 u127 127),Z2250,Z2250⟩,⟨Z3380,(R Z6636 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4952 u78 78),(R (R Z7714 u99 99) u108 108),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R Z5494 u50 50),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2461,Z5996,Z2461,Z2461⟩,⟨Z3609,Z6764,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4055 u22 22) u78 78),Z6941,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5202 u22 22) u50 50),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1893 u38 38),(R (R Z5613 u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6286,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4402,Z7224,(R u71 Z362 71)⟩,⟨(R u56 Z1202 56),Z5328,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2115 121),(R (R Z5716 u38 38) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u92 Z3115 92),Z6464,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4645 u127 127),(R Z7472 u99 99),(R u12 Z564 12)⟩,⟨Z1495,Z5424,Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),Z5818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3439,(R Z6676 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z774,(R (R (R Z4975 u53 53) u78 78) u117 117),(R Z7783 u108 108),Z774⟩,⟨Z1744,Z5516,Z1744,Z1744⟩,⟨Z2504,Z6028,Z2504,Z2504⟩,⟨Z3647,Z6805,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z6856 u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z5002 u38 38) u78 78),(R Z7821 u99 99),(R u65 Z843 65)⟩,⟨Z1771,Z5549,Z1771,Z1771⟩,⟨Z2617,Z6092,Z2617,Z2617⟩⟩,⟨⟨(R Z269 u38 38),(R Z4191 u22 22),Z7059,(R Z269 u38 38)⟩,⟨Z1070,(R (R (R Z5243 u22 22) u53 53) u117 117),Z1070,Z1070⟩,⟨(R Z1974 u118 118),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),Z6340,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R Z7289 u108 108),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5357 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),(R (R Z5752 u38 38) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3303 126),Z6526,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4704,Z7587,Z644⟩,⟨Z1574,Z5452,Z1574,Z1574⟩,⟨Z2402,(R Z5852 u127 127),Z2402,Z2402⟩,⟨Z3503,Z6716,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z6879 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R (R Z5023 u50 50) u78 78),Z7848,(R u84 Z902 84)⟩,⟨Z1825,(R Z5571 u127 127),Z1825,Z1825⟩,⟨(R Z2664 u99 99),Z6168,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4246 u22 22),Z7123,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R Z5279 u22 22) u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5671 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6386 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4527 u38 38),(R Z7393 u108 108),(R Z490 u76 76)⟩,⟨Z1361,(R Z5381 u127 127),Z1361,Z1361⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5774 u50 50),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3339,Z6600,Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4938 u78 78),Z7630,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2432,Z5964,Z2432,Z2432⟩,⟨Z3569,Z6748,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z6897 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1856,Z5596,Z1856,Z1856⟩,⟨(R u84 Z2712 84),Z6224,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z334,(R Z4326 u38 38),(R Z7181 u99 99),Z334⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2074,(R Z5696 u50 50),Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6428,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4594,(R Z7454 u99 99),(R Z543 u76 76)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2254,(R Z5801 u127 127),Z2254,Z2254⟩,⟨Z3386,(R Z6644 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4958 u78 78),(R Z7723 u108 108),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6004 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3614,Z6785,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4064 u78 78),(R Z6967 u108 108),(R u12 Z159 12)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5211 u22 22) u38 38),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1898,(R Z5619 u50 50),Z1898,Z1898⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6296,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4408 u53 53) u117 117),Z7262,(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5333,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),(R (R Z5726 u38 38) u50 50),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3195 126),(R Z6480 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4650 u50 50),Z7481,(R (R u12 Z571 12) u28 28)⟩,⟨Z1499,Z5429,Z1499,Z1499⟩,⟨Z2325,(R Z5823 u50 50),Z2325,Z2325⟩,⟨Z3446,Z6688,Z3446,Z3446⟩⟩,⟨⟨Z782,(R (R Z4980 u38 38) u78 78),(R Z7792 u108 108),Z782⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6042,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3660,(R Z6814 u108 108),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z6861,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5010 u38 38) u78 78),(R Z7825 u99 99),(R u65 Z854 65)⟩,⟨Z1787,(R Z5553 u50 50),Z1787,Z1787⟩,⟨Z2632,Z6108,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u78 78),(R Z4196 u22 22),Z7066,(R Z294 u78 78)⟩,⟨(R Z1075 u117 117),(R (R (R Z5254 u22 22) u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6350,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4474,(R Z7300 u99 99),(R u12 Z443 12)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5365 u38 38),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2189,(R (R Z5757 u53 53) u117 117),Z2189,Z2189⟩,⟨Z3318,Z6570,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4718 u53 53) u117 117) u127 127),Z7604,(R Z650 u78 78)⟩,⟨Z1590,(R Z5456 u38 38),Z1590,Z1590⟩,⟨Z2409,(R (R (R Z5858 u50 50) u53 53) u117 117),Z2409,Z2409⟩,⟨Z3519,Z6733,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,Z6884,(R u1 Z36 1)⟩,⟨Z907,(R Z5029 u78 78),Z7852,Z907⟩,⟨Z1829,(R (R Z5577 u53 53) u117 117),Z1829,Z1829⟩,⟨(R u56 Z2672 56),Z6184,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4274,(R Z7145 u99 99),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5286 u22 22) u50 50),Z1129,Z1129⟩,⟨(R Z2024 u99 99),(R (R Z5676 u53 53) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3020 57),Z6398,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4540 u38 38) u53 53) u117 117),Z7409,(R u12 Z496 12)⟩,⟨(R u92 Z1370 92),Z5388,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2241 u99 99),(R (R Z5779 u53 53) u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,(R Z6614 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4942 u78 78),(R (R Z7669 u99 99) u108 108),(R u7 Z714 7)⟩,⟨(R u92 Z1644 92),(R Z5482 u50 50),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2448 u127 127),Z5974,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3575,Z6756,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z6913 u108 108),(R u65 Z70 65)⟩,⟨Z969,(R Z5049 u78 78),Z969,Z969⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5602 u38 38) u50 50),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 Z2833 56),Z6244,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4350,(R Z7198 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5316 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R (R Z5703 u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,Z6438,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4607 u53 53) u117 117),Z7459,(R u12 Z548 12)⟩,⟨Z1447,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1447,Z1447⟩,⟨(R u12 Z2258 12),(R (R Z5806 u50 50) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3424,(R Z6652 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4965 u78 78) u127 127),Z7732,(R u71 Z751 71)⟩,⟨Z1712,(R Z5508 u127 127),Z1712,Z1712⟩,⟨Z2488,Z6012,Z2488,Z2488⟩,⟨Z3619,(R Z6789 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4074 u78 78),(R (R Z7018 u99 99) u108 108),(R Z189 u76 76)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1921 u117 117),Z5625,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6306,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4418 u127 127),(R Z7268 u108 108),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R (R (R Z5734 u38 38) u53 53) u117 117),Z2131,Z2131⟩,⟨(R u126 Z3202 126),Z6492,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z603,(R (R Z4659 u53 53) u117 117),(R Z7485 u108 108),Z603⟩,⟨(R u126 Z1539 126),Z5433,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2342,(R (R Z5828 u53 53) u117 117),Z2342,Z2342⟩,⟨Z3452,(R Z6696 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4984 u78 78),(R Z7798 u99 99),(R (R Z807 u76 76) u78 78)⟩,⟨Z1756,(R Z5526 u50 50),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z6831,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z6838,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4990 u78 78) u127 127),Z7810,(R u1 Z814 1)⟩,⟨Z1761,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1761,Z1761⟩,⟨Z2602,Z6068,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4098 u50 50) u78 78),(R Z7032 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1034,(R (R Z5224 u22 22) u38 38),Z1034,Z1034⟩,⟨Z1954,(R Z5631 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z6322 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4437,(R Z7277 u99 99),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u58 58),(R (R Z5741 u38 38) u50 50),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6508 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z615,(R (R (R Z4679 u50 50) u53 53) u117 117),(R Z7542 u108 108),Z615⟩,⟨Z1556,Z5438,Z1556,Z1556⟩,⟨(R u126 Z2377 126),(R Z5838 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z6706,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,(R Z6867 u99 99),(R u65 Z25 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R (R Z5015 u50 50) u78 78),(R Z7831 u99 99),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2646,Z6148,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z303 7),(R Z4216 u22 22),(R Z7075 u99 99),(R u7 Z303 7)⟩,⟨Z1108,(R (R (R Z5267 u22 22) u38 38) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6360,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4498 u53 53) u117 117),(R Z7339 u108 108),(R u12 Z456 12)⟩,⟨(R u92 Z1317 92),Z5373,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2204,(R (R Z5764 u53 53) u117 117),Z2204,Z2204⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨Z663,(R (R Z4924 u22 22) u78 78),(R Z7615 u99 99),Z663⟩,⟨(R Z1603 u127 127),(R Z5467 u50 50),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2418,(R Z5868 u127 127),Z2418,Z2418⟩,⟨Z3546,Z6740,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z6889,(R u1 Z42 1)⟩,⟨Z935,(R (R Z5035 u78 78) u127 127),Z935,Z935⟩,⟨Z1834,(R Z5587 u38 38),Z1834,Z1834⟩,⟨(R u84 Z2696 84),Z6204,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4297 u53 53) u117 117),(R Z7156 u99 99),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),(R Z5686 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z512,(R Z4566 u50 50),Z7421,Z512⟩,⟨Z1384,Z5395,Z1384,Z1384⟩,⟨Z2247,(R Z5788 u127 127),Z2247,Z2247⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4948 u53 53) u78 78) u117 117),(R Z7705 u99 99),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5488 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u127 127),Z5986,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3595,Z6761,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3939,Z6930,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5196 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1870 u108 108),Z5609,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6272,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4367 u127 127),Z7218,(R u7 Z343 7)⟩,⟨Z1177,Z5325,Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5711 u38 38) u50 50),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6448,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4623,(R Z7469 u99 99),(R u12 Z557 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5421,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,(R (R (R Z5813 u53 53) u117 117) u127 127),Z2295,Z2295⟩,⟨Z3433,Z6666,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z769 12),(R Z4971 u78 78),(R Z7779 u99 99),(R u12 Z769 12)⟩,⟨Z1740,Z5513,Z1740,Z1740⟩,⟨(R Z2501 u108 108),Z6022,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3642,(R Z6799 u99 99),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R Z6852 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4998 u53 53) u78 78) u117 117),Z7817,(R u1 Z825 1)⟩,⟨Z1767,Z5543,Z1767,Z1767⟩,⟨(R Z2611 u118 118),Z6080,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4118 u78 78) u127 127),(R Z7046 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5236 u22 22) u38 38),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,Z5636,Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6332,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4446 u50 50),Z7285,(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5348 u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R (R Z5746 u38 38) u127 127),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6518 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4695 u53 53) u117 117),(R Z7557 u108 108),Z625⟩,⟨Z1563,Z5446,Z1563,Z1563⟩,⟨(R u126 Z2388 126),(R (R Z5843 u53 53) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z6875,(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z5020 u78 78) u127 127),(R Z7843 u108 108),(R u84 Z894 84)⟩,⟨Z1822,(R Z5566 u50 50),Z1822,Z1822⟩,⟨Z2661,Z6162,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),(R Z4228 u22 22),(R Z7091 u108 108),(R u7 Z314 7)⟩,⟨Z1116,(R (R (R Z5273 u22 22) u53 53) u117 117),Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R Z5666 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6374 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4510 u127 127),(R Z7381 u99 99),(R (R Z487 u76 76) u78 78)⟩,⟨Z1341,Z5377,Z1341,Z1341⟩,⟨Z2213,(R (R Z5770 u53 53) u117 117),Z2213,Z2213⟩,⟨Z3333,Z6592,Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R Z7627 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,(R Z5472 u127 127),Z1614,Z1614⟩,⟨Z2428,Z5958,Z2428,Z2428⟩,⟨Z3563,(R Z6744 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z6894 u99 99),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z5040 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,Z5591,Z1838,Z1838⟩,⟨Z2706,Z6216,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),(R Z4311 u127 127),(R Z7167 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z5692 u127 127),Z2067,Z2067⟩,⟨(R u121 Z3046 121),(R Z6422 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,(R Z4586 u127 127),(R Z7440 u108 108),Z538⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5401,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u12 Z2251 12),(R Z5796 u50 50),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R (R Z6638 u99 99) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4953 u78 78),(R Z7715 u99 99),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3610,(R Z6775 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4056 u22 22) u78 78),(R Z6942 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1006 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5615,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6288,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4405 u53 53) u117 117),(R Z7244 u108 108),(R u71 Z363 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5329 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2117 121),(R Z5718 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u108 108),(R Z6468 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4646 u127 127),(R Z7475 u108 108),(R (R u12 Z567 12) u28 28)⟩,⟨Z1496,(R Z5425 u50 50),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5819 u53 53) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z6680,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z775 12),(R Z4977 u78 78),(R Z7787 u108 108),(R u12 Z775 12)⟩,⟨Z1746,(R (R Z5517 u53 53) u117 117),Z1746,Z1746⟩,⟨(R Z2505 u108 108),Z6030,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3649,Z6810,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z6858,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5005 u38 38) u78 78),(R Z7822 u99 99),(R u65 Z845 65)⟩,⟨Z1773,(R Z5550 u127 127),Z1773,Z1773⟩,⟨Z2619,Z6094,Z2619,Z2619⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4192 u22 22),Z7060,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1072 u117 117),(R Z5245 u22 22),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R Z5641 u50 50),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),Z6342,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4466 u127 127),Z7290,Z436⟩,⟨(R u121 Z1280 121),Z5358,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),Z5754,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3306 126),Z6528,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4713 u53 53) u117 117),(R Z7598 u99 99),(R Z646 u78 78)⟩,⟨Z1578,(R Z5453 u127 127),Z1578,Z1578⟩,⟨Z2403,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2403,Z2403⟩,⟨Z3505,(R Z6727 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z6880 u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5025 u53 53) u78 78) u117 117),(R Z7849 u108 108),(R u84 Z903 84)⟩,⟨Z1826,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1826,Z1826⟩,⟨(R Z2665 u99 99),Z6172,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4248 u22 22),(R Z7124 u108 108),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z5280 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),Z5672,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6390,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4530 u38 38) u50 50),(R Z7394 u108 108),(R Z491 u78 78)⟩,⟨(R Z1363 u28 28),Z5382,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u108 108),(R (R (R Z5775 u50 50) u53 53) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,(R Z6602 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4939 u78 78),Z7631,(R u7 Z707 7)⟩,⟨(R u92 Z1637 92),(R (R Z5477 u53 53) u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2434,Z5968,Z2434,Z2434⟩,⟨Z3570,Z6749,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z6898,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R Z5045 u50 50) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1857,(R Z5597 u127 127),Z1857,Z1857⟩,⟨(R Z2713 u120 120),Z6226,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R Z7184 u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5312 u22 22) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u120 120),(R (R Z5697 u50 50) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3059 121),Z6432,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4595,Z7456,(R Z544 u76 76)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5407 u50 50) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u12 Z2255 12),(R Z5802 u50 50),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,(R Z6646 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4961 u78 78),(R Z7727 u108 108),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5502 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6006,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3615,(R Z6786 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4065 u78 78),(R Z6988 u108 108),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5214 u22 22),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1902,(R (R Z5621 u53 53) u117 117),Z1902,Z1902⟩,⟨(R u56 Z2884 56),Z6298,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4413,Z7263,(R u71 Z367 71)⟩,⟨Z1222,(R Z5334 u50 50),Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6484,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4651 u50 50),Z7482,(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 Z1530 126),(R Z5430 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,(R (R (R Z5824 u50 50) u53 53) u117 117),Z2332,Z2332⟩,⟨Z3447,(R Z6690 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z794,(R Z4981 u78 78),(R Z7793 u108 108),Z794⟩,⟨Z1753,Z5523,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6044,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z6815,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z6862,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5011 u38 38) u78 78) u127 127),(R (R Z7827 u99 99) u108 108),(R u65 Z856 65)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨Z2633,Z6124,Z2633,Z2633⟩⟩,⟨⟨(R Z295 u78 78),(R Z4200 u22 22),Z7068,(R Z295 u78 78)⟩,⟨Z1103,(R Z5256 u22 22),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5646 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,Z4478,(R Z7303 u108 108),Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5367 u38 38) u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩,⟨⟨Z651,(R (R (R Z4719 u53 53) u117 117) u127 127),(R Z7608 u108 108),Z651⟩,⟨Z1591,(R (R Z5458 u38 38) u50 50),Z1591,Z1591⟩,⟨Z2412,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z2412,Z2412⟩,⟨Z3521,Z6734,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,Z6885,(R u1 Z38 1)⟩,⟨Z908,(R (R Z5030 u50 50) u78 78),Z908,Z908⟩,⟨Z1830,(R Z5580 u127 127),Z1830,Z1830⟩,⟨Z2674,Z6188,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z4276,(R Z7148 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6400,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4546 u38 38),Z7414,(R u12 Z497 12)⟩,⟨(R u92 Z1372 92),Z5390,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨Z3357,(R Z6616 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4944 u78 78),(R Z7674 u108 108),(R u7 Z716 7)⟩,⟨(R u92 Z1649 92),Z5483,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2449,Z5976,Z2449,Z2449⟩,⟨Z3579,(R Z6757 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,Z6924,(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R Z5050 u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5604 u38 38) u53 53) u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u56 Z2834 56),Z6248,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4354 u53 53) u117 117),Z7199,(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5317,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),(R (R (R Z5704 u53 53) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3079,Z6440,Z3079,Z3079⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4608 u53 53) u117 117),(R Z7461 u99 99),(R u12 Z550 12)⟩,⟨Z1461,(R Z5417 u127 127),Z1461,Z1461⟩,⟨Z2259,(R (R Z5807 u53 53) u117 117),Z2259,Z2259⟩,⟨Z3425,Z6656,Z3425,Z3425⟩⟩,⟨⟨Z754,(R Z4966 u78 78),(R Z7769 u99 99),Z754⟩,⟨Z1714,Z5509,Z1714,Z1714⟩,⟨Z2489,(R Z6014 u108 108),Z2489,Z2489⟩,⟨Z3620,Z6790,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,(R Z4081 u78 78),(R Z7020 u99 99),Z194⟩,⟨(R u84 Z1015 84),(R Z5220 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1922 u117 117),(R Z5626 u50 50),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6308,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z386,(R Z4420 u127 127),(R Z7273 u99 99),Z386⟩,⟨(R u57 Z1242 57),(R Z5339 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5736 u38 38),Z2136,Z2136⟩,⟨(R u126 Z3203 126),Z6500,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z605,Z4666,Z7488,Z605⟩,⟨(R u126 Z1541 126),Z5434,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,(R Z5831 u127 127),Z2344,Z2344⟩,⟨Z3454,(R Z6698 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4985 u50 50) u78 78),(R (R Z7799 u99 99) u108 108),(R Z808 u78 78)⟩,⟨Z1757,Z5530,Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6056,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R Z6832 u99 99),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38835 ok38835)
