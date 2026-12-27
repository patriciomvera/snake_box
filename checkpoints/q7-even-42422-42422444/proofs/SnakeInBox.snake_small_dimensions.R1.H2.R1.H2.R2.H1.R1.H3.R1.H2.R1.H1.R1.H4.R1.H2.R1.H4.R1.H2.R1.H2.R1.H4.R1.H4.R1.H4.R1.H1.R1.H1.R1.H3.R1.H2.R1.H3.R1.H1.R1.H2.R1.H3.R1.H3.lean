import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100062269456395) (lf 57349) (lf 57349)) (node (lf 102266125508770) (lf 7084387493895012302902) (lf 102266125508770) (lf 102266125508770)) (node (lf 114362699776136) (lf 1117015860944126048) (lf 114362699776136) (lf 114362699776136)) (node (lf 2040053) (lf 7010510422517748121612) (lf 2040053) (lf 2040053))) (node (node (lf 112161729912964) (lf 7527082313574408159256) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 8486367067296275890234) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1130500273425743892) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 108861718052886) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429659287) (lf 9371981900930087698456) (lf 14429659287) (lf 14429659287)) (node (lf 105015911276715) (lf 9371909865326282195008) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 16845684774) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 7674755355251759988778) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 7084369478396991160372) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1008918473831350348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 138002266128458) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440993))) (node (node (node (lf 106663500726404) (lf 105560230330379) (lf 106663500726404) (lf 106663500726404)) (node (lf 103915460059277) (lf 8265006136212335362102) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1103466580228128776) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 114358605185036) (lf 16712130775) (lf 16712130775))) (node (node (lf 663569) (lf 837753100285984792) (lf 663569) (lf 663569)) (node (lf 30239992635415) (lf 954865382295502906) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 1130507970141470742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3383707) (lf 104463939911706) (lf 3383707) (lf 3383707))) (node (node (lf 828746454143238280) (lf 7084387488397454164012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244535) (lf 9371981922920320254016) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587351) (lf 138001058758704) (lf 17114587351) (lf 17114587351)) (node (lf 3440955) (lf 909823888732012592) (lf 3440955) (lf 3440955))) (node (node (lf 12148056227) (lf 8043645206227906461748) (lf 12148056227) (lf 12148056227)) (node (lf 954873085387358340) (lf 981901274113589332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 1144031961552699403) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 9371900852629469298742) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 1103492968507588616) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153058410315284664) (lf 828759098391920660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 9150485864056349065240) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9371954898024021098554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1130512368456482842) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227927) (lf 101166076461092) (lf 3227927) (lf 3227927))) (node (node (lf 221205) (lf 7527172396562072010796) (lf 221205) (lf 221205)) (node (lf 140200551866551) (lf 8265105225299742343240) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024067) (lf 2056376) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 111063023288394) (lf 3227973) (lf 3227973))) (node (node (lf 15503515811) (lf 7896125296833490157620) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520195) (lf 9150566962934502342742) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503516619794991923246) (lf 7453277314084833198088) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3187075))) (node (node (node (lf 9740205143286557491204) (lf 6641602569237720039448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 1035927976699265078) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1103478675124649996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 7674755343157132083220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 963853889852588056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614280857) (lf 8486403099391829803072) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245001371) (lf 1130512369127571492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 12349390886) (lf 3195173) (lf 3195173))) (node (node (lf 794641) (lf 8265105209906579554348) (lf 794641) (lf 794641)) (node (lf 4765294659) (lf 1035937872572366920) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 13154189380) (lf 3490133) (lf 3490133))) (node (node (lf 101166211170440) (lf 8265123228703135580212) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 1008926170412744794) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 7674737322161552801800) (lf 2023669) (lf 2023669)) (lf 837764092583575563)))) (node (node (node (node (lf 286727) (lf 981886979388424203) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 7896044233139708969014) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1117019159478976612) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523817079) (lf 7010555458514021908492) (lf 8523817079) (lf 8523817079))) (node (node (lf 139271) (lf 8486313005409049673752) (lf 139271) (lf 139271)) (node (lf 169328347856916) (lf 7822320309438543102010) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134467) (lf 1130514567077117972) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 7453223280784909303834) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429905047) (lf 7527082324569524437036) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 981890278997311552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 1103478677137915946) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 8781559999676346351658) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 819754094939258932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904130) (lf 1117004865827799116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500755045) (lf 138002668781648) (lf 66527500755045) (lf 66527500755045)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 109958276907015) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123812) (lf 9150449851752004452406) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448837) (lf 1130494775062216712) (lf 5436448837) (lf 5436448837)) (node (lf 17114783927) (lf 7453178241490100633620) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 7527136356769936703512) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8265105217603160948794) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653250196) (lf 1130517865746268182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293449) (lf 111061009776666) (lf 3293449) (lf 3293449))) (node (node (lf 101165338640520) (lf 8486340038001930223660) (lf 101165338640520) (lf 101165338640520)) (node (lf 69823216705583) (lf 7896125307828606435400) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556818512) (lf 1130514568956166192) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162431) (lf 104465953521726) (lf 3162431) (lf 3162431))) (node (node (lf 12148056197) (lf 864790091615698996) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 9150593983432754987092) (lf 47833655337027) (lf 47833655337027)) (node (lf 876589) (lf 7453160220494521352200) (lf 876589) (lf 876589)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 123152013983751) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 963870382929657910) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1130525561388253192) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 882806691967041556) (lf 2056379) (lf 2056379))) (node (node (lf 5704458261) (lf 8265060162915189489688) (lf 5704458261) (lf 5704458261)) (node (lf 101717107974297) (lf 1144016568390025274) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 16845586458) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408153) (lf 7453367401470543560740) (lf 3408153) (lf 3408153))) (node (node (lf 156132396138508) (lf 900814490588217388) (lf 156132396138508) (lf 156132396138508)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 7047258211) (lf 138004682702958) (lf 7047258211) (lf 7047258211)) (node (lf 3457353) (lf 130854232637544) (lf 3457353) (lf 3457353))) (node (node (lf 12416508069) (lf 918833287144243252) (lf 12416508069) (lf 12416508069)) (node (lf 126457260597442) (lf 9150593984532266614870) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040730801) (lf 12349145096) (lf 16040730801) (lf 16040730801)) (lf 3383707))) (node (node (node (lf 13490004101) (lf 7527046284777389129752) (lf 13490004101) (lf 13490004101)) (node (lf 3557187603) (lf 1035927976967716918) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 1130512367516958732) (lf 14027432137) (lf 14027432137)) (node (lf 141304358953199) (lf 114359142055956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 954862087250813060) (lf 981868288764755992) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9150449853405433594008) (lf 7822338327135587500096) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9224371956933029609626) (lf 16443015204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 104464745218086) (lf 3211559) (lf 3211559))) (node (node (lf 6510092305) (lf 981879283478380588) (lf 6510092305) (lf 6510092305)) (node (lf 5570617411) (lf 954875277900152908) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 1130525565414785092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 8781650087062056714310) (lf 3424599) (lf 3424599))) (node (node (lf 32438747504683) (lf 9371927873127721943092) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532526851584983048) (lf 1117012562409193562) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2007219) (lf 8191264170624869285896) (lf 2007219) (lf 2007219)) (lf 94565113888779)))) (node (node (node (node (lf 548899) (lf 1144016568389681163) (lf 548899) (lf 548899)) (node (lf 3020251149) (lf 8486340043499488362550) (lf 3020251149) (lf 3020251149)) (node (lf 99740291233317385855918090) (lf 1144050653250650212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800679) (lf 101164465848332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 7084369463003828371480) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 900822187169611834) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 137998642249748) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 828755800259641370) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 810742498040643628) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 8486511185782886891584) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 1130511270018580522) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522869) (lf 101166881767472) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 7379535397975390371892) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 1144026463994724428) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621353597059760200) (lf 2007144) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 116554944118791) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 900819988146356278) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 1130500272620437512) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372063017957162926262) (lf 828752501322055700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10134659219) (lf 864774698050256920) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8265123232001670463546) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 1130534358420930582) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 10335617050) (lf 3244301) (lf 3244301))) (node (node (lf 6107127827) (lf 7527136367765052981292) (lf 6107127827) (lf 6107127827)) (node (lf 11732696719620923899950) (lf 9371864833728054919240) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153045214564942032) (lf 1130525564072607792) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 909835988728627270) (lf 3350935) (lf 3350935))) (node (node (lf 56628540137507) (lf 8043681235024925491252) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 1117009263874310228) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 73735) (lf 126450683117579) (lf 73735) (lf 73735)) (node (lf 1369121227842879504) (lf 8486484158687564480566) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 1130485979237498892) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 999900282278887444) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190675) (lf 7896161310237346398232) (lf 99516071190675) (lf 99516071190675)) (node (lf 136902151184567) (lf 1144016568390074426) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1130494776941264932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 8191291207615796346916) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 918828888695078956) (lf 1564823) (lf 1564823)) (node (lf 141300197695665) (lf 8486511190180933402696) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1130514569895690302) (lf 7047258181) (lf 7047258181)) (node (lf 3293515) (lf 108864402407486) (lf 3293515) (lf 3293515))) (node (node (lf 12416508041) (lf 954862083760619572) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 1117010363385938006) (lf 1646665) (lf 1646665)) (node (lf 15973613744) (lf 7453340364479616499720) (lf 15973613744) (lf 15973613744)) (lf 3506559))) (node (node (node (lf 221195) (lf 774702705502683160) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 9372062982216054931510) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 137998105378828) (lf 1728595) (lf 1728595)) (node (lf 9445881521099734106302) (lf 7453178242589612261398) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256632912558071889926) (lf 1008889886529028120) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 9371864829330008408128) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1130500274633703462) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 999890383721447462) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 1035922479141126188) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 9371900864724097204300) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 16443293766) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 130855440597066) (lf 3440987) (lf 3440987))) (node (node (lf 90067113590792198824411146) (lf 9150593965840568942644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 1144034160576118874) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 9127657480) (lf 2023603) (lf 2023603)) (lf 954862082686615563)))) (node (node (node (node (lf 1597573) (lf 981890277923356683) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 7527136373262611120182) (lf 97318390292645) (lf 97318390292645)) (node (lf 13691871426) (lf 1103458883646619656) (lf 13691871426) (lf 13691871426)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 139273) (lf 819738702179123224) (lf 139273) (lf 139273)) (node (lf 9002839869819446395028) (lf 918836585679126586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 855785094605422618) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 819749696892747820) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 105560230625344) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 16845717546) (lf 17114603743) (lf 17114603743)) (node (lf 3473719) (lf 7453367408067613327408) (lf 3473719) (lf 3473719))) (node (node (lf 10773348923200854310916) (lf 837768493851426868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 963886875604074580) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 6493884492663606050824) (lf 7449960491) (lf 7449960491)) (lf 3506539))) (node (node (node (lf 78582687194285503361908741) (lf 1008923970718318603) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7449485359) (lf 918834386655871030) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 1130507969201946632) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 25233924214) (lf 91269397528596) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 7896107267041817853976) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371927876426256826426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 1130500273828397082) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 7453277329477995986980) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 864785693166534700) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 954873078876897352) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 138001998348358) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 1071965575314260038) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912192639614982) (lf 900818888634728500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1144030862041235540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324303) (lf 7010510420318724866056) (lf 69826438324303) (lf 69826438324303)) (lf 3449251))) (node (node (node (lf 1122313) (lf 139646433263627) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 8486511180285328752694) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 1130493675819008012) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 107762072190996) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235077) (lf 954846691000483864) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 7896107289032050409536) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287405265141786) (lf 1130500274499485732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 7453250308979743342630) (lf 3522845) (lf 3522845))) (node (node (lf 204817) (lf 8043735273822407524396) (lf 204817) (lf 204817)) (node (lf 1153027620231151792) (lf 1035937872303915080) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13134550210374361710628) (lf 16845881406) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342673) (lf 12751536190) (lf 3342673) (lf 3342673))) (node (node (lf 12416589961) (lf 8043744285419708792884) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 1144031961552863318) (lf 57729796874311) (lf 57729796874311)) (node (lf 974899) (lf 7453367386077380771848) (lf 974899) (lf 974899)) (lf 83569594793991))) (node (node (node (lf 81000834017446539126980612) (lf 9371720692151699734552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 7896071256936496496698) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 1130493676355878932) (lf 5839151171) (lf 5839151171)) (node (lf 2105599) (lf 7453277321781414592534) (lf 2105599) (lf 2105599))) (node (node (lf 10268893331) (lf 83569998069784) (lf 10268893331) (lf 10268893331)) (node (lf 1414162721943142426) (lf 9371900858127027437632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 1130512369261789222) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 101166479114282) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 1035922479409578028) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 981896875664425036) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1130517869235929162) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 102815948431523) (lf 1116991671688265780) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 1117015860944076896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795)) (lf 98963160465419))))) (node (node (node (node (node (lf 155653) (lf 864793387331960843) (lf 155653) (lf 155653)) (node (lf 12483649698) (lf 7379535399074901999670) (lf 12483649698) (lf 12483649698)) (node (lf 1663051) (lf 1144037459111002208) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 7453232280287582666764) (lf 2007253) (lf 2007253))) (node (node (lf 13691617421) (lf 8043591147639215128600) (lf 13691617421) (lf 13691617421)) (node (lf 6863008549520194945170) (lf 864793390150582330) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 1130507970007253012) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 111060741341206) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782161559) (lf 1116976278525526040) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911211163) (lf 8265123235300205346880) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1130525563401519142) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 111062083518506) (lf 3260721) (lf 3260721))) (node (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 9371954907919625748556) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 1130534361910591562) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145))) (node (node (node (lf 1089541) (lf 1144019866924613643) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 864791190724673590) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 1130488177992351752) (lf 5436448843) (lf 5436448843)) (node (lf 16712130743) (lf 9396092940) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 837753100688637976) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 954865382698156090) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 1130511268676403222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178761) (lf 7453367395972985421850) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 7379535393577343860780) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956091) (lf 1116998268758081600) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479638) (lf 1130507971886301232) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3473723) (lf 11812012080) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 9150566961834990714964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164155175485482) (lf 7453151213295266594824) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 119853479051275) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8265105215404137693238) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1130514566271811592) (lf 5436465227) (lf 5436465227)) (node (lf 140754200461496) (lf 7453277320681902964756) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3556941843) (lf 9371846792941266337816) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 1035930175722520634) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1130514567479771162) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277079) (lf 7453340379872779288612) (lf 3277079) (lf 3277079))) (node (node (lf 221197) (lf 8043681230626878980140) (lf 221197) (lf 221197)) (node (lf 17114325179) (lf 963880278131654728) (lf 17114325179) (lf 17114325179)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 114361558171728) (lf 3162439) (lf 3162439))) (node (node (lf 15503646887) (lf 8043699249423435006004) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718439) (lf 891813890416492552) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 9740205143287027277830) (lf 6715389545532692463640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 100062672486454) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 1130500272888872972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563640414) (lf 8191264177221939052564) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087250813074) (lf 963853890255241240) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 900825485704495168) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 1103492970386636836) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 1071957877524906022) (lf 3227941) (lf 3227941))) (node (node (lf 794689) (lf 963864884968865836) (lf 794689) (lf 794689)) (node (lf 5033730115) (lf 1117002666804592712) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130512371275055172) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 114362497499206) (lf 3539285) (lf 3539285))) (node (node (lf 101166882275464) (lf 981883681524891700) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259970569) (lf 9150593986731289870426) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056437) (lf 108860778528776) (lf 2056437) (lf 2056437)) (lf 1008900880973791243)))) (node (node (node (node (lf 286731) (lf 102261292744715) (lf 286731) (lf 286731)) (node (lf 3288703019) (lf 8043618185729653817398) (lf 3288703019) (lf 3288703019)) (node (lf 58829979639883) (lf 1144040757645852772) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 7453277316283856453644) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 810731502924365848) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 8043681238323460374586) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 16442884116) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 7010510430214329516058) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198226) (lf 7822230229749414133804) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150619963546) (lf 9150566950839874437184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756520526) (lf 1130500274902138922) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3424565) (lf 11409358890) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 8486322028001467220020) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1144026463994675276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1103512764549021776) (lf 57731273498697) (lf 57731273498697)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 112156897542155) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 7527172402059630149686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 1103475376321282056) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781975) (lf 84672327663636) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 7822284261949826400280) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 963872581550260282) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 16442900502) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 8191264180520473935898) (lf 3326217) (lf 3326217))) (node (node (lf 101165338624136) (lf 837764095804915756) (lf 101165338624136) (lf 101165338624136)) (node (lf 69823216672815) (lf 918844281857867848) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942032) (lf 1103496269726875696) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211583) (lf 909834889216999492) (lf 3211583) (lf 3211583))) (node (node (lf 99517413499013) (lf 9150449850652492824628) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 9371954912317672259668) (lf 56630151028807) (lf 56630151028807)) (node (lf 827469) (lf 82472499068936) (lf 827469) (lf 827469)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 123152013983755) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 9371909859828724056118) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 134699302060040) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 909828289731313684) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 918817893578801176) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 1035930175990972474) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1130525562596212762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 8781532974780047196196) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 9371846803936382615596) (lf 1269911) (lf 1269911)) (node (lf 4362592305) (lf 981894676641169480) (lf 4362592305) (lf 4362592305)) (node (lf 6778806341) (lf 1130511271360757822) (lf 6778806341) (lf 6778806341)) (node (lf 3490121) (lf 7305793463174249873470) (lf 3490121) (lf 3490121))) (node (node (lf 11208532105) (lf 9371864822732938641460) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789314) (lf 9371954913417183887446) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248690353) (lf 101164197412872) (lf 17248690353) (lf 17248690353)) (lf 3408255))) (node (node (node (lf 13490135177) (lf 7822194189957278826520) (lf 13490135177) (lf 13490135177)) (node (lf 3959873587) (lf 9371981917422762115126) (lf 3959873587) (lf 3959873587)) (node (lf 15101206733) (lf 1130514566540247052) (lf 15101206733) (lf 15101206733)) (node (lf 140204310388959) (lf 122055723565076) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 9371927857734559154200) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8265060184905422045248) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1130525563267301412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 111061815083046) (lf 3227943) (lf 3227943))) (node (node (lf 1297089473536000016) (lf 981879283881033772) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 13356277955) (lf 8486457149184428113996) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1130534361507938372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 114362765934666) (lf 3490135) (lf 3490135))) (node (node (lf 58827026571307) (lf 1008905279289163828) (lf 58827026571307) (lf 58827026571307)) (node (lf 12101532530700077023240) (lf 1144034160576069722) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2056439) (lf 909801898499457032) (lf 2056439) (lf 2056439)) (lf 837768490630152203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918839882200645643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 837769593363054646) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1117019159479009382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 7231979437793722482700) (lf 8523800663) (lf 8523800663))) (node (node (lf 139277) (lf 7527091320773662916632) (lf 139277) (lf 139277)) (node (lf 101716973625493) (lf 9371846811632964010042) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681647172) (lf 1130534358286712852) (lf 186922681647172) (lf 186922681647172)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 1677910025) (lf 9150395803058917769260) (lf 1677910025) (lf 1677910025)) (node (lf 12685107381) (lf 1008911876761583680) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 1130512369530224682) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 7231979457584931782704) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275589) (lf 8043618184630142189620) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 8043744303011894837332) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598311496) (lf 138003608305758) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 116554944118795) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 9371846809433940754486) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 134702523547656) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 7453223277486374420500) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 8486367048604578218008) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 981886980059775034) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 6107389979) (lf 7822284272944942678060) (lf 6107389979) (lf 6107389979)) (node (lf 106115691405495) (lf 7896161336625625464904) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 138000521297968) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 936857586492899398) (lf 3375425) (lf 3375425))) (node (node (lf 56628540203047) (lf 8265042163909842763828) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 1144030862041186388) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 7453223270889304653832) (lf 69826438324327) (lf 69826438324327)) (lf 3375481))) (node (node (node (lf 188423) (lf 7114358795) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 981884781439172662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 1103466580496564236) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 101165002719252) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235091) (lf 8043735262827291246616) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 9372062984415078187066) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275482) (lf 1103475378200330276) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 8781587017975575740452) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 918828889097732140) (lf 1826967) (lf 1826967)) (node (lf 869299194305118384) (lf 1008916274808094792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1103496270666399806) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 111063425695806) (lf 3342667) (lf 3342667))) (node (node (lf 12416589989) (lf 954862084163272756) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1144031961552814166) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753461969072) (lf 104462731952136) (lf 140753461969072) (lf 140753461969072)) (lf 3539327))) (node (node (node (lf 352267) (lf 8486276976612030644248) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 7379562422871689527354) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 9445881521099733975230) (lf 693636812966674454) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777027746147745798) (lf 9150593950447406153752) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414164371814629418) (lf 8043735284817523802176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 138001058676774) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 7453277332776530870314) (lf 3162411) (lf 3162411))) (node (node (lf 6644080675) (lf 94565114347564) (lf 6644080675) (lf 6644080675)) (node (lf 13624729795) (lf 8265105227498765598796) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1130525565549002822) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 13959495760) (lf 3490139) (lf 3490139))) (node (node (lf 90068884478223274941366282) (lf 9371954894725486215220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056419) (lf 81373255860236) (lf 2056419) (lf 2056419)) (lf 981883680853491723)))) (node (node (node (node (lf 1335443) (lf 105559827677191) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 7822284278442500816950) (lf 103915728511147) (lf 103915728511147)) (node (lf 14631403723) (lf 1130480481410842632) (lf 14631403723) (lf 14631403723)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 9371765728147973521432) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 9371864826031473524794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 1130496975025029142) (lf 186922681532436) (lf 186922681532436)) (node (lf 3457285) (lf 909828290133966874) (lf 3457285) (lf 3457285))) (node (node (lf 101715094462613) (lf 819749697295401004) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 1116998268758032448) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 1130525563669954602) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522871) (lf 7453376415266868084784) (lf 3522871) (lf 3522871))) (node (node (lf 10773348927598900822020) (lf 7379562419573154644020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 9371909876321398472788) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459531) (lf 7010393326728413020168) (lf 7181459531) (lf 7181459531)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 117654455762951) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9371864823832450269238) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 1103489669972656136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924200) (lf 6494019607249497178132) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161207443) (lf 8043681219631762702360) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008908577824047162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 138001058578458) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))) (node (node (lf 14698373275) (lf 8486367059599694495788) (lf 14698373275) (lf 14698373275)) (node (lf 140200686117047) (lf 8486457146985404858440) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 138002266783818) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 936859785516154954) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912193109417990) (lf 9150485879449511854132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 981902373222563926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324271) (lf 7453250292487068925960) (lf 69826438324271) (lf 69826438324271)) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 126450951569419) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450157) (lf 1008906379203444790) (lf 1450157) (lf 1450157)) (node (lf 53331750395977) (lf 1130494775330652172) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 8191237155624174780436) (lf 1810621) (lf 1810621))) (node (node (lf 117110136316053) (lf 9150539907251877609496) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703129) (lf 8043681241621995257920) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510733439179) (lf 138001058660388) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178785) (lf 7231916401692590342182) (lf 3178785) (lf 3178785))) (node (node (lf 532505) (lf 954857685714108460) (lf 532505) (lf 532505)) (node (lf 1153027620231119024) (lf 109958277136456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 108864805060676) (lf 3375445) (lf 3375445))) (node (node (lf 828759099600830600) (lf 8265105214304626065460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 9372062999808240975958) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059)) (lf 83569997447179))) (node (node (node (lf 112711552835717) (lf 6862999526919656341528) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 8043645209526441345082) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 1130494775867523092) (lf 5839151123) (lf 5839151123)) (node (lf 17249067233) (lf 909828289865531414) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615582834835) (lf 1116976278525476888) (lf 100615582834835) (lf 100615582834835)) (node (lf 105016045559979) (lf 8043744292016778559552) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1130514568285077542) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 7453340383171314171946) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 981896876067078220) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 16443326538) (lf 135805189808295) (lf 135805189808295)) (lf 3342687)) (node (node (lf 102266125508770) (lf 1144013269855141940) (lf 102266125508770) (lf 102266125508770)) (node (lf 936859236700815496) (lf 1144037459110953056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859763) (lf 84671790792716) (lf 1859763) (lf 1859763)) (lf 1144013269854748683))))) (node (node (node (node (node (lf 286725) (lf 918836583665713163) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9372063005305799114848) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007221) (lf 828755799320117260) (lf 2007221) (lf 2007221))) (node (node (lf 112161729912964) (lf 8264952076524132401176) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 9150449853951027707962) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 2105569) (lf 10067181590) (lf 2105569) (lf 2105569))) (node (node (lf 14429642899) (lf 1143997876692402200) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 981890278594658368) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 137999850209318) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 8191264189316566958122) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 7896026217641687826484) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1035940071327170636) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 1103503968455868496) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795))) (node (node (node (lf 872488965) (lf 109957874253831) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 8486367065097252634678) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 9371783742546483036184) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 9371900854828492554298) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1130512368188047382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 891797395594592282) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640532) (lf 7527109346167288709164) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823350956087) (lf 1144019866924957760) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 909831590682116158) (lf 3506491) (lf 3506491))) (node (node (lf 12148121765) (lf 864790091213045812) (lf 12148121765) (lf 12148121765)) (node (lf 954875284611965060) (lf 1008922871475208276) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 876645) (lf 6493929528659879837704) (lf 876645) (lf 876645)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 119853881704459) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 963870382527004726) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 1130517864806744072) (lf 5436465223) (lf 5436465223)) (node (lf 2089211) (lf 96766955749396) (lf 2089211) (lf 2089211))) (node (node (lf 46732801122323) (lf 7822338305145354944536) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 102261695742010) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1130517866014703642) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 7674701308757696561188) (lf 3293463) (lf 3293463))) (node (node (lf 1812111373) (lf 8265042159511796252716) (lf 1812111373) (lf 1812111373)) (node (lf 17114325175) (lf 963880278534307912) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 16443179112) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 14899675230) (lf 3227975) (lf 3227975))) (node (node (lf 126456052375714) (lf 8265060178308352278580) (lf 126456052375714) (lf 126456052375714)) (node (lf 127008023044291) (lf 1008923970986836054) (lf 127008023044291) (lf 127008023044291)) (node (lf 17047609574) (lf 909828288926007304) (lf 17047609574) (lf 17047609574)) (lf 3416479))) (node (node (node (lf 10268778629) (lf 7084324427007554584600) (lf 10268778629) (lf 10268778629)) (node (lf 3959857203) (lf 1116992771199893558) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 1130507969470382092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640382) (lf 909808495569223700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230218758660702340) (lf 9371909843336049639448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 9150485886046581620800) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 1130514568150859812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 7231979452087373643814) (lf 3309861) (lf 3309861))) (node (node (lf 4362280977) (lf 963864885371519020) (lf 4362280977) (lf 4362280977)) (node (lf 5570601027) (lf 1144024264971468872) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 1130517868833275972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 13288407110) (lf 3359063) (lf 3359063))) (node (node (lf 101166882259080) (lf 981883681927544884) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874249) (lf 9371954915616207143002) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 7674755336560062316552) (lf 2007267) (lf 2007267)) (lf 94564711235591)))) (node (node (node (node (lf 286739) (lf 102261695397895) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979607107) (lf 136347495776356) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 9150395792063801491480) (lf 647215) (lf 647215)) (node (lf 169328347742228) (lf 8265042167208377647162) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 1130525562193559572) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 8043591158634331406380) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 9371927879724791709760) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932669026382) (lf 138001058709546) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3473717) (lf 909828291610361904) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 819754095341912116) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943860034904068) (lf 1035940071595622476) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 1130534362313244752) (lf 66527500755017) (lf 66527500755017)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 112157300195335) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 8265042165009354391606) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301387) (lf 1130496974085505032) (lf 121510062301387) (lf 121510062301387)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 7896071238244798824472) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 963872581952913466) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 1130525562327777302) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 909811794104107034) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 9371783753541599313964) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570990) (lf 8486421118188385828936) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123709958095056) (lf 1130517867491098672) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244351) (lf 13154844740) (lf 3244351) (lf 3244351))) (node (node (lf 810742502000967812) (lf 9371810779537410097204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 1035944469373681748) (lf 56630687899719) (lf 56630687899719)) (node (lf 827437) (lf 7010456377123196321800) (lf 827437) (lf 827437)) (lf 3506547))) (node (node (node (lf 13221798021) (lf 123152416636939) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 137997836943368) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 936849887495585812) (lf 2056413) (lf 2056413))) (node (node (lf 5704687637) (lf 918817893981454360) (lf 5704687637) (lf 5704687637)) (node (lf 12953526455) (lf 9371981919621785370682) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 137999044902938) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7453376408669798318116) (lf 3195163) (lf 3195163))) (node (node (lf 1564827) (lf 7822338316140471222316) (lf 1564827) (lf 1564827)) (node (lf 175926223028272) (lf 981894677043822664) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806309) (lf 1103490773108179006) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 107764890763326) (lf 3195211) (lf 3195211))) (node (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 126458200129735) (lf 1035945568885309526) (lf 126458200129735) (lf 126458200129735)) (node (lf 17181819088) (lf 7231979435594699227144) (lf 17181819088) (lf 17181819088)) (lf 3441023))) (node (node (node (lf 109961364447364) (lf 7895981166252251250712) (lf 109961364447364) (lf 109961364447364)) (node (lf 3691405347) (lf 1116992771199942710) (lf 3691405347) (lf 3691405347)) (node (lf 15101206729) (lf 16442818572) (lf 15101206729) (lf 15101206729)) (node (lf 140204310388927) (lf 9932963860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 1008889886126374936) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115755) (lf 918839883811356736) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956382669815962) (lf 1130534359360454692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 909818391173873702) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1008900881242652716) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 954875278302806092) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 1130514570432561222) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 122059347443786) (lf 3359067) (lf 3359067))) (node (node (lf 58827831877675) (lf 8486511179185817124916) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532530700077006856) (lf 9371981937213971415130) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651)) (lf 864790088797028359)))) (node (node (node (node (lf 1204357) (lf 954868679756480523) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 9150422830154240180278) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221763) (lf 1144040757645885542) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 7453340366678639755276) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 819738701776470040) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 8043699252721969889338) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647124) (lf 1130488178931875862) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260675) (lf 7010555466210603302938) (lf 3260675) (lf 3260675))) (node (node (lf 1677893641) (lf 6863008545114027376684) (lf 1677893641) (lf 1677893641)) (node (lf 12685107373) (lf 9371954901322555981888) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862871) (lf 1130514568553513002) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408183) (lf 7453340386469849055280) (lf 3408183) (lf 3408183))) (node (node (lf 10773132750418740527108) (lf 8264979113515059462196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 8265105231896812109908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960547) (lf 1130534363252768862) (lf 7449960547) (lf 7449960547)) (lf 3391851))) (node (node (node (lf 4630683653) (lf 116555346771979) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 8265060179407863906358) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 138001058430984) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 8191093040436098662420) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 864774698452910104) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8486484160886587736122) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672326) (lf 1130494776270176282) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426299748362) (lf 8043645201829859950636) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953575611) (lf 8043735289215570313288) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652176) (lf 1130534360165761072) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 13289062470) (lf 3408193) (lf 3408193))) (node (node (lf 10846928735012479320070) (lf 900818888232075316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1035944469642133588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 90169080578056) (lf 61030076833871) (lf 61030076833871)) (lf 3408249))) (node (node (node (lf 319495) (lf 136347495727111) (lf 319495) (lf 319495)) (node (lf 1369129474381430800) (lf 9371927874227233570870) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 1130488178260787212) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7453340371076686266388) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283283) (lf 8265096191712208519192) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 7527172407557188288576) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 1130496975964553252) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 122056797306916) (lf 3440925) (lf 3440925))) (node (node (lf 1827007) (lf 9150503889449974857772) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595545776) (lf 9150593976835685220424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 1130517868430622782) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 114361960628286) (lf 3178833) (lf 3178833))) (node (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 1035945569153761366) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181573296) (lf 8191210127429340741640) (lf 17181573296) (lf 17181573296)) (lf 774702701744422923))) (node (node (node (lf 614411) (lf 774702705905336344) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 7527136375461634375738) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1130485979774369812) (lf 6107603027) (lf 6107603027)) (node (lf 9445881521099197104318) (lf 7453250300183650320406) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10256777044238889312274) (lf 9371954879332323426328) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1414164371814629402) (lf 954868680830386240) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 1103486373450989606) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 909828291207708714) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1116987273641754668) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 963882477154910284) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 138001997692998) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 14899019870) (lf 3539291) (lf 3539291))) (node (node (lf 90068884532267570048622602) (lf 1035926877187637300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 1035951066443448416) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403)) (lf 98962757812231)))) (node (node (node (node (lf 1597587) (lf 105559827677195) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 7896071254737473241142) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459299010) (lf 1130484879457419272) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114800375) (lf 891789699013197836) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 7084387477402337886232) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 8043735281518988918842) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130500273559961622) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 12349292570) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 9150404810258172526636) (lf 101715094462601) (lf 101715094462601)) (node (lf 864795044787683500) (lf 1144019866924908608) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14967070935) (lf 138000118644778) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 7674755358550294872112) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927599370608644) (lf 7527136372163099492404) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 954875284611965122) (lf 8265123246295321624660) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7181459499) (lf 7453115184498247565320) (lf 7181459499) (lf 7181459499)) (lf 3211631))) (node (node (node (lf 10000343173) (lf 117654455762955) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 954863183272247350) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 1130511267736879112) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200477940) (lf 828755799856988180) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013756563) (lf 900803495069286424) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1008908578226700346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130507970409906202) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 909828290805055524) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 864785693569187884) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114341567) (lf 954873079279550536) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 138002669437008) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 13557497930) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 9371846808334429126708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8486484176279750525014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438291535) (lf 7010555456314998652936) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 136347495776267) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 9150593966940080570422) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 1103475376589717516) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058959936684220) (lf 882786897804951572) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117110136283269) (lf 9371900836136794882072) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 8265042170506912530496) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 1130507971080994852) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 7453277330577507614758) (lf 3244321) (lf 3244321))) (node (node (lf 794649) (lf 954857686116761644) (lf 794649) (lf 794649)) (node (lf 1153027620096901296) (lf 1117002666804543560) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616135) (lf 134702925938750) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 114362363281476) (lf 3391829) (lf 3391829))) (node (node (lf 101166882275492) (lf 963869283015376948) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259986953) (lf 1008926170010091610) (lf 57729259986953) (lf 57729259986953)) (node (lf 679987) (lf 107761266884616) (lf 679987) (lf 679987)) (lf 1143997876691730443))) (node (node (node (lf 11543879812) (lf 7084360455804573614104) (lf 11543879812) (lf 11543879812)) (node (lf 12282388627) (lf 8265006138411358617658) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 1130496974890811412) (lf 6107586627) (lf 6107586627)) (node (lf 17249067201) (lf 12349259798) (lf 17249067201) (lf 17249067201))) (node (node (lf 118207768879251) (lf 1143997876692353048) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648939) (lf 963875880085143616) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034775) (lf 1130517866820010022) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7453367404769078444074) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 1144008871808679980) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1008918473428697164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 16845979722) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375457)) (node (node (lf 11544125602) (lf 1116991671688314932) (lf 11544125602) (lf 11544125602)) (node (lf 110514207752328) (lf 1035951066711900256) (lf 110514207752328) (lf 110514207752328)) (node (lf 1728691) (lf 7453223273088327909388) (lf 1728691) (lf 1728691)) (lf 837769590141796363))))) (node (node (node (node (node (lf 548869) (lf 954865381221548043) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 7822257256844736544822) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829174317131) (lf 126450951569508) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 810731502521712664) (lf 139275) (lf 139275)) (node (lf 169328347856932) (lf 7527172404258653405242) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698602707) (lf 1130512368053829652) (lf 14698602707) (lf 14698602707)) (node (lf 2105537) (lf 828752501724708890) (lf 2105537) (lf 2105537))) (node (node (lf 118209782145171) (lf 7084360466799689891884) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029098) (lf 8486484164185122619456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 909820590197129258) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 112157300392012) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1130525566220091472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 109957874253835) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 864791191127326774) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996941) (lf 1130493675550572552) (lf 5167996941) (lf 5167996941)) (node (lf 17114783959) (lf 7453160227091591118868) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 7379562404179991855128) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 8043744288718243676218) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7674755346455666966554) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 837764095402262572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705591) (lf 9372062987713613070400) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 1130512369932877872) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 12752191550) (lf 3522875) (lf 3522875))) (node (node (lf 11611185285) (lf 8486367063997741006900) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1008922871877861460) (lf 1630279) (lf 1630279)) (node (lf 876621) (lf 828744803935240200) (lf 876621) (lf 876621)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 1144034160575987723) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 8486466144289054965814) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 16442785800) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 855785094202769428) (lf 2056411) (lf 2056411))) (node (node (lf 3556974613) (lf 7896125281440327368728) (lf 3556974613) (lf 3556974613)) (node (lf 12416639157) (lf 1116994970223149114) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 16442933274) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 104464611000356) (lf 3326231) (lf 3326231))) (node (node (lf 172045) (lf 900814490185564204) (lf 172045) (lf 172045)) (node (lf 1144019871287689398) (lf 9371909869724328706120) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 126459072495778) (lf 16845832296) (lf 126459072495778) (lf 126459072495778)) (node (lf 3260743) (lf 1507432) (lf 3260743) (lf 3260743))) (node (node (lf 11879637157) (lf 918833286741590068) (lf 11879637157) (lf 11879637157)) (node (lf 117661167575234) (lf 1008923971389489238) (lf 117661167575234) (lf 117661167575234)) (node (lf 17248936145) (lf 936849886690279432) (lf 17248936145) (lf 17248936145)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 7379472332187444281368) (lf 110511187370117) (lf 110511187370117)) (node (lf 3557187619) (lf 1144014369366769718) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 1130511268005314572) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563509310) (lf 8781559987581718446100) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087049461892) (lf 981868288362102808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622809) (lf 9371846814931498893376) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1130517866685792292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 7453340380972290916390) (lf 3162407) (lf 3162407))) (node (node (lf 6510092313) (lf 9150548925446248644652) (lf 6510092313) (lf 6510092313)) (node (lf 5033746499) (lf 8043735291414593568844) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 16443277380) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 999907975907491910) (lf 3408215) (lf 3408215))) (node (node (lf 1400875) (lf 9150566944242804670516) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 119853881786458) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007251) (lf 111059801817096) (lf 2007251) (lf 2007251)) (lf 94564711235595)))) (node (node (node (node (lf 548883) (lf 102261695397899) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 837769592960401462) (lf 3020251173) (lf 3020251173)) (node (lf 99740291179273090748661770) (lf 139646433312868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 12349177868) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593105863934033926) (lf 6863008534118911098904) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 99517816152213) (lf 900822186766958650) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 134700107366420) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 747682207518474266) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 810742497637990444) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1008911876358930496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195735) (lf 1130507971483648042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506485) (lf 12349472816) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338053) (lf 7084387492795500675124) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342723) (lf 1117004865827848268) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 16443490398) (lf 66527500738633) (lf 66527500738633)) (lf 3211625))) (node (node (node (lf 2483134469) (lf 112157300195339) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 900819987743703094) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 1103478674856214536) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577650871) (lf 6493992585651732906004) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 8265006119719660945432) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 9371909862027747311674) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470487) (lf 137998776467478) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 8781559990880253329434) (lf 3195149) (lf 3195149))) (node (node (lf 3959644179) (lf 7379562415175108132908) (lf 3959644179) (lf 3959644179)) (node (lf 11732696719620923932718) (lf 918844282260521032) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 140752589668572) (lf 16443113520) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277119) (lf 107764488405060) (lf 3277119) (lf 3277119))) (node (node (lf 1368103) (lf 7896107282434980642868) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 116555346903124) (lf 56630151012419) (lf 56630151012419)) (node (lf 630829) (lf 7453178234893030866952) (lf 630829) (lf 630829)) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 1144037459110920203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474381430828) (lf 981884781036519478) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 2056381) (lf 12349243412) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 9371864807339775852568) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115288719513) (lf 1116994970223198266) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 1130534358689366042) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 111061680865316) (lf 3244315) (lf 3244315))) (node (node (lf 1826971) (lf 8043699245025388494892) (lf 1826971) (lf 1826971)) (node (lf 106115691389105) (lf 1008916274405441608) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 1130512370872401982) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 882809987549134910) (lf 3244363) (lf 3244363))) (node (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 126458200121538) (lf 117654858530902) (lf 126458200121538) (lf 126458200121538)) (node (lf 17181819056) (lf 7305766411889671651336) (lf 17181819056) (lf 17181819056)) (lf 3473791))) (node (node (node (lf 106507) (lf 8043555118842196099096) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 1144014369366818870) (lf 3959840787) (lf 3959840787)) (node (lf 123159329734856) (lf 1130525561656688652) (lf 123159329734856) (lf 123159329734856)) (node (lf 9445881521099734106334) (lf 828747003898052630) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47832446984211) (lf 8486511163792654336024) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 918839884214009920) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1130496976098770982) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 11140923430) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 1008900881645305900) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1130517868967493702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 13556842570) (lf 3391835) (lf 3391835))) (node (node (lf 58827831861283) (lf 1008905279691817012) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 1117012562409242714) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (lf 864790088797028363)))) (node (node (node (node (lf 1335429) (lf 963875879145439243) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 7379562420672666271798) (lf 3288702989) (lf 3288702989)) (node (lf 119860459299010) (lf 1144050653250650218) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798679) (lf 7453367388276404027404) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 8486322012608304431128) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 918836585276473402) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 1130493676490096662) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 7453277323980437848090) (lf 3318163) (lf 3318163))) (node (node (lf 1261021641035644936) (lf 7084369473998944649260) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559221) (lf 1035933474257403968) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130517867088445482) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 104465416306736) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927599370608674) (lf 837768493448773684) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342661) (lf 963886875201421396) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 138004682096744) (lf 7449960523) (lf 7449960523)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 1144030862041055243) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 918834386253217846) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 1103486371437723656) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307161192) (lf 7453232284685629177876) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 9371810764144247308312) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 981886980462428218) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 1130496975293464602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 8265006130714777223212) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 8265096218100487585864) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 108864000032838) (lf 3440961) (lf 3440961))) (node (node (lf 10847144907794593103878) (lf 8486403092794760036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1117009263874359380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 6494001586253917896712) (lf 61030076833839) (lf 61030076833839)) (lf 3424633))) (node (node (node (lf 581639) (lf 136347495727115) (lf 581639) (lf 581639)) (node (lf 1369129474381414416) (lf 1008906378800791606) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 104463537258516) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190661) (lf 954846690597830680) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297241) (lf 7822320312737077985344) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558295504352788506) (lf 1103478676735262756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 11006705700) (lf 3490077) (lf 3490077))) (node (node (lf 122058542629014) (lf 9371864818334892130348) (lf 122058542629014) (lf 122058542629014)) (node (lf 1153027620231151800) (lf 9371954905720602493000) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 16443228222) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 122058542137406) (lf 3244369) (lf 3244369))) (node (node (lf 12416491657) (lf 9371900851529957670964) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1117010363385987158) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931)) (lf 864774695634010123))) (node (node (node (lf 1155085) (lf 9150359763266782461976) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 7822284280641524072506) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 17249067257) (lf 7231916392896497319958) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517546404981246148614) (lf 1035911484024848408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814563866) (lf 954868681233039424) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 1130507971215212582) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 12349423658) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 1144008871808630828) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 963882477557563468) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 1130534361642156102) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 1071978764487688286) (lf 3277151) (lf 3277151))) (node (node (lf 90068884532267569981440010) (lf 98963160858676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792580) (lf 123152416669792) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056371) (lf 7453160222693544607756) (lf 2056371) (lf 2056371)) (lf 98962757812235)))) (node (node (node (node (lf 1597603) (lf 105560230330375) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 14631395522) (lf 1130485978969063432) (lf 14631395522) (lf 14631395522)) (node (lf 16712130791) (lf 111060070252556) (lf 16712130791) (lf 16712130791))) (node (node (lf 401425) (lf 7379535382582227583000) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 8265096210403906191418) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 138001058545686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 7453340374375221149722) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 9371765739143089799212) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 1035933474525855808) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 1130534359763107882) (lf 17114587355) (lf 17114587355)) (node (lf 3391803) (lf 8191264192615101841456) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 7822284277342989189172) (lf 11611185315) (lf 11611185315)) (node (lf 918844288368394372) (lf 981901273710936148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181262891) (lf 76974940848136) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 117654858416135) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 954863183674900534) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 1130512367248523272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058410315284664) (lf 7453250299084138692628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 900803495471939608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 9150593969139103825978) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 1130511268944838682) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 12349374500) (lf 3162391) (lf 3162391))) (node (node (lf 119859250946194) (lf 9371810775139363586092) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819325111) (lf 9371900862525073948744) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 2007224) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 999910180299456586) (lf 3195205) (lf 3195205))) (node (node (lf 12282290339) (lf 7822338320538517733428) (lf 12282290339) (lf 12282290339)) (node (lf 118210990497987) (lf 981902373625217110) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438291503) (lf 7231916385199915925512) (lf 69826438291503) (lf 69826438291503)) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 139646433312779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581233) (lf 9371954895824997842998) (lf 1581233) (lf 1581233)) (node (lf 101553310987325458780586000) (lf 1130496974353940492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 8265105198911463276568) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 900825485301841984) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 1130511269615927332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 532497) (lf 9150539918246993887276) (lf 532497) (lf 532497)) (node (lf 1597507) (lf 1144024264971419720) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 138001460822078) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 122058944790596) (lf 3424597) (lf 3424597))) (node (node (lf 96768164659336) (lf 9371909858729212428340) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874309) (lf 8486511200076538052698) (lf 57729796874309) (lf 57729796874309)) (node (lf 1666396739890462770) (lf 7453376393276635529224) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810742494416699403))) (node (node (node (lf 13691363460) (lf 7379508360984463310872) (lf 13691363460) (lf 13691363460)) (node (lf 12550824099) (lf 864793389747929146) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1103478675661520916) (lf 14430150867) (lf 14430150867)) (node (lf 2105593) (lf 104463671476246) (lf 2105593) (lf 2105593))) (node (node (lf 12282175639) (lf 1035911484293300248) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 963875880487796800) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 16443031590) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 6863008549512073887796) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130525565817438282) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225)) (node (node (lf 12483657899) (lf 1144013269855191092) (lf 12483657899) (lf 12483657899)) (node (lf 114362699792520) (lf 9371981940512506298464) (lf 114362699792520) (lf 114362699792520)) (node (lf 9224480056518695862450) (lf 6494001588452941152268) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p35459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440e0f99101811e41ec37a50f78f821bca86dd0f721b6317a87fc6471fa24394652802521fb044c02d50fb8c8e34547e88d12a1f31ec437550f78426082466a50f58f621a9a86cc05521b143ce323844f08a643c667d8fd119f143be04790ed8d661a3634686fd04a943ae143818305e943a63e4871ca1cf157c2b38d74a1cb191c7e8841b18d210bc6b750e38c92191417182d3068d43868178636a1bf07cc86ec6f5213e094286dc20718b14366013805aa1af40c431b50d5813e42b2869ccfb0ace35b2357c7c30d5d43463238cb51986159c7e88cc0a19f33e42ae8d04a19b1acc04746a18d421f1c33350cb847242b2864c07300aa05d485990c783e61ba4862c7c30de9430e02a90b28d5b1acc3e086aca18300ec03e50bf889e114c6b650bd8d6e023a349c08f0d661adc34686930d461d1484bd09700bd42ee04783b70d6e1ec43a250b98d2e094285bc05500ae33e285ac16d040542ce0ba81b6a0cf191c83343bd86ce12cc1de50b18c8e113c2298d291fa2349a857c5a106ce133c20950ad811e1acc34686fd04a142ae7e88d72a1531b0407850a7815a053465b50a599823f4466150a380b6000c07850a18b4234ea84fc7c30dfd427684c808ea1371ec436050998d821ec435b46978d2e1c1284bc007076d42560388073196d336e66d82071a19424e3e086be98f3050403e804318f1423602980290132044c82ec05b011e4174351506b8c96173a66fccdf184e0f5c670505b8c92423a827c64f0c92416c827906b211a4246114908f82fe080a846d06b210e35226b5c17100e610d42178d6b1b0600dc1b18012a117156c1de50878c9219141a782b385660d1a835cd07211634d4846905b210e087468f823b00e60154324864502aa365482b808f0d6e1a4c3759061053e41aa846d08b1a6a19243228099189e0544846906ba0d60d1a846c5f70bd6076415f508ba09e33b4683816f20b608140a68ccf00e2423404f908aa11b415c0aa8d94a11708d402a86490c8a023c82f86b706921a4c1a386eb053e06d2827d08720b608143248645043e088c68f8d3500e608cc0aa81511b2a32c482b8053013e023c35b86930dd6413c683905f20c20d2414f8346a09f421c82d821f1a3e01cc1118d35046605546ca905702a232c4029809f011e1acc34686fd040a093432486450692413c1a350898f821b9a843cc73029a050c66750858c9e1924841c22d210308c483fc179040541f63e08742a0f71f0c35a50798d1a1a8c02d5077808a01f283ac1b520e71b0c3cf86eca0e303c402d906f8d7e1f04351506d84be0d72835c34f1a9141a632481fea0cf10bc20d505b829a416a3cac7c50f2941963779063811e1a5c35d506182ea06d282fc24d011e1bf482ec7c10d65416e6678c938282050c6498c7320b3010c03e50578c8e114422690559aee3f446c150539f1618d2828c5f30bd6070c2bf4f8f8c123e3a827c2b31a91413632285c4a09717142e750498cf2170c33850038c060e5438dc4f909411a7e34f871a8307400c38e41818302060c2ff50478c3a3fda822c49520871d8431c869d8d3a1ef2820d00d205340a43e3503f84be40f634385d4a0770bd42ee84d2a073040c15f50378c16163431a50358ec2099434e870f051140ce30486669fdf3fbc38e5031851240be3da902d8f8a1c22815c7b50c71408630290208d331edc34c8737069940a635087b30c71409e346875508c140962398494a047185c1d684b4a04309c414b501f8cfe188c7f6501d81820a22168c6230c021a0c16886408c7f180433f863ea0371f1c350870705114066300867f0c79405e2ee8288a02b182431c50138c06030425147338d421cca808c75f0929403e23a84d2a01b185433347138f921c4a805c60105ce1902804c5290eba1f143bf500788ee134a802c7c720071f24383500184c60a227ffc06b07fd3ff6301827301b60a5a7fdc4f30cb93fe607682aa9fef1a0c30082e50c811eae3d585de8ebf1ee43af476d8eda1f2436846cb8d3a1b2a7fac75b1fe71f243b64ff18eda3fbe3e487b29fdb180431e4feb8d321c5c15547658f921d927f4c64906120c2c13f81fc8e171ee43854fe7803600742a34fe5830e07f27f1c61b1fc303b425b47818a521edc3dc87809fbf185419282a89fbb11cc2494fdb9f863f660bc81fc9faf0cdc1844fd5851e3f4e05a80de882f0dcc20b4fd186e6107a7e7c60505b20c5c14a4fcd8162037a7e5cdef07b2378a321c6810c853f260028001046a06dc7e3c2510dce3f163e086fc861b192418a830c9f8719241864729846e094c19786fd0f821ca27e0c6450cfa3efe18c865c9f7b0f2431583c69f771d1c7dcc79f0d853ede1898273052905f60bd817d0bfd130e31583c909853ed631e861f0c420f3a7d9c4f708793ec62f685f909893ebe34186429f5b02c40704fab89ee11027d4c6010c853e9e300861d0c813e96322864915a1132626485ef09853e8e62184cf18913e8626284c30c563e7a7cbc36d1f2d3e7e1f78f9d86d60f227cdc3f307913e661fa806c9f2f10ac20b4f9587e60f1a0fdc17f03f51e1e3e287869f2717d42f38f9189ee19727c7c6371f1b19947c5c7b31f131f243e34f878c1a18e27c2c60f0c713e0e241848500413e0631c85d9050d3dfe135832105e53df60bf81c49ef713f47bcc47709a1) (ReplayFast.packedGroup 6 0x1c7415f90e303b2308c089825b10e91c760aa8ccb02a232540e381cf220e416c6598c23209e32dc84a8455047e4232176c25b0e3a32f4176864512fa0c8c12f893c8e3b0bb42fb85eb0c8a052c4c681cd05861c743998259133325f4193891a8e6719143998321064e2c92399c64514de0c8c513471d931a074c0a585f70bd607341618cdd1abe1ccc38e855314c51c76176824704d61c7417a473384be096c49e471d869a1ccc38e498d82960bb42fb85eb0c8a0af44c6825912fa266448d498d8bee17ac15e82ed0c8a26345138b2513330c9c69b498d8bee17ac15e82ed0c8a34dc191832114dd0bb6324825b125507a64cc814d133226340f48cbb0c92438c0ec815105d926664c681e91f4a17dc32489ff197a32ec0e98cb3158a06444cc8fcf058e2a0c890c325142527fe7d285f70bd619240a589ff057a284c12f9135150527fe0a58fa50bee17ac32481cd0586284c4ff825f150527fe1029069064a343c67b823b13fd26360f48fa50bee17ac324898d2242052c89b91271a4644f4541832514260b0c16381c9133233640c88ac4a27b193c3258358a24f1924327864b224e0d645415139a05e0a1a893d13702963e942fb85eb0c8a192c3249127064a284c16181c32095449e1258249040a41a40a58649101e20346508d0f224e081c67b8cdd02ea075c89181f71872320c37b912502221ec4353805aa26f052c7d2864f0bee17ac325864906aa0af45418a13226b0c9469b5121997632e40f4898d224232f2896c46b0ba5448611b864903d2203c4068fa5040a07fc65b8207225a32cc61181c9013632d40ba81f70dee1bd43d887c30dd61bfc830832504a92636102864920d2053465b8cbb21c6054489682ed914632540898c2283d30bb40a681e9197509be30985010ccd07a6176820520d22634137871d0f921c1c323864521c605440a68155192a32dc84a8ccb03d244b46118113120a226447482c70a0e222c846912885db26341768cbd0296328410290691a1e07a48918c83014e4482894c265050d26361768205131a05348348d0f03d227fa893c1c9039a33741038d2293ff053410290691a1e01cc0a58ca11a6e27fc103820d1a46076461c814f1ab642342268451088e43946a8511f9aa2113c6b049ff9a6e08143248cdd03a6348c8938c650412343c0bc8200931b09ac14f82ed04de1c743e48707040a19143248cbd20d20d1c65b8151192a32ec87182d9069e44b465c8c23040e044c143888a85db1914176898d064e0c845928645063e08142fb864922723f3c4ff81ff0c8a44f466a498d85da09bc38e87c90e0e0814324898d22520c8c88f81ff1a19447e88f82cd058e26a48a18286a23f289c88f9135050d2636176831f0bee17ac4c6426f8bee17ac137831f05da0be4135898d84ca45040a591290646263489b81c9223e0b0c513498d8bee17ac8a2911f1f9e0af44c651458c9e178c2fb89a9144e0b1c14a5141840a192489fc1ff196d0bb60f482ed228244fc1919145197644b40e481d3184632d465c805101364184346c68d0dcd45166598cbb2286289c5318191223d450e16682c71352064458c513f8c8a29bc8a18cb3228a0b1c89f51458c9e178c2fb8645052a44fa8a1ccbb0c8a074c1668cb906962c928a0c2ed063e193c322864b064e0c845929141225e32ea8a0c5f70c8a32cc7e7913f93fe44f60c88c0e85db0c7c32786450c960bb41938321164a44ee12f8358a273193c32591330c9e192c897c1d306b10bb60a582ed063e193c2fb85eb0c9644a4191912f226e07240e982c306b2289a89bc14b0c9e17dc2f5864b226d44be0a5864f0bee17ac325912f226f0af4513913384be0d52897c5f7225e0b1c7e78a26a25f44a4897898d144e0b945368609226644d60c88a62a2670a1c898c7110e761efc31c512f859a16b458c51298c8a16b4607426f85ea0bdc137826b03d244868909129029a308c65d912d83b2075c65c8207196544ae050808ea253081461c912921823192894c20d041233740ea8d22a243448465e814b19420264089912500a2081402d86a30f821b9c8308cf7224e3194106820919ba071c69151278c8e192409f801500f9448e3238649224544963238649004e320c891c0b3027d44860288073029a05440aa8c951996026408980f10d7e1b0c3e0879f0d461ae40478451089a111c87f8cc2a23f0b3416c898ca23b09ac19382f4a23710d404047c78f921f1c8195119996e16846614fa39f46308a882d105048e193c322864b0c9244641ae8346a233441488485f70bd6445e0a882bea22b17cc2f586452227160c2e25111846608d4677510fa16e33bc68981bb0ac23472884c24720d6193c325835d220f1914324834703864132882d069048e19143258649220a41ac0a8814d02aa171484a85d508ae441c0e881c30af2027c1a3834904ae1c043d886a7221e326c60f8cad0466014488490aca21f027c885c053221a08cc85691091ae631248858d92a21b014c6168d1d1a26442e08983dd00c54426228844d187e43fc6b651078c8e17cc2f58c9919de340c2c180530466027c7e890ad089a33ea878c451089a43c2882d10520d2027c11a81af00aa17cc2f5864502aa17140a68583212a0e9c88390ad21f6113468d5107846a015432285c50ab63f1c8595105848e41aa875c26521d5)) (q (ReplayFast.packedGroup 6 0x45ee322844b089e35cc6ca91678af217128b2c5a11afd07ae00586470c9207ac87ed0fd22ce33ba87ec00b21fa0ef41988113029a33dc04c805100e608f482e50fd804e448c63d50f180a200ac1f1805c877b191c87841eb8c8e191432481eb089a115422890570b8a15e48458d6c83d707ac01483bd0e861f04351833100a2026487e510b848a347a0f5c3bd0e8a1ec435b814d00a207ac0e4917b19ba01cc8c641eb877a1d143d886b720b6053468681eb00e6463c66e41eb829a0cc482d8d0d077a1d1c3cf86c30e8a1ec435b87430f821a8c14f812d03d2053c0a580590c9605dc0e281c7230234ec03a85a1230615e42ea8457231e4594691809903d6442a8c7c051231b08f48c5c099011d462682d864b0b9e15e46898d271a9e08f48c3c09b230b0d2c12a51818c8e1924845c41f003a04fa1dec29f0662014432383bd2116337c0bb81c9038a34ec2ad8fd1083e351c69c835f07ba0eda66fc05100b2191c6728fd1083e33841af836d0966337c1da517ba0b634340e48cd4a1170cc4028814d053e0ef4845905b0c8e45ec68a90fb083e12cc68e835f2301422e3238d511fa2107c6a7801f06be12cc84581c4a2f701cc8bd8330a3030f741da43bda0b60cc409681e9029a01d41de85a11a1e091468681c922ff423466a43bd853e0cc4028917f2302156c1de91830af233840e48d38a30733b40e48d48a30319140e285c502ee33b28bfc07520b60cc40a6864522fe171403a905b00a2156c1de85791a9e45ec689517f9ac2347c8bdc23d21190cc6005812d03d2053c0a6814b00a232646508cad20b602648b58c9b00e608f404786b30d6e1f043d886a30e8a0cc414f917b194e168484b8cb0a2f701443238fd1083e329400f835f06da0714651855b22df0f5c1db43318296053c656916b029a32840058c9920b6326c11e809900a201cc04786b90f3e1cbc35b87b10e8a1acc3e086a3212e32c433083310696327c0e68c9ca12f014432285c50af2156c6528caf07ba425a8b4c52708c9002e0a7814d029601448b4800b194232b404c824122d645ec8b7808f0d6e1ec437590b58c9241840da90b5193545ee0a5814d00163284120809922d217dc2f581af05860144327864b06b232741a587ff22e941c602890a30ef21bbc0da800d000a41c2005d169029e0144324917b04820264005811321461de43779061036a45de85a8d1aa147014435486c52145002e8bd824122d2014432291770f3e1ae437681b50376002c2ad808f0b8a45f622a9056a2ef45a48bb517ba2d2053402886470c92449404c8113014b016c35187c10d7e02928bcc6470c8a192452a8323141545de361917180a2191c3248113014b03c4052813ea2d345a40a6814b00a2193c322864b0c92328404c824122e20d648b1834b22ea200c1938822a2eb052c0a68ca10696053c656916b21dd45ce65485c9196141e683c86b2a2e3052c0a78cad22d605346508241013201448b7808f0d661f04351912318ea009c08a805aa2df01cc0378c9b22db4564628516b8c8e11342288ca71fa232928b4c14d00a2191c32482a3224a0264089805b0d461f0435986bf22ca08ec68791678406006c09f5165829a044c04c814f1ab6014432391231906029c07984b31a9e3f446a88075089a023a8b1cd230546327283dc013011e41ec34746f98ef21be28b0c1510575457e3248cd920fe342a8aec2b5226d08060bc8200a2b7107c69447418f621d028acc649043a07fa356c6ad011d0ace35a808e8433191432482b28403192410c8200a2af43d43585155815a03c28a9c47709fa134a8a8c4fd17f5453e03981f0a29b0c8c1a6514b886a361a38fc7c50e3d45261119076a28f451444580c913a5451606380cd11b1450e00a813ea283193c325811b06ad44f623a90448d3b1a743b051378c8a19241a78346a26b182431b51278f961dbe3e2876ea243426c37b47b78f721eda883c6bb011d263665e814b19411d763b587850fa11c763e2875c8a0f043c14442ed84ca0a220f4c6470c9207a4176898d0a0e052c38e8d231942014c04f814f1ab6441c687820320b6007c67b841f046a354403a844d2159441e04f864500e608cc8838d610b8a156c85690c908a233dc2bc8d4ea20f11548835109883e3542883c23300e64352863c1c91a6d3f161018d0e8e3b052c327864b0e3a3f141ac89fe9f8b193c2fb85eb05860af482d81c9059a08a4863471d8c9e17dc2f58349218e1ccc16182bd20b61c72399c3490c921ccc8908fa48de71bcc7e2824c93ff19244ff50c78c8a1924495897d064624f2826c1751333431c8304507931a0bb40f4864f0c9626641ac8506933332f432786450c96192482d8999209a24ac4be8323127a0b341aa504d8c9e41324ccccbd0c9e2664826c229039232ea4ffc733150526663228649133224aa283ccb500aa0bb465c898d197a08dc0f486470bee17ac32286490696027c541882116122c94399905f0586141c0a98cca931b0bb40f486450c9241ac0a68cb9131a32d402a823513fe0d1c826829f0ab606ec04f8fc693ff0bb40f4814d197226348358349196a08d402a864702aa4454665809f1fa2330c03a844d20bd2636882864f20b6442438ec1c904510bb60f482ed029a07a417686450c921c741a3834f19751c7612f81e905da17dc2f58151192a) (q (ReplayFast.packedGroup 6 0xc1968cad22d63264396800b192a01c40288645047616d465885c50ab606dc37787790d76023c04ec09b013a32742e48ca88b6b000c64c823b065a32b48b5872d0016325403880510b6a329c26785a10132023c35a87c30dea1d344ffc1f30b5e10422dac00b192a01c402886471fa2107c652835f06da159c65183d7076e1d143d886b723150cb6001815319321cb40058c9500e205546508241013217dc2f582c300a2191c2f98645065a0d2c39986bf193a16d465885c50ab617240db858319521bbc7e88779194e1aec221808e8b6b1cb40058c9500e2090404c80510b6a1bbc3bc86bb0d52023c205844908a643fc65345b5848206dc2af8cae865b000c0a98c990e5a002c64a807102aa328412080990bee17ac16180510c8e191419681b70ab616d42e28c9d1962159c6528fd1194e113c04786b50f861bd485a8c9b05de16840fb45b58e5a002c64a807101323284028864f0c96091c1ac89ff1a0232c42da8d2c8e5b19240b681750406326a196c0510006054c0aa8ca10016325464c8099065a090437387c10dfa1cb412a91628e5b054c0018099001632540388c9902aa328412080510dde1de435d808f0dd61ec439686f70c8e17cc2f58645216a326c0ba82ef065e07dc2dc8cb10b8a17242c18ca91fa2110c65350b58016054c64a91592153050c628432d80e209043238649216a1bbc37386eb0ef21f043d886bb0dfa1cb4047832d05de326c10181ff003e081420f824d194e3274227844322e51a3632285c50ab61a340dd4d2d8486014404d90ee9a0308d432285c50ab61a340db4cd187920f4402f47a98f8a1ea42ef4cc9846a08ec6918d0f0e07096c0ff46df84b641a236ec20503e11afe32386450c9245e41908325157106e632386450c92287c586832714f5000e66881b900063402052c6a30d4e1f043d886bf0dba03cc888816a80070554089809900a242a489b80a50dba1b7c3d8879f0d4e1b04375870300b6044c028800301e612ac089809900a2018c1e88cc922be34c411d90b30966156c1e68d269993026469640a5a1520554089809900a205ac05286bf0f821a8c37e805b004600940158d2d1a62149c6644d2d846a0952664cc631a4a422c69640a58132044c0b591370c96192432280a5053e0d1c32790a906ba05540058051199201c40568143224a03cc380870522221ec43bc8d3118de33ac35386bb046a011403f805b00c6023c0158459229635a289bc64b0c921914052829f068e193c854835d02260264005805106521a8c35387c10f621afc36e870102d6449465c8235049a0814103913ea24b05540568141028603cc8888d3118de323411a824d040a4162888c6470c8a13f428090e311d542a6052829f214744dc6a0432980a20ca2668cd59214633440898099048241c2668d0a3001606e4089809900a232d467b915521521b0462d81410f6231ec396905919a233bc11e90fd85de0cb2668c20500a2456410f8cf119a208dc014824d00b643ce87a8700a153002c0a18cb483731914324834903720a7c1a390a39a020a8c6ac509d801632f405680eb02ae044c04c80510c9a191c322864b00ba1a8c3e086bf01e612ac29a85229f8b19240b681751f89422e21a807e99670dac1e3483982260264376c05100c507ae25585250a4506e6089809901d6002c02880a5196a01c48aa86bf0d861f043cf86a30d7206e404781eb19a20ca6014805a83d70264028805b0046009462d914900fa33c410f91108373191c2fb85f30bd6191487983bd1a0e340c2e28155058633dc8bc8733081633ec7e88582814b044c04c800b0662029465c81b9196608040f58cb68373044c04c800b00a219140b790712146090c3bc8ccf0dde06e2052c331014a044c04c805122aa1afc3e086a30652318c012805a8663044c04c823520e10ca6028811322aa1b0c3cf86ed0d7e1f0435180990c8a0ca4838805b048600140148331037306e41dcc55b0b890cc668f820119d90ca6089809903d708ec83840ef8b8a34d2052c051022602948aa86bf0f821a8c361879f0dda044c04c80510c8a41c402d82350476090c002802922be06e48ac855b0b8a347a052c1130132002c8388235047632e48ac8cb68017191c324814f0016029487e8d02814b0cc40a7814d0296193c32386450c96416c0f580ef014a113422a844708a2415c87d85c50af235d46a78d6f1ada172420d90e520ce10ac1ac822d1a4e11a46b1834b04120f8c49740ef8c9a191c2f5864b0bea01cc037807518be345487d8fd120ce12cc26585311a2e149c41c40a583d6416c0778331029e05340a58051014a343c04c81130652023c35b83b90f62000c8544329a0b619342f586450c9619242fa8245046e347c68585c50b9215e42988d170996344c29384b317960ca455443b98662044c04c83b8814b0cc4089809901de0cc40a68051014a000c89280f1047a4272052c09901de0cc402886470c92029283cc23d0466348a1dcc05120f107ae82d80ef0662053c0a680511ab6346c04c8073047a07ac04786b70f621b048b841eb829e191c324917b211635fa077c3310016053c0a680510c8e0a7c0f58d031ab6416c04c81131a36350c039823d039233ac0148171211a016c35187c10e861a2c8bd8d7f1fa2107c6b9801f06be0db40e280131ad2156c07783d70771) (ReplayFast.packedGroup 6 0xf746b18023223631a2396c0030c8a17142bc80a520b6016468d815502a60cb46878c9b230a43cc88642538c96000c2ea86450b8a15e4052800b20b64254028864f199208b483382531a36344c68a815508960cb485642538c96000c2ea864f20b6332411690670c8a17142bc80a500164254028823319fa0554396825306963304661844b20bd33f600186450b8a15e4005905b212a01446b98d7f089642b2129c2330c96000c2ea864f20b6332411690670c8a17142bc80a50016425402886470c920d64396834b05de417c1298a7b15061c0437f840b0f621f0c6c08d6d0d4e1bd41ee81f1000a017a664c0030c8a1714052905b0c9e192c324910506b20cb4396834b124224fc19381c3122d1cb600186450b8a15e40288d5b1abe353c0a983dd19420944089870500c61de435443bd86960bbc49040a58006002c32280a5088e115422684511a5a415c2e285791ada08660a190e4814b192c2e7800b0006416c84a8051014a0cb404782190d661f0437e9185218d0cb683c82371a1d086604790ad0d661f0437e91851a1e081c66e40a5800619142e285790016416c84a8051065a08641a480a5046643ba052c00304320d240a8905b00a2016464d90a702260294886432d800619140a8905b0c9e192c324835d068e0a7c19682331a190cb6005800320b64254028808f0d661adc3e087b10d461d1436090970226455465d409da0b63474119808f0d661f0437e918504aa357c1a482191a8d000e0058051065a02740a88cc9000632d467b8d03077a01c404c808f0d661f0437e872d230a33c2396c0030132002c65a8071199201441968d03077a023c35987c10eaa1cb42e48d0519fa332e29383e508c9000e66486450e5a17142ad832d0016014432480031a32332c0388099214a42ac698834b1a0205b40ba8fc4a15719142e286470be617ac2e485831b0e3f442218d7ea14b023c35b87b10dd6192465190b322ed3f161018d1a9a333324322872d0b8a156c00580510c8e192468c80991a5a35a4101801f02da107c6518075198535a684a8cb702ea328a696c647089a11448524d1980e2000c66486450e5a17142ad80510c8e17cc2f586490132160c1d38fd11a3205b4006800502ea080c87d844d099e023c35986b50d6e1ae43e087c30f621e7c35186cd0dd61ddc02d813503760c9c0ae850c9a33328c0db8447089a1b9c6bc87c10b921bf48c28d28931b023c1a590ec80073324322872d0b8a156c04e8151065a000c028898d1f8a356c038809919463346323844d08a235447e88d4e999302740a8864919a209046644cd1813a05443248cf7047a08dc677870319e11cb604e81510e5a27fe4ff8243048a33da4ffcd0704823582396c099013a0544196800b00a2193c323864b0c921cb46838ccf1ac2365482b8071011e1adc3d886eb13fe347c101801f02da107c6c184cf036a0a7c35f913b037127fe0058ccf00e2014482b808f0d6a1f0c37a82ef02ea07c41028c928e5b026404e8151065a002c323872d1a06356c66589ff1a360bbc668844f08a642ac6bf4cd193fe346c0ba800b199601c40288647011e1ad435b87c30f621bd43a281f70b4235fc7e8841f1ae60d7c1b68567192b45bc6b449ff8016332c03880510c8e1924101801f02da05e420f8ceb1afe00a42278ca3011e156c2b386b31ae61f04668472d813202740a880510c9e191c322864b08aa32541ac872d1a3201c404786b70f621d144ff8d2d19ee33ec6788661216934b6696864b0c9e05441ac86470c8a19240b6816f1f8a080c8af86611a2a42d61a584cf161934b622a805100e2023c35b87b10dd61acc3e086fd0c96193c0a88359036a0a7c69686491a1e348c0ff9065840a0942696c6611a5a0d2c83286be9a5b01c422a86470c8a2c346969065899e34a268cc64b0c9e02740a8835908aa002c3228cb5197a32e4330834b104634b2396c09d02a2325422a800b00e61cb465a8cbd19720d2c6964c9588aa026400580510c8e32540f48cb51a32425465b9119011e16847e8841f0d6e4344660835f06da1ec465f874522dd346600580510c92080c8ac801f02da31540378025011e328c359855b0ace1f046608cd18d46334264ac45501320144038808f0d6e1ec43a2872d13fe1ae43cf87770d661f04351809d02a234643308c95099e34548ac814318d5346668791590286319264ac0990a1a325468c4ca98afe0f3264ad159040205740a1832918b127fe02886470c92100c20f801f06be0db41018d1119de325487d472d88aa02640288071011e1adc3d886eb0d6a1f0c3a686f5013a0544323872d1fa227fc8338cad1952050c6344cad8286316a654c0510ace42ca64ac56722dd27fe196809d0c961934298864702a211540288071011e1ad43e186f50e9a1ae43cf872f0e5a106c2108fd10d661f043aa86450c9227fc33082ef065e058c56049ff9aaa353c29383db08bd1cb603884550e5a33dc7e28d51099e16844ff472d8c8a192433082ef0b322b422dac5a1156d02761968003001601443248c95193232b4038872d22d616d464d8203003e027465882431952328c04d809122da3272654c5eb0bea156c2b38ca5098a0f3a04ec003001632541968cad0c9216d464d8c9903fe45ac396807100a219142e2855b013a328c11a825b1939328e83281b68b6b)))) (q (q (ReplayFast.packedGroup 6 0x35cc8bd8c70865f10342e48d73088e35ba077c00320b60014052815101de08f4177800b212a0144323808f0d661ad435c87c10f861e7c3aa86f50e5e11841978d731b2a1b0e7e88141028635fc6468c6f0b42416410281f4865f03bc11e82ef099e1a3c330832f0c9a1914325864902c614bc560468f8c8e4152230c005013a000c20685c91ae635d46658d6e81df191c6a78d5b1fa2133c6a840a5a1f6133c68d40058016000c82d909500a203bc2308005199e32dc63c823f011d001600280ef0006416c3238649177e1a3c55b80a502aa343c6b087570b423542052c647177e19243478ab70c8a2ae405280ef074e002c2f985eb02ae413c2d9857d15691a3e052846101de04c434781550d861cb23a3cd0f047e3582361c00320b6002c028864702ae413c11f8c9b1a3612cc26787431a2a1b0c20f879f06be0db43a383b507ae3442052c00508c203bc005800320b6425402880eb02a202946878d61047e023c35a87c30e9a1d5c8578d508eaf002c001905b212a1184028800501de3584687823f011e191c20f875706da352a5dfc133025e1a3c0aa80ef0d1e413c0a883a70006416c32385eb0c8a17d4265872d047e326c68d84b3177e16ec5e1472d8d1e054404e8003210e1184005905b212a014404786b70f621b0464f87430966350a347c00508c203bc04e800b0006416c84a80511a1e358411f81410286023c6418c650d6a452482c87c319ba081434786f50e5934b6326864700fa020c00c8047083e10e266fc00b0006416c84a81f103ea05c46768ceb0b42337a002c0ef000a335632585cc997f023c35987c10d46017a63cc0ef0016191c68e841f0eae0db465f4c67828231f262ccc9b18a2325c82c86dd82e21b723a1c051022603ca002c00b0006416c84a846100a203bc64a808f18ce34740028ce70d661f04351809d0006416c0288141229231f466a80430052422c3a18d10800b03bc6338d1d0016000c82d909508c2014464a808f0d6a1f0c37a82ef000a07c41028c58800b03bc005800320b642542308051192a023c35987c10d4602740028c7907ba017a62cc0ef18ce3474001809d18b20f7463cc1cd1a8d3166005800320b64254230805101de325404786b30f821a8c04e81c700be00940148c7918b13476001905b001634660f49119199d104e2d0841299cf000c82d800b196e32be0a18c5e992b08f48854c6788c203bc005800320b642540288647083610ac8338c671a3e34441228757011d319e230800b0006416c84a8051047a023c3ab8cbf0286319a3abc6b30f821a8c028802b0e870f5c02f4693828631ba230c0ef074e002c229844504a6333c6c69067076f050c63940ef874e0274001905b0016016432686470c9217240778451089611146c38d17198a36246bc815507ba106c20f8d5506da0bbc1fd8d6508822a3c2aa914919cd03be04e86450b9217142ad80030016416c84a80510c8e03bc3498d1d1b1208f41ed808f0e861adc23087b108421d1420d83b706ce3602349c0510006416c00590950c8a17142ad80ef07ba1d0c32387570d2611942928c950e8a1d1c3d8879f0d6e1b0c047823d196e346c0a98523193612ac08980ad01e5325602886470c8a0eec1db84ab06ce148c64a469387ba03bc04e86450b9217142ad800b0006416c84a86928eaf0144001905b0016425432285c50ab603bc1ee8743013a17248b486939a2e08f434947438c8e1d5c3ac87b10e621d1435e83b7011e0d7c1b3823d083e3452077c09d0006002c0778cbd210e32ea077c09d0c8a17242e2855b0e86357c6c4815102aa0f6c65780ef1b251d0e1ee809d0c8a17242e2855b00a2191c68c84fb02aa02946aa8113015a34b41db87430e8e1f043cf87550d8611940f580f29a5b001c84e4d19813a000c68c8d5b210e350a68cc3dd013a19142e485c50ab6014469681511a3203be05680ee9a5b191c6aa852708ca1d5c3d88745076e0d7c1b391089a330274001800b02ae421c64f40ef80a2044c68c409d8006002c0288645013a32e40778d2302a205548358c9d1a6217142068113015a156c6998d2707ba114468cc4b301e63eec1dd40ef800602740058cb90c9603bc8588d35081a1754693844b1a52419c67ec14318c503be001905b013a342c11e800b19720bbc84a80510c8e023c35a87c30d9a1bd43a680ef1a4e3f446948011081a34d42d08cc983ea16bc207440d8c8a459a008c23d05de003c0088135081a07da077c00b0006416c84a809d1a1608f4028808f0d6e1ec43a286471a660f7407783b706be0d9c8ad40ef8c8a156c2ae80ee8d2701443494c9580a2191c6bf8fd1083e35cc1af836d192931c67e88d7e8e5b000c82d8d0f001642540288647005205c400981f306be1684884409d8c9602742e74253a17e35dc2258d82814b356c0a98ca0813b0294005800320b6425402886450c9617142bc85d504a608143968233040e0824638809d02aa364c6378cc920ce1a8c6bf87c122f64332638c00319fa054c67581c91a850276129872d0412081432580030baa19142e285790016416c84a80511a3233246ba809d18e2112c8338d809a33094c39682090466192c00185d50c8a1714005905b212a014435186a70f821ec43598701011e46248c2844b18ca419c6a84cfd8226325c0e48c9e9993014403190f100b6) (ReplayFast.packedGroup 6 0x192453482c318e6101c0f39159040605b420986dd02861d3236ec2a3194a31442b380931945104e20990cf21ce104e32386491569101e2f585f30b0e192436e840719f233bc68282ef0b42104a639c5eb0be6161c32386491a0e32c46bb82a31b2e158455aca1102662942534c5eb222a193c2fb864b02a62ad40ec82bb06ae31cc0dc47578586329c1518a1114d60bbc1918d150eae2892203c2a3080e0bbc64d46dd8c9229a417786dc8e5b000c61682ef0e592ad62f585f30b0e000c32386451852313c61f8fa3156a3122356c6ad00f131a664a8c38880f19241518ca5196231ac203472d800619246148c1f0e5a313a534cd1f0be617ac689858718d2165c5344c9583b234da649cd950c9a192c2988d8d0c8e19241778c8d8a4e2ac2644c1d90575321e0508ca2990702846bc4c79800602846224c5f98be08f411d8cf698bf317c6874c75853e000c0dc8fa303b234ec639c4cf1a8504d60f8800d02ea04d467d84cf1a0531ae6358cb098e311b42ea432da0f20cb46854c678bd617cc1d385871a3631a46334c6b8b42326a634cd1f0ace33ba633c6451a3e33bc64d8661054629aa632c5f70bd607140e682bc98bf09046774c59811e409c35946bf869629ea0dcc6bf03712f0e1a581b8977f0b4c15d4ab983fe343a55ac6610ace2fb212bc6a70f621c0412b4aa78c8e191432482ef0cc22ae22dac6470c9235cc68d8d951fa20bbc2da8d7e91d7191c322864915722ac42808aa68eb308ec830475784ba07fa3a6ccef22b2316a397c08f213203ca003c08f0d661adc3e087b10d461d1400383b48e5b0a8c36ec5a1142507d636686f50e9a07d2367c4570ba91b0e18f864f0c96192469383590d7b0d2c541468f88d61752003c00700bd07d6177823d00e207d22dcc2a320e11436286800b1a2514361d3844b00163452230c237048233c2209c55d1595101e2b38aca877b413c6b0432f804a01e215bcd830be617ac32286490b0e434c5664219a1ea1bda098c64b0ba903be635822d013b08241de408d856e160a031c6490406007c008c647083d002e2f985eb0c8a416c88940059a36317c68b84cf20ce3452001c0990006002c3238005002233047e8840d1a390046031832f02a6055404680050016000c82d909500a2191c322864908c2004404e8fd10262447c05682ef15722adc09a85b90d9e1a3c3d881430886101c3488c731b1a2a546b59182813b35dc129844904310046230806300060014197815501de054c046809d0016416c84a80510c8e023c35a87c30d9a1bd43a686bd0a1a3f4400880ad026a0bbc6ac40119942329c00884128a1b353c17786dc88c3018c0018005065e0554077815320b61d5c397406380060014197815501de054c82d840d1a26353c1778062865f000c82d832f08c20014077904f047e02748438d0c865f1184001809d000a0cbc046800b20b64254028808f0a1a421c0a8904f0016000c82d909500a2023c35a87c30e9a023432386c30e5a3f443ac800f015a104c65347598e5a1b0c3238fd10016000c82d909500a2023c35b87b10d821ad43e1874d0d661f04351808d193e1d0c08984ab0eb2104c69d475980a20d7c00383c707a20172396c0051a711b0e001905b1a19143635c879f0eee1ad43e1874d0dea1b3484a81570c8e143435e86c31a9e3f440a081431aa2320c63285a100861044210807e8d87191c322864905de1b7455c8ab71fa219848b246bd9ac2324c1778205026a00340f8450d8c8e19146878c671a36347c330850d02c60574586914111d51186001809d000a0cbc005905b212a0144230872d0eb2054439880ef080b1af404741f58b42004466441319962113c65340ef81de08f411f8d4f081a3582077d05b1a1e344c2068c94811b03bc0a981330d860234031800320b600143ab808d026204cc04e800b212a01440a0814303ea112422790e5194e32246358d6d0226452482c8ce5040a00a40b881f10dee1ec434886a70d82004c02e874306be0f4425583c683eb050c0468131026619243478c9318e6110c2058405040a088c6c68a9903ea33b46b586f70f621a423abd0fb089e347a031c005013a002c001905b212a014420685c91aea32946898d6f07ca044c36e86f70f62018a361c0ef02a60554001905b0d861d5c3a3cc950e8d1d5e077815502a61b0c005800320b64254028808f0d661ad435b87c10f861ec436d86f50d821cbc098813302a60554002809d0016000c82d909500a2191c322814102861d5c089874322aa12ac14f85230a4a05ac55a85990e66356255ac29f1ac21a3c2cf87328eaf31d4628914918b11b760a08143190e31a48a490590dba3382397c00b0006416c84a809d1936339c8a4917e8d87001404e800b0006416c84a840d194a344c6a78143047a31a48a4908d19c103be005800320b6425404e8005065e014405280ef02ae1cb4827823f011e1ad43e186f50c8e04cc39786c31ae51cbe099800b0006416c84a809d000a0cbc02880a501de055c396904f047e023c35b87b10d821d1435a87c30dea191c267872f1fa2329c0a08143191231ac8a49059040a337a397c4cf026204cc32686450c9619246528d6d0e86050c87284fd0a0a115c2988ac08e5b0274001800b02ae421c002840d1a71018e353806281df000c04e800501de0cbe323832f22fa)) (q (ReplayFast.packedGroup 6 0xeee1e184c683eb416c3a380030c92313c616844f0b420bbc40681f50f861ad43ce808f18f2054c1dd8c3f0b8231342ad8c651f3e05dc61e8c270aaa2b121ddc44f000617042ae8c4c83d700140018693000a191420985c50ab610342e4905b212a191c35e8d151af2320c6b68d81047a015c22283d9011e1acc35b87c10f621d543a2846503d60eea35ec0050c8a17142ad840d0b92416c84a81cf000630b463c8c45187e313411e844300ae0d9c1ec90ba8827001400184130d27073c61c468d839e310a209c0050826073c4ff45b5a20207da209c00520b617240e78003185a0bbc36e4005800a32d402a8cc300ea025c65e84611972193c3258359013e104c667844f1319104e04f8cbd069632d402a81e90826102c5e1829f0d19104e03a809f00aa2632203c01700d90ede0208f98800b001404b906b1a6e348c04f8cf7046a01540018c390c8a19240eb8cdd02de17142ad81b70dce1f0437e8251040a081c55c42b78c8a104c1918a3a800b025c002906a83e301540db40f58c9e192484081fe813b000c3248c4f185a168417786bc800b0014324820302da025c07a809d19f503d63258097000a19240ff820302f205b400b820508c217cc2f586450b8a156c0f8815301ea0adc2ea858307e601b40ee811f076e050463d43b780aa06dc37387c10dfa0d2c12742b7800630a404f80550696340207ac55b02da007c00b8461000617cc2f5864b186233c464e916300aa02b40de85d50b061bbc1f98f950ef201b425586c5021a03d20f8c64b0c9e0d6400f801708c201c42f985eb02ae0adc0f885d50b060fcc7ca810100d907c60018c49089a07c215bc01f000617cc2f5864b186234c426785d50b0606e40848f9483e3000c614809f00aa0d2c82f4005812e001467d8d1502ea027602a8d290696027c68040058c8a17142ad809708c201c432785f70be617ac325864906b200140a982c30372027415b82ef076e00ec2ea858307e601b4086840703e2027c64c834b230a014c54187050816418a0f8c2ef00e201540ba90b30dd61ec437b81f0880f11846788c9d22c60154859907322a90ede0018649185230c460f834b0546280215bc153056d0276325864f012e0d642fb85eb0c8a17140028153058606e42ad846100e2192411682b705de33f41db809d18b50ede02a90b302ea015437786eb0ef21ec435d86f703ee102c04f808e856f11846858cef193601541a5809f05461a32052c64f045a000c616869318610016325864f012e0d641db85b5014a0bbc2ea8005056e340c2678406814b192c327809706b233bc00280a48d73028c223808e81df3454694864f0c9203ba349c0030c92027460d41358d72023a002c0550c96193c04b835908c201c432483b70b6a001417782b7080e133c1a5809f1506102c04786b50f861b3437a8135040e33ac0eb8d42880f192c3278359080d0ade01d86470bee17ac3248d31099e0adc0dc82c3023a3e640eb8d2519b234cc2aa8ab2800b00ec03b864b0c9e0d6422b846100e217dc2f58d0b1a36001404f8bc3089a0adc047829f05861adc08e87b100da1bac1f9910e8b6b193c324822d195e0bbc67e8407099e027463744078c8e192435f43b78006191c3248c2d18623e8c17786be856f193c2fb85eb0c960aec1aa81b883e307c4129c20521810296325864d0a62191c6858d1b1a2e0d2c26785271605025e32480a5197a025c3818d18812f32d41208055198601d432286490b921714662855b0886025c8ac820318aa05b412940979986172466284430c8a17142ad8cb5056e025c1db8c54856f090402a8d68814b029415b43b78b9223aa129c0971945029605280031886076469d40a5880e094c2f985eb0c9202948ac8203003e0edc2da80030e990ede2038cd4814b17dc2f580a50586101c129864f0c9a178c2f985f50e5a33541f983b700760754036857f03b23e6c7cf8295003a12840738124876f17dc2f582c30e5a193c3258649195e0bbc1db85a10e661d5c54145b58afe3e6a052c40704a60e9c3248153014a27fc1f98693002e00ec10185b48d2717cc2f5806d020232a22daccaf0d2616d455383b68d27133c34949ff8006313c7d18c49154e30b48ac874d8286306a052c153080e27fc12983a70c9e19343258a0b14d202948ac843d03b20d5c63a874c814b01c432480a505de2ac46ca8d87089e16840fa80a10f861ad4406808e9563133c5538c9294d317dc2f58c889417192c32685310006191c3228c4f1f46312462286610a4e2f92203cd7d0c921c0c203474d837204cc20944078bee17ac20382c30b921d34475c25b1a591d36326843d195e0bbc20990a9054632b2203c6490e06054c2e48253074e01c462f8407014a0bbc36e88eb1a0605d43a648eb8c9e192c26781b90eaf07641ab474d80aa054c32285c50ab617248558c871b0d0296325864d0a62191c32286491a2e029468d8527149a2f941938ab08dbb192c32685310006191c3248fa31892323462244138c8e19245098a0b08122812203c1530b92192c32685310bee17ac08482bb03b2000c7d18c49185a0bbc475425384a60ade0018c6884a717ac88a85f30b0e17dc322864904a633ec6c190d30eae44546c190d30bd617cc2c386470c8a054c6bf8661056e04cc5f64253a22a27fc2f585f30b0e094c85b80710bee) (q (ReplayFast.packedGroup 6 0x1b8c3758013033206dc1d785551dfe0fc477e44438c4218f2196c23700e605d419684431bf2082423144438886050c706444382ea110c104820703ae37f2221c23700e60bbc22181f6865b0cb474d817500e608dc0eb8e89040e118e22181f288c3050472544438dea1f0c37f8413813e08dc128440d8412081c6fe43bd9db23a341a5809f05de08dc76f807303ae3acc0b882070de607da178d09f0de906e60dc82f11dce3c5477d8f251d3e01c4206809f0779103610381d71d850ef60ba823521bd0bc61788e971dba3bcc73c807105de09040ba82a303ee1bdc37a87b10f861b0439581eb02b643f2178c237077a10341788e751c0e0a8c2098eb503ae3bd2209c09500aa05bc1098fc703690bc611b807302ea0bc47388df705de07dc37a87c30dfe082404a825085e30a8c0ba807300aa08dc1788df904122662178c2a302ea01cc02a823705de0bc2206ce8d0817050c70143bd9dd63c0c11b832d1ce20a8c0ba807300aa418437587b10dee07cc1038e8903ae3a6a196c17500e608dc17781f70dea1f0c37f809f046e419486041eb80aa0a8c8aa41b9837207ac7738f151d3e3bec6e8809b02ea01c411a832d21bd0ee63aa8462865b081410390771d8507ae0f58eea83eb1a9c3d88701230907ae0dc824103d60a8c7388e791b5239d4038809b05de05d40fb86f50f861bfc8c241eb848201541968daf1d2e3a4c738809b00e605d483090710dd604443d88e290dee416410281f2837307d40f58eeb054606e473841eb83ea07ac0fa832d1dd50d6e1af83af06a712ac2ad83cf1e350cb6120805500e23c0c177817505e307dc37b87b10dd641820facee71e2a3a7c77d8dd11c2a08d403881750136082486f41eb9d1a3a5c6fc8e9300aa09040378209209906e60388241054639e46d48e751bee026c1778175041243740fb416b86b619541a94125854639ea04ec005029a001404e90a281eb1cc43a9409d800a17ac2fb911701ea076404e40a588d210e204ec29f013a07a405280050c920d3c0aa8247063e000c3238fa3185a2c2455b82f1069a1cd43e2870921c60b1c474850713c9027604e80f5a2b20764001874d184502760ec8003185230b411d85a1013a313a052c00522ba000c0ec8c1e800b03d469d80f51a6e001409280f5037a01d409685f70bd6052c15e81e90c96193c1aa81b90816029482d81cb065a05ac1968d2100a6027c1a58cdb20bd05ae03a814b193a104c1a5840c814b001409685f70bd6052c07a82bd03d2192c092864f06aa06e420580750c9207ac0fa8461014a05ac69083bd20fe192404f834b20be023c50086b703da1ec463e86c107710ef6891800482d7052c64e809f22e903d6002812501ea000c62181d119f6075c672816f1aa211840a58ca700a60a8c0da86e70f821bf42fb85eb058634a409681e90c9e192c3248359013e0d2c500824d03da08148348d1481eb05ac0e881d7029607ac03a8645014a33dc6918d5f19ba08d404f816f029e356c6688ca30ab6157c2e283bc814b192c3278359029607ac2fb85eb058605ac03a812d03d211840dc840b0812104c230814b03d603d48918443013e0d2c05240f58a1a03d4232834b21b6417a232cc6319b2342c106802f0d59110e0f58cf1190233648b1816f20ea0ee2209c14b193a325c04f834b20be08141039069193505ae001864f0c9630e4618823706b205aa206d05b00ae207c652840d18d505ae03a814b000630c404f8c1f00a60d2c8918c1d014e043c0a78c49089a023c35986b70f821ec436d86c102d603c4079829f09fa06e21dcc0a7021e03c2092c003024a07340e78c34856f00741d142018c92080a0fac201193d06f60018c34824b000c63486df0bc6192c002814b0bee17ac16181bd03b20ee432781d5052a0d5c15b8413024a07d2209c5eb0be615fc221812d03d2052c2fa80b3029e119403584c5079a104c8508d4888cb19342f185f5076e128407241f5888604b40f4814b0bd617d403683f3098e34ec323864503ea119c29184130b423522221c6470c92450a209cc671a2507d60dc8c6b081207d41518cef0b42341a1dcc005029617dc2f582c3037a17240ec825b20d20ade327864b06ae00140a585f70bd60b0c62f8d3b0372052c0f5812d03d201d42058d0d193e080467990610dde1de435d912b1a7908061518cf283eb0adc50c41eb80a6015464c41bd825a07a40a580030c8e19146148c43183e0154120807505460274627844f0b4230b4834820122b208146138c1b012600bc3568409029e29543308c48813b01d402a80030c9217246228c790886023c35b87b10dd602740de816d02ea080c616409d8c8a0ee2002c003000a027461181d1197503be00f83a2813b027400280031872074469b409d8c96193c0f58359000a416c001809d188603bc82d864f2182072c114409d83d60274835413181f602fa04ec00503d6192c3278359013a416c19690950c8a10342e2813105de070c0e881cb037208a42098465218207d4286c09f0126318a232c44b08161b0a209c0571a7107d667e90db215904c6685850d1a26027c02b898c814b094c82f409da0b6000c3238649185a30c405282ef013a0d2c2068a8314f604c461f840914ea3134234843514e60f5461e41eb800a000c349800500061a340f58413000a416c84a81cf03e9) (ReplayFast.packedGroup 6 0x5d402a802300563c6421a8081040a07cc39d86f7218a156c87a82b31f3e1bb41d58f1a86b708ec0ba805500b61a8c84990890e561a2c079835b21851e5e089844486a702641a9844582a239e21a9c0ad00e20d4c0158f19088a1a8c37683e51e41111611d80552126422439580f321861114255855b0f423c6a1a9c23b02ea015402d86a321264224395868b01e6430c222835f06a5004e0798fb900250cb61968f028f2305047494783844e19723bcc43700fd1dde10587788ed7044c7414755803e0e7a196ceeb02ea028c04f87551b5e0cb471480430f2d0cb60ba8233022a0cb43c886a31d1243dc02287aa8eab3bac04787770eaa010c02281510ed604540898e268ed71e443d147558ed61e7a22fc6550ba9028e051845f1dba3bcc74b8755047600ec03683b703ae0f441f98f191e423ae478d8555006e15841b0873b2186081437480810d7a10841c5445f9e061ec475440a3811e028c76e8e971e3a117c3aac11f0282390a22fc7831d2e01c4779823b00aa00ec03683d101421ee4102808108421cac3aa815508be149c78f47b9847605d402a81f3218a0acc3c1c155088e3c7a051c7831db23a4c78080a3023e050471f40a3814600ec03681d71e0e3ad43b587b88f831c442ef47b982de08d412887010dc643e40f885611dfe0fc477e80370aaa06623c1c7b11d1a3a9c0ba80a303ae1e0c74447b180b21dda3d7c01b03591de604f87788eef3bac3bb81750086027c3cb47ad888e05546f447ab8ed607ca3d3ce61088e055473147778eee1e960a08da28eef05d404f81d70eee081c3d1c1411c651e861b583ce8f3f026c3bc479d8ab60f3c70c479b8136082c3bc4797846601f410287528f2705f40d64791813608cc10382188f1b181430082e88f171a5438347899e82158479843b98e560ee2206c40d0eed1e1623485d48f0708cc10387528ef7006c05c829703591ade35c90730d6d1de60ba877784661d4a3b9c6f50d351dae102807c8ed30dac1d04371a1721aa210cc171005207cc10c805a86df0dc41b785fe8ec3016c83786b68eb319dc7d347578e261c1a3a9d0dd03e51d3633f8fa88e931b8c37b42c18e0a14a2047ceeb011e0a7c3a482c08e97044c35b47499e063bac0478f53053e05d411a86b90dd243140fb82ef1d510b0678a8e971de608f4177817503ee1bdc87c81b485730ae42f882c08d5b01bc356474780aa328a3a2c0551a01130e26184c48e7f18047da432f80de0cba39dc23b21911ce63248fd680bf014402f405b80a2016a030c05100c10176028805c836b01540da407980de01e20f9c07303e5103e03a840e876b015c1da41bb80aa06ea079c05301e503de02980f6882301d420841f780e607da221c60108851cce3dc87aa8e631ee43c5472d8f721da238bc7b90e2d1b4e3e286d28d231ec434846e38f621b8a395c7c121991a2e3e0868a8e4f1f043cd471b8e761ce2388c73b0e4d1c2639d87108db31cec36c47058f0a1e0a381c7850ee51bd63c2876a8de71e143b046ef8f0a1d2a36bc7850dad00e63d280388dd71e943cb46e78f4a1e32372c7a50e911a563e486948dc31f243c446df8e621e8a36ec7310f251b6e398877a8d9b1de43d046c38ef21e42360c7790dc91afe3cf87768d7b1f0c39f46bb8f861b822efc7af0bbd1a6e3d685de8d2b1e9c2ef40398d3600e2009c69500251a4634880128d171a2c00946b980aa1d6235bc0ad01e3014c07846b5808e422a359c61f1fd91a9e32290488d270c4c7fe46438c02190a346c0491fa919d63008fae8533181414c429b8c0a0a6a339c6450ce919c6322867086131924184466f8c8a19ba320c6450ce5128e30184a289cf191c27344e98c8e13a2275c64709d5139632384e48953180c25444a58c061292250c6030941129e30184a6852f181414b429d8c0a0a7214ac605052918f63008640861f1924187430b8c920c2a183c649060d13b632384ec813b100c04e45e38c3e40622d0c6051f6d15761b983c68a1b000c62144bd800630f2231c0031861102e0018c2c877b000c61442938006306a0fac003187106de0018c4c811f3d4c0db808f03ea0a461de8e9683eb08dc0fa8e8d1bf23a4c037820902ea118a0fac40b08ca01c411b82ef02ea07dc37a87c30dfe06e404d8e1f041209420dcc1431b39023e0dc808f1d2e3c340a08e43023605041488e42811f3c0c0db81b9011e0a4c25e8daf03ea38a408d8e9a897b05d4039823705de07dc37a87c30dfe082c20942939d1a050471b811b1dbd023e775808f1b5e07d47148e9b052302c402180df20b20a4c148822883eb026c11b811503ea4362047c17500aa01cc11b82ef03ee1bd43e186b50dfe050428680b10216023c04d8255869608dc12a408f82a602c40218237188237a404f86b9011e37942288ddf097a038403f908b0e35143611b807302ea0bbc0fb86f50f861bfc8c38da2865b026c86c41b7837206dc74b8edd065a0ef60a18e0a865b3bcc120807102ea0bbc0fb86f50f861ad437b87b10dd63c3401d8055023a01b48598f210ac23c6c1f98f1d0142023c22381531e3d06de0dc83bd065a3a4c0db84658286381a0dbc34b046e3bd408e81d7036e02c401d90c101be0ebe18d8228836f00ec08e81d71d6a05bc783806d013e3a4c0388e3f015200cc1298055049a417c38087b10d22))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc13784950ebe1f325e1c25906b92ae61728674956b069414a4ab181b60b6c14b46838d061972553c4f50cb929a627a84a094ab182489e40e9890e139a071c0e9002a038a505c481200527fe30089fe94030dcc1e443a58a5e05541ab439d873a00641d249ff8cfe19724f2c4f10902128a26cc50509b12666239871d0925263624084a691d70c8c17b48e98c5e0af242dc68704be173a428c25f02d5207e23f84a4901b1a1423685348f93098c19282aa8f8b13d43e1c47f09451ee618b865c8f631c8438582ec8f5b18bc08182bc8f5713ec27347a7863e0c223d2c62f020613123d1c4ff088e13523cec6550b991e6e34385cc8f2f13fc26a479180d610023c4c35f0ed711d43b0d0110ee11d26343906c8e771a1c32e46ed8bb218e2362c48109c91b0623585cc8d7b0c5432e46b988d614aa352c0cd029114ce29988508b6b0be429ed0e90da114ce2d2885a8a5b3fcc1af446584ca0be2230c25906a9111e1b28770871b1c841b2c7b70c710d7e23a84d686a7196c21c435189e613aa152c41b083e0db47d542918056026c1f1805e84a700ec03f423d8a66194c29640f1854603c20fbc48709de143c272408f86d612fc1e34083a1721b1202dcf0300b602640fb405b9d5207dc02d8253011e016c77581f7054a3d4c11e817500aa020c2e48290854b016c0fb81530ed508f611e825382a21daa11ec76b02a63d4c0ba805501063dac2238f6c843315bc2ba85fe8423151c2ff41f79bce07dc04741eb8a2a14aa043c37706ea17fa041c073047a0bbc2da405b80b6021c04180991b7504963e082f28107023c0438082812f065436086c4810f016c04c808f0f46016c775808f012e021c0f5408b88fe1282043c12503ee371402180c102a236a40508de5015a074c6d98175010e022c02a86b7054a0a843cb807f040a10d40f98dd90dee00dc371869106ca08420fbc1d91e79049609281eb83d6024c6ce41eb83b2024c7064125824a1e920dcc7330ee21342092c1d902a2021c04580a11e76075475e8e7b02ea02b47258033024a1bdc12981f2824b05d402a90f90d22430c1af855b1f361e2204bc08f0286025c3ce8d9c812f023c775805b0372025c3cb8225061607ac6e2808b0f2e0814021807f2292050c09280b10232038435c839500d907ae3cb82250086022c0ec8c411ba207ac17780a102be046c6f2889d0ef20d4432e41b98372023a0f5c1751ba236a417781eb224207da0dcc1b908c104960ba81251c1a430410281f30dee3c943cd8e7a837307643d241259ba236a415186b680b73bac047805b024a06e410c8ef4844711d426842199d261e442328e3f02a239d4056807100aa074c0218eb502de00a419487610d461a9415282a121261a2c35d80f308f2084603e8205032a0664144853d0f1506e602d8ef500b63bac092808f1df63a4c12085b91cea01c402a81d31d6a3c1c0b783290d46422439581f10abe3c240a98f05088e1724780419b84e20a52092c05b011e36ec041c1d91de9016e775808f024a020c02d8e9b03a63a2411d807300aa0ca4351872b0e760554755405b833605d411d805b03e606e41088e0c837305440e981750476016c0f98223047601cc014820d1bee02b41a9419b83361a8c844823b218605d487b81f3040a0154039872b20b2050473287a70abe1724733419b8652066c0e98ece8337452475e4083824a06e40478eeb010637e411d817500b607cc1068e8903a63a6a041c23b02ea4524744821906520814352808300fa1aec35e84210086011c7148ea31d5a00a42aa83e3033603341c643ab8c4e19ec28a86408567046c06f4223828637f20dcceeb024a08ec0ba81b900b607dc17781431c29016e11d807300aa1bdc86290f521f20acc02d86ed218600ac01283d10756156c70b8f9d1c3106e60478eeb024a088c11d81b90282416472a4223847605d4039805505de07dc37b90c5229243d487c82b30652016c37690c300560f441d5855b1d923e7476641b9840a088c10c8ec2824b3bac047812503721e8a39dc455088e3abc2e48ea683731cec0dc823b02ea01cc02a8797028245241028da31b6607cc02190c500fe0acc3d68de5086a376401b87490aa637aa39dc1430e761e72092c08f024a1e8e6d781d91d3504960a181248f3f112462c4125811e3bac11d817500e601540928dd105de07dc37b90c521360acc0f58da902a637a422384551bca17246f64125824a1e760ec8e0c824b08ec0ba807300aa430410281f3218a0acc09281d91e4904960ba823b218208140f986f721f200ec03f9149024a10d435cc23b03b23af47a08f2b0aaa00dc3a44125824a054c0ec8f3f088e3cea092c6b903b204923cdd09b03d51e5e860807d00861e922e5c5cb0cb91dde048802500b51d4e27c865c8e9305c40f9874903311cee12d90c0881b038407480b50529028e23f9002811f023c786808f01463bd2148cf7108aa3db2051c7771dd5023e0478291011e3bac051809f1d2605d411a8df904121d4a051c0a30f3611921adc26505e50d4e089817500aa016c351909321121cac345874321860d7c25583b30f39028e0518464865b13e425140a3837205d404f81d70819023e04780a3065a3b7474b8ef31b821e5c1a9835b1e391116143902d0e6a0d321adc797013201c439d844500e202b41ad473b8476) (ReplayFast.packedGroup 6 0x355424d44e38cd2138c27986470276389c72585e10cba0c6470b4e4b8c8e392c721c25b210138e657a85a515ed389e09d908f1c663894713814d0cd213cc20a8647040a11a472185e11f7a197418c821b1caa058c71c4e57968639162d28b449c73033471c8e6b1cae391472f816100aa0904228905e9cab058c61f4e439c66389c27186471c86392e32c8d889c87191c32e8e3f9916051c6364e3780d6048a719c017040538a630e86409c4f02cc0734e2584b61752334c12d09e610540f38077086210bc03d8669027616d263acc750b4516d670c8e1f0b6a1a9436885a521d2119455d4e1f974a16945d345b58b6a2af270cc9eb0b4a27ba334c21d0cd217543438e179bca38562d2816315e937960b18af69b1727442d289d29a5707e40104669843a01dc69586689b0b405c24a4d2b8baa04b40f3868702761fb42d281630b6a29fa3f6c163150616d606682650b6a0522334c4e30c8e19a400d813d040519a610e87ed0cd217424fec9f90b4a27f261fc9a9137316944d24669843a05342ea8669187d1fb6110821d043e3d743f6814d1a5619e46c286871d763b4476289b91da5361634385571aa7058c4d24d2b8cba0d643398d531a5636146c589b9869619844d647ed9eba088410e814d040a1fb4334c6510042061c0fc86690b8a15d4315862d07ee37941c285a5137137964cb89fb1312277419385011ead1fb632e83590bc2354c6958d850c820d2c04f8237135a1fb4281905e8ea3113c3a84c1b8c2a306a3bdc0b10ef5310e02a8c429b5f17ec6f24d5f8c1a36ba6a8c02f1abd348e1ee8d229a6b354469a4cb98c0632e226cc47709b131c63428c7084ab027c12a4ab1862e2ac2661c32520190cbe048832e8e730c4439c4cb780e201d4661807300c632da706c6470c9204fc00e841f029a00126f4c67d1bd1379e1398de6998319e4660477980861de2705ce031015381e27385fd1f85380e038807308c937f634e8f869bef09e415d4ded8c3e3fda6f5c5ef1fd937a619d8cd49bcf0c4c1834de586120c3c18a8fe49bbf02c400a801d0742347668e839e9bb717ec2c14dd984e60c4c1844dc58c4e121c28d84c09b77146c0744db38092039a6d7c473097136a627a84a29a5b34b47e54da79a5a37c26a7c9b5019a2ce2696cd4f1a59368e0668be49b3b12042734d978bfe0dbc6cac5450041364e30490530cc5363634385d29b13061c1014d8782ee07126c1c6bb0dd13606023807c9a4b349431b4d7f89f2129a6bec475092535e681486629aef1a6431d4d73813e1cba6b7c147028237ea6b6d09b01e535ae25980f29ad33d6c1f08f629acb13cc21e4d638c5e0b0a377c6350dde0fa26b0c4f908fe129a691c3d91a45357e10980789ab71a1429846c78a161b6c36344978e3a125a6acc1ed1efd35563b18709051934d669a8f5a9aa30f5c1ee8f609a9f0f6c1ee8f729a9705d43a34d498f8e44d269ec60f1a7743848004d39a2620bb269ac3e31ec934ce3da8d31a05a4002696cf6307ca3d92694c6211a4f1a047f64d258d2a1eca691c3d51bb534862fc85ed098d1bbe37787bc8b7309042dc4d1f8d0e33122c2d02d051916062c285ed0b01347627c87c29a3719e432e4d198bba176425a4d178c12198a673c16f19cd345619190329a2740b41434c9b993618ea688c53f0ee5343e27987b89a1b0b9c3a6444584c61112685c61d0cef19dc7f64d07821e369a682c113022a3892681cd031ece157c7b44d038ac2159c7bb4d018cce0b0616087d099fb0c948068cfb869a1c6c3e94cf9a05a0a2267bc18b048e077a679c3130cb933c6188835899df0b9c3ac47738c2e1dcc8114ced81964092675c62f010d339e11a874699cb17e42fe818899c3080c0fe8cdf84f2337618a830899b705bc12181f099b300ec036474f8e821d3a66ac6290ce11d4620785c10d9a1d42668c053220d333e1bd85fe82ff05fc0fe4c658cf63192664ccc90e49332e66580c7019a235a665c88701922742664c70309a5331632483110cb933062e18cbd8c4a19ba65dc60b0c6932e623f862f0bfd32d63448fbe99630f3c1fe4caf8c5e1312641c5d70bb2320a63dc629067631ea656c62f098132a613b80d50535134627f84d0856f005415b4ca7834a0a72652c06b03c9328e77c8e1104123c42650c0c920491a9e31286a686cf0d9c83d4c9f8d361bcc2494c9d88123dea64dc7b5205a0bb264cc0cb192f44c41444c9584c6031c14443bb8c560eea649c3271f1d32363da902d2251322623a8494990f186c7fc4c83892a32061448c7d8e121d8a63dc67d0c8131e627d84d298eb1bac3914c7384b608b2633c26b0c1e319a635c60f18d531be7f587cc98d331a41554c6b855618e4634c69f0f7d319e17a8feb0e411ee630287b898cb14542974c6389fe134a62fc48709d50176012805d22ae0cba62dc6210c79315639987cc98a30c645e14c4f8cb60d72626ce4f028b3a740a28e0e830f06140c385fe989301cc1199106988b01540b7868a9887090485e4c3f8a4e3d7a61ec6110cc930e639a8737205a1edc7c04c35807e01b2618c6850b9d1f1e3e387b2985b3df40ef42afa24e134a153c2a70bb20aba614c6df0df5309e2bc81c498471a0432e472f80a61cba60fc04d004130762a1862d0bfd0bc6119824d05e2453a60dc32720812fb6170829697cb)) (q (ReplayFast.packedGroup 6 0x79c721831f06020d0c19f81511b8a1e2475785a502c62e945ee8bfb14ae033423a90011d1a1c34265862b0dd63b245fa47a38b4a288a3c4c7a302c62e9c5fb8be11802300c52d8789019a11d4304826320023a24383862b0d2a14e45fe4edf88ea3e147f884d09c8707e418a864919c23a7c6e28e431d5e38d62d28163174a2f745fd8e3517f13abe71c8e5b819a16945118d331635390e3d18163174e2f846008c031c6b033452a47a395ee2c945898b191612033427f8e350aae396a3c4c5ff1c8619443c2452d84b60494181812d0f8e0c54324852d085b3b442168ef28ec311cc757442d9d9e107c1b6840318ea1e242d28edf085a3a7c3b08ba517622e7c5d986090f451d860b18bdd06be11d406687608f13100c3c48efb8b4a2bd277ac5a5161d1e2606685a50f122c1263ac67f18ea27fa779ced1062a08c4181812d0f8e1924767818b083e007400c80e706da100c76f842d08d23a7c7758eb31dd6058c5f080cd06be0a3438587709c873bac0b18e429dd72c4c58c8b2515ee2c2457180cd09fe0e1472d4ed19d9e1f1c73a8ed09dbf110476cc6530ba93b4e064913c9da339ac767c46b05493b363298c748a5b049420f8303060a04b41bd83790f8e0c54324840300ee10bc2198e331d3e356c29685d50ca219fc2ff86070edb16943b686d11d73058c5d246d18d4a1b5436887b71fe60d7c31c8be88edb2c3c58e8af50eda2c12296ce9f1d4614b4759c163174d14b675186a502c61b442968be09d472c4c5928af716121db63cb876d0d493a7e33c86410bc21972719c5d50d0a371673a8e6a9b17058c4f54d1182c627ba4e9c5a513d51f1e18a868704ba1f1c4e98c75885a17524e9c6491d4e0cd42f48cdc8f8f0c0c1ac47c188e63a7a341c3c31b89138e3008682843719e4339412589e6138c27380e908e2179c2f785f91ce20494279864708063a9c3e08d8b13a6086c342867f0b4a31d45d88bb3174a2a8457a860d0a020c8c2c3c7c70c71086e4e9864709e6423c20a865d043608843478e3308d20f1c889858718ea16945d98ba515422eb459c85011a2131d62d28b9693a7191c2798ea703ce2a8c5dc8b9915ee0c8c1ad86130e221f4c1378665174e16c4342846b0ba6086c32e47c183ce19e466086410cde0c7c2d889d31b1616945508c750f822eb24e9c9d315462e645da826506b6185c39087330a722eba092c4e31ce213cc27385f90bde179c23880e9024a3a8c75c8eb29d9314fc2d985a29d7714fc34a4d1184ca344275cc64709e63a9c75c86850cfe169475d8ebd1d923abc5fc4ec98cfe3af476180cd1d3e2f94762c323158d3b0e7578c109d7b2f4c5e880cd0c12411275dcb1b15fa2c3c58e8a7f0c1a03342808265204a1d6c7c486950b2a198a75cc64709e63a9c847841503ce100c32e821b044238cc347845708d20f1c88985870b4a3aec75e816315763ae41918bfa9d7b2aac5e98bcd064616cc63a4ebb95fa2c3c58e80cd0a0240248124eb39d661a1c3428e749d6713cc323865d0632086c3478e749aa7354c70c4ea39ce213cc27385ef0bce11c407484031d463f040f3867919821904337831f0b621ae42d28eb318ea058c75ccabb0f822fd263acaab179a0d6c29f8c749d672bf453f8b170f8309941ad853f0c2e1f02751c4f309ce179c7514ea9870a3f72751cfc10cf21ae473ace190b4a354a092c4e31ce2423c27984e70bfa17bc23880e903ce3aa473a8ea302493aae12c82309d471a1c342867f1d563a8c7598eb582c62f1a759ceb506460d6c38887d304de3aca75aceaf159d3a8e0668ea2824b39d475485fd0bf217bc2f3847109e6191c32e831904360884347908f1d5613cc20a908f024a38cc2348ead878e160a092c1e71d5a04940b18abd0646300a756caad17b20c8c7564eab95062c4c57f8b251d3614040668613063e0c9c24a8a270eb60b0c3b280eb096d39d675485ef0bce11c42798e750cf23aaa759cc011d5f033474f4eab89e63f040f386410cde0c7c2e18eab1d5a04960b18abd17fa04945fb4ead979e2ab4066826505e61c84385875f0516155c24c4eab95062bfc58c8b1f024b099430b853902493aa62f38ea913de1a147c9821b0d1d38ce22087851c660e82754c4f30c8e058c4d48ea786321cea73ac67b0d7139c627984e70bfa179c23880e90c8e0c5466e865d1cea1a147384ea397b2305c74fc60d20893a6e57f8da3164937966f28ba69d2f033424a87630e12058c8008a269ce31a1c33c867f063e0cfc74985a51d1a2e5c5d88bb3174a39c451e4e8d9d2e3a3452b8e8317f13a360668be5092a3a345224e97963a058c5fd4e939d122e9c5dc8bb7173239c451f4e899d123a4c6008e8314b534ce6998f849d2703345f2849514923a363b1870920013a2660b8a6f1d07098c0668e7ba0623e1273ac64709e6139c2f383150cba17f466e80e90d0e1a1433c867f1cd60c7c2d2833f13d627ec4fc89dd131239c613787cd0f6e3e12735c9ef02c626a2271c4e31ccf1a1427986b89cab09746c644e3825a138c09d81e71c32399c2d28abb1caa2e92733cba7157a39560668e549ccb062c146438d8c120e32731c25b0f0939862c68bf49c872fdc5a980cd0cd30e1472c44e38cd2390c2714e5584ca1ec417c4e438276390a728c15d1161390e32a8e429c9b39342938e509c4f) (q (ReplayFast.packedGroup 6 0x254e5c385ad0b56254a5c3c9730b5e2e1a779c97b0b5e2e3a76fc5a70b4a16a44a84c73808a01fa185c315024a0c2c20c801900fe31ca6f6c2631bd93b462d38ae89d7b169c2d28b689d5f096c1144ea7848e08a2751c58919753a7e74b8bf70b562e0274bc5a70b4a2df2749c9d3181937ee6fd8b189d1b169c2d28b889ce308a4735c22d034e01fa733c5a70b4a2bb21bdc37b0a8d26fe2d389be9c67096c8254e07819a320c7444ded83160a1a3e7c1e50b6b094c11844dd825a03a226dc36d08310c2e092830b1c0e136a185c3150b6a399c12e8687061637b4825430b89b60c5409285b504ba399c18585a50b561a1c5c88b8f019a18247358e711471136e18a85b51cce0c2c09287830c9213745d78c0f019a3a4c53186150f9e303427184db20021c3c37990251d5e2f3a3e7c0cd1ce113760928e33062a16d4733825d0d0e07e4092864908063a3427184dd1da237b42d38b8b146e2e1430a87ce9d1b0c542da8e670616097409285a71d193a4e0fc833302763382746c68717122e2c30480cd1cd628dc738c263192d39ae19983588f9f079c2d98ec90dd61f3c332831f06b1399e3438649066e3a7c32084dd0e7317c439c4e338b4e2da270ac3410c5219025ddc9c70b4e27da2dac1251c2a16d4243830b024a1e0c5dd8e329c97405c24c4bbb9d5e2eea719c5b5090e0c2c09287831d5e38cc2d38e439c4e3032719cb891c4f03343e345b5824a16d470ac6d11c0f16946f2c5ab16d91b465b485a7175d16d609283150c9216d44ff84ef0da216946f28dfb8b562bba6f2c5a50b5637160b18b808da31b4458c8c7582c62fda5fec16316f916d618581250b6a2eee2d280cd0f8e274e2d58b8e8f8f320c77945b5861604943e384ef027616d23e3c6d1181a1d845e746d18f8e169c57645b58b6a1b423fcc5a717111f1e0b185a716f91e26315857c8617049418589f70b5627223c1c37308311b4627385fd19b916d6092830309ce0de420c4433819a1252185c5a70b4a271a092c125062a0c2c2198c7286173c1409287830616111e3fc8de4861704943e3841f06da16d41bc87831fa2100c4e9830b088d16d618a842f18e50c2e324831513fe2ff42da844100ee0c2c18f814d02a23f0c2f884cb0b4a3a3423a847317750c2e18a8307061617c4096814b099616943688e270bae184c75e4447824a0c542da87c7088d16d613c833f060d111e20f8379062a2ff432489ff0f063f44223831f029a05447e185f109961e24749847502c62f82223c649062a27fc5fe8783083e0db41bc8fd108060c1c18585e90be204b40a585b509961104223807702c63a8a4e9c7c7062a2ff432489ff024a1e0c2018c75067e274a63ac31517fa19244ff878308060c1c13c89d39cd6274c2d289e313f227ec76f89888ff338542d28ba48fdb16945fc4783862a1924343825d045208b421987830bd20c36186814d060d1f1e18a812509e604ec70345b5862a192421785cb045910b61319138824b04942168f00824b1f1c2358125085a1f1c21784f30b6a191c75385e70bc2392a29ec6a50a7a380a3e3ce67024a10b43b685b583ce01c403785b50f8e16940b1881c8f8f01c403787f90fda20d23b6c68704ba1752216c42d08d610b427b8d5a885b39c43b6842d085e0c5412d8c75046110b6738876d085e1f1c216476d9c6604943b6807100de10cc6fd476d9c661f1c73883150c920494038806f080627fc12d841f06f20dec1b68bfd0882087c2ea86511c860c0419f85ff1b8a181c3b6884d1d2e20d2721c41f003a0064073831506da19244ff8e429c6738cc21987c71ce210b612d8303062a19240928071085938ce73887c706060c1418a8649024a01c4037840313fe3a7c20f837906f60db4220821d1c66175432885ff0c0e1db4426884510be20d406684d09ce304ec7384f9989f210ac25084830902107a35ec6490d793e56176828904c6283a7c0c1631ef7056c4764f7784b207740ef82e300d93aae18c8eaa9d133a2431c4f7186da107a26cc5011775111e6008bc717c2300c306844709b13db600c841e9ed70db42504f698c120d927a9c0b301bd3d0658d816317f13cfe5a9816315c53cf65918163180127c64d5816313e107a609981e89e7704cc2324f1f9e3e2eda798c31f05513cae131828a984718046114f2589120082790c0cb22793c7e2d28bb09e3b16945f54f1b8b4a2fa278cc25b04613c3630a83250cc93c2630786369a4b14fc3058d249e0f13dc782c6850d713c0e19191351fde0d6a296c2ed205e44d2092c52d024a3c06101801f083d3bfe08184c89dfb058462c4ef38c7236163da902d0e3a3612775cf7b1fea4092766d1390c753a5e76684751d2d3b461998ce089a31dac2684ecd819a2fbc6998a529d8716944fd4eaf8c42130274dc33f05792e4e27f850117253a262c287b489a311d42684e5b892612d41e985289c6b00841408da7891617fa696cd2d1b4d389e5f58bd308ea3b0a3c4ce9b162514b612d81250a5a1e2463ac21f1d9e107c00c818b0c920c5463a801d01ce0db43e38ecd08822ff42348ed11c4e38d471c8e89067e396a744c1f919c2396a713c31517fa3bac0b18ba717ee2d4c06683851c4d2ff632483431d3d1e2620181251fa21f1c20f837906f60db400e801901ce14b4324831518ea08c421784331ab6) (ReplayFast.packedGroup 6 0xcc66f88f231d0a0cc477747c98c2a1f22538cad3064229c28b3c415087145961ea8de2a2c7106427547579f4e1d5c3e4515f88de1752634c60918d24052514c62d1f1a17fa50aca151451280e1918a02a2bb0c8c5094dc387b20f946e1515b8c5e369a8acc27504ee00827c6c27b04fa00826bcc6091f192f063048d78950b175c2494a29950a0c9c5144b958a022f025c9cb9317294556317848b04fa17fa6b1c1550a46054c6b1514f8c5e40e28a5c1030571450e191832514114506793834b1e1d229619088a4972b2e542828b9ca27f13f4472513d94ee0c9c50d4a15864a0c8c50a51378e2e1f3205ac0b5016e17fa899cc8d226944be2d388c49f670a947d9512b8c5615fa260c4c702a61302893c5ef094144960df82bea2470dac1e5511f83c630d40ee4fe18a0a3f8288dc2d90e91446634487b8a22f03b473e5115a1c60a52889c3250699444604c805ea21f11d42398afa9fc311dc7f047478e8e0a9a886c5151981442e3e68f0ca213187c693510789f6356a350c4fb0d41253e2d5894ea20316ac4e150ff8bf2120c75650fd8c5617fc6cac5431b2902961ca80a4a14f151485350fb8a0a0c2a87bc393094d43ce3ae84b6a1e311d4185c7b50f661dbc7c4830b09a543be0508c58a1db1c743bf45878c12161a873c2cd21c940fe234903ea1cb1a1c8994f6984de3da43e6478b8322098c3c550e3834206a401050df8c5a070c2a183c10b0543762d2902ea1b7098c30a8732a1b30b8c3a4473d8c5e1cf2869c5a9163143464ad85a9175d433e4ba85a91819433603583fca193055466050c78b5a16944bd4b878c1e2e1a72dc5ad1cb5431663e8498a15f42bc38350c38c36098c34d46bf9fae2fda09ac1350d7e142a157c61308ee141415786668f17186c3c58fa6a17f098c0658288921f243c2d489f6a06340c460750b984c6186c39950b78bae134a85accc3200a3e9a859c2d70c793eee80e87a88eb30b7c3ac4f8d9f1a18e205dc0bb02151dfe3bf87cb1f7542c624485fe86cb13fc30483650ee21f346319033025a0c7c6ec50af9fe6134a7ddc6130a023eea7f1c47709fa3f8a7f5c0cb1fd509261258249026942ae1c08fdc9d771d6c3058ebaa1530f0c1ff50a78382160a39ec2d320711a2e345873d0715429626990a389f61902850c62d0786160a6c6c5b11b191e063c08638a13f040c6b14c6388ea318a84ec2630c1e0aa284ccbe308ea2ea284bd095060d27a684b89e909fa277a84bc50109fe27621abd12f06ad3d5684a83088a4f3d542938f56a12b09fc1408020a11b183c3068a1c8e731ce4840508b866e0d5a843c41f087d420633e83370c813e8e3048c9692af3e8c2d385a912ad3e8e4be85af17213bce7d18ef2a03b11c42ee901c99f733ec33250798a0a345a83bcf0d064a33ea83ac5011b25407680e84a6a0e309e41a08308a0df43041fd4ff1842a3e9a6cbc649004209fc6cb4f6b8c12183c5374125824a3fc420d4125824a3fc47b5506d979e16b44b2506b8b62173a49ec5ad1279136627f84d89ed713e420f83791ed5419e192826ea0cb18b42a285fe9793141427f8bc8a0c707f47e150618c0613e468f505f88b614a282bc505178941560b1896ca0a713c424084a113ca413e1b6804b073d41360609000a097120427884a0a09314fc80850298c5617fa7f8c12509e2120409d84e69f9703044f24f9f8b4e28da775c04d0092129a3d3c4ff0ee21f343cb830ba06604b43d34125861604945d78ff10b5a257234cc6990c6d390e2d882470ba504962d281249c531e0489a4445864a1112092c30b1d7a16a4092895a86170c2c33c8e291dd640a40928fcb1c863e7c7759029024a389c7e54fbb8cc63eec294504184b631c27dec04d07413b3e2d986110cc52e1e13187a92055254e0e18b8689a3032c3e3430b9fe23bac1858fcb019a100c82084d11d9e254a268c4d11f794116235841a89a316b44b584d112dd4106607902f8b5a25f27f8c30b024a106a7decbe709a22fda775d02f205204947de830b1d9e033482085a508063fc42d4896912da3bac2218962a08319fc2d28ff0a06316a44bb502f9c4e3ef2814c30b08353b3e20f801900fa3b3a7dec30b083604947de502788ae1742640cc810935405e2808662a0230eb42c690110c711b8637087b2a0231eec37385689c530d0c71446b98b4a1ae2488c2630c321a52271c5ad12210c2e18584e31e03404478085ad175d40464ad8e5b8b4a257237ac7050dea1bcc3098e5aa0133e9c10a834c9cb711cc2808e5a9ffb18b415f4ff98c4240627cfc5ad12f53e6e0c8842d885a3e1235cc5a91271138e7cf830b1faa3e6c2798e2709c613cc7fc85ad12f619fc0b186b912dd3fe6606867f02c61ae45fb44e39ff216b4324897b09c624f27fcc649181a138c58c4feb990233b27cdc30b1f3e3fac2d284f31ff216a47cd81630d7225b27fcc67f1fe316a44ba4feb86163f967138fd49faf16a44b64fd59f7a3f2e48885ad13ed3f1e2fe830e9f8b18ac1e184c09f7f11a42e64fbd8b4a16a44874fbb88ae16c42e64fb788ae02162d885d2808b01140424fb5848e17427d7c1911f4f098c1434f9f86163e7c4a94ccf86f2333a7d1c5a70b5225527cfc30b1dbd3e6e324893912ea138e18884e29e0b1b8c0ca4f018b4a16a44ad4df79dbe254a5c3c62d1bed)))) (q (q (ReplayFast.packedGroup 6 0x307e1b78c1e801b00340da527f8ac207c2614c23f03e630a42e0527d81fe0af26a5c0731a9549ee270841ea4f31ec48db5277a4ee37741ed8f5ca4ef0f4c1eb8deea4eb0e5c0348400a0430a54810804901c149ce2d589ca9d8b3b1443885af11953b162d688698b5621a2430cec510c1242e12d91568dc33a8c370890a9d8b16b46654acd9d8a2c6a540caf506462a8248fc8a5123e16b4490492d95022b341908a6a9243299c58e83211591247e2d68917922e288c1938a7e922f0c941918a0e922b2a04192832314212296452891712420c9c49f48a5922a247c190892c9137223c45288b6911f223c44d4a71942a29c28ffcf8514cd29f6510832714f9242e29c91fe861b0c54186486b802e01fc115486190c2031c064890a90c321ac0668860a4e30424657526f8cf248ea936c6790b89024602683a280bb024402e47698096039a077c603002e03ba07cc0f9017d0ed60238768801f003c1da488f911e2242506c323064a2832935c5ad125d280e1928a02955f2abc5258321160142ce31190b2a4d31ee40714299a1c60a62876c47321da124a933c3df1ec549960e181e2a4c70fbc2be521988ea032424a4fef9f0a3fbc7bf4d6f9ade4862930c3f30ba938be10682091c5d497e12d85ce9ad317c42fd857c88970f746b4436788960d9a6edc5f11bb51bc636e86f0a4bb121c276525b8caa3892141c01f003a0a0a203c1c304b607740ef82d319b208ac2038202a48712349215097862a49640fc9096a4b3008409e8f54a4af01fc117515786360694114426984d2030c144432fa2ae0cba92ac6510ba9344e3c38d130bb61562929c60f21c23e9a632c65718c949461fe86b507fd493e3008605019a27e26a2c2d31a89493632b86512497145c29747698c061da2924c1010989491e31682c29d4f0b6487244df86423dfc1a681e71d4d0de61bc84df083d491633e831906761182921c3512483053c272523f830e07f23aac0170ea948f606087c2a2b7456c010523b8c4e1484320523983ba077c03582e8a2df053c8b7523784ce0a228b9c47f22e546ae3018647235548d627f8d16a1e7184c87986668e9f11cc309826f0a0243ca1c5c363081e1d3c1c5523380760202918c47f0f86128402582b2a45f11fc3d2522d8f8a13d4915c04b094148a6193826b05e5489e024868d01be04f418452258e0209420cdc2c7033506ee12081baa44718ac85391e500412a065908a81064e2892910c0a1080942de16681c303b9198e27f8f891fe642dc331521f867a190290ec4f90951486e2ee84b898a705040a38c52a43337cc0a18e2aa42f37240898e7ca42b006c06f40f3815a03ca909c42b09b5484627a852e849b0824119824ca41f0fbc65942b381620aca906c6892325482600a9208a41709ac17a46978d2e0952178c171040e0bc2904c01d073d45268a4821d03113f3601e8fcc86e70dcc1e752078a0222b60b1815d115948169028b1502ba22da902c16302b623d2224c455089214a2901c05300aa0ab2900c31904b208a28ffc5890ad91a4684d869108f245aa8fec31923f70b8c872411b823647e6058810aa3ef032c67c51f5820604a28f9c0db053947c604d837100bd47be0638e88a3db0b4c12f91dc9bfb37f47ee4925a25224928f5c04d035947a68ac802101a20a5a8f3c313053542a603590a88597188c165863ea3cb150c1e28582a3c7036c2524c5598aa199a8f0c5fd0be213128efc1e706b5477619c816aa3a70c5c8e9485b8b62216a8edc5b11ca9476624584c6a3af171442d51d5858a40828e9c2c50335474618c825d0d0e0d62687c6471a1d26664cc90148eaf18543ab51cf8ace157c79b4c6f8c2a31bc8064e939d1a3a4a65fc051197d4736217807f003210626cec4f11b39472e77082a31e4d47261768c7d2049428e18f90a2a38f19e43204d319a621f2a8e0d1c1058547161328fa2896f0c848db447b814e11ec25b51c3836615aa8e0c31f0b0d46fe22b879aa37b04cc8a951bb819a40028dcc0af014e12528dbc26505e946d623984b4a36713e425051b1819a126a8d7c5fb0bda0afa8d6c2650d2946ae278865ca35319e466a51a784d60c8415451a58d0e09742e751a380fe08c24ccc9990f6946865e485fb0585467e087916aa11719f4845511b862e446a052c4f90149354604a8d509a0f13bc683516d862645b28cec4f518c9466e3118681216546662358418a32f096c0d281e4a32b19ec29a519389ea14d28c0c67b09de46028c8c03d00d92ad618d8ab4a31f055429750c9a1921a9a8c6c0cd05d9462e18d865ca05718348155189818236a28c3c67b0c8a19728c2c2652307031c64b51818a2214c2845c311211517362e285cc824f040c093516589fe403269acd351bba45946f8517f820e0f24263517d857a0724161515b9f1a456a8bdc0fb057d45e631681c31d5945de07f8128a2eb15dc2ff488f8646223a8b9c62f0206131a5e4c62d0b052e56080812881cb012c0724b2797922e545f14a7194e22c9a858c48906f941a631790b09b43080c1174d078a1e03a2682cd051a0e3682498c5a712610a4e2319069052545c6287852e9b4f18ac6d3516f82aa0c22882c6550b9d24561928323122941a683491050412102a8b6c273052d45ae05380f29b57043c08a8daaa2d300440025161a2c20afa569c12506f9) (q (ReplayFast.packedGroup 6 0x3c1a041cc3f15d2137418d82050956406c2d284c309f6143c66187cb0f9a40b438b80831b15130e32d831518be0c6c07484c31ff24c7a80dcc5f090e12ac18d83150cb60814271826326820a247df84c32686139a7dfc0cd154530fe7df8319063630fa7dfcae90cb60c5451a8c5f090e0c647df84e709f645c413192f10b4a2bdc54180cd064e406a978c263122e4cac80dd01b20193efe57484dd06323efc8b8ca230b4a289a7dfc3150632130c6ddca7f0b4a2a0a261c615025a196c1268655064e447438887d3201a199427d85b11f7e130a574c65b063228d45748b1d0b4a2c92574c65b062a28d462f831b15d216945d98ac913f6299c06690010e0e43a425b812d02c6341c5fd4ae98cb60c6c62f8a3509c62ee47fc8e27182d28d6243851b264a36ea26ec6550cb60c6418a831b2642317c26e933b0b4a2bbc9968b7113962a6c51d80cd04c60a2438390e9096e04b40b18d071705137618c831b2642317c18a865b146a2864574899d14ea098c066832705121c1c7c490e9201a447427d84dc946b1954990865b267a4bc40b1917114694bc62d2831b09c612ac102934125e24d0e27d8cc30f9a1c5c0415341864a185432a8707205a3e2439a8665069a4cfe2d882470b9d4cf60b1917116f92a868dd8aa0a6774cb45c5408384c61f2467e8fdf0512467c04f823501054ce603d80de98bf317c32d824d0146147426153378b4a2a6299ac5a509c54cce98887c2a6634c24589815b11e1130e24380e90296130a997c07f25c50a2e63e828aa65b146c6dd8627029a1902995c0cd15e924867138bb2922f245c4905321a64216ac2d3831b264e138c60693299c4e2eba993c65508854bc6243865b01d24bc427253258c4e052c2625323864646da990c42118bf121c32d84a109b6317a98fc9971542389c563531b8be217a498d531d8be24c6e2fb85fd1b11490692084ea817b02f409f531988ee141425a5317864e09ba78dcf1b17dd4c56307860914954c4e2d28b5297e72c9c5f9531181a6036401052e797ba16945f052438c224b9a80bc613202d093620a9242812b025412652b38d12484287bc68725653c763158f1c83570c6c0d5508589f243da149d08505253f3608c8fcca48b0b3492251e58c5647928eec2cf23b91b1627886c4a45b11fc916530f8c1a40427f0c6131fc11dee00a877aa2cf13cc8b3506584f64192986c67f1f7d1b1e363916aa6170c447aa527787de11ba8c8c3f301e3047c8c8400da13643e400680f09bc749dc6f18f5aa61305740b188b4a60f23e4982c5ad10e94c0e06d87c2935316245b044e389c626a297fc32125fd27de2f7901893df1c5c15449c9863e4742271c4e313ed222e19e91d089c7222c17192e109c5222e44589c902ba27ba6f4c5c31bd1346e3228d1a880310043d083fea603053c2754d1181b20e6425249a99352272468852ff84d6321a97ec39109414bee27b9186a5f313dc35e52f785ce190a97ac32125e7050490552f182961e0c26452ef81921f02553c603154d4bb6342852ea5d714e42c58568939327dc34285ab13924ba627b8f6388d614d26f1cde31ec5118618c868708c124f62d2893ca5cf14fc2d9856aa5cb033457c52e3846208ac18a82028ef31de48c552e186321d22881c07322054b7e28781f7242608f2156c0ed05594b762d28948a5b7050464452d988fe1f0c250804b073e0dac26052d7866609e43d652d584d61ea2969c54d0f514b463048e88a59f323480a52cd85ae316a965c89d0afd4b26191826ea58f4a742a38fe7002e037a281c67f24bd116622c85031c514b1619e926ea58740cc81dc7cb0e3e1dbc81d5241a48204fa960c087078d4afe00b801b01c12a165428638a57b1104279841f087533163448cc4a577046c0a8923aa5730c841938ae685e3027c1a582ef05e10d9e03a8366a0bb014411a905ca29f06fc8a74f25816e3c9281cc2d320714ade342831b05b62f0a14cc2dd09ea036c25185fd0906121414c52b58b56169c60752b3863246aa62fd24118bd452e021807ea07318ac0e190392296040c2fe815509894ac68a18a1ca55f16bc2d58968a55b2c9c60252ab89f227fa7c8c6851f212a9e3428aa696f716ac2d28b7aa553069c78c52a788fe120c8bc50059f4e40147864e9b81fe09e474d52a18636456414d51d5873635fa5efc31723a601248ea4a5184e20b243d64a4da54229443058bdf0d4e183c5288a4d068a4a82528d2a114a2181c33d85190cdd4a961e192a383861602950c609253f2fac2d28bf0a497195432d924a9e3b150c1e2857c94a318245288bf10c123c725dec31b034a066a528c5c30c162f7c305860f14a218345de834507554a7600e801901bd273606480c713993eae2338faa9bc749dc1f08de29a9708ec6a5529b84c6460a94cc0cd206a126a94bc64709e6462e302918aa52b0e5490e529385ba465a87dc47721f52dce5b985ab17894a462d28abca51f07b49144fb5a02a0c943df8d790e3616c47da834ca51716ac51a502b84c647dc81541ab8356037414d489d8bf617b415d489b813e4a2a447c88f11360c94193889ca51b0c5c8ea51e784e6479a945c23921794a2620f841909e6139a943c20319ba07f22bdc5730af617fa8bac57122e94a1666e817f061d0ca63518328a50715e41e75281810e0f22395c2370e55) (ReplayFast.packedGroup 6 0x1954864825b163a17542e784ff08ae16c429486630ef90bd62cf817109ba03dc04b924b01060c64581813305ea163c58742f5960619c431382650caa0bb437087070bae3fcc87484d321460bd2370d0e105d919c62968b148c0f12847ce91728b3f03dc26e8265012e492c041865505da1c1c7f990e902c619c429690d70bae181c526813305ea119426984d7063e13ec2cf8641180519c60b8858d0caa020c04b80f709ba058c17687090f7e1c1c8748ff304ca492c69c90150bae181c526813305ea119426984d7063e13ec2cf86410ce22ffa0b8c17102c61b820b8c6e101ee025c18c87c7268638e407b809709ba0bb438390e901060c64132831b0cb61964327808b0f86028c43e87a50f5a2c140ae813311620bd418f817090fb099473d47ad8b56169457747a5944616ac50c475b80d647d2376c10305a623a2370c0f709ba099404b924b01060c6432a86e1161e2d3c5ee813305da1c1c3878ff321d21b5c17a933b2646052418f8a5717f618bc32084fb09a6135423a8427174a028c5be46e1a4960c6432a85ab0dc22b747318aea8dc316ac07b84dd012e492c32a82ed0e121efc75186e116fe398c5a846e181ee025c26e82ed0e0e43a42d2924b010619c40998be08ce3099499182f5063e1a9c60144dd862a492c26e85d9a5222aea26ec319062a058c6dd449988fe1f0c8b9931106d61282201d22f02aa05c21c6c5d919f105165018a9281fb2a5c2d38ac481ef492c18d8315063203dc4ca8163131d03de92580830636025c07b89e1071a273c07e875b191103f632d83150636020c92580970632051407b89a3071a03f44f089cf08ea04cc7f990e906be134c99d840309f6261c24c87b50da6052403b8427087e271224cc4dd09323bfa26ec9b3206e40544f68cc113e512661e1867081fb27844e7847502660dfc24c875b0ec63fcc36c835f09a60524201842709f601dc4e2843d09ba03f409f8e2a81fb122c07e8fa089bb1da424580b11f410e369258083063603dc4f081330632268c0a2865b0cb2193c23f87c301a6128406c838d09ba1ed437090351f0a261a370cd950ce327ac75189ec89bb1c7c3b7920b05ea261c2ee8c790f490e3618f832102e2261a07bc08306360c6407b8163134103de0a2831b0632025c32a813302c60e3407b899f19123fd480740f78caa0c6418a831b012e0514041838d02c604cc32d86590c9e11fc3e180d3094204fc07b831f02e2260419389ad0c4e137426392311d39137632c847f0c9e189c18c831b028a196c3e184a1063e05c418a86550c8219c44c0808301a604fc1d38153134a13742e189a689bb183c2c486e1054639ca0b8c0d908fe18bc8b9903506d617ec84f931081ef11fc32d814509421f0c06c8319063604cc32c864f140e26b431384dd098e0dac988818101ee26047c6873c81ef0c6418d8133012e183c90587210e4a1edc36b87030c6e052426a80f7084e05c226ec0eb0206319c4c0438d82c613ec27f89ad0c4e190418f86ed133e11fc9244171814626720a2d24b06360c640a2887d11090516925831b063205740ad89a281ef0c6c18c80a79336163c4d2409795e6492c18d838d0632025c54f815d10f9025e18a808309ba0b4c3d68103021a0e344e684ab040a05140a08221044e39bc7488e87014e03dc0198171012d1eb605e814d0f5921f60b1887c953f273c064888489bb492c18d838d0632273426e898694ef169c4e3438d819a2bcc18c8e3902c6196c06087c314ee492c041838d019a04cc5ce438d819a29dc925865b01821f0c54f831f071a195491d8baa953f43ac8db87210e4a1edc36b863b0aa6051c3528ba494ef030432d87c30cb60c6418a831b14ee492c62f80cd062a196c18c831b14ee492c54f49cda47a196c18c83150636273453b924b019a317a91ec65b06320c5418d89cd14ee030492587c3153d29de060898f019a1f0c53b49cd81060c649a6831b139a03344d0813308ea48f2979c4ff140d48f6135860f0c721ed438f92d526960be24e6c08306324d3418d865b0caa2732579c65b2479273606089cd0f862bda4e6c0c10c1e18e43da876f0e3e09ac9798141063e0c9c17c859f0f86273457986270c8213ec26a534d86424bce7c287b50e3e4bca9a5c59d09c54d2628b9270a68f007400c80e6a68b041c05f5035a2aa32e406f90351f194d0e56f92c38b4a2b8a857cadb0b1e2c12690c3c91a4140d61b591729a6304cc85782ec961b04cc23a8b0c9993199c0668d30961b33249054a0782664b0a4bfc97f019a281a46dc0cd11b5273658689ad15f24b9446d48d3833e069c0104883939a234c066888293ab11fc534405f87a2017a376cc8902661d6c37990e90f7a1bb417a48dba06a3222446c88d0192031c4ea488d91b603344465341817e365284fc181213d01e60498078a67b02642dc533b8642482a996c59903e54cae7138bb8810714740415309a6564c242d2815d02c622c2995cd8b264b056c478c8ed0b4a23c2990c8bd0b4a22fa978c5a51679406e46b85a511b1316e16a8c5a9f7f16945c84b719c4e2dc2041c4870cb6020c074814b195d0e361c693229deb16c42814d8b9dea2c4a54fc163153d317e0b18994987f3efc2714ae989f603ac63744dd82c62602041c4dd187e020c261850f0b4a296c0b18c3e8a1f058c52b44c38a1e))) (q (ReplayFast.packedGroup 6 0x5d411d8b3101e60d340b181411ae6409459b40f395ae16b42a4932d224203ca46dca7302c62a32433cae702c62d5a37cc9430c1e057c31c87b50e3e0b6c0a2834713623c9c50b8a2b05d248a40f3890b0b5a24bc433415f9286183c16d8145145a40542c38d790f6a1ecc3df84fb08aa1c7c389871b11b609ac88e922924060aa40ba823b16623e6c1a6815f189216b437c932c9f3704b456b813315b615246838ad8966340543df871b0b0e35e422a8adf069a1664105815f2205236e46d8a8e945b1a1416d8b5f0b564ba45984a2b94e6056c44f4a1795be056c45e49b195ce056c461494385b605145198a2f142e161c27d81630b5628ac516435b864e40543da871f13624b3c7cd835b03163fcc4a1500f9fd62d7a7facfc9145d3fce0f3920094573c1c51548db9e0e236a7f5c5a516c93f262d28a309f670c9c7c490e9201a13ec7d9920a98df03b42828c6e9f6704b46ce4fa1819a435a79fc68906b9352e193826b0c121e947c287b50f661efc60d871f0e261c6c22a92290552453404f8d4a9cff13dc8c54a0382662d2a0a2c145142e051495c8a72828b05141908a03146538be73f81131ba52eae13c8153029e4a1416142db975639bc7178bab0c8a0b6c33c83191e7d3aee17192e097572eac32282db0cf238bc18c8eba9f1719e428c852e9edb11c48c44f3f8b4a16ac3a98b2e9d771d4c2a54e159a722d724a2ce15151d24be75d85ad125e059c4a24ebb95be059c5a74e9188fe43f272acf83094538565ae8b43117a26d430691849b0340b42a982868d8b414c3624d5583823392676c15109950a0e14192c08d3b17e495342db85b61a7456ac337062219f489d499ba57e0a6a3e0c9b51a9e1f1a34ecf3f1a161f04572869d1c4e266a34ec7c115ca2b7c33c82db0c8a181418985ab15aa19742798adb24d62d545de88a7142e3e1434e92188f831f0467685a502c62d4a676cf6d0f83342c33c82db0c8a1f0456f89bb16fe266c0668d5515b240943b187092002285c28c8e1496ff18145bf47c19c5626ec16d815b117a33b43e08d5586860eaa676c2db0c8a18141898f91165616bc5aa894699ab35546764b6380f608ba5aac27305ba2ad216dcd0b05b63cfa51ac0cd23910b6e16d8d1109e628d416d8d1116aa39bc33c929716c52d5616d8d110cf21f0494b8baa969b16bc4a349bb8b5636023e0cb5d1686353c3e0454b99aa2caa2a4c60d08e609ac2a585490aa2327a2a5c60d08e618d43da871d25aa152c7ee48db8b562a1a16dcd0b05b51ee680f8a2e85b73a1c79f8d111c5e37e416d8b4d16950b6e3dc82db11b626ea16dc3190c8a181416d8f91118205745aa47b99caa1ee42d28e2709c51ee63dc82db0b4a4c840ae8b5285b70b6c75d47b98cf2191427b87b911b64cd272acb5d1caa2d3c0ae88bd1d760b6c7484ebb867a118272acb5d08ea19e4322846b09ee39543dc8b5b0b8626d46a78b5904ca3aec6444f3fa5e22ce2717ce2f1e7e3db25a6c5a516993cfe2d28f3e9edb2b7c77fc163169d3a4671389b49d0f39bc5d54e7b89ee11ac739cfb300fa3db42014e6f8b5a4b72717ce2b1a212d8e2d284e31c4e2d8a715c4f708d646526fcca8f0b4a2a425e1c2d9062e2f0a6ddd2d50a9635f2688cd11165636062d28b2e9a7316945b14d118b5633562d38b5a8cdf18a466a81550cdd252e5198f9b129533e606091e68a2314444e64cbd81b62792653c51b098932361c991b298fb032c69c4c7989f63de2633c5fd1b512636278898c98bf349c2f78da88a0f098c30a83251e1a1f2c3e6902d0e2e141c1554c0584c63faa5f2d1cb1cf92f8e342918a97c317f414b452b89ea14aa5d4cfff05d12dfe1898f90956313d440649db81b62ac42fe84a309f2194c16d8da9062e2dfc4ed8ba897572d6c2d489469753097c8af4b9d8b562a3a4edcd1123d20e444ed4b7f84ea2ac24f4c34524dd27860aa8cbd068d22164f4888513c12dae328865906b92c0e5f484ff17f12bce020806c95d70f549334abf9ec23d941e98f72851746c4066828a953f01bc03a8df895272fe45e88bb117ca304252ec133055d281e18a830693e7183498a49f189ea12a2229cf83094d0d861b0845293db41a48ad445380ae114c85d42c984e20b2415e49db9f06478a247c48f091a00824e7c5f92681273633d852e933f06fc0ed44138546104c11b800d0e0107ce0ba823b03e5263e18d8ca6930f05bc93f4981846a026c7e491f091e72cb45b5838517090dc604d8371052122164f9850513b521f682b8bfa8f5b323431a47538c061d4a3d2cf851f163c323b9c1250d8919c67178df28cc717c42fd857e880710f46c0843885eb431c86741838caa497a0b8c485267104c623b84fd0ee503de069827d0261020e925809701064c9c33182f506360c543388abf0cb6196432781711752060c06080f683072f8c099818314ba056c20188f282e32f8c0998655092203348c681830e0e29747f990e90c5e05c2338c1630cc5100e23f87c308061282331c097264e0c642ebcb1b0b4a2c8a2cfcc7d19111376099933a85eb4c9c925831b012e0c644f84183a002060c99d4171a36e4c8c0b1831f180a2f8c84c90a481ef1f0c5d440978106167c0b880f709ba025c17a85d71935181e23f86068baf0c642c6858f0cc62c1409985d68cc70c6458b45d78632) (q (ReplayFast.packedGroup 6 0x254c0dd80ff156204a43068a03092e056c46e4497819a125a501c8fd25de2eca094c8e509a22e6a07fc2d301fe01ac0a8812892a70b3412f92e1216e49944a991ed1869254e01f82cd038618b486f8a03185206b218bc3450d4d06ee0e1862d03760c5c4a992051b7626bc59f89b292a70c5c0dd81c305a6254c59889af15b626ce4d9858f13d526be4d7858f13b92cc64de858f13f50c5e0dd831715ba386218bc1bb062e2b7456cc4e30b4a277218bc31703762b649024add858e28b256cd0df0c5a070c1698b3100d607848718ec309c52a3657e858f15b11d76587858f15b906ee0dd875d11872bf42d28afe8ebb1d740dd8d8b062f070c59f41bb862e06ec4618b57151a2f142c78b40951b1824546858f113a22e25abc1c3167e3dec2c79312967f40543d987651f1218247b490170a020c7c6b948c38376230c46acbfb0b1e2d5a461c317037615fe0b382b485df2cfc2c78bb2856b23f42c788c2837706ec18b82ef0c5a070c3ae8609202a1efc38d88d5063e0ad46bc834d0b62091c951857f0ba217e4234927707e6077c0c58e89018236ac252901a91ab235445688f182b6237a46ad0150f661d947c4860921be0bbc31681c3169236047bd88d50c0623c475385b11bf245a413c92470bfe052c6d74ea78c121d940e192a30cc60e9c92380eb097217748c14df99af20c8c94848d582b623526c0c1c3202e14046b9c5b12546198c1d3924701d612ea546c16711c11f46132818b227106ee3ae90150f7e1c6c0dd831f151a35e41a685b1048e4a8c1f985d08ebb481418bc3171ae62b9c3ae858f25851d7607f831f05a6070c3168b3105de2b7c5878afd15ea1d74280826f160a1f44278870520be2bb4543825b03ba09344694ae795ce163c58e4d7385a601ac932825b0e9f24f45434317862e1ade35b80fe862f03fc18f82d3038601ac93281e1048e062c1a68735205a0a34060812a85df070c316849105de1d3c166825f25c242dc932803f185206b41388317057e1dec8104c2984f60aee19c82ba979315fc2c085e525811d3e98482ef81fe0ce48648df912a603fc16981c305de163c5e486b715ba2b643a78ae6979326cc4de874f135d0bbe6fc895305a612440e18d7305de36024a9c2d3038618b461442ef8c660b4c31681c3050a34fc35b8bbf0572254c793931d02964c7c77b82ef1d391ade1698d3f03863b846a0862d1662043414f831f151a01946ca91791792021c0a882792636053473e8ef70d6e3a72546c1c324ca0784123818b151906ee0e18ee121be0f44316855b053e3c9c15d81bb1f1a422401180690d4644446e44df98922437c0e1862d05a601ac59881e121c636cc0954a85869a1cd439b871d0f6e154454240ff85a6070c07f82b89b7709c416391609b0327ec4f5874f13b935ce5878afd0e9e2c723adc2cd0eb530a613880ff057d1d7623b862d185214142fd875c892f18e47448c970f6a15542ee8496933315444cc489d818e154c744474f88e61404316875d0bf6227415f831f01d61d3a3aec6090c5a2f242bf83a70b6212d43ae8d169a1f0b4c3ad4cdd871e10e2624c0d5004130e613c82c302963372614c50508ee0aec15f831f01d643ca5cec39126212d2631684710bf217f45e482c3074e03ac25c4b3589220a1466587c6966309f48bd44298c162f043c089990b7e16f421490ee96530c7c7b44adb8c5a3da450b85b1063e4b2a546cc3906992a2e1918d78950f434c49c4a73963a3da457e4a2d838618b41389160940709c49468a0301620afa515c1c32141285e2808bc09407438c8e949db975a389c4fa492f9e1a390c88942d985b245b41398fcf034206a420886050c923c9487e80d501a224ba4d8cf252051250e24490fc925f09cc1888fcf05b2248e0d486fb9fb645b436dc0b301c1142e1718f3e882309cc16c8ab481d30c9c8b284ff026640ea056ce1500b702b47fa80f301d2016a1adc3190ea5090e27f826322ca35246c087ca81d31a1c80a87b50f661c7c6fc83271836482c27d8fb30266280c1ad89db117648440ae892e80b703cc7fa860f015a40543da87b30e3e1c4c491832704d6306c6bc8c6b05524474914812d026603a4285824302ea079c0d780eb08aa13ec30785ad0b5616940f98c290df6156c29c80f525aa104423884af00b6139c50084f309922ca2121c26b202a1ecc389860f064e0aa43da871f245205d488e81331af2090c60d845524062d242d685a502c2440a285c71f245216645ad40e9a02a1ed438f9229223a04cc096826b0f661c4c3078327055206bc60d8d7908aa13ec29289430a1613bc07484e909ce157423885ef0bf24b542c185390a762d82285cb350b5a15242d281f30a161b6c37d4943a05a2ce450191bb0c8e13bc88c89b4924702b47fa80f3202a1ed43b7871d205a1a1c5478a89237626442d6892312862a345ce8a871a1e2a2c96d8c6292871a1c95b889f0192486424d8a8b070e4a5c54348db88ea36ea433c3171d4d02b616d8145015a3fd4079886711b524be09681331b3a2d2246dd01511b61ed43d9871f1f66482c0998adb02c62d22433c2db028a1a142c386f989f648420afc68525d103ce16d900e815b0b6c0a289430c1e057c31c87b50f661efc38f871d0e261c6c37c810d10ce161c6bc845511b609ac88e922918d2480c1548071015a) (ReplayFast.packedGroup 6 0x30a627a8d0f0c0d256e4ad85af16d12ffe3248b7e979311b47ff87a10f212cd61b28b35173b41045c6c15f1bed2cd659a8b9d17192eb62d78b2a973b16341b2815f0a952e3605e8b3506ca2eb471389f5177a25c40af8ae096af2c5c2c68ade966b163c05e858906ca057c596c5ab16592c862c78e6093d311cc8d646bf8b4e2e121b2c3650d7e02f459a8bf50b1a0b6c5fb8b210cf227a474b846909f202941ca8e6316a30dcc8378440968316c48d44b3f8b4e232a59ac16306721afc1b28679017a2c5c2c68b3505b52c8635f8b21174a2fdc4f48bc50ec227ac5de8fd69643058c59049e993d20d92590c3651642163416d86bf067219e459acb190b4e1ae47318aec96431afc05e89db177a29564b885a9180d1afe1b2858f05b6162433c80bd0d7e398c528c5ab0b4a2e3249dcfe722a91afe2d685a512f10d9649d86bf06722c3c7bd893b0d7e2c842c68b4f06ca2d04500cb7d0b4e2fda4c8c9e5173a412a35fc1630d7e24ec4c846bf82c60d94590893b0672163456f8b4115da10a62d38b1886cb24ec2148365178a2e943b089eb177a1afa4c8c3391ca110a60b18428903716bc5ba442986ca2c842c6893b0672207458e881b15ea2bf4280842886cb24ec4c8827906ca2fec5d28b3f11da28044f582c70b4245b418981a9034203048108a5514a22f72500c4d117490d96500899104f22c84305893b06ca23f45d984d10c7227ec3da82c70b420c4c38e81a90342408490c8a5117d50d965a88a01132224ec59a8b5702ce09e444382c70b420c4c1b281a90342408452888e6966b2cd45abc16711ad2d46500899104f224ec19c8b1d15ea389c4d282c70b420c4c0d481a106ca2c148108a51803a0cfc92c4a01967e2646590858d12760ce44c88b0f169e343c7bd4991964224ec4c881630c160ce44588a7f15ea31f44d28bbd150d2646590858d12760ce405e8d0f16be2a3c56f832316a226d452892f3029a05545a5925d140226425a8cb39050a1f02590c93b017a0ce458b816317e92b862d78b84927702f42c48b210b1202f419c893b15c22c440ad88ee9277058c5708589067202f4459893b0c1222725a4c48f09d92d0623483950f212cfe169862f1d352c865ff80bd0b120ce40b18b2095c32b84169806b22ed24ee2d689a7177a24ea570c0bd0b12163c5a8833902c62b82573c4ef0cb92b6e8a58230951b0c4419990e695131a1c2e4835886730ce41668850899711fc2654a2b96be1634605487d90fa2f724e5c48109e2490405984ea9323121c28e8cac92a7180c2ff864d094524fe342852a9173019c1cc83fc914f0e441be46c1a56a1b0243fd2b517151b065b889ca8cc72e4c68b457f961e48d4582457381ba312225fc4f9062e128c250839326210c5e27c84831f064c441cd84a8857715142fc85432622128a0fbc5f90ae6132a0ddc6850d81042623f8d1d094903fe91584a2817b18b40e180ff23ca02f4166825f03ba499401f8f8d057502f607f9039037602f456e80a703ee0424158c167136504260dd80bd01fe2b7405381c3221a2cc430490150f663e2408485b10cca0c7c1918317092d07de43f858f110d02f686480ff0376070c31680bd15ce12fc05e82b101fe40e40dd86b715ce40543d98f890c12070c8f2862d0b6219945e0831f09f645a40fb90af1e4214c4301847f245a27547c690fd1bbe1312298cad70b1e2bd20fbc68509de07dc8cc8530856306ec573862d038603fc15884bf8cc6160425f857e913f182427f87808ebb194c2e746b79162163c45342b183761d7407f90150f663e242d88bc1246a13ec857848724e102f615880bd021303fc28b86b6817b0ac434280ff207206ec0e191e50c5a16c445c8d7917820c7c19184fb017a1a3c18b810909a222ec540858f15110c5e13c83168213227c2c788a0817b172408482c31ab6055c13c84ef017922e615a8517117122ee91688ba917322e49168f0711770e7c4ea48b989a20bba25fc4fb097e470235bc6b701fd0ac607f81c305621604331862d0d6e12fc455c15505851ade0e1857fa25617e493842b181fe070c2d8857f1af20c7c15883178212491a158c0ff0b622f0427d8d79063e17f418b82b1195d15fe0dd80ff207215fc46a43178386042415c41bb81fe070c1e192a51bb6170c0dd85170a3a358a0ddca2b0bf20f0c65640ff92a603fc0dd8add014e0c5c0dd80ff15ba26bc7c387b30eca2cc40e186b70c1226bc31685b11af20c7c1918b49092e192413c8c39248e052c7f4830f0cb248fa24bc9910b1e265a0ddc95301fe125c18b8ae70376070c45588bb202a1ecc3b28f89151a18243168d7920f20c7c8578b4909de1394273855d02964682455c4fb11762f0224bc0ff062e254c0dd8497115622e445dc5b10d6d22e645d815b1172163c47048bb978213ec6bc8323202a1ecc7c4828520f224fc0ad8adb0b1e227c3b988ba95b722843b988e6927f2f0427d87611e0e056c499d12f11b122ae0ad82b48d6f070c31690510cc62f2224bc6b701ff03fc18b89530376410456e8fd48253091c34740ff82520c5c4a981bb208203fc55884970c12389c57a8933115606448f7449795f222dc5808b1d127e4b940c88cd4825304a4304831712a606ec07f8ab1167e2b6c0ad849711c12cfe18b8953037603fc558876115b7056c80d4129862e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37dc0dd85b102b60ad241dc71f163a24e458c85a7251e2bb45ff8a7e8d2714c417790c90d26163c3facf81150d1a4e05e80a70b1e33542ad82dd0d2607b45438d4b0e4f058c55d46b78a3233021a7c60f25360d3c47c42b58d6e1e9415a4531971a0bbc864858f0a62415449c4531817a163c66a85311aa608542164531817a163c66a85310deb2c740b188d48a63183c31c87bf0e36444c54342efa2360bba1a7c60f25362cfa177ccdb04be3f5430786870b1e029c21686390f6a1c7c6fb90c90b9e41842d882ef0b52083c607922915890bbe4bb8927064e35e2158c9d7085a2902136c9f30c721ed438e8fdd14962cd4216847313bd0596247813906a1034621684e2814f432405e80a713e6059413680d116be28bc16c8adf0e4e18e2068c26d02ca029c05e834f01a228f41778b970a62096c19287a51ed216c46188ba481a3029c0b2826d01a22f4c5018e2712962cc2068c0a702ca09b41a787f5040a02f44f9825b0c721ed43d987bd0e3a3e2415886f5215620ec3d28cc30b62173c3428bf710962124068483b961e1d1c57642b195fa20ec41e82b1179d1fd605e8a4504b61fd47c3494b863609423fac7b50f7a1c7437a90ab14ae28dc3a3c6850d1d0d3e16c86871d762f0c1a7426d8b1e059405380bd04da3f243a382ef16662b5c12d83250f4a3da42d88c31166d1d1e2c78feb014e26642c78e4484db163c0b280a704da4bc405e86330b1e016c16c8b4716ca1044239853b170e26f2136c58f017a0b6451941659a3a029c2ad89b10fea252c8188c991066235c5d78b970a6203b47c283250f4a31ac2c387b302ca11542dd826d0e261d1a64cca87064a1e947c285870b621efc27d92070e36444c123875d25da23b49778bc48feb34744d887f5014e252c64c9031021a0b748688273062616847ed814b22da030454383250f4a3e142c384550f6a1efc38e871b069a08e404f8d6296ff2dfc6fb4d639cfa40948dc883d0e5d326668e87f513620b7405e885a9363446c3fa485b868e245c79347f59a3a029c05e89f319aa3f5431c87b5205a46ec86841ed963a303c4bb8ac903da3fba1a7c0bd17a60bbc59882b52056299a053d0c9014d0ac63d28cc301a316ec15840a7869e029c30280d1012e18ac0d2825b121608c466c81df0382423c82d827323ce010c792857b09811c9e3df871b0f4a16c48898163048e30c45a7434f81a2025c12880a685633e143df871b0f4a115486a911284a318140d28b5505ba242c98e8294814f029c12882ef16620ad41a780bd0562299a1a7c0bd0b1e28cc158c60f04c63262128c0a701a21c9c12882b10c12235c94d89d08563094412d82d91362221c4d287a50b62173c34282b084a302f412d8609012e18cc4c48895147a032c744818b046233640f2825105d10b669708251869e4742053c0a705de389c59840a78e4e034442d90150f7e1c6c3d987131f121ed4816810d040a12ac0538cc30f4a1154889809f04720944380909b05b21fdc3fa90ac85b340048b587c8814f034439382d910b62bd405389b1a02a1ed481691ba90b702f44c488519c4e28f216cc09705b11c9e0688097040a156c05e858f05b240543d987bf1f121c6c7e488510f4a330c22a9113013e08e412886fd0e4e17062d285c090a340543da902d0a6246ec05342d9a5c20974343834f06b103460688d1d20610346068885b1a3a214416c89b11272356e0ad8870936316a458c886782b623e2428c55b223602f466a89b11ab5034642d80bd0c66034402d858f10ce299c6078977159207b46b188511fde2c72433c0bd10b603442ad88671ac7446c1a34cdb8b1e252e05e8cd490cf219c05e863300b6163c4a58cdb1ab724e46a5892699b702f4319805b0b1e26c62d48b191a962b124a5c0bd0c66016c2c78cd481a30b74302864904e616848b681a1035203446ca89b090b7216c4a54c979a66299a4a5cb31206202f42c7894a90b7336c2ad885b1a3a325a42dc31f10b635e268ec58f1cdd336e66d8d1d1cde356a66dcd1d1ac5325e7ea80bd0c1233541318c97150e336c192810f18d5358e2c78d5b9faa02f466a82630c12332c64b4d1d821a156c05e8d1d10a239bc4da8cdb145d3476086855b017a163c4288cd51faa336e80a87b30e263e243da902d0956098c2168289150e3c343e48fdf22d641cc66d4cd5923216a4531485185c62142656c2cd06770cec4284c7d808e08ba2dac5b503bd251633d894498930d1493e4c39816a0382337c6790cdd30a60a982c28927122c59643f79fa20fda072c0b701c90a2e1458492934701ac16981e4932b265419189a297931ad411649bf8c721ed438e849b1d1226fc271412b87ea04aa4eccb35051711d423989d90bba0a2a59ad04309252cb6317917e95c3056c0b188ee936f2cec71389b69587169c2714a8b8c5e11fc4a9434f8d0e0c7c1a7906b1af128ae2e285d086cb3a2444240bd86ca1a1405e89458c520d1428c86408d7f1a3c35f40bd95862cb41b28b3509ea180c3428339017a18cc5588b57169a28ac0af8ae1177a096c35e85cf128a16c42c68a8a969b11fc9a44ac3965a2cd41b28339017a30a45e48a2b16ae057c27a86030d0a2b8412d86bd0b9e16c4545858d1a212a2e5458ac295c32b842c68b4d16552b865708970965b163c2c48b3506ca02f40af8ab11659) (ReplayFast.packedGroup 6 0x1bd44a4806708760c7c91d840103aa076475f85530fe910ee3a78f01150a3e02033c1ed007619e43c2824708d21bd41288949017a0b740358b9501a2019c03e843b06fe18e43df871b0e9e2504780834d1bfa058c1908aa8887711a421d92bd07f610547e84a03868649ba4fac1fd02f21afa068c60b01a1019e00c83cf072e019c1fd47838f06484c1fe49df9816169460a49db817a299c2c48a6a937b37dc23480a309f20e545a880a4936f0c44343825f066a0d624d9c06b05c626c612f81e51b0e078a4d7c399072245624d4c62b078611fc260499b95e20c8454d49998bfa1302264c15502a213221c7c38f07820fea4a4d0c903db2e340f644b78c922dfa0f6c6f5096e00ec05e81ed11aa252416e8df7128211a47da920483db252437a803b017a26647c28df70f6611a47c488a5048e17442d88f0d21ba07b2452cf850f7e1c6c889834d03da16b44524999817a25024a4c6f50e9d25064a089190b4a246a4a0c5a90b5a298a46ac2730626168441e814d1fb520f613983130b423f6418347c18eba174425184a9057617bc93146f5a23612da35fc27513351a3e19e86a6896f12dc6fb458d85c6329225bc03b014e09467f28f00814f11a41ca80a514160fda01dc4b70076029c1288e86896f00ec05386bf04a302f40ddc31b1216069412d8f7d0462077c0ee82dd19b10346306860f148d029e0dd80d1014e00ec34784b71a2202f4319805b20c2094225bc03b13522d6a128c4b70b122d3c0b18b5683773a1c068c03b03761afc128803b0b1a163c05e8a611642183c131918302c6034235fc58d0b1e00ec52a44b78b4a2d62053c0a7007612dc59d858916711a3e342803b05b638ca25bc0a7007626dc2c487c08897033464042518d0a16342c7803b180e096c35f41bb8b1a163c4fa40d191ee3aec5ab40a7807616342c789da807703440dd80a7017a00ec319805b04e606ac18d86490c06094412d890b034a08c40fc8ca919b23e0c6ca81df0bfe15dc3ae85d10d6a1282068c03b1a2202f4053803b03763fd4225863300b60c543248aa7096e034228bc1f90619034630786390f663e2406882db16be2d3c56f9067168512de05384f9017a00ec0dd863300b60c54301862b08fe128425180ff0726365c84a80b122de1312068c5a50aa60342225c03b017a18cc053805b20c23442205c9cb13c90ef61de89410b4e25221dec5a90b5e2cba0ddc03b1d0d04260a084b68077029c30181bb007613d434286bd219202f4084834704b6173c2d8851713e6018c1de819f034e3e0c0c580bd0b1e245c6d480c11af23a2459843bd814e13d434280bd2192180c35e834704b6018c28b8633077a102a031d18b1216018c002440b88160ba497181c103b90ef6342825b0baa1a3c27a83bd003e006499743bd878e0ef48538755224d0ef697193110d6a12a2084c685014e13d430190f70eda32d4822918f000900ee0dd803b034a06ec01d831b014e180c084864904e6479c0d580db04b6242c11881f919b23e0c0ef91750af6174435a8d3485df180c7484109837600ec18d825b12160944118908f020b33640ef403b877a163c0dd90c9014e02f4177810513e618e43da87b3205a3e2401d818b02123a24060844b0b621bd468b857f09f61dca37acfa714cd15fe6bc8d170afe0c9441e444b833e069c7c1825b0eba128a084c0bd1312269459889b320ce26ba01dc1bb219202f41de810505de0c54324825b014e18cc114823103f2102c084803b0032112c2ea86530dea01fa41ec4d914ad1bd61c9843922ce148c092444b8b8e1d4c8af403b878e4c4401d8f8301f3425407c8020807701ec023803b08de112c6918dd707be3782084c25b062a08a40fc82310eba1744084801909061a4e35a91b300fd042698881090d6a114a084c07b08dd041617781bb077a029c31586f5033e069c08281090376069c053847f0c56096c05e863305d21a4c41e48499b86371c1ee8f32907b11fc3248603212a45d488f410982120f148f281c903963cd41ee8dc8820b18ac37a81a7033e0c54324825b0c0602f43198f1d0eba234c84a8e3526660ba4315911f020a45bc0fb46f5862a096c05e8633045208c40fc840b0e8a4b6424bc65322bd102e1748cd903c90bbe0dd83bd0b1e0bbc053840b034e067c7c1818b017a43244f9891704b61bd42318d790b0e16c40c1875d0ba2125c41e907f1cd520f6842824d01820d9224bc3c726221604229908f1791102e86480bd122e029c20585b11af21bd2205c25b0c06060c2e785d10452192c98e908f0b0207740ef92c1078e11bc8c885ef21090bbe2c781bb21920ef412d8633017a029c04b840b034e067c23f862b068e245c301883d05d20bbc69b860f1b1218e411687b319b21c4c0f181af213a0aa41358496907b3c9c0e491e502134c44084474588fe13e4646933288c70bbc2168d52881708a484781dd23ca077c1748065023e04221dec1bb04ba1a1c05383bd20c2457a1dec1bb014e20f40dd92e1234a072412e83190d0e029c1a4819f03ae069c101822d00fe1d4c20583bd08c605d404f8744907b1db49008eab08de418403d908f1eed20ee34285178a2e484207cc13701f11ade237903c8d270f142604531a67e444a177ca2314ae0ad60b3889483770bbc05385310d261adc14c858f19b6183c31c87b51076)) (q (ReplayFast.packedGroup 6 0x180c05e86330b9e1d74882864b0cf20e3c49f8e71034e3e0c0c18f7d094604dc7f382e9016a078c31883f50115034e7c184a5072203e2005c0230076029c033825b0016496c0698a51033a06941298a54833b019c01d800b24b6096c0698a510eda02f43198c730339034e01d80670016496c12d802301a606944858273035632a411881f90042094c1e0839107f5034e033825b001617442d885d50ca600ec92d876d2082432401180bd0c66034c0d3819f1f0604dc13681839f0604dc06f80210722114a09bc1830945034e91c87cf0af22ea2005c0670076034c00581370632096c496893f0405002e18d800a826f02f4069806721920d1c01d9041004618cc09b81a718e6067c7c18a510cb6025c251818301be4a748fc80b30832055c4e5852283074bf4988413784b6067491c8183038215e4971807f04a622e417481e481a7019c18a80d3234a0cd454440d380ce0c5412d802301a6069413981ab2345034e05e803b0046019c12d8315127e123c0d38e71026e05440aa812501a60c0c6ce831f1f064324820825b043e1d748098364843f16c410f4365831626a490289f306ca161a069cf831c6e034c9888d950782229a09bc1a71f060c5409b88d31b2a0f041c8837d08362644913898c891f096c05e86330f9e08c491c82e900fe452c45c85790f81118e1e19222887b136443e400b84b60694118890b0c0a2954847931d07e6160414d800b0b8e1de21d3c3a70e121efc31c84318c1e182c53043a7a2523e9c507438fa4723df411441399d320504723402380ce008c44580bd00ce00ec01190c90cf2398c09c816584b60c6c0b2890a8517094c0ef413980ce096c01d80230cf2398c8649041017a18cc09c818b02e748e47be886b038904e605e8a331aa610b4428402380ce096c01d8949004604e423485d10b62398c32a904102e6242c0d286bf0462080c03d91e701c209b609b831f043f35e4902417380ce096c01d8949004604e423485d11cc6195410f81730b89087e05e863300ce096c2e885b1007641040ce818b08c6481407180bd0c660ba43048d791782223c27d889d132a059c72680c922790676848923882e7008c01d80671292096c09c84690ba216c47318653208206740cf81a702e5067601180bd0076019c4a4863304b604e423485d10b62398c32a8653208248e411881c100f605ce90284691af22f0418f84fb026e049466e802082cb3df40d285b48273019c12d81730272181418d890b034a4c740b2413980ce18cc05e82e90272060c04b85b113e60a2c2a9885a82e7019c12d8315027209cc0d2816595b60a6a09cc03b00ce4104319825b017a0ba43e7818b240a182409c85510b4a451c4df4139999604ae7448d52804700ec03390410c66252412d80bd00d64a4c09c831502ca24fc01185c5038a17443ae923908ae062c3c182b1025628cc500889f02c62c12095c9db085a28cc4fd402380ce04e412d831502ca24fc01d904100d64a4c4a489bd0046062c0d3812b0b6202f40ce8bc109f604940b9813b169105ce05e89f30c721ecc7c4857f0cc615444ec412b804600ec0338139062a26f412d8165208201ac94985d10eba04ac0c580bd02e60676136855110fd04ae2a183c1268e15f42c08d690bde07248b7812b15a505ce0c583150832234c1588137063e161c4428e071725008e01d8067129204e418a89bd04b605940359293021a077c118807f008e0064011841902e615e492841738ab602f44f986390f6a1ecc38986c100ce096c3ae81df035e00ec10283d102e6067410f42b18276086427485fd22dd087e7658eb71b6208e48f8419d87a215442c886dd0d5601846da4173817a154c2c8878f0d7606740cc826702e61ea42388219043e443c57a421f9fbe214210cc13b09d50596033825b007611a42e885c500ce00ec731865308d204e418a806b2526059410c81a7212a0c348b7821f024a10f210cc03b08d201ac033825b0ba2077c2bc8ffe8273019c12d81390432291c033825b0b8a441210cc03b00ce04e4515894904b6291c01d8067017a27cc0359293030616c410c818b05170a2c6bc86c0851702f448b85ab0aa216944df8b6d019a138a10cc067030600ec035825b03be07042bc925125c504e6515803b00d611a42008a2b007601ac0b2806704b6398c32a8a55031611a42e885b10ca602f44f99293208204e431c87b50f661c747c4841f08720dfc136828b0cc50596234838e8273019c01d8e630caa096c23485d114a201ec0358a55033e062c2d886530ca2192c05e89f32526093424788d302ca04e4218928907f613ec1d3821904c218e45e087b50f6640b43b282b1050e46d456c4a55a122077a528c25b2105292e116819f040528ae033825b012e28ac523c93f1483080c7384a338b122942515c0670076025c4de825b13eb11a451549bd80d64a4c12d90a9078611a48669251056e1da4954823102560724911494984b60c6481f892d127e080c19a91d0927f005c0cf91a2925b0c647359200922b0d0c09b483d9996393a09bc315003a005409b8f5484db09b415847f58b8a469237ac91512590946128926e887711b428c893e84a3189c0a881ec80cf00ec4a489bd00cd07b629084c480cf37dc0f68e2b04a207b40338313068620f46f382dd13e9019e6fb81ed007619e43c2824708d2) (q (ReplayFast.packedGroup 6 0x9601280630d72018c01285a500ce16a4438816712d9019e012808500c60d0c76f40638c56019c58c88f900c6059c5fb4067a6620094315930500c7019c00580ed1d090096348863300160e8c042866d00c60ba406886350f6a40b43558439025600941a788868d57277464a88e08d23169433640638b4a018c21c45b78a7e16dc8e1466d810a4104998466380c64cc2315c8e302b62bfa305cf8303f233922b5c5a515f90e9e23884a2810b002c042863305d23d1a084c7b5205a1ecc80e8910810b4c240428941010a0e8c08486b90016034431a87b50b4e1c7c2d2815b10e2232c6ac8bff11410426042874f02b64c1a042d3090cda096c1d180d10c0618cc34284f50d7a02b408483a70ad6169c04285a51129021634280d1230a460c5088a051412176c2358085261d15ae34289891316261429d85ab261e1a444c143a789c622648c28a12821318cc30184f50d0a1af4056866d05d2096c1d180d1001618d43d987130c1604240c585a5074e265c4ee89a525fe221a084c60309ea1a1435e86350f6a1c7c2b58d330a1616944508109116115ae31a85a704b61eec373862b0a7e15ac0d781db19b208ac0f389b91fde056c43d456b8d0a15b42b583ad0b6244b44e0462b934e056c444460b8d0a002c31a87bb0dce1ed481684e30cc634cc305862b018e0eb42d588cd25d61a4623580848cdb0e8c0dd466b8b4a2c5a031c31b0c061a1427a86bd230e0d1c031466391f23254271462b818e23fa305c0c711c5171e2d2933086eb0f2c1ba84a084a317f412845b9867e2eaa0fbc5ed03ed016e319805a8b6b191c7fd45898c264c62247c64f091d039624e80e4849b13cc126458185b62d7a2bfc071153d0c06180931a845f120c84242018c9e0804117400780ae001a2bcc0af0d21154631092d886cf015c1b3454381364172285c60f2535136604f872a891f195493444399f0239446c5441182ba28821fbc5a713390e8e02e838f8c660ba41bec00b1e8d0d960638894860b1a1435e429b80961032094cba702ce236202ec1291296017207cc3ab0a2a05448f0405d82520a6c0d280f923ce1044139864906360814302800b00ba096c8648f91046201ec07080b3016237647588e851e460c7c8b78071240a027c0298f751f1e115486542b7803201ec025908680bb04a414d81a501f2479c139831b195203740068d9500ba32342b9429b8252096c07c8129034a479c18d8ada848324140ad8b24832b10644e540f9a2360c14094819501f2069418d824081f304a40ca8365060a069418d838f01f20a6c95f82b681f303e41fb41958252065413acab504ea0ada0cac12906ca065431583c3214e0ade101890a832b432415b8129177a069410282850ab6002c1a3890b211e065215bc365060a04a40d2831b0c0a0adc322862506fa0a6c1b7804b07450df60d2831b0c0a4c741be8ddb078231f41d1437d839a455a15bc129177a0c1415b810b1216423c1be4241931e2ad41fb8019081906567778f591dae3d840b78241006e06546c181f087ef0c6c302931d16c645621d7c385070623121b2c129063606941b2430582520c6c0d2830506c90e3e0d2908f039a0eba1bec34700163a147778f590546245c2d28a2722ba29ba1b2c25b14aa33641184305814e0c121a1c39509f2119c534843909020fda182c129034a0c6c485825b211e16d2094cadd223604a416e88d502520b7486483470016247c7944129a23604a20abc15714d104a618284b7060a4324342874f128237dc09488a4860b1d3c0b1932484db15cc871829c84a309d42b991d522b1087e75881411cd9078e076921b190d06ae49185a0833b2e6407688d882e7120c88a415787320e442b98f831b5104ae033911680bb070402e40f98782376a069c6550451025e06d87c480f316cc3d24067821647e42428da880bb07e40c4400d801a3e0a01dc31904b2142a018c48314d100961ca84f920064a545058483090a4ce4843402391fa225419288b0801b07e46aa400b80ce003418d800b004602f401286450cf21d4c0b24025817a00ec033800b001a096c4fa8164801b019c005825b001a175493685d0801b019c005800d11161fd2006c03b08d2019c12d800b0046180c05e863301f205cc0d3819f1f060034327865b012e060c2518fe7016202cc05a86310cd619b40ab400d8046019c31980bd0076002c12d846901f205cc0d3819f1f0631cc2e38e7123563df42e282030836094448a88d3072200340f1806b01be1292006c0230076019c469839106860bac32f800b017a3df40cf81a70316096c10283d10c660ba40eb810d01a6030495d8025033a06ac049812b001a01742dc8e77084a39e2006c2411b8236fc6d28031084a0a8c03c800d0d6106ae0958df5267a36620cec19d02563b746db81ab1db506766ff812b8696027c3944025801602f47be806704b6081401d83d1025645bc0ce821f012609b4012805d060a3c542128f12860b08d48f8426d80aa37346ea8dd11b7a00c42268425046a1ab210fce131c12366c11a8370833b3b947008ee7035636e2095c00b017a3df4182812b033906ae212805c825702f400580d10076019c820825b040a0f440d58589025506ae0d5821f1302050c74a421f828636b20d5ce091302366a0cece0102863a2a07cc067007611a4005825b0046) (ReplayFast.packedGroup 6 0x35e04285a50016354c27c825b0c1e18dc3d987130f6a1c7c816826324a640040c580c101ae0c5411884a300f6065a06bc5a502c64bd455d408582c63a5a031c6050636263c0d2825b1f22035c8d140278b4a2bf40138af50016183c31a87b50e3a40940608085000e018c3a74027810a009c00380db09ea128c254848301b6399c1cd83170e9e068c9504085810a07ae005860f0c6e1ed481685a5134a46ec57a4085804e002c30786370f6a1dbc04280c113ca36a423885a515fa26945828e67170e166c63c8f06810b183c0f540618c1e18dc3da902d0435009e2b580270016183c03086350f661d943dd86e70f6a1c742d28d8b15be2bd47ee8085162e0a8c8da83d30f01009e013874f000e030e06d806385ba263a030c3d1004e183c003800b0c6e1ecc7c4876500c2169435c8d8b15fa207457a8dfd08e6018c58b90c905462c7453991b5202e0cac0b0836080c7183c31b87b50a7e4b545aa8a7e80c318dc3da876f01b632f494a85a50481009e013800700c204344dc800b0c1e399c31a87b5205a1d3c80087b309f23e242d28d8b15fa2b7c061825700c50a8e27d850119822c72150c7bd0e0a1eec3728529095a0f9a12bc25b21922c7480b85010b62409c3c04063903a183c31a87b5205a3e9c80080330f761b9c37287b3162e018c29f83ad12220dfc2b6847907ce1bbc622845d065101ae30786350f6a0fdc81691bb1da1018603089b8804f001c005874f0542009a030c5a51c4e2bd2013c20507a20434035825b1cda37c4791802700c2026c12b42a18182183c00581eb8c6e1ed481681ea849f12048b1424195da2c3c57e8c9d1609042633d8645072a04243a9421f8b4a3e7a10dc0c103d7169480089a4836b098c7d0419d8b4a2cfa0cbcf830bfa182c0fc81af1e62281a0b7c5a5110d056632384ef17c504ae6f28bae80bb40b41318fba800f001c02e812b144d017600387a30b4a00960ad8894800f001c012805d02b205bc005860f0c6a1efc38d87b31f1237dc34284f708d624bc0f5824082df001c99841598e9e0176005860f000e18d43df871b0f663e243da871f004a020c02e838f0c0a069426f93310d0a05647c8846b125e3e920acc1590b56219a0acc15b1199017612d800b0c1e001c31a87b50e3a40b445a8c9509c6017458c815915ee16ac90c80c915de2c2424d9297070a19e44fa8ae282b3001c45a800b0c1e18d43da902d192a198c27140798b5224c2003c0070b4a06743a7400782b2069402e85a5000e3e143df871b0f6a1c7c012808309be05bc2d380790872056c5ff852a80f32e2c03c8b8482df056402e81b5037505662d280071f0a1ed4816816f0922332c800815b110d001e0b7860f004a12ac00585a51162207431a87b50f761ecc3de871d0dce3e24365819700ba2c5c29f85b70192126c10d8b1d1d9e16cc9218c3d0ad20a8c228811702b20f5c003421b82de002c30785a50c6a1ed438e81971162032424d9219160a086c56f838115da19e494b421b8b4a05bc0cb805d036b096c33c878502c9065e005860f0c6a1ed481688b1217e26920b7c16f032e16940da41e38c8a19e48c541b582b6235a0cbcefb02df0e3c0b781970b4a06762d48d5a832f1d3c0b7c05d0376017401280a302c904a62f88999077e4562068cccb200102e633c86bc806f0f5c6e54025804a00dc05c8a3f11324bbc52440b9806e02e4836803701724c1c005838f00ba034431a80250f6a02e410f8f0081730e3c0d2831b00ba034401b8025001618d43da87bf0e3e1c7438d816f017204a40cb8b45179e0e1426f849b19f22ab20cbc025006e0e3c02e80b90252002c06886350f6a1c740cb88bf1d5223e20cbc025006e0e3c02e80b90252002c068824e8253002c06886350f661d9438987bb0dce2ebc46c8b99167a2ed40ce83ad25d6078c25d85b10cc20c7c27d821b177102e60128037071e017400580d10c6a05bc094800b01a218d43da890b20823df477780b91d0a0a840cb88e302ce2f1a0cbc47301da1ea447f853911f104a6820812882df1ed438e8af7116a328457f403780160e3c02e80d10c6a1ed401b80250e3a05bc2d28895194229120b7c5a514790216239860f069d00de01b80851f0a1ed438e85a50b5221c465089628173042c0a581510172006c9434085804a3c0401bc38f00ba06ec0058037071e01744a08285040a069412d890b1efa3b5c7778f2302de08d40da86e90d7616940cb4037810a00dc2d288e0806f056c01b4085806e00941c7805d010a002c1a984731f0a1ed430783a30a5609ac96a8d250a7623da295c5a511410e8e7c287b50e3a169481280c10b52479c0d2887086a724cc2348fb511ba19e47318f00810b03b40058f47010a3a121a7c53f1a4a0eb42b682a11abd0d0e73681151be100de0058037143a009450d8891211a093e31a87b5043f1c746504037874600da042c14b0236087a01bc00b004a423431a87b50e3a19ac01b837f0b4a2bf47ee8af4806f18cc0058f611e8e0ba484686350f761b9c2db874f050a08140d2825b12163b5c7918f7d006e093c777870103623c12033c16714b500960128067010a04ae0ad8898810b019c01280850c06169444a85a7146e0e540958a69021217d47c8412b82ce295a084c46714d219541a983790a55019e012917080c7269458b853f0211)))) (q (q (ReplayFast.packedGroup 6 0xd3a04ec3c106e60ddc318809d0bfd0e8e59392ad17e613f45ed438f8b4a23ea1b0cc3500da00f414e4353810e131a149c7ed1801071e7ce8d2c813b00142868293038e0272194c3291c410d3e6d3894300410946128834f07be0f846f8434f9bde0f8c7b9432987b6386a18bcf8323650aae5f084a48537073c6ed42999be2044c74242519ec23d741f28ddc849f012c1d0424d803a00640704241881a0a7211ec5a910ed082e424820a8437094488a420b9b963d0c1ed8f3683e716945324197832e3cb20f5c5a512d9078e14a829700923eb20dacf391dc615847a441979b920f5c79a412f85360a72082c6851ec503e6233879081871204127836d09d502e61268f8c80f330746ca8a2880d7183482440638c52471a02ec25b038604141184027a64605041764007800e009c531805d0b56057c51c405d800e009c52d8163144d009e003802702be087a013c0070b4a143c5114007800e009c307800b00ba18dc3da87bf0e3e1c6c0358063017225cc25b8079158902e6003802700c601ac02e84b70c1e002c31b87bf0e361ecc7c487b50e3e16b46fb892b0d0a11ac99d892f026625f48c0896a80f30c847bf820b069901ae307800b0c6e1ed48168007004e138c131925321ae0304031806b23762ebc4f28e7b1bed01ae131800b0c1e435c06086370f6a40b42d691bb12ba01e46d44063804e001c02e8c750b5a058c4b7405d8e9e001e003805d00c601741028027000e043403580b90186183c00586370f661c4c3da871d0e3e058c5d38abd04d60c8499d8f7f234e0aac09781f302821bdc8128d6c80d7009c02e806b0c1e001c0058b1901722a0c07c8af70a9218d457f87b50f661c7c7c48197161213cc24381e3164a0c9c88e812d0f56199a0cbc71d11b503e658984f901f22bfc7c387b31f12078c98b8b2481730a6402ec02709c6098c035860f0016017431b90d70f661efc7c4871b0172065c066846b1c561a144978bb8832f138c131860f0016017486b80cd1d6502e6307800b0c6e1ecc38987b50e3e138c13190d70182494c0c580b91b524874238839b0f52065c2a692f5158902e62718c750016494c27c82630c1e435c06086370f6a15341d387a880bb138c131860f00162c6402e8fa115ed017602e82630c1e002c31b90d70f6a03048168da91f4e01e623892d280bb017454184f904c6183c0058b130c6e435c3da87b3018240b47c492950f863e9c5718aff0aae153412d8b87262e0a8459284570cf243242e98b1f0b62404202ec4f904c6183c005863721ae1ed43d980c1205a1c4c3e18fa715fe062c02e8b131b5248741cd819680bb183c00584f90c0618dc3da902d1f4e098c86b80c1045e153402e8b87073611dc05c8b09164a2ca484b406b804e01ac03c8007036a058c0318b80836b009c0358079000e16ac0b1806317ed068e27785108257121c3138ca680f3009c03c860f001618dc3da902d09c646ec095407980f2183c035800b0c6e1ed4816802709c64004060925304c6180c27a89e51b5211c4307800b0c6e1ed438f87a9060a153456284dd17cd01e6013806b1b8a009c03585ab18e901ae0138dfa80c3183c0da402780c201ac01381a300f209020d1c06b02be086c005802700d6018430786370f663e243da871f03d608f42d2816315762fec0d18f7e847b183c31b87b50e3e19e494b85a502c62aec26e8bdc83d7020c30786370f7e1c6c3da871f0c6607ac2d2931f09be062c9298d528437009c035821b09ee4934182421b800e2d54005802700d6018430786370f6a40b40f5834f0b4a46ec6a941eb8c1e18dc3da902d08fe13e425180c1200239d20d1c5991e1901863a78007004e01ac030860f001618dc3da871f034607ac2d28b1d16aa29fc6498599245107ae307800b0c6e1ed438f8679252e16945828475140629fc1358133062e0be20d1cefb01f313e498140d7a5be2752042c47f236501e627b846b098639ca030c1eb0016009c03584f908fe0184251406b810a009c03580f900f2183c00586370f7e1c6c3d98f890d0a255c04bc5311e1901e603c806b81ae183c035800b0c6e1ecc7c487b50ede1c74013808502b2025c07c85a70b4a2de45c58f0d0b2e4b6c1af4097800e035c0138085012e3af206bc60f001618dc3da902d01ae3af42d385a52376271a07cc515047a11b4313910d0756191463280f925021322035c085000e018c06b800b00d5035e042883b004d02160428e66804f0ca40d1821b01ae183c013800b0c6e1ed438e871f1bee2ffc2d285a91e02258c49392f520490ca606b81a3000e018e16e80630bee2ad20d1c21b01ae009c003824116aa183c00586370f6a16941a781a308e61c9c3078328869f058c70f43299fde0c5e2ce92d485332d54003421b81ae001c14c802701ae001c2d280c304350a8e23b891081af035c3078027001618dc3df871b0f663e2415183290b4a29dc715868508d60c5a194c60f001618dc3df871b0f663e242d282570d0a11ac4978e2b12410c5e49789fa854739d406b80270b4a389c75c42579c4e3af206bc0d7171a035c013860309ea0c14307800b0c6e1ed481685a504ae0a8c0af8a76854740047b68b8684af169c2d2860f001618dc3d98f890b2a16747868fef159238ac54b40d7804e035c120c5a5043716a482a40d781ae009a0d1c1631789) (ReplayFast.packedGroup 6 0x343c9428ba4023df412f828b1d550f86171816a833b28041f0815d03390f860ae88f884af095c99443db93860f6691a8fb7113d0f562d88c9286530ca42d6894e8787058c601413d9b8a2bba061c13d01850e0e27a860707050e9e23b91ac87474b944d6438f80160db61698f46832b102c4f2904b06da06521b7c47f0f8603fc1b743838f8a48b423f836fa53a2cb406f43618666080a197c51b18f50c1e816904c85bf033416ecc831b0a18d2163c4e3147232544664145865e1dda04ec09d028a0eb437a42a58cb608c20b9c68902e509d648c85af146d084627784e680d301a44b141eb86de066a0ddc1eb12dd06865c48be9081230320cdc17d042104e63228d88825317ec4e740698b5a206a006c069062609cc0068bbd0272066a006c1a1001901a60948069034228b400641a1a19201a2023c0471b4104a603482c7001a446c35386790b862782034c069203e01a43ac800c80d301a40948bbd0626066c0d08273060d01a603481bb001904a613a800d177a04a213ac2a504ea04a215cc62918910a9603482c7037704a433c8e63037504a609482f4847b2bcc0ef41a58ece12e20b2c1cb057101a60b2823d00d2407c0d2429d959a3042149cbd1204a2ec211ec759034b05940948ef3034a0c6c11e416585260b1c0b2429385be04a4779424d8eaa0dbc2a341f780423c9405884c483eb19c4716413983420c1a094c129027202f47a341e182aa23a209cd11b058e001a006d11b0272003403482df025d04e60f0911b001a0d1c03482dd05be18140948139034a0c6c12d8231208233640fa8f911d25078688d806905be001c1498163223601a416f829c81c307845068a7c801b446c003806905be00340708e8d13a5038600380b59d1a3032006c139054a06948f380b50ae60034139864900d20b7c30280e101460d8405240e1827200340dd40b5827206948f3831304b608c402182a5001a09cc324806905ba0b7c302824d0db603842a38309016a18c42e281f707c90d863188cce86534abc5bc400da23601a416f82dd001a04e48208007052b171c14a41f78ba211a48a5400d84e6192403482dd0c0a07dc09c81a504b60a9497191e719b2010c0ef857722ea15c40068c3883ef446c003806905ba0c4c13983db0c920b7c3028139034a096c15291e70eba08c42e8830519b2010c35a91cd03be45bc15881f707463dd476a8f5f0aaa0a52183c1fd051d04e603482df02710aae1c78902854b07e4139830c853b001c2eb42978b56233a14acbf911f6059c58d428f860e05347e141f383e629b213bc4a30f8617bc87f426d8652367a06ec0dd1b9a0f747a540dd87c60f546e74069a23601a4189834701ba19547d4424184820c9c1928a74848328141918a1883cb169460941e38b4a2fba0f0cac1162a0c8452f409d813a2aba0d4c6150cca27bc3e6409da5620c9c8a18a7880d301a40d4809c82af055c55f41ab92b616ac2d6894c83532d5446a415795d63d741ec8f5a813b09d404e412f800e29c2085c10b025e2ec204ec09d0c86027488d83470c0a37dc7c8846b0c8e001400382a514e243040fa409da236027409c8df70c7e17ac4ff84f302ae245c4a08f01035216a44b4897712da249c27f8b0c83532b146078bf701d22f9a0abc9410b4a16b4495896f12d603a44be4139a236036a097c381070a2e22085c383070a2dba06dc00705e9027603480db23e60a5c0d085fd0be209dc094809d04da08bc779409d8946194c31e4069813a01a41398ab5035501a60348643021504a688d80068217446c1fb40dd800e0f9a06ad28909d901a603481a9034a027406a82730df5035688d80d5068e223c79340d580d2069488d83470352027406e80d5242e07540e58be52282104206ac1e30ef604a40854069813a037414e82950d7e04bc12080690bf6446c2d0834703ca07840e280d523f2485c4478ec71e9a3d642aa843881ab0f0c3c485c907f5027606e8139034206a404e8f8302ad027609c81a511aa037409c911b034206940d4874d013a0754147829701aa3e0c1f040d58272069406e81a103521d3404e81d5051e0a5c06a826d08fe028c1c883bf209613042f6841b21610a3e2fe828f0556128c1fa8ed8813b0d8414b86050ae63e0c6468391074e011404e83fc87c30d1c2b983912096128429186531f52001c53883a31ead0d8614789af055504e606e82950bfa400c09c823d84b61f3a09cc0dd052a17f48018df681bb0d8406e8273156a235206ed19707c2037414b85f10272086e340863c8273446c06e81391a0a08f209cc3470296001c538813881bb0374126824f0e9a446c1a380ad000e29c47a68dd307c63d620b9c64715cd03761f080dd18ce0a5a06ec3e109ea446c1a380d501ba05cc250821b073e0db40028c2307ef001c1a383e794e23c9a0b9c5fd02e5086e1c9821a87c30f9c1f083f704e606aa1fbd11b000e1d341a38f27142a48121f0d11b0e9a0fdc14e8297055606a42fe85f104ee45641b584c1047a042c1f043f781ba035420681a121c63e0c1fb440d81ba0a542fe915907ef32346fb423d800e08f21f3c361232d0f961e484c887c30d8468243df8b5623221edc14b02a20c221e9cae1116508f611e8902878345445f5434f8a460d3a1d5c1d5036d0e9e1c883bf07f90dde2d58b82869f0e8c7a241f783ee)) (q (ReplayFast.packedGroup 6 0x136437e462ba602148a2c9c4cd1f2d086e2f8821a816f038c06f80b70941164600680de8afb16442e8859286c33244647865c86ab0d841aa443d817a352214dc57d053617246f143d3887a0f4a088c11102890c860038b2314da0c84567460b84f21bb20f2c1e5181117e61668c508bef16c48df45f59996016c44641c7838e0942160c5010582405a2f5c00d09c502fe2fc85fb017d175e1e883cc8993003499a41f5899207d22e9c0172429174605e805a8b87309c00f92828b6f133429145a180423e3489244dd89ba244a2cec615055244dc806459b8e3a40b41ed459986220cdc33e83588b1b009c3e9457985ca4b82013c7090e22009a2aece0f02863a72105c121041615722bbd095061d10f60868ae102ba2c42023c04d008d0f061e0843d17a512ce0bc800d035900161a3800485070a0c1e3400fa12641f42598451001e35aa1e0c43d078115ce45688de8ae34b0469a456b8d0239fa2aecae502b623020ced03f033915663298c4e8a93025c779453b803600540d64531817a3e3a295c31f08c1146e608829d14ba2b1a1dfcf8d004227b47068064860345cc1df9310845b0c04116406584fa019228ac5b309c50a86066876b054114462c084ff1695143e4fd80cd17651436316916089db0c5483844df819a2eda26ec0cd12bd13266f98671042638ea261d29d045d0d86116823102f20d82260c5b10ad102c613e80b1092512ee2398617193d12de2ae8cb3087d12b60c392568927070c7fe44798282454a22ec04903590eae13d914e87473e441d5874680cb122c9a2404f80ca01ec06c839b009d05c6114908f03b504de7c1813681f300341ca9003252a3eac07c8170858f051470742a18266318a135c37f0ab1016e02d800684872be41d190251601016e005800d00b507a618886491f22178428c908080b71694121845d00b607a427c84e320c2180c7e08a6f1ed62b4431b92531a761ed4060854d0f864b545ec90f708ee2fc20f4c05b09c609ac121932b066e18ec3da902d08ba07a480091fd228909ae31d87b500b6138c22e902d0e3e07a48009253228a30fc0c591fd08f2480202dc45d095a13e4121906109c612dc81785ad12de24ac48d826b0c1e494c31b84932306155c2a687b5018221d43d492950f860b1c12f805b12ca25e4150930f08ae363225bc4ad08ba11ac34384f90a6912b627185ad1c4e2572249c5ad1a7a246a121c5a5001a124c271845d048644d43d98f890f6a1c7c816868704ba07a48009253031648040f39229095a418487b8abd07b22ada256c31921b245120f4c6870632389c51f906121ee1d4c50981e914a5090e00691350f6a40b422e8493096e12ec25685ad0b4a3f544a081bb12d60c9c12144b788ba44d43da902d096e12ee8308fd5128246ec72d44b7a26a1ed481687b3095a3f544a091bb1f66396a256c5ad0b4a24aa249c45d08d6124c2d8879a892711746c9849189f63c1a22ec00d08b9123e1c28d7c88bb002c99a85ab012e062c2d2925314710a2e25380490f5e037a09ec75523d5025e0ce813d04ae2bb45fe800d027a095c4e3828b04ae04f404b89451715025e0ce813d04ae2bb404b8a37017a44d42148a97091e2dd43b08b690c0613d422e448f812e28dc05e913508522a5c13c86490f6a40b4304848f051a12444a88083154e0b7c5b44491817a085434c831f02b61bb44654097812e0c9406080cd091e2da45ba89e516f205041574097a0021c1c8168f890e6a1a1404b448f818203343e28b6884af00340ce813d04ae169c58c8163140111e618f91de84af169c12b84790c9204f45dd8bcf1bee1d8418a8aa7175d11e61458479128a4ad223cc6090b4e0a2c23c80bd027a18dc5dd8429158911e609e819d163110a63da902d0e3e009a12bc00d085211e412b813d0b4e31d40058603233a1f1427a8c0f018211742968ac488f304f45dd4257827a095c5dd4429833a04f4214441ba296368209ec00d0b4a106c2d5819d027911761828df6883711742d5841b0515117622e84f50c0616ac14580bd033a44d43da902d0e3e16946fb84e315de0c140138a9888bb00342d593350b4a389c5b6441b8b4a25145c843db819a0a342ab8e4a866b1c5481685531f4d0a2e003819d833a4324145819d248a37da145c28b1bed06ae0d589ea858f097c2e1910521b106ae4768c9514ad067600582c710fe06ac1638335033a2df46fb90f716f213fc7148d9305bb115c8ed419d866a0b1c16e92e105c6067216ec335058e06ac89a85af0f7a25b438283db05ba057443843db928e417c27d84ff0d8a25a216ec25f0b190b1e00582dd058e0f6c2d58ebb119e142c51d82cd25c10f6e4ab82c7a26a1ed481685a50b5637dc75d800d25c20b3416342dd8356003419a9273001a44d43d985ab08223e24343825f138a43dc1ed41ab83560cd4171825f194a1ada0d5c41b05ba0b3405e800d25c206aa20dc2dd059a106c00680e31079106e00683350b5627140ae888085bb002c20d800d08ba332c69982dd147911762d285ab16e244d43da902d058d106e0068335266a27ac0ae88868357218416e81aa882316b42d58908866b097c6fb83191d56410401d8cd908220cd452a44118d120d62206c4a301fe128490480de881727448008a3c8813007424943fb8cb6123a1fbc48319190f9e029857887cb) (q (ReplayFast.packedGroup 6 0x5ec0e28319062207ec07281cf03a200340e58ab90692005c0b6806d218219540e08df303ea38c47208e3d1ca600bc04a87010dc606642aa85d507ea39220e0c65b0bea0c34254417b8382039432d835d03a200340bd435d8952010472a417b957217d472740e5839e0744006803d02f615645b5868706ba193c1fd80b70ba603941db81c522ea1e721a7c37d069d0c361db845e82f700f40068fd282f305ec0bc830c875f12a401e80b684a334b489182508123024465843ab821a03b41d685d71d0247e472f43978b4a2f521c5cbd10a362fa21bdc945000d0de617685d886a7003470c433f809a0f92141c67f1c49094e25f8252841731c423686432212076420041218416228205bc0b70951037699080dd02421a04694886d0bc621cc1e6858b075a35d479b89ff203e0b941418d0b10f10a0e432886310da185c192833f08d621a2090c4f710d1037606e84f506a20a1420685ef1a4d03763408285264215e41a8839d203e096c2818d290baa037432d85e3079a34d466c92a900d90376694839d26420ebc30083051f16223c1a38f4f024212f406e83cd0aea0a0a1a8c25b0e8d0cce2d280ac85a3167c80041fd83fa1062164c2d3075509a616792d6844712241a94185819a11d40998d31214649e2056c2c904462b7c88d89b504d20b44517826306661c3c37980ad151e088c56f911b05922ce40c283bd00fa353c6448b4a84d316045ae86092262088c56f911b136a09a4517826305920cce6a7828884d3088c1348ade84470b2459c8185128e02b45478581066628bc13c854b084201f41a88b4b06f22d7405e83631b261ed487885a9205a1c743b78313044626d46a7844f051a392c0c7838a86f30ccc3dc4363817a44d21a8c4fb015a2a3c03e85111e0e2d3a199c33309f606144a38bad1e0e06140568a8f169e0ccc288807d07790cce2c08185128e33f410a800d216a26d2164c33315be3bfc0568a8f0c920b245534333830a02b45479061077906161998adf030a15e45ae41858b0202b4547833315be002c89a87b5205a2d6c88d89b5030a28bc2d39001165641846a74333830a0d24199800716b90cce0c28a2f015a2a3c18a864913fe19fc2c0800d04b6140c4da85d50b6240140c58d11086e08c20c2d01f030909a60568a8d151d06162c080ad151e2d7430480bd0c6e0ccc3da87b3063e1dbc7c48cdf025a06143428b4f16b61604688807d1696144426a8597246906160568a8f06660c7c66f812d0b02182405e86370f6a1dbc18a86491a22061403e8753169e2d2c6318b38815b09a4056858106a22b7c013815b0fa622f41bc8a2f06c63a1a1bcc67f0b02466c9668b4f2592395a1b1c58106a22b7c01387d3015a3bd47864351957202b614282eb104a209c2c08b5d015a182405e8637226614b43de818b01821c1404b8d4f084213e43e1815f1cae2d3c83a8f690a0209142248efd1c510cfe3ce86610ba909a600689b4830b0b243248aa70d0a160405e86090c6e1ed48168269169613bc03e81851a9e025c73289b485930c547434269817a160413c86090c6e43ec72b833f061218bc05e85810c1218dc3da876f0e3a40b43698825104e04b40a6814b169a2ce41af8ed3117a0b244da8d4f04d21a9414692371c96109c01783630d150cce2c0843d09f60ccc56f8163169e3c1c68843338d0e09741998cf0861f14fc25d42fd8f5a176217dc2df1c3d0ba609985d88563062c04b429b84ba457a140c4ef1845095e21082568433306c450420b8b4a228a0fec07d083d0496546805a82431724236825300da30d400b92e281cf0f347b240db959e03565468a6c80fb01f4279865505620034336807d0caa19fc343841501b6049400b927b01aa418a06dc07d0caa049420a927b02aa3d5206ac27901b501f603e84f301aa039c09d8fc70431039e2798155027613a206ac07d0c8e13cc0c28415024a138407380d5002e05542bb40e7824a17c40aa830e81ab13cc03e8647030a049427080e71a3e197420a866d01aa05540a9851d0b720c3c2bb80070bf60a040fe82e902420e5c1cd876900823ab41e381cd0c7e082a090c51d05d2001c0a984f30882430482c92750bf63ab41e381cd053618fc0908d0511810ba623483c70b9235a20fec00708be10bc0fe900b05e907f67f682e90ab9039e32c85e91f8503561bd864709e6061409283790cda347c2ff82791fda036a03ec4f300fa039c06a41858c0a33ca073c64705fe138432e86050249035603e841509e6035428f866d00fa13cc20a80d506f207f40c2801702fe191c07385cd02aa45bc0a9930b0cb2491c0c380070c3e0bd2073c66d00fa13cc20a80d5085e10ac0fe81850036005c07340d58c8e035409285e719e5039e8b78379062635bc25080e680fb13cc32386710cba0bf417d82ff06a21204246807d1aca10fc234867b074101f6279866d0ce2191c32e82ff05f60bf403e867b802e4a1a338c4f30bce0862336c4f3062a0ac4336831509e6191c33d86710cb919ee18a85e922dd19c612d8671082a234c069c3150462034c03d8d2a8ce319b418a828122dd19b633684f3062a0ac2336c00d024919ae188874882df05bc2714663803e00640d64661848e16c467d463d82664472318cff308c918b6191853089b313dc04b41b59dc2473c0da40bf829e02fc010425584aa) (ReplayFast.packedGroup 6 0x1fec2b5819482d700340d18e191f96022a0acc10100e201bc0ac800d0346386429e8e1e82b304a4038806f106e05ac39286d70d4a05620b5c1291c060562080c1630201056600687fa82030364038806f001a0562041c65506360c540418163012a03643f78803102e380c38887d302ba09bc98b87d7216604020acc7ef1c061c9436b86a5102a3f2c0a44129840a025406c81291042058c42684ef02b2203442984e302b6343406e41298252025406c807100e605ac0bd867f0302200c3f782f724520b2c080418180e201cc47587eb0b4e4a5c402417b82d604a470185a5101505e60b185d882d7025403a80730e461bac0b2cec90bc614ca094c16502520c5404a80d702d627fc277816d82c621320b5c5a70b4a20aa0b2c12901b220842d3881282530c5404a80d709e627fa091c4f5232627c435a8f970a5e053c2bf41078196387a080c7ff06461ff206fc35f1065036655c809481af383465b40b180e201bc3528149014703240b7409590ae169442e408d80de1a92045c7b11c05021e2d28842810b0ea43a8402f8cd60214864825f0ab2021c97086750d0e04342ea802f03ba447c01f8663207e11b41f981ad0832006c85384630bde18ac272834e805f021c086802e810f097c0b58151242d021612f86870b9e02144d8833b0b89021612f810d010e0d2412f867525c207fc045903f246602140e58ee1011a0cf4872845f07e63d1c2b08f34811b072c12f86870baa0fcc2e281b48117043461a810d04be021e01781dc810b07940058f111c223be46518233012a24a44bc87010dfe07bc87c86af03e23b840e58ec104ae354203fc16f05da048202ec3791c3100164ea84f501ae3dc402e80190106180c553830500090176685805c80f3020c3a9804d0aa1017600c805d00f2001a02ec05d0c4e11fc08081ec80bb017403cc04d0c8a020c33e8753233a0a6a02ed19d052901364d4805d258a013202ed1d7009b3fe405180478032001c749404382f2008200cc47f0c5e01fc00c80430096011c026805d0be6037c4a9405d8032180c03f80430096011c317847f02fa07ac1dd8107183d011e045881f0c9a012465c804708fe06041dd404b8096010c00c817b00fe18bc23f860300ba01e465c819b03d6275400692c70986129c12d849680f300341c18065017a0a5202ec04b2236017432585f880bb010c00c807f0c5e11fc3018cb903d64b1c02e40659a8e075c0db405d8032020c23f84a71ac2194c02e404b8032069c03f804b00ca021c03c8084810f01fc0258cb90c5e021c0e18107058605340944087809601fc177406588fe01fc301804b183a0e7c021801900ca164405881d3039d019623f807f0c06012c60e839f103d0176166825918e60d52025c01908fe1934775804b00ba007403281bd0392012c8f2805c80cb072c911405d8be618bc8b48155011a132a025c3c522d2055423f80190c9a3bac2f9807f0c5e254c0cf81f6808701fc8b9922f0086012c1e2816d22e611fc301857b0e79012e8b986030c0e0f243268cea80330064025805d0087010c16483008097012c00c810300fe18bc041847f0c06207c25080d90c9a495c111818726210176025801922e6040c3aa920906d64c4401080410245012e00c810308fe028c042832d0736070200cc019008611fc02584a101fe037a025c019008601fc3268cb91352011e00692c68087028c03f862f010611fc30187c303c2207c545864d07320194177816480330064041805c80330064041847f0c0618bc0238043045e01fc65c8547030e3aba023c04308fe00648ea808303a9006602187c502f611fc02384a70c9a012c23780188097094c056404780fe020c3aa804b0c92011c138404b8c5e180c1268cb8803301fc317808308fe180c65c824d0032021c0b2401980fe32e4317808308fe180c6f1806d00320592021c04303f601fc0fa8cb90106012c1164253812e34e2025c04b00fe07d465c81fb0a8a3482116c05d0a8d07ee03f81f5009618bc301822283eb012c0e0847f0c9a12820e0c07f0c5e11fc2638caf06d60f2403c816d82aa45a203cc47f0c0605b403c404b8382012c06f41d58c9209c20e0c17b2096060418684f9056d0606083859082f701fc317847f0c0605ec0e08103259a0b5c15f864b030212620e0c17b0f8611fc07f81c101bf00340b680de82cb151c0cd8017095901fe0b2807f0381059603f827b04f2020c0fd81f50206021416991f504a6106c0b281d5045909c612d806d14a907d60fd827104fa09ec13c80df0d1a07d4186c0971d2507ee40f807f83f609ec13e830d00420e4c03f430d84f609e40418da104b6292a0fdc27b04f2020c02341f5810611fc03d91d5009236820b2c1d702c9010e0218083255107861c8881e839f041c13e847f0c5e4764250864d1972073c204856f0eb9073e23f84a10c9a041c30183bb12750706045817b8ca6316a032c16d00ca18bc2458107029e13120b6c1c102f605b400680e3072a34a400d904123d615220e0c62f04fa041c24581c1098a05548be41c1801a05ec083862f091613140b680e3072a025c0e0901f05290706166810704fa07820bdc16d020e09f400e8015003618bc00680e3093e07dc1b781c3115505b6169827d020e23a400e8015003618bc0aa81f681cb02f431d402f867200bc0e88748805f))))) (q (q (q (ReplayFast.packedGroup 6 0x23402d8431008a05d40ce800d0c8a062c038862702f905d602d868f086204fc56a806b0cbe00b41e8808d0cfa00343228174808b016c31985f50c6a1ed4816871d1f2a01120bac319009a1d4c1588070825732b434789b3005901c6005863500e21ed4816876f025606dc4cb413f8d1e002c035865f005a0f44046800d195a016c218903f012e062c21d89b300b618cc2fa86350f6a40b438e828d008b32244e8402d911619f40ba802d06220cdc0f48357012d00b60ba8519005a05d433e852e805b05d465692c5219201ac00684f509ee13641e680450016198c29d8fd9083a04fc6d98d87005905d612f817500160b8c7a341b7a37a27720bac67d0baa0034656805b219210c400586350f6a40b43d9876500d618cc0f085ef0c4e16640ba80c10bea129419681b683c3115c656805b001a4324218867d0c6a1ed481681ab0f0213ec90f417d88fe05f20eecc95141d05d603f8f9500ba26244f18fe313b901ae28f806a825744a42168a0e80d704ac035817518f6075602d800b012e062c929821f14c505d633e8174825701ac33e812b02eb13cc7e085e1243d04ae63d805b001a2eea035cdf70cfa04ac03585b1067a19ca095c00d18f63674030c00b1faa25040308f0080d7330463d817500b60034096814b025610c400586350f6a1c7c7ea894124a60b7c69e82631e02030494a80ad00d616a410782f9158901ae4b9896300d625c20bac51f02761ce2054c6831365024e30b89e8805b3bbc7b28e231e163ac47b78e6d012600b411d817501520d9a0e7c629068a30a432041cb872e2f320b2cf0d1986115419282630e361c2434f834d1f4e3f7c04f816483831484676923a837b259c187897a836f04f404b417d8c0605f419f845d094901be037879e836b01bc12a401380de004a0d6c06f0d15066e0378542832b01bc44d413580de04d20c3c06f2441060603783e682f701bc83d416d80de32fa0b5c06f049105960378ce682b301bc1dc414980de3342094c06f1885048e037872e821301bc62c410180de101207cc06f2179037e03790ac806f3cbc01b8f3681b330445fc80e9158d02c6239850118a902962d28ba0811b4a7c0468d0b1e35023604682db207e32b402d80d6811b018c052800d011a2b0c4e1408d8162023206bc0d716f102c615880b081af169c5f340b184ca002c76640a580c6003416d80a5266a278a052c0b1014a002c06c80d714f5036608480a5001605e406bc41f1936030411740b18cf202542d68e631c4e256204ace27173d018e00383410c5216e4031408d956e169c54a408b81f2025a043c2e5005d020e7cc841880f301e410682131a1101e6669820919ad01d62ad857c80e7223405e85f480e30bf470c406f80e601bc03885ab105d01c62d2807280df01cc2d2806f02da01e40378349000e01c43da83630106217a038c00d0ede1c7c27b807300e201d404585ad00fa1fa4422830506be180c41a407390a6048c03c806f0692001c04385a910b21f9c03987b506c501ce06b806f00e201d4039871f0ede23ac405831500fa210c1af879710662a9c4254087a19214cc04387b50f2a1c7c006807900de0d24003807500e6214c06c853f06822d042d1408780f2002c31d408380f201bc1a4837a80df01e4037800b0106021c7848800810701e4037808300b616941b1885f1bd20232043c07900de0d8c05e8083010e2162046cea30a65021e6f48cbb0a6501be04187b5012a003438f806f0c0643dc27880871a3e0362043c71f00f2021c02d406f8e3e1b4c03780df011a201c70187f0811b01e402d871f0da601c4039808d0fd602c42d682f7059e14ac3ef408d8da601c404640df824a01e2037c07100de1fdc3528832812b1ed43b7807900e201d40068101012a2a3402d80df108504063da871f001a01e4094810100b504a606c885320c2048e2d3882a82031c7c2d28a8d0115036670587f6812b1dbc38f807100ea02540808e0301b1021e2d6808682031dbc38f88071c06025206cc35f1011025603880750fe20d7c3f9408b89c6380c407408780f201bc03981250fc2380c3ef8bdf058a474c94684b320b23812041c81d0b4a208203cc07901b2021c3eb800d0fde025404186d50e16325480f87fe810701e406c80870fae00343f7806f018e01c40a44079810601e404581630fc5022e0418079012a056c97b87d4810f343404a4083812a34340ad85a90fb501e6080808b012a0364038807500de020c04388471046213c03c883706be1dd436c815b0d4a05243ee87fb01820c6c170821b17d901e604a8083010e213c340808b108e035c038807500de13d403c884108ee135c3ba86d90292030409140878106021c42585a51099021e04a8681011601c403a81290f321c0c0b2808709aa13ec2d285a71e0e20aa043c08b010d04a604a8681011604a40ac816580e201d4422835f09aa1be441a415980ea01cc76491090a6504a604a807500e61dd43888165012a180406b80d900e201cc410885311d6203c18a85ab1f2220ba041c0d90106058c4114083801a058c041808b01b201c403a806f0fde20643cb87750db21a9440a8821012a035c06c85a72556204a045c12902020364411808b02c6213a045c08b0252204418a809501ae0a02080cd0b0129022e09482eb012a035c080815902d6213c4f280c10116) (ReplayFast.packedGroup 6 0x287a080c15b1c7103ce006808701df056c4d040d781ae021c58485a51609035e0b192e6815b021c03a805b149d021e19c80868137003c97c408f9f2636a2043cab9011e026c043805b0129026e043809b00b6293c005802d253e494c89a80d703161ed404b92010e3e41840f380ac81af25a4016929f24a644d43da8329041e1c7c83080ada4522aca04dcab9011f2fa455c81e2810f003455c89e700b6278a03cc00d010d01266fb831500c6012407287b31f121edc13c80791d3e020487d87a7246a227c2cb842316ed020695a8fbf171501e65bd80d68093003c31980970c92011c23f862f07ca0cfc02484a480eb0a7c0034073801a27ea028c6df0d9a04040a48055054d011604f80de801f01440228d3f001e01cc32881d124c233fc6c885e50bc218046b88583021d01460288d3f001e01e4039807505c60744102811d021a011432b86510c0234bc6748d91195633fc2098d5702aa14bc079407983ae003a03ac00f2182003c69f8051023e011403c808100ea051c62b4075801e34fc028811f008a045403c86010c0a064417189ab18a6053403a408180e631dc63f82131be501e630086030c0a13746454051808a34fc00780730c02180c30281d719b2223402881d1047a01cc32c82310cae1944300836118ee31fc6428df30aaa084c4ba407580e6355c1a58d2e80a3003c3018605023e038a022c00b1b21003e03c804500ea01cc2f486590ca21804301813f08d20204184800f00e2073c1ac80511d1a0c82028c0810bc2003c30080510bca01d42c1860300e207946a68cf50ac23572007c5e90102003c03a85e102a60b0c04d408182aa003a03cc14f001d01d6007814f00ea308403c8073185e003c2f085e90cb219448b7815502a630dc1ac808f057a06fc0e482030102309203cc07300ea30bc00790c900f20d1461981bf0392053c61b8c2518423384040c2f1185501e6301807100e601d46178045027e11a432c8601038a3df400b801f02ee03bc61584190452309461d8c410102081c60c842512a901d63018045027e11a403986590c02181403a80ad00e2042486481c51efa079400b81770452020403c891d12be25544ba891304c60e1c0de4109815a01442f086510bce0702056c0750137003c03985e90cb219448b7815506b2355c047c601025d01d603986510386173c2e2860300e2003c0aa85e10bd218040a982bd05a60aac0898caa80a3311c022813f07de01cc0078d671a5e364414886a902aa0582022cc47001e01cc301804500a234bc6b3839d076a0dac047842118da093c7de8cab191604446744051815a02aa022cd7100a202aa007cc47001e02ac0228d7100a30f746c84045801e02ac6238109001e04fc301839d086a0dac1278e3e801f003c0228c4700a201cc6c78d2f1aae35c422881b4801f01141e88c4702a232ac6c78d71022620e400786a2808b311c09f83ef030a01146b38d9100e6053469784690cae179c27384170056178426280730ca2173c14886a3212632ac6c78d7b198e044c226874b03360a7c2e18cfe808b355c09f83ef1ace36440398d2f188e00ac09f81851b1e19442f086410bce1314234846d07a2195c3018605013608dc148837102da1aa4102844d0d8601d4022837319c613942aa83c0830b04fc62383ef1ace01cc6978d910522054435481618d2e355a088c213022104fe0399254822b1804301924f176101e6039807918c2315c1038c5c821f15840f241099ace02b61f18d9080e718043018605021234fc0ec810f015a038c0398c8a815b195c32c86510c06181462581150159043e6c88601055602f412f878c8213097c084800700163512084c60104b60bd2079c5531e8102b60718360815702ac2f18108815702b405585a516c102ae74380ab0af20422055c0ad0992043c0798e870212140c05685b10b4a28c441480ab15c5043e80f810881570c9413186110a7230f480287cb0f9a064c0c68553205a1ea438b87310ad2400405587c906d2043c25880128213385408480ad027e016c16d80e50f6a1efc7378d110b4a1a1423584f716ca166c59e8603241a1af45718027152104fe006833309c504260568e1500b60b6c00680e50f6a1ecc3de8f890e0a26ec2108e6f0b4a20a45a98b6509c6166c59e80191cae3da428090170a52112412281610211036e1668e4e815301c46858bb0811b04fc0db808d208e0b6c1c2800d09c601c426f849b0ec61c2494c91bb01b502360db813f001a138c03881e109be07b4038806b05c6422c56783d10cfa0034271865f030a47240468bd7065e02a20f6c07103c230040f5c15d0555078609f806b1fed06de70f81b702ba23620dbc07119de2eda09fc06b0cee3cf4038c00d00e203943da902d0e3a06dc09f81e103d30f6c27141e18b4a06da09fc02d027e111a0dbc00b001a07840db89d083c304fc713819c836f00b409f82fb1c4e385a0cec02d02fb00346a94175954225fa09fc94500e104ae2168274807700ec155406b8c5201ac038c02d000d01ae30e8f1f00d61874312809103c901ae035812b0c3a189c0388bd708e6430c37984df092901c6035812b0c3a189c2d28bd108e601c2095c61d0c5207ca048c5390a7e3032038d0c30de610ca035c61d001a27f2022c663012100b6656800d025601ac09f868f00162b5432f802d07a2)) (q (ReplayFast.packedGroup 6 0x2ec2002c349158e0a740b68349000a49e40968d071e81051e343810e800b0d2406080cd1762058c5fc800513ca13d45e88087028e2b1c1c58133139a13ec80387750e224cec4a28a64830f1a149748e92830b05745fc40f3a4f20bb409687070d42139a026cc11160603cc53290cf009a1df47c48cc3163606068308e9281e748bc31785b8809b30445818bf9010e006453280d9009a057447d80f304fe1d12026c04d0156417c5c441778c920c440978bf902ba47ec47d4175869213340ba8ac7062a192409741758cbe0bac043838b16360c8c0028bb1026605b40b9c0cd24f105b600689f8822b13dc08a4165893a093a0b0cde307f202aa0aac5ab11c1003e00783be82a3003c2b8414d801e0e8a09cc00f027105260078222828f003c182413f801e4bea097c00f1f2104ae0079064823b003c35e4115801e32d2089c00f0b9504460078fc0821f003c32e4109a4f2176207cc61b055903d60078d1a817f01d444a40ad801e006c8aa80bf1f61023e1c68e88806f02ac4ea83c7006d022e4eb8f3b154901860308006806704443d987bf1f121c4c699842d0066098c30792030e361e94192858718d205948898fdf08aa08e42b181b1013e03e40c08b8680c3446c05680610116016c01681110f6a40b466587c70815022e03080ad0116016c016810e8117003c07a84f50212021c02d8061011e02b480a87b50f6640b438f8765022634cc7d380c10f8a33140458fe10a0a0862045c96301162aaa089d02d00b6003c27a8cc506ca3e5207ac05b02120184056811306ca02ac88d805b015a01840848087022600b408887b5205a06ac131860f005a016c08887b30e26480c3de87051f121ed43b7810f09fe459491a889f20be0cac224818701ea05043cb84d30b2e11f42074113805a016c08887b5205a325c1768d33010e016c52b8a0f1f4613fc18885dd04c20c2a084c05b015a00b408887b5205a04241768c971a66283c968818b00fa025a084d11b00c2023c06b802d00b604443da807d0211044680a91fe821302b402d8061005a40b408781090f664052084c10906ca3ecc087410983ba048206bc48109e2025c09e828a80c3042403080d70a264aca06bc05b011e00b4818810900c200b408989f301ae044431c87b31f66047408a807d0bb1047602d807d155504562808a170bee1e02088c05b005a299c52b8a450a020442089c05b0212018406b84f3011e02b43e180c11a663352030d11b011e0182088c25f0d0e00b402d8a6702220c7c1f041118c121b3c6804109805a016c056810902262484088808709fe227c2fb8bc08227057c06b410981ae057c06b84f9015a04243e190610182016c0168d3314ce47145074109805a016c06b808f015a27cc83089410782021c69986390f6a1dbc084900708f20ba2084cbd318362aaa06bc0970316016c047812b0159023e05680ab011e042404b818b005a016c06b80970316016c80a87b5205a381c7d38a57146e28f422d90f7113e021a084c02d00b6023c056911b1d76043c80a81090f6a40b40d5410f94ce142c47e4109821e021c18c90f7005a016c6658921202a1ed4816871d0816322408480868223016c52b8e831c3d043e80a87b31f12227c16e92348213003c32384f30e75035e2168a66811f1a2418c80ad00b600b488d800b01ae299c131860f24a6435c0c580c10a1e023c04b40d7801e002c3448319015a016c88d81d501363e4c0b9808701ae44d469e87b5205a1c7c31e80c11b5205d206bc00f015a0c640ea8173010e13dc65a8e0d0d12026c02d800b141e04cc66640ada236016c487911b005a016c4fd800b09c644d43d98f89015a3864007825f06321a1c01689fb07b2169c04385b5138d02b688d800b0d0e00b402d89fb131209745dd809b225a0f544cb40a5a26a1efc38d87b31f123c0c68a914d0c5a08fc04f84552205022e1079228810f021c78d80d725ee022c47385ad011600340b7808701ae0aac437904101b902561c280aa810f021c08480a51c4e2e7c2d58b66810f029403880ad0212021c072929f0852035c27b8095001e03943da85ad0b3625641828a9c810f02f408480a5010e0b7c71c4109801a278c00680a5010e2684038929f01ae016c07287b30b5a16ac7c4890d13861a1423584f70136264c8838d14814b003406b80a500b6039405e87b50212025c0c59101205a1e1c2c282870182176c13589f08213035c082c4f5020903be18f8bbe814b00344f180d709ea029407780d7015a03943df8087160a2acc0138945253d03ce28b84be81df003c1828e7a814b003c05680e50f6a40b406b8097031644a419483051565022e0ad80a501de02ac00680d7010e268406380ad160a03942d687b5126a166c2c28e390316022a077c08702b62c14043800d02b6268406380ef126a029405580d702220644146870f1ff21bcc57d8ca1156238e2077c0a50156410406b40a58212021c08780a502b6021c58240a5801e035c2928a4d01e6031c05284f5010e163c37085ad02b629ec1828934814b003404380ef010e02941bf811300e24a7c80a87b50e3a46c4080411382120446043810f82b62c2a052c109014a2fa408480a5001a04344418ba301c619a2052c071253e40543da810f0b360292087c4d1173d04260ad80d701e6031c0439109160e34a480f8afb0756) (q (ReplayFast.packedGroup 6 0x3c00f89e500e1008616982b8803f016c07287b5205a132417680c1001e27945dc401589e6191c048802e801f132402d80e50f6a40b43d98087002a44a4007854d01b1003e00a800f010e008402d802f0032132407287b5205a44a40c5871f0f7e04cc23281e7007a009c2d2801f15fd00f602d802f003203943da902d099244a40c59201118616945ec89451d69008602d80e50f6a40b4264801505da0304007871d015a02ac043848f00e2031c01088dd17360b4c093402180b603943da871f099200540438133236e0c7c81682ed018e00bc38e80ad0156123c3df80271c7247f480d401f859a04e200ac5a50992016c07287b5017a007c0608585031600bc3dd80150032021c05680ab0dce40b42108aad051218342ed8085080e2b4456580210cdd007e017805b017a03943dd80150032021c05680ab0dce1084117801f0b4a2ab43068085080e2b44565866f0a7200861d684c0803f00bc02d80bd01ca1ed42648015003213e404380ad015610840c585a51a262ab41bf8085210e2b4411380f4801f016c00780bd015a007601e801b86da01b200ac05b01ca1ed438e80ad0156021c24785a51545003e056801f002a01b4010805b01ca1ed438e80ad0156021c24784c9003e007400a83a100b21eec372902d017a003c22b83ed0b4a155c8948aa2801f09f400e8015003602ac16980fb0926151c00783cb02ad008600f801b09f20d7200fc059010e02b405584c900b603943dd86e50f6a02f4017803f06fe01042d28d130042007c1d0801907d213240c580ad0156016c017808b155a0eb42038aca811706fc13d818b01ca1ed438f902d0f660bb404581890a6e17b406c80c70266238c07791b68117079c79d402180b602f407287b50992344c0c585a50e3a02b40558087091e1c7c3df802f011600840388bb9004e04cc3188e3881172a8c010c22f004100fe02d80e50f6a1c7405680ab010e123c264902d005e022c0c5803f033e169489480b51545022e045805b015a0e3c66c408b805e022c12d82a4811700bc2648285015a3aac02d80e50f6a1c740558087091e1c7c05e9087045e01c471c81110456079c2d2808b1e062a8a05ac4f908a502b602d80e50f6a132405680c10b0a062c05a8103005d02b605a805b005e02b40c5810384b6268a056d03f005e04c403d80b5014e1324142805b01ca1ed481685a52252161461f82870c920c5413c807d0bba04bc09f862f020605240568517004104fe043805b04f200bc18a80a700e2132414280e50f6a1c7409f830b0786090a09fc0a700e2132402d80e50f6a1c7481683db17262ee209cc25906322a340b84131826200bc3298e62826311a4017925b00b602f407287b5099211a4220837f1a26062c78c802e8223096c01740b5805e410481f85c6814303943df871b229a390c316406f814201ba017c0b500b616942d6800d059a00bc12f91dd10e9042e272808681e7367404340d98c1a0e9a05ac0b501b2016c07287bf01e6003418e810b027e3f542d285ad0e9e25f4013892a821700342d5805b012e062c07287b5205a03642d68925082103ce2d681ba81bf08e406f40858f661d947c487b50ede41e42828085048a40ca042c4770b12408c0428f7881b337dc03e8e7b0b5a06ec05ac1631279024e14f8241133501ae49089fa809b01840538274806b0e040554005830e00140c282aa800b0bd40498087006a013400280d914c900160028b1b063200d403580930a46021c5fc8c1117a214041678d4301e62ec43438753016903ce0268ac702da00d41508c10812701ac5e8816d009a2b1c0028b1b012643dc51a8bb081273bcc0028b1b0c8e024a035c11114ca00d402680d9010e121c5638c11064e1854035816d021613c44f280c101e5042e055803502da01345638c111762033494c80f309e6042a088c00516360b3c97082f4812713cc17a80918632051a035c06b000a1d6c58d406b806a01340028b1b14ca036404389b3009a2b1c01a8c1114ca0c9c0b68265090e3f1457483ba809b064c02682ab030e0612026c00d000a2c6c188804d0d1201ac048809280d7001458d8649022a3a4a026c9f900d6001458d826914ca00d4608804d16062ec417a861523a20c7c664409385c60e92048c4f71de501ae035803518222f440028b1b06221924779807d02ee04bc8308087063e0abc0a08a9280d7303400689f917a219240028b1b006a30440358bf9016a41845d889c91b4501ae0028b1b022a1fe2002c2f506923d0401a8005010e30440ba8e92806b30343fc8e2b1e820bd412e8599248a299400689f9158e044460692c517a243240f2853f006a2ec4035809301221c1c6f6403597a213c427a808717f213f401a4091a402079c132813908e242e439089c905e500d66068bd108ee024409887f917a21cb401a83b11a3104c65e88091181a2fe43b887cd22a63b3c0968c11001a27e4131826514ca2b1c27682f4806b10845e8861710aa1d7c39690230156029c5d882931fba11ec01a81ad04ce05b2048cbd10c2e11dc04884cd17f21ccc34d813103721dc437980ab0342029c23c8292800b00140c9c07d1d2500161a48c11158e0a740028bd11e82184c00689f9004e1f4c33384fb033608440968192833727e401387d30cca099423885df0b2a3032002c005219d064e0b992792312) (ReplayFast.packedGroup 6 0x6e09989c924f1005e0018015010e006c5db801d001a138c1688016803b000c00684e309be006e0018180802f000c06a40158006191c00583190d0e043c2798e928023000c0f5400f8b1602aa003c003000a001c591867d0c8a0bd4749800f022a0232007c00305ea0d6c749400b80060bd2003c00302c630040018e2b1d25000e00b80212612001c04b801509f2000c2358403002a001c04b800d09860084001801100362a9a003c007001602f400680030cc6005427a8021001e05342358403003707f418e400f801e001c00580e50f663e2405e800d0006198c3428021002a04f445d801701ae019461a8087154e00dc18e81d300c6173c2d8802f20f2255a00bc007071e002a007c00715620052005c02d0029001e0018021002a003c03a804d017a0db400b4003800e002c00a8003012e069c0cf825b003604dc32d8a408037002c8208016800f002c8208021000e002c0018097034e067c00a800d0092412c27880c30305002e010800b00c6018400589450016000c04b806101ca1ed4007902d0316067489480fc8017006c001800a8037007400d811c803b008400a800300c213d427880488037000c0078021002a018407287bd0e0a02ac006868500921dcc74f84fb20be058c5764003802a007c05e8f470006005400f81a7033e02f414f84f9001a07240e981d706620acc72a4017801e00f2001c01509f2007400f80bd014e012c0018077096e006c1b68016803700540538d2d0155005e00a8017014e01b2001c03f0006005400f801707ee3e3400d800d05a612fc6a08e0f1b9206fc3a9822119ca06241968fcd235d000e00a84f9003a006c00f80a70096016400187530082089401f82d3133e12fa020c0ab096e09b201fc01509f2007400d8021001e14d421c401d88d6003c00e803d804210e200ec017002a0fdc00f80a700960f1c00e86b506fe115c07287bb0dca02f40558421040a043416982c707d9007600a83f7014e02ac00f84f9001a46cc25480b70bde121416985a10232065a00bc015003e029c02580ab09f2003400b804f073601ec07f83af040217bc2fe81508037005400f801b038600741cd83931f1a02f4006803d007e143402082b3248e0c7c0218021001e091c6bb82991161010e0e181de8083005400f80a70036070c27c8276807f00f400a801f0036070c00e839b07263e3432580a709f20b4c25f82bb1ffa076c095814b22920594626403d802a007c00d801d07360e4c053804b09f201b415d91788037005400e839b003e02f4053801b002a029c00f804b073602f42108205015600341288f471be21ad4711814506860acc14c401d802a007c00e80a70d3a46ca00ec01509f2029c00f804b079a02f405584a9003a34d2019c481010d00864db8020805b2ac40304021867200b400a801f0017003404b818b001500560108015001e00cc01e88d7017e02f416f403d802a13440808033801e008400a8071001a038c0358ccb202a1ed4019903f012e062c047403381b60182010c03d006600fc038800f176620c4030804315ea01043428047017a182401f82050a6210f434c84550041011e540809b0da1010601f8033001e0184021825b15ea0b4c05e8071176620c40558e1f08b20104023831f0c162a02023c0bd0c1200fc10285310d3205a406f40439d7600fa020c00f00c202f40558071176611644188b971ed206d47874033807e3aec01f9041001e2bd40388bb30c1220c41e8810d1c3e00cc6878b97175e169c50b85010b7601bc3c0403380e2003c5d98015006628f201fcf01007b00f40668014807b1f1c00ac015001a3f5200ac00d001e00f402089a5000e2eec01f868508d6026c00a404185b200f200ac015132d00fe007817c807b01c40078072805f003c034401f814e0182005c00b001e2eec040913301f9005634280a0801f16ac00780150b4a2bbc092801e802b0d2400a8063003f007c0079336802b00540078080803f1324007805b012e1f4407240158692001c00f85d1226a1efc38d87b31f12003c00a8633005e011c10285a5105a2ddc54c8d15229a18b42848021813e037a00fc015005e192418a8aa7001e16946e2401580b6003407287b5002a169438e902d03d100562d28de5001f00bc02d80e50f6a1c7405680ab001e192418a8015025e01f4043848f1c3e2a3470b4015801e00bc02d8315017a03943da84c9002a0dfc689818b02220e4c324875301a608a427c8147025e007c242830301ee4c2200fc4f903f20e6c13c92870166395200ac4f9005e003c02d801509f200bc007805b099203943da801f03161614060822f131a35fc843848500f6010a00fc02f001e0c54118822900f607e418b401584f20c543248015043a0a3a00ac1130881003e2d2800f09e6191c264805b01ca1ed43df802f002a0064038859b007a2ee200ac4c90b4a0054007805b01ca1ed481680bd005e0814556883f05be44a41768b99031a030406390f70902475447188c3017202940108bd8802b016c07287b50e3a02b40558ea9001e13cc32384c90f661d9481687bf005e00542d2803d003e03042c282ed0512062c2ee90f7080e2a0c5658163204612442ec403d9546009c0488e38803f27940074015801e007c2d2801515a22a0c0d18178803f169402d80e50f6a40b426482ed018202b4055871d1d52)))) (q (q (ReplayFast.packedGroup 6 0x11c4257812f01aa1312020c0130002098c2de85bf00723f7c19a80568073000401c800f0ab600dc05e803d01cd00e600085b30b62037c2d580b8802716b4000c5b30002030a004c0370179000600082630b7a18440298563036200243e480390e161ccc7d39001031e010467e815b095e02bc009847d02c61b1a020c00100a600e43858ff0807318442df85bd000201542b181b100121f242b3855f064a098c39b87cd069a330c125816b032a3ee43a085af042a085c143870d0e0e1b9434a84af015e048c8cf874302ce056409a804108ea11f4023803902f50026192800880a70c941318fdf00131c5438b902d0e6e4022000c5b1000203ec047400184c616fc30883250272014c00080090112480c3ab871703321cdc3719225069904e62d8813b0272035419282630b7a16fc30881371fbe1f242b180eb008a13ec09887350f5211c4262413b84c616f42df85b1027501160228cfc82770c9403b80fb10e21f9409b8c86827303ec4b1412f8b6204bc0ad80bc826f1c5c39b8131808a0d3202bc53904c60c9430882a90e321c5c37387370ada0d3402b8044825f01f405e8077001a03ec0b788e110da06442e782470889010e7748f591d8e3c5c0218f508257007461640f18946036e2f780da80f703c403d411b823601ea093c1d100f5047e08f807a817f076403d4085839a01ea039c1d700f5019e03d8073128201ec04280730b4a16ac44c8a39017e0d440334125836608e40d4411980060ff2083c0bd02b6041a08ac07d21d902ae29c807d017a02ac05d84730f521dfa088c07d10da398c463410580c6128a049c093020a28ea085c4fd0a0a01e2035c063006e0f3c3d08483094101260358048812701ac049409d80d60272084c06b07a5001639f8004820f01ac2b9402380d6008a070c06b01c104160358240820701ac21c410198be001207ec443000903ee281800481ef01ac48b40f580d6223a077c06b240903a6694800481cb37ac00240dfa61a001206ec6b30009036e80c800481b33fb400240d78c46001206ac6210009034e30f8004818f01ac58840c380d62c6205fc06b144d02f603588c2817701ac71c40b980d62bba05bc06b133902d60358346816701ac45440ad80d622c2055c06b115d02a603588b6814b01ac4d240a380d626b2050c06b1165026e0358a24812f01ac511409180d6241a047c06b127102360358864811701ac58e40878bc60012021c2350ac2010c4c3408585ce0012040c00500f60b9c03780e3014639a203ec67f000901ee3a6800480f301dc03588f502b62c5203bcd0d000901d6031803722460dd202dc05b000901be037806b088d01be00292f700de12ac03a820b000901d6002807500ee235c2d680dc80ef01ac080407580d6003471c807182b605ba037c00500de387c694807080e70b54002407180de387c03580051c72056c97b88d080df01ac70b406d820e3862021c6f1008501ae55c800480cb019489f88f480cb1414032403f9e9a3d4401f8dd280d3018c8fc80bb0945019627f88de80c7018c27c8df680c700143298fed1a16187c2e2850280c30a0c002405b93ee1032016c0330059016623986130d29013e1898273051d00de7fc8004800700142f18002805b00840854003806e000c053802c8007000c01bc037009e19fc6f580591572016c030806300ca058c55c8065157211a42d5815d1a1a22a2032c67f00ca2c440068d0d1c3222bc1318539000e0a7c64a85ad0e0e24dc38982a3190e008408e80e080cb11a40068d0d1c320f7c131832518de321c0108715060e128a031c05b00b211a4003803706ee343402d805908d20574003829680c300dc33f84431572230c0308d0d11e1018633f844315723434456405b957200dc686843880b319fc2218007009e0a7c01b800d1a1a0edc02c805b00c2238447e802302de22c447682630a02167485a8cfd035e33da030c15d02b62c3a02dc00f07a5013e80f8ab9009d016617289b0809f00dc0278d0d00b2016c15a8a2280b700dc0278d0d00b2003c23485ab1432059c449405994ae003c234928a809f00dc80f8a591a1a225c03c816714490136060804b806600842514049801a269a01bc46d00064bdc00186811bd6003427a846b0819000e01b800f0005011e1e8838880870f442be404187d602aa01fc3d7015500f61d680aa807713ac043402f8276021a013c415010d00862788086803f02a45d9401380a6004a00ed01f0009006e12880aa8033071c05540179de23bb42678e8e802b0554463400b82123862003cd0b000b00142d28002800b001c0108005020a002a008c6852325001e2d58002800b004400f800502c6006a002c02d000a021c003807d002d001e2f58007002a004400f8323000a021c00e802f004e05cc3b1812d1a0e409400c4005800a002e00d801102c6007a002c00b000a005c18a8649025e00b2002c01d000e0054008801f064604cc0b985ea8007000c002403780060792017c00309bd00b60018e928043000c5c7401f80062c8a00ec003176d006e0018c008033000c5eb401780062b3a00ac003182d00460018017159e0054043800b2236138c00d8003002a021c00e8c01000e002c88d84e3002e2b3c60b80e90022137c53682cf003211845eb831f14b90076001800b2236138c00b8acf002a021c00d80c70075) (q (ReplayFast.packedGroup 5 0x2940058081002a0044820800f010e012200ac001017602541c38467016d0046000807702de02ec820835101c60e740648e5c8017115c0304005864a4004383902d1f121c4c39a8f0d19860d3400984550472027c02885c0800701bc000c07d01ba000403b8003001a13d40af805a80072ac4000c0db0002000c08f81048007000c000800501b601ec1db8d7f08dd000e00080bf00fa006c2ea4001806e00041e68077006e002c00385b70002041c0848103021600f40078f66800300dc20080110016018c06d84a3006e01f406c80d7023612840018299000204742c98007241e17c432485c5002a0a3c7ed81130255005601b85b7220a021403b801700ca340c084401180c6036c07f84a30002004402780771ea5004603e800100c6047432482ff02fe3f6408981de801700dc005802d06e600441fe839101060ffa008c00b005a008406d801901e21284215904e8017036c0108001006e002c18a80110076054c00a8027080200e414c80771d89009e01b837308de136c0b040158002009c0fe4011805e0002005c02100fa0004324810e800b01f40084001800e00740028031006e00140008525001616dc025811b014e02d403b8015006602b42d580b28067018c01980430941005600081670002002c01b85250b6e012c00a807701820484006807f0e0e3e2496480ee802b001401b8001014e02f40b380770029002e0028001016a00dc005810d00d200fc293801b1c5d00fe0028031814e0102005c001016a002c02285268037018c03e83f50099001603e803701b2034c002801b002302fc2ea400580fa0364069807500c617bc25080b5006e000c7ac809d1ec9000600080e1002200c401b84f525da001403e80d90bde034c53480ff013a000c349814f1c3a050c752403180020384008807d006e036408085ef023629a400183f50532002e03b80f48003021c0298037008e002c05a81cb079a0004080803f0061000600680bd0bb2290c5e58e190002163461e4053806e002c0088bc50b5a01844b04047806e002c053804700222dca026c0e50941002e0058047816a011603e806301b217bc250803f80063d62018c07b007d001603e8037241e00c4002400b80220d4c00885d9016a0a140228047001604cc750400b80c6004403e812d0016030407284a2808f0044079804b025a03040054045806e16dc27d828500f2184c33387cb205a013402e40439c5e01cc05f812707e2010a020c0930b5603da005c527001500e60358118802716c407d801d12820006000800d0a29000601c804100aa004c000853904c616f42df8611064a04dc3e480eb008a04c427d87350f52) (ReplayFast.packedGroup 4 0x3962009c001001e00d404388f28023021c0af800f00ee0422004c0010176003c005808700ee0074050809b180a0022007c003002a003c00880950016098c225400f802a0044005800f0006000400b807d01fa14e430c8263000e01dc00980a90156016482087071f5e0232009c01708e614e430c801308e6098c003807d00ee1e2c64f8879070e398c46740138026436c885401780fa03f4003807711ca02f40099005032216ac088400f80fa03f4008800700ee002c001801b017a003c5ce80ee802b0004008800700fa007403b800b002a03f400c801f0036005a00fcbd3001e02f200dc0cb0c32098c23980ed23ee1b2438a8767022e321c07c84b901320ecc09490f500be00a401590c51e550066000861904c6235c47e80ad0fb2008c470801320ee3c340d4812508e61f2c3e681b121b640b439685410aca400425a80cf018a027c284817a802b0054000800b0022001c03b88fd015a004c78687cb205a034200ac0010022002c00a80178176003c00f4015801600440038015002e2f4c04580e902ce01e200bc00b0022003c00a80bd01d201dc08140158c32098c23980ed007a47dc0d24011803a019c04b80770049003e00985068017002c03b80708017002c04885ad0149002e0078e190016001c07d80a30b620b04004400f8002))) (q (ReplayFast.packedGroup 2 0x23da000c0c717ea002c0008004802f01dc477401580ce004413183250c2a16b42d581110a020454058854f21690016002806680270034004400f801a003a008c00d00ee0042000c00100d90046000801300220e7400580e300de0254000806f019a3962009c001002201bc009800100ee038c6658011073a) (q (ReplayFast.packedGroup 1 0x5a001c007001e000c03b800d0012021c48040038032004c006800b006e00140018077002900260b38008800b001400cc16700250016043800f00ee) (ReplayFast.packedGroup 0 0x10e003c0068011173a000c00389df0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35459 : (runProg 6 (evenMask 217) (s35459,get4 s35459 0) p35459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h114 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4347 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5418,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5848 u117 117),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6962,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4788,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z5516,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6128,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),(R (R Z7274 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4897,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1484,Z5624,Z1484,Z1484⟩,⟨Z2407,(R (R Z6436 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3547,Z7673,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),Z5314,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5734 u117 117),Z1723,Z1723⟩,⟨(R Z2662 u116 116),(R Z6668 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4455 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1110,Z5436,Z1110,Z1110⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u121 Z3047 121),(R (R Z7027 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4820 u114 114),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1355,(R Z5545 u114 114),Z1355,Z1355⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3341,(R (R Z7366 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z593 u80 80),Z5222,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1554,Z5646,Z1554,Z1554⟩,⟨(R u79 Z2446 79),(R Z6496 u28 28),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3593,(R Z7721 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z892 84),Z5344,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u114 114),(R Z5764 u117 117),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5472,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),Z6006,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3120 u108 108),(R Z7118 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z440,Z4847,Z440,Z440⟩,⟨Z1392,Z5571,Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z6268,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3425,(R (R Z7529 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5247,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1592,Z5673,Z1592,Z1592⟩,⟨(R u57 Z2521 57),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,(R (R Z7757 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z947 84),Z5364,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1794,Z5794,Z1794,Z1794⟩,⟨(R Z2848 u56 56),Z6833,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4768,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1235,(R Z5494 u114 114),Z1235,Z1235⟩,⟨(R Z2053 u56 56),Z6058,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3231,Z7158,Z3231,Z3231⟩⟩,⟨⟨(R Z488 u78 78),(R Z4870 u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1436,Z5593,Z1436,Z1436⟩,⟨Z2336,Z6376,Z2336,Z2336⟩,⟨Z3489,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5278,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u1 Z1663 1),(R Z5698 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,⟨Z3713,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5390,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1831,(R Z5819 u117 117),Z1831,Z1831⟩,⟨(R u121 Z2949 121),Z6864,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4391,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,Z5422,Z1079,Z1079⟩,⟨Z1879,(R Z5855 u114 114),Z1879,Z1879⟩,⟨(R u57 Z3019 57),Z6983,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4794,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5522,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6148,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),Z7314,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 Z538 79),Z5197,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1496,(R Z5628 u117 117),Z1496,Z1496⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨Z3564,Z7677,Z3564,Z3564⟩⟩,⟨⟨Z859,(R Z5321 u114 114),Z859,Z859⟩,⟨Z1733,(R Z5741 u114 114),Z1733,Z1733⟩,⟨Z2668,(R Z6684 u116 116),Z2668,Z2668⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4497 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u118 118),Z5441,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1936 54),Z5980,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z3057 121),Z7062,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5552,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u108 108),Z6216,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3357,(R (R Z7384 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5230,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1568,Z5654,Z1568,Z1568⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6512,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3606,(R (R Z7739 u28 28) u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u84 Z904 84),(R Z5348 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,Z5772,Z1767,Z1767⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6758,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4649 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z5477 u117 117),Z1184,Z1184⟩,⟨(R u7 Z1987 7),Z6020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4852,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1423,(R Z5576 u114 114),Z1423,Z1423⟩,⟨(R Z2240 u108 108),(R (R Z6280 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3433,Z7540,Z3433,Z3433⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5254 u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1606,Z5680,Z1606,Z1606⟩,⟨(R u54 Z2561 54),(R Z6568 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3656,(R (R Z7768 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z998 84),(R Z5369 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5800,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u120 Z2914 120),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4773,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1245 57),(R Z5499 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2068 120),Z6076,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3242,(R (R Z7163 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R Z492 u78 78),(R Z4879 u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1443,Z5598,Z1443,Z1443⟩,⟨Z2345,(R (R Z6386 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3500,(R (R Z7601 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z778 16),(R Z5286 u114 114),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u1 Z1674 1),(R Z5711 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6620,Z2634,Z2634⟩,⟨Z3719,Z7831,Z3719,Z3719⟩⟩,⟨⟨Z1025,Z5396,Z1025,Z1025⟩,⟨(R Z1842 u44 44),(R Z5826 u114 114),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2953 121),Z6871,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4419,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u54 Z1086 54),Z5426,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1895,(R Z5862 u114 114),Z1895,Z1895⟩,⟨(R u57 Z3029 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4800,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1326,(R Z5528 u117 117),Z1326,Z1326⟩,⟨Z2136,(R Z6164 u116 116),Z2136,Z2136⟩,⟨Z3321,(R Z7333 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z5204 u117 117),Z548,Z548⟩,⟨(R u126 Z1530 126),Z5633,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,Z6464,Z2430,Z2430⟩,⟨Z3570,(R (R Z7695 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z882,Z5328,Z882,Z882⟩,⟨Z1740,(R Z5749 u117 117),Z1740,Z1740⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4565 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),(R Z5450 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨Z3069,(R Z7085 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z415 65),(R Z4832 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5559,Z1370,Z1370⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3375,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z606 14),Z5236,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1578 u15 15),Z5662,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2504 u80 80),Z6524,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3613,(R Z7748 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z932,Z5355,Z932,Z932⟩,⟨Z1779,(R Z5777 u114 114),Z1779,Z1779⟩,⟨Z2825,Z6798,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4675 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5483,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z6036,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),(R Z7134 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z469,Z4859,Z469,Z469⟩,⟨Z1427,(R Z5583 u117 117),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6352,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z7558,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5262 u114 114),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1650,Z5688,Z1650,Z1650⟩,⟨(R u54 Z2572 54),Z6580,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3668,(R (R Z7778 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5376 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,(R Z5805 u114 114),Z1818,Z1818⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6850,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4778 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z5508,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z6096 u116 116),Z2083,Z2083⟩,⟨Z3259,Z7182,Z3259,Z3259⟩⟩,⟨⟨(R Z514 u15 15),(R Z4885 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1464,Z5607,Z1464,Z1464⟩,⟨(R u126 Z2380 126),Z6408,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7630 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z5298 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5716,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R (R Z6638 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3737,(R (R Z7839 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z1044,Z5401,Z1044,Z1044⟩,⟨Z1848,(R Z5834 u117 117),Z1848,Z1848⟩,⟨(R u121 Z2957 121),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,Z5432,Z1103,Z1103⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5954,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4809 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1338,(R Z5538 u117 117),Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),Z6184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,(R Z7353 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z574,(R Z5216 u114 114),Z574,Z574⟩,⟨(R u126 Z1541 126),(R (R Z5639 u114 114) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u79 Z2437 79),(R (R Z6480 u44 44) u108 108),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3577,Z7706,Z3577,Z3577⟩⟩,⟨⟨(R Z887 u20 20),(R Z5336 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,(R Z5757 u117 117),Z1753,Z1753⟩,⟨(R u54 Z2723 54),Z6720,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3808⟩⟩,⟨⟨⟨Z61,Z4595,Z61,Z61⟩,⟨(R u7 Z1139 7),(R Z5460 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u118 118),Z5996,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7103 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4840,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5565,Z1388,Z1388⟩,⟨(R Z2213 u44 44),Z6252,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z638 79),(R Z5241 u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1585 79),(R Z5666 u114 114),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u57 Z2509 57),(R Z6544 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7753 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z941 u20 20),(R Z5359 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,(R Z5785 u117 117),Z1789,Z1789⟩,⟨Z2839,Z6809,Z2839,Z2839⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4691 u114 114),Z141,Z141⟩,⟨(R u84 Z1219 84),Z5489,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z6048,Z2035,Z2035⟩,⟨(R u126 Z3206 126),(R (R Z7148 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z481,(R Z4864 u117 117),Z481,Z481⟩,⟨(R u84 Z1431 84),Z5589,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2321 u61 61),Z6360,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,Z7572,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z5269,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R Z1656 u80 80),(R Z5693 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2584 u58 58),(R (R Z6588 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3696,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1013 84),Z5382,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1824,(R Z5813 u117 117),Z1824,Z1824⟩,⟨(R u57 Z2941 57),Z6857,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨Z270,Z4783,Z270,Z270⟩,⟨(R u121 Z1274 121),Z5512,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z6116,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7242,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4890 u114 114) u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5616,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6424,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R (R Z7650 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z5303 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5726 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6656,Z2658,Z2658⟩,Z3756⟩,⟨⟨Z1054,(R Z5406 u114 114),Z1054,Z1054⟩,⟨(R Z1866 u108 108),(R Z5841 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5419,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1871,(R Z5849 u117 117),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6965,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4791,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1282,(R Z5517 u117 117),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6136,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),(R (R Z7279 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z529,(R Z4899 u117 117),Z529,Z529⟩,⟨Z1487,Z5625,Z1487,Z1487⟩,⟨Z2409,Z6440,Z2409,Z2409⟩,⟨Z3548,(R (R Z7674 u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5737,Z1724,Z1724⟩,⟨(R Z2663 u116 116),Z6672,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨Z35,Z4467,Z35,Z35⟩,⟨Z1114,(R Z5437 u114 114),Z1114,Z1114⟩,⟨(R u54 Z1927 54),Z5968,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3048 121),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4822 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5547 u117 117),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z6204,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3351,Z7371,Z3351,Z3351⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5223,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1557,(R Z5648 u117 117),Z1557,Z1557⟩,⟨(R Z2448 u103 103),Z6500,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3594,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z895,Z5345,Z895,Z895⟩,⟨(R Z1763 u114 114),Z5766,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2745 u61 61),Z6742,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4627 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5474,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7122,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u14 Z446 14),Z4848,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1393,(R Z5572 u114 114),Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z6272,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5250,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u79 Z1595 79),(R Z5674 u114 114),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R Z7761 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z952 84),Z5365,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,Z5795,Z1799,Z1799⟩,⟨(R u120 Z2856 120),(R Z6841 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4769,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1239 57),(R (R Z5495 u114 114) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u56 56),Z6060,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7160,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4872 u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1437 84),(R Z5594 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2339,Z6378,Z2339,Z2339⟩,⟨Z3491,(R Z7596 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5279 u114 114),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u1 Z1666 1),(R Z5703 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6604,Z2626,Z2626⟩,⟨Z3715,(R (R Z7823 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5391 u114 114),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1834,Z5821,Z1834,Z1834⟩,⟨(R u121 Z2950 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4399 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u54 Z1080 54),Z5423,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1885,(R Z5856 u114 114),Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z6986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4795 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5524,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2125 121),(R (R Z6154 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩,⟨⟨(R Z543 u67 67),Z5198,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1497,Z5630,Z1497,Z1497⟩,⟨(R Z2423 u15 15),Z6452,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3566,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z864,Z5322,Z864,Z864⟩,⟨Z1735,(R Z5742 u114 114),Z1735,Z1735⟩,⟨Z2669,Z6686,Z2669,Z2669⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4531 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u118 118),Z5443,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,Z5982,Z1951,Z1951⟩,⟨(R u121 Z3058 121),(R (R Z7064 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4828,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5553 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R (R Z6218 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3359,Z7385,Z3359,Z3359⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5231 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1571,(R Z5657 u114 114),Z1571,Z1571⟩,⟨(R Z2501 u108 108),Z6514,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3608,(R Z7742 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z907,Z5350,Z907,Z907⟩,⟨Z1771,Z5773,Z1771,Z1771⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6760 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4651 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,Z5480,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z6022 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),(R Z7131 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,(R Z4853 u114 114),Z456,Z456⟩,⟨Z1424,(R Z5577 u117 117),Z1424,Z1424⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨Z3437,Z7545,Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5257,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u16 Z1614 16),(R Z5681 u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u54 Z2566 54),Z6572,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3658,Z7769,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z999 84),Z5372,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1815 u67 67),Z5801,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 Z2924 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4774,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 Z1248 57),Z5502,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2070 120),Z6080,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3254,(R (R Z7167 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z493,Z4882,Z493,Z493⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨Z2346,Z6392,Z2346,Z2346⟩,⟨Z3501,(R (R Z7619 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R Z783 u15 15) 16),(R Z5288 u117 117),(R u16 (R Z783 u15 15) 16),(R u16 (R Z783 u15 15) 16)⟩,⟨(R u65 Z1689 65),Z5712,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6628,Z2635,Z2635⟩,⟨Z3722,(R (R Z7833 u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z1027,(R Z5397 u114 114),Z1027,Z1027⟩,⟨(R Z1843 u44 44),(R Z5827 u114 114),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2954 121),(R Z6872 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5427 u117 117),Z1088,Z1088⟩,⟨Z1897,(R Z5864 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3030 57),Z7001,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4802,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1328,Z5531,Z1328,Z1328⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6168,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z551 16),Z5206,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u126 Z1533 126),(R Z5634 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u79 Z2431 79),Z6468,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3572,Z7697,Z3572,Z3572⟩⟩,⟨⟨Z884,Z5332,Z884,Z884⟩,⟨Z1743,Z5753,Z1743,Z1743⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6704 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4567 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),Z5453,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,(R Z5990 u28 28),Z1959,Z1959⟩,⟨Z3071,Z7089,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5560 u114 114),Z1372,Z1372⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z609 14),Z5237,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1580,Z5663,Z1580,Z1580⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6528 u116 116),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3614,(R Z7749 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z935,Z5356,Z935,Z935⟩,⟨Z1782,(R Z5778 u114 114),Z1782,Z1782⟩,⟨Z2836,Z6800,Z2836,Z2836⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4679 u114 114) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5484 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),Z6038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z470,Z4860,Z470,Z470⟩,⟨(R u84 Z1428 84),Z5586,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6354,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z7560,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5264 u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1653 u80 80),(R Z5689 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u54 Z2573 54),Z6582,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3670,(R (R Z7783 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5378 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5806 u114 114),Z1819,Z1819⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z6852 u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4779,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z5509,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3260,(R Z7186 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z515 u15 15),Z4887,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5609,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6412 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z7637,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5299 u114 114) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1698 65),Z5718,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6644,Z2655,Z2655⟩,⟨Z3739,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z1046,Z5402,Z1046,Z1046⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,⟨(R u121 Z2958 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4445 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5433,Z1104,Z1104⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5956,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3034 57),(R (R Z7018 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4812,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,Z5541,Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3334,(R Z7356 u28 28),Z3334,Z3334⟩⟩,⟨⟨Z575,(R Z5218 u117 117),Z575,Z575⟩,⟨(R u126 Z1544 126),(R Z5641 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2439,Z6484,Z2439,Z2439⟩,⟨Z3579,Z7712,Z3579,Z3579⟩⟩,⟨⟨(R Z888 u20 20),Z5340,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1756,Z5760,Z1756,Z1756⟩,⟨(R u54 Z2725 54),Z6722,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4597 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5463,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),Z5998,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7107,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5566 u114 114),Z1389,Z1389⟩,⟨(R Z2214 u44 44),(R Z6256 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3388,Z7517,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z641 79),Z5242,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1586,Z5667,Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R Z6548 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7754 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z942 u20 20),Z5361,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,(R Z5790 u114 114),Z1790,Z1790⟩,⟨Z2840,Z6823,Z2840,Z2840⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4695 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5490 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2041,Z6052,Z2041,Z2041⟩,⟨(R u126 Z3209 126),Z7149,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z482,Z4866,Z482,Z482⟩,⟨Z1432,Z5590,Z1432,Z1432⟩,⟨Z2326,(R Z6364 u28 28),Z2326,Z2326⟩,⟨Z3469,Z7580,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5271 u114 114),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1657 u80 80),(R (R Z5694 u114 114) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3707,(R (R Z7799 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z1017 84),Z5383,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z5816,Z1825,Z1825⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨Z292,Z4785,Z292,Z292⟩,⟨(R u121 Z1276 121),Z5513,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),Z6120,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3293 126),(R Z7251 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z522,(R Z4892 u114 114),Z522,Z522⟩,⟨Z1475,Z5617,Z1475,Z1475⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3525,Z7654,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5728 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R (R Z6658 u44 44) u108 108),Z2659,Z2659⟩,Z3757⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5407 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1867 u116 116),(R Z5842 u114 114),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z6928 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4379,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨Z1873,Z5852,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4792,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1288,Z5519,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4900 u117 117),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1490,(R Z5626 u114 114),Z1490,Z1490⟩,⟨Z2413,(R Z6444 u116 116),Z2413,Z2413⟩,⟨Z3550,Z7675,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z5318,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5738 u114 114),Z1726,Z1726⟩,⟨(R Z2664 u116 116),Z6678,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4489 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,Z5438,Z1116,Z1116⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,Z4825,Z387,Z387⟩,⟨Z1361,Z5550,Z1361,Z1361⟩,⟨(R Z2186 u108 108),Z6208,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3352,(R Z7381 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5224,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1560,(R Z5649 u117 117),Z1560,Z1560⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z3595,(R Z7735 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z901 84),(R Z5346 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u114 114),(R Z5768 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6753,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4635 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5475 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z6012,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7124 u44 44) u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z450,Z4849,Z450,Z450⟩,⟨Z1421,(R (R Z5573 u114 114) u117 117),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z6276,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3428,Z7534,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z657 14),Z5251,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u79 Z1598 79),(R Z5676 u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5366,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1805,(R Z5796 u114 114),Z1805,Z1805⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6842 u28 28),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4771,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1242 57),(R Z5497 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u56 56),Z6068,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7161 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z490,Z4875,Z490,Z490⟩,⟨(R u84 Z1438 84),Z5596,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z775 16),(R Z5281 u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u1 Z1668 1),(R Z5704 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z6612,Z2629,Z2629⟩,⟨Z3716,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5393 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1837,Z5822,Z1837,Z1837⟩,⟨(R u121 Z2951 121),Z6869,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4229 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4405 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5424,Z1082,Z1082⟩,⟨Z1888,(R (R Z5858 u114 114) u117 117),Z1888,Z1888⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4797,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5525,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨Z546,Z5200,Z546,Z546⟩,⟨Z1498,Z5631,Z1498,Z1498⟩,⟨(R Z2425 u15 15),(R Z6456 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3568,(R Z7691 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z873,(R Z5323 u117 117),Z873,Z873⟩,⟨Z1738,(R Z5743 u117 117),Z1738,Z1738⟩,⟨Z2674,Z6688,Z2674,Z2674⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4537 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),Z5447,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1952,Z5984,Z1952,Z1952⟩,⟨(R u121 Z3059 121),Z7083,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5555 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,Z6224,Z2200,Z2200⟩,⟨Z3372,(R Z7386 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z599,Z5234,Z599,Z599⟩,⟨(R Z1574 u15 15),Z5658,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6516,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3609,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R Z915 u114 114),Z5351,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1773,(R Z5774 u114 114),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6770,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4659 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6024 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z7132 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4855 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u84 Z1425 84),Z5580,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R Z6288 u116 116),Z2295,Z2295⟩,⟨Z3443,Z7546,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5258,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5683 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),Z6574,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3663,(R (R Z7772 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5802 u114 114),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6848,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4775,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1250 57),(R Z5504 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2073 120),(R (R Z6086 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3255,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z503,(R Z4883 u114 114),Z503,Z503⟩,⟨Z1458,(R Z5602 u114 114),Z1458,Z1458⟩,⟨Z2347,Z6400,Z2347,Z2347⟩,⟨Z3503,(R Z7621 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z5292 u114 114),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5713 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6632,Z2637,Z2637⟩,⟨Z3733,(R (R Z7837 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z1032,Z5398,Z1032,Z1032⟩,⟨(R Z1844 u44 44),Z5831,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4431,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1089 54),Z5429,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1902,(R Z5865 u117 117),Z1902,Z1902⟩,⟨(R u57 Z3031 57),Z7003,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4807 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1336,Z5534,Z1336,Z1336⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6172,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z7344,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z557 16),Z5208,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 Z1535 126),Z5637,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2433,Z6472,Z2433,Z2433⟩,⟨Z3574,Z7699,Z3574,Z3574⟩⟩,⟨⟨(R Z885 u20 20),Z5333,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨(R u54 Z2720 54),Z6708,(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4575 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z5457,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,(R Z5992 u28 28),Z1963,Z1963⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7092,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4834 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5561,Z1373,Z1373⟩,⟨(R Z2210 u44 44),Z6244,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩,⟨⟨(R Z625 u15 15),Z5239,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1582 79),Z5664,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6532,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3615,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z938 u20 20),(R Z5357 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R Z5779 u117 117),Z1787,Z1787⟩,⟨Z2837,(R (R Z6802 u44 44) u108 108),Z2837,Z2837⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4685 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5487,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z6040,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7139,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z476,Z4861,Z476,Z476⟩,⟨(R u84 Z1429 84),Z5587,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6356,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R (R Z7561 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5266,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1654,Z5691,Z1654,Z1654⟩,⟨Z2576,Z6584,Z2576,Z2576⟩,⟨Z3689,(R (R Z7787 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,(R Z5807 u117 117),Z1821,Z1821⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6853,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z5510,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6104,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3261,Z7232,Z3261,Z3261⟩⟩,⟨⟨(R Z516 u15 15),Z4888,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5611 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6414,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7646 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R Z5301 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5719 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,(R Z6648 u116 116),Z2656,Z2656⟩,⟨Z3741,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z1047,(R Z5403 u114 114),Z1047,Z1047⟩,⟨Z1857,(R Z5838 u114 114),Z1857,Z1857⟩,⟨(R u121 Z2959 121),Z6906,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4289 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4447 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5434,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u117 117),Z5960,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z3045 121),(R Z7020 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4813,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,Z5543,Z1340,Z1340⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨Z3337,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z580,Z5220,Z580,Z580⟩,⟨(R Z1547 u78 78),(R Z5642 u114 114),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u79 Z2440 79),(R Z6488 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩,⟨⟨(R Z890 u20 20),Z5341,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1759 u114 114),Z5761,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u54 Z2726 54),Z6725,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4599 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5467 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),Z6000,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7108 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4843 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5568 u117 117),Z1390,Z1390⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨Z3390,(R Z7525 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z644,(R Z5243 u117 117),Z644,Z644⟩,⟨(R u79 Z1589 79),(R Z5668 u117 117),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u57 Z2515 57),(R Z6552 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z943,Z5362,Z943,Z943⟩,⟨Z1791,Z5791,Z1791,Z1791⟩,⟨Z2842,Z6830,Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨Z163,(R Z4715 u117 117),Z163,Z163⟩,⟨(R u120 Z1223 120),Z5492,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2048,Z6054,Z2048,Z2048⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7150 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z486,Z4867,Z486,Z486⟩,⟨(R u84 Z1434 84),Z5591,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2330,Z6368,Z2330,Z2330⟩,⟨Z3471,Z7582,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5273 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1658 u80 80),(R Z5696 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2619,(R Z6594 u116 116),Z2619,Z2619⟩,⟨Z3708,(R (R Z7808 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5384 u114 114),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1828,(R Z5817 u114 114),Z1828,Z1828⟩,⟨(R u57 Z2947 57),(R (R Z6859 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4047⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4786,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1277 121),Z5514,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z6124,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3294 126),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z523,(R Z4893 u114 114),Z523,Z523⟩,⟨Z1478,(R Z5619 u114 114),Z1478,Z1478⟩,⟨Z2402,Z6432,Z2402,Z2402⟩,⟨Z3545,Z7661,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R Z5309 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5732 u114 114),Z1706,Z1706⟩,⟨(R Z2660 u116 116),(R (R Z6660 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3758⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5413 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5843 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z6953,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4383,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z5421,Z1077,Z1077⟩,⟨Z1874,(R (R Z5853 u114 114) u117 117),Z1874,Z1874⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R Z4793 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5521,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6144,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7310 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z535,Z5195,Z535,Z535⟩,⟨Z1495,Z5627,Z1495,Z1495⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,⟨Z3563,(R Z7676 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R (R Z5739 u114 114) u117 117),Z1729,Z1729⟩,⟨Z2665,Z6680,Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4491 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z5439 u117 117),Z1119,Z1119⟩,⟨(R u54 Z1934 54),Z5976,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3056 121),Z7047,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),Z5551,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3353,Z7383,Z3353,Z3353⟩⟩,⟨⟨(R Z596 u108 108),(R Z5229 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1566,Z5652,Z1566,Z1566⟩,⟨(R u16 Z2463 16),Z6508,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3596,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z902 84),Z5347,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z5770 u117 117),Z1765,Z1765⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6754 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z5476,Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R (R Z6014 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z452 14),Z4850,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u84 Z1422 84),(R Z5575 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2239 u108 108),(R (R Z6278 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3430,(R (R Z7535 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5252 u114 114),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1601 u87 87),Z5679,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R Z6564 u28 28) u116 116),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3647,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z997 84),(R Z5367 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5798 u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u120 Z2912 120),(R Z6843 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3880⟩⟩,⟨⟨⟨Z182,Z4772,Z182,Z182⟩,⟨(R u57 Z1244 57),(R Z5498 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z6072,Z2067,Z2067⟩,⟨(R (R Z3234 u61 61) u64 64),Z7162,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4877 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1440 84),Z5597,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2344,Z6384,Z2344,Z2344⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z777 16),Z5283,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u1 Z1672 1),Z5709,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R (R Z6614 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3718,(R Z7830 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R Z1839 u44 44),(R (R Z5824 u114 114) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2952 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4407 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u54 Z1083 54),(R Z5425 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1894,(R (R Z5859 u114 114) u117 117),Z1894,Z1894⟩,⟨(R u57 Z3022 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4799,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1322,(R Z5526 u114 114),Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z6162 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7330 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z547 16),(R Z5202 u114 114),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1499,(R Z5632 u114 114),Z1499,Z1499⟩,⟨Z2428,Z6460,Z2428,Z2428⟩,⟨Z3569,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z881,Z5327,Z881,Z881⟩,⟨Z1739,(R Z5748 u117 117),Z1739,Z1739⟩,⟨Z2680,(R (R Z6690 u44 44) u108 108),Z2680,Z2680⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4539 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),(R Z5448 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u121 Z3060 121),Z7084,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4831,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1366 u28 28),Z5558,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2202,(R Z6228 u116 116),Z2202,Z2202⟩,⟨Z3373,Z7387,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z605 14),Z5235,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1577 u15 15),(R Z5659 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6518 u44 44) u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3610,(R (R Z7746 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z917,Z5354,Z917,Z917⟩,⟨Z1777,(R (R Z5775 u114 114) u117 117),Z1777,Z1777⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6773,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3841⟩⟩,⟨⟨⟨Z87,Z4671,Z87,Z87⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5482 u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3199 126),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,Z4858,Z460,Z460⟩,⟨Z1426,(R Z5582 u117 117),Z1426,Z1426⟩,⟨Z2310,Z6292,Z2310,Z2310⟩,⟨Z3445,(R (R Z7553 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5260,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1637,(R Z5687 u114 114),Z1637,Z1637⟩,⟨Z2570,Z6576,Z2570,Z2570⟩,⟨Z3665,(R Z7774 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5803 u114 114) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6849,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4776,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5505 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6092,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3258,(R Z7178 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z509,Z4884,Z509,Z509⟩,⟨Z1461,(R Z5604 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6404,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R Z5294 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6636,Z2651,Z2651⟩,⟨Z3735,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z1041,(R Z5399 u117 117),Z1041,Z1041⟩,⟨Z1845,(R Z5833 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2956 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4435,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1092 54),Z5431,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5871 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3032 57),Z7010,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4808,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1337,(R Z5536 u114 114),Z1337,Z1337⟩,⟨(R (R Z2160 u44 44) u58 58),Z6180,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3326,Z7347,Z3326,Z3326⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5209,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R Z5638 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u79 Z2434 79),Z6476,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3575,(R (R Z7701 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z886 u20 20),(R Z5334 u114 114),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1751,(R Z5755 u114 114),Z1751,Z1751⟩,⟨(R u54 Z2722 54),(R Z6712 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4587,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5458 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5994,Z1965,Z1965⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7101,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4837,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5562 u117 117),Z1384,Z1384⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z637 79),Z5240,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1583,Z5665,Z1583,Z1583⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3616,(R (R Z7752 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z940 u20 20),Z5358,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z5784 u117 117),Z1788,Z1788⟩,⟨Z2838,Z6807,Z2838,Z2838⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4687 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5488 u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u126 Z3205 126),(R (R Z7141 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z480,(R Z4862 u114 114),Z480,Z480⟩,⟨Z1430,Z5588,Z1430,Z1430⟩,⟨(R (R Z2320 u46 46) u61 61),Z6358,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5267,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1655 u80 80),Z5692,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u54 Z2579 54),(R (R Z6586 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3691,(R (R Z7791 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1010 84),Z5381,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5812 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3999⟩⟩,⟨⟨⟨Z247,Z4782,Z247,Z247⟩,⟨(R u121 Z1271 121),Z5511,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3291 126),Z7240,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z517,(R Z4889 u114 114),Z517,Z517⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5613 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6416,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z5302 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5721 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6652,Z2657,Z2657⟩,⟨Z3754,(R Z7852 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z1049,(R (R Z5404 u114 114) u117 117),Z1049,Z1049⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5839 u114 114) u117 117),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6911,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4453 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5964,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z7023 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4814,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1341,Z5544,Z1341,Z1341⟩,⟨Z2180,(R Z6196 u28 28),Z2180,Z2180⟩,⟨Z3339,Z7364,Z3339,Z3339⟩⟩,⟨⟨Z586,Z5221,Z586,Z586⟩,⟨Z1553,(R Z5643 u117 117),Z1553,Z1553⟩,⟨(R u79 Z2443 79),Z6492,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3591,Z7720,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z891 84),Z5342,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u114 114),(R Z5762 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u54 Z2729 54),(R (R Z6727 u44 44) u108 108),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4605 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5469 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z6004,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3119 u116 116),Z7112,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z436,(R Z4845 u117 117),Z436,Z436⟩,⟨Z1391,Z5570,Z1391,Z1391⟩,⟨Z2233,Z6264,Z2233,Z2233⟩,⟨Z3422,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5246,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1591 79),Z5671,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 Z2518 57),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7756 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z945 84),Z5363,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1793,(R Z5792 u117 117),Z1793,Z1793⟩,⟨Z2843,Z6831,Z2843,Z2843⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4719 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5493,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨Z3211,(R (R Z7154 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z487 u78 78),Z4869,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1435 84),(R Z5592 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,Z6372,Z2332,Z2332⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5275,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1659,(R Z5697 u114 114),Z1659,Z1659⟩,⟨Z2620,(R Z6596 u116 116),Z2620,Z2620⟩,⟨Z3710,(R (R Z7812 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5389,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1830,Z5818,Z1830,Z1830⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6863,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4191⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4787,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1279 121),(R Z5515 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6126,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7261 u44 44) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4894 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1481,(R Z5621 u117 117),Z1481,Z1481⟩,⟨Z2404,(R (R Z6434 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3546,Z7667,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),Z5313,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6664,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3759⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5414 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5846,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2964 121),Z6960,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35459 ok35459)
