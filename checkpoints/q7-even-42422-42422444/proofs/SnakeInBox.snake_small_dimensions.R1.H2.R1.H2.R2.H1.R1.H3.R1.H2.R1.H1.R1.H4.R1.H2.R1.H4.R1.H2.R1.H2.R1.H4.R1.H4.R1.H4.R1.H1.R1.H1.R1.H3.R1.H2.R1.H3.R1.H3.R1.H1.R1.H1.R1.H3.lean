import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 14899019870) (lf 57349)) (node (lf 11476967587) (lf 126450951569419) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1026920777712959542) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345375905) (lf 134706147819630) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10268844169) (lf 83571943604235) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 954846692342661144) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532526851584983048) (lf 8412679177889687191624) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621361843598311496) (lf 6272613637970259607564) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1812111379) (lf 1026919677798285319) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 8265096202707324796972) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125297862) (lf 1026937270387376212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 999900282413105174) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954912905) (lf 1117004866834595916) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 7896161325630509187124) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 1103490769484300296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 107763548586026) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 7895981166252251250712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 8043699256020504772672) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 16443326538) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 963853892201398296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 1026904285038542872) (lf 3020201997) (lf 3020201997)) (node (lf 113813212455107) (lf 9150611991234194735176) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324271) (lf 855785093665898508) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182836929063844724740) (lf 1026920777309929483) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 981879285223211052) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 9150593984532266614870) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437688) (lf 8191075029336124031002) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698111123) (lf 116556688949255) (lf 14698111123) (lf 14698111123)) (node (lf 12752076954) (lf 8412724202890844700724) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867210) (lf 1103472078591655956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 122057602613296) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 9150395792063801491480) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 963875880487796800) (lf 47834058006599) (lf 47834058006599)) (node (lf 134155788370084) (lf 828750301493461000) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 81605370723245044590002182) (lf 918828887084204039) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 114358605185036) (lf 974947) (lf 974947))) (node (node (lf 14295670933) (lf 105560230330375) (lf 14295670933) (lf 14295670933)) (node (lf 11437260579116744491030) (lf 7527091336166825705524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 1026940568922259546) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 1071957877122252832) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1008926172358901850) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034767) (lf 1103503965234642976) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 15973417070) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8486403077401597247512) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 1035933475868033088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 7674728314962298044424) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 94567328989228) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 8265042159511796252716) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 112158642618444) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 122055723565076) (lf 1728691) (lf 1728691))) (node (node (lf 963870386017198214) (lf 109958276907015) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925158) (lf 9150449850652492824628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 1035953265735155812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 10805780625) (lf 123154631311456) (lf 10805780625) (lf 10805780625)) (node (lf 5033730115) (lf 954863185017077814) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 134701315325990) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 130855037943876) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 126452293746699) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1116992771199942710) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430625952) (lf 1103503967247908926) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1138699) (lf 136348502523915) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8486466127796380549144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 8265123239698251857992) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 91268860657676) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 98965107064884) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 9150539918246993887276) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 1035944470984310868) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 104463671476246) (lf 16577781975) (lf 16577781975))) (node (node (lf 6789122479188201341064) (lf 963886877550231636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 954862085505450036) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108003719927611542) (lf 134699302060040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 114360618450986) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 774702705905336344) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 918839884214009920) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 16443490398) (lf 1876069) (lf 1876069))) (node (node (lf 11610988677) (lf 1008889885857349643) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 1035911485635477528) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1035937873914544200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 7305793435686459179020) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 100064618856502) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 9150593961442522431532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206673) (lf 9150611998930776129622) (lf 15101206673) (lf 15101206673)) (node (lf 2007261) (lf 114359544709146) (lf 2007261) (lf 2007261))) (node (node (lf 10403094669) (lf 1026938369496236039) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211759) (lf 8486529193584326639668) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1103489670777962516) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 909831590682116158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 9150404799263056248856) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 8412697187890150195264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 90169080578056) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 963864884028997639) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 8043600165833586163756) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 981896877409255500) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 828744804740546580) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 105562176995392) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 8412535051706494795828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134419) (lf 1117012562409242714) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 114359947362336) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 119853881704459) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 900819988146356278) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701855) (lf 134702523777060) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 111063425695806) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 7896125281440327368728) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 8412634141893413404744) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 108860778528776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 94567060717612) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 900814491930394668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 963886875604074580) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 7010483406417541988374) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 954875280248963148) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 125352782151780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178765) (lf 104464745218086) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1035953265466703879) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 963870382929657910) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 134701583761450) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227973) (lf 122059079008326) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 9060728938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943859833552900) (lf 8043681241621995257920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778806339) (lf 16443277380) (lf 6778806339) (lf 6778806339))) (node (node (lf 614411) (lf 810731505138958360) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8412697165899917639704) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936859236700815496) (lf 9150566955237920948296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 876645) (lf 7674611223571009454092) (lf 876645) (lf 876645))) (node (node (lf 10403111059) (lf 1116991671687872523) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 8486466138791496826924) (lf 1482931) (lf 1482931)) (node (lf 12396644407632502292496) (lf 8412697199984778100822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 108861718052886) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278472) (lf 1026937269984591883) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 8486466143189543338036) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 1103475376589717516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 12349472816) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 7527082313574408159256) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 8486457142587358347328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531981545509) (lf 134706147213416) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119165653132) (lf 7379508371979579588652) (lf 95119165653132) (lf 95119165653132)) (node (lf 981897982089117834) (lf 8412670172889455689804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936113) (lf 8191246158425383026700) (lf 17248936113) (lf 17248936113))) (node (node (lf 10268876933) (lf 954868679756480523) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476296319124) (lf 9150611975841031946284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107603027) (lf 117656200757334) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 8191102054232423186464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832377997) (lf 1035945568885194763) (lf 14832377997) (lf 14832377997)) (node (lf 69823350956063) (lf 1035926877456089140) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 134702523662358) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 13154844740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 8412580072309605793816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497987) (lf 8486511185782886891584) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808365607) (lf 855785093397463048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695879) (lf 1008900883591462956) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989769868) (lf 8486529206778466173004) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 91269397528596) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546404981246148614) (lf 981894678989979720) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 7527136372163099492404) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1026943867457142880) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 93469494558756) (lf 3416479) (lf 3416479))) (node (node (lf 6375858207) (lf 119855828156506) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 8043699250522946633782) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 134701181108260) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 130854635290686) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8486421091800106762264) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 7896161336625625464904) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108012517094375590) (lf 936823496263729160) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940557) (lf 900818890580885556) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 8265060173910305767468) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 8486484175180238897236) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261021641035644936) (lf 1008918473160097803) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136901614297269) (lf 7822338320538517733428) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232641372183) (lf 1117019159881777254) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 114360350015526) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 125351439925255) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8486484158687564480566) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818464) (lf 1103503966308384816) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227975) (lf 8781650087062056714310) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 6641602569237720039448) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 900825485704495168) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 16443293766) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 918817895927611416) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1008916274808094792) (lf 1663051) (lf 1663051)) (node (lf 827437) (lf 8781415867995595816972) (lf 827437) (lf 827437))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 14027448521) (lf 981902374967394390) (lf 14027448521) (lf 14027448521)) (node (lf 25233924200) (lf 114359276273686) (lf 25233924200) (lf 25233924200))) (node (node (lf 10404368998033136959498) (lf 116555346771979) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 8412697181293080428596) (lf 12819194011) (lf 12819194011)) (node (lf 1558295504352788506) (lf 1103496267310956556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 108863462883376) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 8264952076524132401176) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 8043744292016778559552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 828744803935240200) (lf 6778560549) (lf 6778560549))) (node (node (lf 253963) (lf 1116976278524854283) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 8043591158634331406380) (lf 4228259887) (lf 4228259887)) (node (lf 5167996997) (lf 8265105227498765598796) (lf 5167996997) (lf 5167996997)) (node (lf 17181819056) (lf 111060070252556) (lf 17181819056) (lf 17181819056))) (node (node (lf 117108257235077) (lf 1008911876090232843) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1035922480751755308) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 1008926170412744794) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 891813892027105312) (lf 17249018049) (lf 17249018049))) (node (node (lf 120957017735308) (lf 1117010364392734806) (lf 120957017735308) (lf 120957017735308)) (node (lf 11732696719070564040734) (lf 98964503085108) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810645) (lf 1103492969715548186) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 13557497930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 7527172385566955733016) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 1026926275271098432) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 999900281473581064) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 8486367059599694495788) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 104463537258516) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 1026930672914726923) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 8265006135112823734324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1035951068054077536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 111061680865316) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 1035951068658057312) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119024) (lf 8265096208204882935862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105785658228184424664121374) (lf 1103490771497566246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375425) (lf 8781541999571487998020) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277830) (lf 3408255) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 8043735262827291246616) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 81373255860236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 96767089967126) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715094462613) (lf 1035940071326973963) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 8412634130898297126964) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248573974) (lf 1103473177297993736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 999890383721447462) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 134703731900490) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457353) (lf 13556842570) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 15972810856) (lf 90117)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1103489673596534846) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490069641) (lf 117656804573195) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275464) (lf 8043744270026546003992) (lf 101166882275464) (lf 101166882275464)) (node (lf 12101532530700077023240) (lf 8486466154184659615816) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1621361843598295112) (lf 7453205258689818394636) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5570207763) (lf 1026919677798285323) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 101165136936982) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349909) (lf 1117004865827602443) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184565) (lf 8265096207105371308084) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553951430) (lf 1103492968507588616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277077) (lf 108863060230186) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 8043555118842196099096) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 16443375696) (lf 15504007363) (lf 15504007363))) (node (node (lf 11611021453) (lf 981868287690473479) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 9150611964845915668504) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 1026930674659786824) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 12349177868) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981044251920580612) (lf 100064887128118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 8412724198492798189612) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 1008923972731666518) (lf 14027432081) (lf 14027432081)) (node (lf 140754200461496) (lf 7453250302382673575962) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805797013) (lf 116557293273172) (lf 10805797013) (lf 10805797013)) (node (lf 11946770586) (lf 8486511179185817124916) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867162) (lf 1103473178103300116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 11812012080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 810731504266543128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9150548936441364922432) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099004218327990436) (lf 87970057289736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 918828891043889196) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 810742499382820908) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 8486484170782192386124) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 9396092940) (lf 974931) (lf 974931))) (node (node (lf 7822230218758660702340) (lf 105562176831552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 7822239241346715402292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 108862389141536) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1026940568519524363) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 7527172402059630149686) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701915) (lf 1103473179177041956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 107764890763326) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 900803495471939608) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1116998268758081600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941383) (lf 107761266884616) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 8412616112101741101100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 8043744303011894837332) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 9932963860) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 963870385950048390) (lf 109960223342664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 864790092957876276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 9150621013826612281444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260681) (lf 12349390886) (lf 3260681) (lf 3260681))) (node (node (lf 12953329817) (lf 1117015861950873696) (lf 12953329817) (lf 12953329817)) (node (lf 6644342851) (lf 8043744286519220420662) (lf 6644342851) (lf 6644342851)) (node (lf 1008928926708973774) (lf 1103512761730449446) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3547567) (lf 111063962566726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 136348502524010) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 100064014712886) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 134702925938750) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 810731499300257799) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 963853890255241240) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 8412697192288196706376) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459531) (lf 8191102043237306908684) (lf 7181459531) (lf 7181459531))) (node (node (lf 10403094675) (lf 98963160465419) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 954857687458938924) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 1117009263874359380) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 8191210135125922136086) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 981901276059746388) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 8043744285419708792884) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 1103512759717183496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277079) (lf 11409358890) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 9150359763266782461976) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 918839885556187200) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264549) (lf 2007144) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 13758472325) (lf 1026904284635267079) (lf 13758472325) (lf 13758472325)) (node (lf 96768634470564) (lf 1116976278525526040) (lf 96768634470564) (lf 96768634470564)) (node (lf 927853687049044106) (lf 1117002666804592712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 900825487650652224) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 1008900882987483180) (lf 169328347742228) (lf 169328347742228)) (node (lf 8265082710607389065360) (lf 1026938371241181270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17181868252) (lf 10335617050) (lf 17181868252) (lf 17181868252))) (node (node (lf 14832328853) (lf 1026938371845161046) (lf 14832328853) (lf 14832328853)) (node (lf 35738356211743) (lf 1026919678201331764) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 1103490770289606676) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 12752191550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7379562404179991855128) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 8486484164185122619456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 828753600028393480) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433739) (lf 963864887317676076) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 8412724216084984234060) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 82473304375316) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 918844284206678088) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091763) (lf 819754095341912116) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 119855224012890) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 122056528871456) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1117012563415990362) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 900819989488533558) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909938767) (lf 1103490771363348516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 114361960628286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 8043699234030272217112) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 8486421118188385828936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 891787499989942280) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 82209907429036952849055752) (lf 94566456066059) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1369129474381430800) (lf 7822338316140471222316) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 963886876946251860) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 87970996813846) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 963882479503720524) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 8412616116499787612212) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1117018060370149476) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 8191210143922015158310) (lf 3195149) (lf 3195149))) (node (node (lf 15101075617) (lf 1035953267681312868) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 963870384271835190) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1103486374122078256) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 13288407110) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8456585227) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 8265042170506912530496) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806307) (lf 1103503967650562116) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155211) (lf 819738704125280280) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8486484142194890063896) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 981894678385999944) (lf 110514207752328) (lf 110514207752328)) (node (lf 876621) (lf 93467883945996) (lf 876621) (lf 876621))) (node (node (lf 12013723795) (lf 1116991672963498036) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 963864885371519020) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502259728) (lf 8486484176279750525014) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 8191246163922941165590) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828750302635262088) (lf 1035944471588290644) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 963869283418030132) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224275530) (lf 1103478675124649996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 999900284157935664) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 7822230218754297856024) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 954868681233039424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181))) (node (node (lf 139275) (lf 1035911484024225803) (lf 139275) (lf 139275)) (node (lf 96768634421388) (lf 7527082324569524437036) (lf 96768634421388) (lf 96768634421388)) (node (lf 1679437) (lf 954875278302806092) (lf 1679437) (lf 1679437)) (node (lf 16040730801) (lf 891789699013197836) (lf 16040730801) (lf 16040730801))) (node (node (lf 12147957909) (lf 963875882433953856) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 1026915281496997932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933443) (lf 1117010363788755030) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 93469226123296) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832279693) (lf 117656804737110) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672815) (lf 9150620987438333214772) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 1103490770423824406) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 107764488405060) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8486367048604578218008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 1008911876761583680) (lf 127007083520195) (lf 127007083520195)) (node (lf 56631493189671) (lf 891813890416492552) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695919) (lf 1026915279751708679) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 7896071249239915102252) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 1026932872340865100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 93468420816916) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 1008916276754251848) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 7822284277342989189172) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 9150612004428334268512) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 96768029491236) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1026943867054456839) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8412634131997808754742) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 1103512761596231716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 8781650082664010203198) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 918817893981454360) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720617126) (lf 122054918258696) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715081) (lf 918833289090400308) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 8412634126500250615852) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 981901274113589332) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 7010510428015306260502) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685128) (lf 1026932871938015239) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526455) (lf 7896125296833490157620) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 136347898544234) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 122056931524646) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 125351439925259) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 981884782781349942) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 134701986414640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 1071965570348154950) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 7084324427007554584600) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 900825487046672448) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459491) (lf 1103503967784779846) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155085) (lf 918817896196046872) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 1008916276150272072) (lf 58829979623499) (lf 58829979623499)) (node (lf 630829) (lf 7305703363693911605260) (lf 630829) (lf 630829))) (node (node (lf 46732801122323) (lf 963870384875814966) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 8412724221582542372950) (lf 15101206735) (lf 15101206735)) (node (lf 140754200477940) (lf 122055857782806) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269907) (lf 116557561544788) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 8486484157588052852788) (lf 12013887643) (lf 12013887643)) (node (lf 12765570287405265141786) (lf 16442818572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 891809490222497840) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 8412526029114077249560) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 8265105220901695832128) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134550210374361710628) (lf 7010438362724686807048) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647179) (lf 83571944439832) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 8264952087519248678956) (lf 7449485359) (lf 7449485359)) (node (lf 5436448837) (lf 8412679180088710447180) (lf 5436448837) (lf 5436448837)) (node (lf 15973613744) (lf 8191264172823892541452) (lf 15973613744) (lf 15973613744))) (node (node (lf 117110136316053) (lf 1026926274868150283) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 1116987273641803820) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 12349341728) (lf 2105569) (lf 2105569))) (node (node (lf 120956615032972) (lf 1117010363385823243) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953575607) (lf 8043645207327418089526) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 134702523744288) (lf 1810637) (lf 1810637)) (node (lf 3375413) (lf 13960151120) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 7822320290746845429784) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 9150611986836148224064) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 104462731952136) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731789) (lf 1035922481624170540) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 864785693569187884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 108861583835156) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 1026930675532202056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100617327796375) (lf 8412580087702768582708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1117015860944126048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293649) (lf 1035951066443415563) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620231053472) (lf 8412670160794827784246) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 105785658228184424395685918) (lf 1103492970520854566) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408193) (lf 114362363281476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 8412670144302153367576) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 954873080621727816) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7305586270103599759372) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 981883683873701940) (lf 14027071633) (lf 14027071633)) (node (lf 12953460909) (lf 918828890439909420) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 1008922871877861460) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 855785094336987158) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 112157300195335) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622839) (lf 918833287144243252) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038389123694614) (lf 1103475376321282056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490065) (lf 8781650069469870669862) (lf 3490065) (lf 3490065))) (node (node (lf 3422871587) (lf 1117018061242564708) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 9150593966940080570422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 134704134553680) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 130855440597066) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 1071978764487688286) (lf 155653)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1026920779055136822) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564941984) (lf 1103490773108179006) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 13490135177) (lf 123154362793995) (lf 13490135177) (lf 13490135177)) (node (lf 101166882259080) (lf 8265105198911463276568) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614661) (lf 963880278534307912) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960547) (lf 87970325725196) (lf 7449960547) (lf 7449960547))) (node (node (lf 1812127763) (lf 1035926877187244043) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8486457131592242069548) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1026937271729553492) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 1071957876451164182) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094446217) (lf 112159246762060) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8412670159695316156468) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 1103496267042521096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 111062083518506) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 8264916047727113371672) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 8412634137495366893632) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 134704133898320) (lf 15504007331) (lf 15504007331))) (node (node (lf 13758505101) (lf 981868290710913048) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292621) (lf 1026904286380720152) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1035937872572366920) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291503) (lf 7453340366678639755276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876947) (lf 1116992772206690358) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 8486511174787770613804) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206729) (lf 8486529212276024311894) (lf 15101206729) (lf 15101206729)) (node (lf 2105589) (lf 93468823470106) (lf 2105589) (lf 2105589))) (node (node (lf 10805797005) (lf 981902375571374166) (lf 10805797005) (lf 10805797005)) (node (lf 104465551409306) (lf 1008905279691817012) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253801626) (lf 1103478675661520916) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 130853695766576) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8412535036313332006936) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 963875881829974080) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788124324) (lf 8191075019440519381000) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187975) (lf 918828887084204043) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 981896876067078220) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 130851279847436) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 105560230330379) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 7896026217641687826484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 1026940570264436826) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 8191246169420499304480) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1035947767908483083) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 1103475378200330276) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 108864402407486) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 900803496814116888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 105561572851776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941351) (lf 882780300735184904) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381430828) (lf 900814490588217388) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731147) (lf 8265105231896812109908) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 130851816718356) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 1117002667811340360) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7822320306140008218676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 1035953267077333092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 999900283486847014) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1117015860944044043) (lf 15100813465) (lf 15100813465)) (node (lf 5033746499) (lf 8412679167994082541622) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373654) (lf 1103478677137915946) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178821) (lf 909835983359918150) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 136347495776267) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904130) (lf 7822320312737077985344) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 810731504870522904) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 963853891597418520) (lf 11611234467) (lf 11611234467)) (node (lf 114362699792580) (lf 8486484168583169130568) (lf 114362699792580) (lf 114362699792580)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 98965375500340) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 8043744281021662281772) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632502292552) (lf 116556689129556) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577650871) (lf 855766399552307222) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278484) (lf 1008922873824018516) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 8265105214304626065460) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 1103466580496564236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 130853293113386) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 774702707247513624) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 8265096213702441074752) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806341) (lf 16443621486) (lf 6778806341) (lf 6778806341))) (node (node (lf 112711552835717) (lf 1026904286984699928) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 83571340296216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981897982156300426) (lf 109959619362888) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 7453376395475658784780) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408787) (lf 918839886428602432) (lf 14295408787) (lf 14295408787)) (node (lf 101716973625493) (lf 8486529189186280128556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1035945569153761366) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 828753601639006240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832328845) (lf 1026938369496236043) (lf 14832328845) (lf 14832328845)) (node (lf 69823350956087) (lf 9150611980239078457396) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 16442884116) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 104465953521726) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 8043645190834743672856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 981890278997311552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 91268592222216) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695883) (lf 963864887586111532) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 819749697295401004) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989769924) (lf 8486511192379956658252) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 828750302298767380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 954873081225707592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 819754096684089396) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 1117012562812010586) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 10738270240) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 7822338321638029361206) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451415) (lf 1103492970386636836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 122058542137406) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 8265060162915189489688) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 918844282260521032) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 111059801817096) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 94567329153068) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 7896125292435443646508) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 8265123246295321624660) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1008918473160097799) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 900818888634728500) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 1117019159479009382) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454617) (lf 1035953265466703883) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1103490772168654896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 130855172161606) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 136348502573176) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853827) (lf 8412616123096857378880) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 134703328591940) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 864774700399067160) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 981868288764755992) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699792520) (lf 8412724213885960978504) (lf 114362699792520) (lf 114362699792520)) (node (lf 876589) (lf 8191120057635816423436) (lf 876589) (lf 876589))) (node (node (lf 14161207443) (lf 98965107228724) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9150548925446248644652) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 981902373625217110) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161192) (lf 891795196571336726) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 963869284760207412) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224275482) (lf 1103489670241091596) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 104465416306736) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 7896017195049270280216) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 828743704423596040) (lf 7047258149) (lf 7047258149))) (node (node (lf 139271) (lf 83571944275992) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 7822230229749414133804) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 9150539935839179931724) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248690353) (lf 8781541968785162420236) (lf 17248690353) (lf 17248690353))) (node (node (lf 14295441557) (lf 981890277923356683) (lf 14295441557) (lf 14295441557)) (node (lf 1098977826827436180) (lf 1035922479409578028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 2105593) (lf 96767761055776) (lf 2105593) (lf 2105593))) (node (node (lf 87971266199692) (lf 117654858416139) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216672799) (lf 1035926878798266420) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843421) (lf 16442900502) (lf 1843421) (lf 1843421)) (node (lf 3211569) (lf 13289062470) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 864774698452910104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 1008911878103760960) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 927837190414745734) (lf 1026915282100977708) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226791) (lf 8043645201829859950636) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989720716) (lf 9150611993433217990732) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 100615582834835) (lf 1026930672914726919) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647172) (lf 1026943868799320160) (lf 186922681647172) (lf 186922681647172)) (node (lf 3457285) (lf 12349374500) (lf 3457285) (lf 3457285))) (node (node (lf 35736342749209) (lf 1026943869403299936) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 918834386655871030) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364418591) (lf 1103478676869480486) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309887) (lf 7453376426261984362564) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 9150503878454858579992) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 8412670170690432434248) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 9127657480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456905) (lf 918833289358835764) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 8486421102795223040044) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 981901275455766612) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 1026932871938015243) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288719513) (lf 8043699249423435006004) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104422856248672278) (lf 1103458883646619656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 11140923430) (lf 3260687) (lf 3260687))) (node (node (lf 3422855203) (lf 125353654567012) (lf 3422855203) (lf 3422855203)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 193520556703776) (lf 134703329247300) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293511) (lf 114362765934666) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 7379472332187444281368) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 7822338327135587500096) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887652990688889487364) (lf 954846692946640920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703013) (lf 1008889887871205400) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7453277316283856453644) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 981884783385329718) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 981879283881033772) (lf 1466531) (lf 1466531)) (node (lf 14027432137) (lf 8486511197877514797142) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284664) (lf 10067181590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 1117009264881107028) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 981883681927544884) (lf 12752142506) (lf 12752142506)) (node (lf 122610245066955) (lf 134699570495500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 111062486171696) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 8486313005409049673752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8412679173491640680512) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 819749699509993516) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 12248998395249496195084) (lf 8486466156383682871372) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753461969072) (lf 909804097522712588) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12147925125) (lf 1035933476472012864) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 94566456573996) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 1008926171754922074) (lf 14430150867) (lf 14430150867)) (node (lf 2105537) (lf 999900283084193824) (lf 2105537) (lf 2105537))) (node (node (lf 120957017686156) (lf 117656804900950) (lf 120957017686156) (lf 120957017686156)) (node (lf 12953575599) (lf 8412580088802280210486) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1103486373048336416) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 14899675230) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 8265042148516679974936) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 1026926276613275712) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 8191210127429340741640) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 94565113888775) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 864785694911365164) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1035940072937799756) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 111060607123476) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 1035937874518523976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 8486367063997741006900) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681532436) (lf 123153758896224) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 11006705700) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808763408) (lf 123154362876000) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1153027619828400288) (lf 8486457137089800208438) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195735) (lf 1103496269055787046) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440961) (lf 122058944790596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 101166882275492) (lf 8486457120597125791768) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874249) (lf 8043744296414825070664) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 82472767504396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 7896161321232462676012) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 1008922873220038740) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715631349911) (lf 112157300195339) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614297241) (lf 9150503893848021368884) (lf 136901614297241) (lf 136901614297241)) (node (lf 118211661586583) (lf 134702523547656) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 96768432144426) (lf 3178773) (lf 3178773))) (node (node (lf 6644097059) (lf 125352782102535) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 1008906380545622070) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 2007224) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293515) (lf 13959495760) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 126452897923174) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1035927978309894198) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005126304) (lf 16443228222) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7379382255801213173892) (lf 126452897726475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 8412679151501408124952) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 963880279876485192) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570224147) (lf 98963160465415) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 954857686116761644) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1035944469642133588) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 7305766419586253045782) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349897) (lf 112158642372619) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 954862084163272756) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 16442785800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 909820590197129258) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 8412490000317058220056) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 8486421113790339317824) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 1103512764549021776) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552868493) (lf 1008889888475185176) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1035911484293300248) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 9150620998433449492552) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503516619794991923246) (lf 104463000387596) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516071190675) (lf 1116992771199516683) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 1008900881645305900) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027399313) (lf 1026938369899003990) (lf 14027399313) (lf 14027399313)) (node (lf 2105565) (lf 101165405372442) (lf 2105565) (lf 2105565))) (node (node (lf 14832378011) (lf 1008923973335646294) (lf 14832378011) (lf 14832378011)) (node (lf 1564735) (lf 1008905281033994292) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 134702523645972) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 891817192172601406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 78582687194285503361908741) (lf 3342697) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 30239724199971) (lf 819738702179123224) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687948871) (lf 8265123235300205346880) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 720650714149552136) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 918828891312324652) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 7822239236948668891180) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 8781650055176219508748) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 8043600170231632674868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134467) (lf 1035947769519194202) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 111061412429856) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 119855827992666) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8412616117599299239990) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701903) (lf 1103478676735262756) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 8191246185913173721150) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 7822338305145354944536) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 7822338331533634011208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7674737322161552801800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 94566456066055) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842879504) (lf 9150485875051465343020) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 8412679184486756958292) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 828750302432985110) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 109960223506504) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 7896107282434980642868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1117018059967381604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 101166210678822) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 123154363039840) (lf 12953329809) (lf 12953329809)) (node (lf 5570617411) (lf 8486466144289054965814) (lf 5570617411) (lf 5570617411)) (node (lf 123160269373646) (lf 16443064362) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195205) (lf 114362497499206) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 7896107289032050409536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 1103496271069052996) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 810731499300257803) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 8265123213309972791320) (lf 11745452195) (lf 11745452195)) (node (lf 936859236700815496) (lf 981894677043822664) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13355938164155175485482) (lf 7453250294686092181516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161191059) (lf 1116991672695062580) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 8412679162496524402732) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 8265123247394833252438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117028512710705334) (lf 7305793441184017317910) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 828746454143238280) (lf 1026937269984591879) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 8412679166894570913844) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 7379508360984463310872) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 8412670166292385923136) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806309) (lf 134705073422430) (lf 6778806309) (lf 6778806309))) (node (node (lf 13758734477) (lf 1026904284635267083) (lf 13758734477) (lf 13758734477)) (node (lf 96768634470540) (lf 6715425585324827770924) (lf 96768634470540) (lf 96768634470540)) (node (lf 981896882577490058) (lf 8265096220299510841420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17248936145) (lf 108861046964236) (lf 17248936145) (lf 17248936145))) (node (node (lf 117110136283283) (lf 954868683179196480) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 1026915280154820652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839167571) (lf 1035945570495938646) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 91270202834976) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805747853) (lf 1035945571099918422) (lf 10805747853) (lf 10805747853)) (node (lf 69823350956079) (lf 1026919679543509044) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810651) (lf 134700107366420) (lf 1810651) (lf 1810651)) (node (lf 3309863) (lf 1071961177267748926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 8412724209487914467392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 96766150443016) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433735) (lf 981879285827190828) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 7527136367765052981292) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 1008918473831350348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 87970862596116) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 963880280480464968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 7379562419573154644020) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 8486529217773582450784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326211) (lf 130852622024736) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 119855223881735) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 7896125297933001785398) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451407) (lf 16443015204) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 12751536190) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 8412634115505134338072) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 114358336749576) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 819754097288069172) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 8043699245025388494892) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 8412697198885266473044) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 90170020102166) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261025489527685140) (lf 1008918475777507404) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107974297) (lf 900818889976905780) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 126452293779558) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 8191246172719034187814) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453030032) (lf 1035953267949748324) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818512) (lf 16443113520) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 999907975907491910) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 136347898544139) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 8486403099391829803072) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 1103496271203270726) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 900803497418096664) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 981868290106933272) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699776136) (lf 8486511190180933402696) (lf 114362699776136) (lf 114362699776136)) (node (lf 827469) (lf 765688909446594572) (lf 827469) (lf 827469))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 8265123224305089069100) (lf 1499315) (lf 1499315)) (node (lf 14027448525) (lf 9150566962934502342742) (lf 14027448525) (lf 14027448525)) (node (lf 25233924214) (lf 111060741341206) (lf 25233924214) (lf 25233924214))) (node (node (lf 1270031589404983306) (lf 116557293109332) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819259547) (lf 8265123228703135580212) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224209946) (lf 1103490769752735756) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 107763951239216) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 8043591147639215128600) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 954868682575216704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 81372987424776) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 1116976279532273688) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 7896017206044386557996) (lf 3288719399) (lf 3288719399)) (node (lf 5436448843) (lf 954875279644983372) (lf 5436448843) (lf 5436448843)) (node (lf 17181819088) (lf 7674755338759085572108) (lf 17181819088) (lf 17181819088))) (node (node (lf 99516071190661) (lf 1008911878707740736) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 9150620983040286703660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839151171) (lf 8486511200076538052698) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 855785095008075808) (lf 17249018081) (lf 17249018081))) (node (node (lf 120957017735316) (lf 117657073172566) (lf 120957017735316) (lf 120957017735316)) (node (lf 11732417495893667069982) (lf 1116991671688314932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832804045) (lf 1103475377529241626) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 108864000032838) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 864774699795087384) (lf 12282290339) (lf 12282290339)) (node (lf 127007486189767) (lf 8486529200181396406336) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 12349145096) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1026932873683042380) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 12349243412) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 1026930675263766600) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 8043645206227906461748) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647124) (lf 1035951066711900256) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 108862657576996) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293663) (lf 1026943867054456843) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695649) (lf 8043735279319965663286) (lf 141300197695649) (lf 141300197695649)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 918817895323631640) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 954873079279550536) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 130851011411976) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 954862086109429812) (lf 14026940553) (lf 14026940553)) (node (lf 1450157) (lf 918828889097732140) (lf 1450157) (lf 1450157)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 93468555034646) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 1026932874555457612) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184567) (lf 8265060178308352278580) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419007622332438) (lf 1103472077786349576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 130853024677926) (lf 3293455) (lf 3293455))) (node (node (lf 6644080675) (lf 1117018060974129252) (lf 6644080675) (lf 6644080675)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 134703463465030) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424585) (lf 122059347443786) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608674) (lf 7527046284777389129752) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 1103512763877933126) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887797105876965343236) (lf 954846693215076376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 8486529178191163850776) (lf 3288702989) (lf 3288702989)) (node (lf 99740291179273090748661770) (lf 1026930673317609544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 96766418878476) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122309) (lf 1008906381149601846) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466515) (lf 9150566939844758159404) (lf 1466515) (lf 1466515)) (node (lf 15101206733) (lf 1008923971389489238) (lf 15101206733) (lf 15101206733)) (node (lf 1153058410315284664) (lf 130851950936086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1794203) (lf 1117009263874179083) (lf 1794203) (lf 1794203)) (node (lf 12752142490) (lf 981883683269722164) (lf 12752142490) (lf 12752142490)) (node (lf 122610245001371) (lf 1103464382010146836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 114361021104176) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 810731502924365848) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 8486466149786613104704) (lf 47833655337027) (lf 47833655337027)) (node (lf 134155788370116) (lf 82472499068936) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 647215) (lf 900814492534374444) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 810742498040643628) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 963882477557563468) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181573296) (lf 8781559983183671934988) (lf 17181573296) (lf 17181573296))) (node (node (lf 14295408773) (lf 1035933474257109003) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1116987274044571692) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 8486529214475047567450) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 101165808025632) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 1008926169741606919) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 864791191127326774) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 16442982432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 1507432) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 8412616101106624823320) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 1035933474525855808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526567) (lf 7305793433487435923464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 94565113888779) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 7527172396562072010796) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1117004865827848268) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 114359142055956) (lf 1859763) (lf 1859763))) (node (node (lf 7896026202252887867526) (lf 1035937872303685643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 864790091615698996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 1117015861346893920) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 130852890460196) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884619280) (lf 123152416636939) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 954863183674900534) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 16443031590) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506497) (lf 13154189380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490004101) (lf 3539327) (lf 13490004101) (lf 13490004101)) (node (lf 96768164659336) (lf 954846691000483864) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101532530700077023300) (lf 8265105225299742343240) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621353597059760200) (lf 7453178237092054122508) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675923) (lf 1008905281906409524) (lf 1543675923) (lf 1543675923)) (node (lf 1581233) (lf 8043735273822407524396) (lf 1581233) (lf 1581233)) (node (lf 16040845519) (lf 8486529211176512684116) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 12349259798) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462601) (lf 112159515033676) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 918833288486420532) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1103489669972656136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 12349423658) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 125352782102539) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 8486529194683838267446) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890896033) (lf 16443179112) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342667) (lf 130855843250256) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p32722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c12747758a4a07ba060c775018145fe0808196a2fb03f427780d4a2f713c406a47838242213c3c151798a4a1afa866c7ed0eb91dbe06090cd0edd45de17780d4a2eb0de41b04675a0be19d23d3c7a701810af615e81f88ff71fbc43887faa2e7025c16380d4895b0264256517181f20352881c05f01821dbc437875d00ea001c87547f185fa03523b9c0c12206053a004c0c10ede1dcc437885f0eba1fc40398009089145ae060876f0ee621bc42f875d0fe245ac22444b1813212c28b7c06b059203528b6c51f0d7d45ae0048074a2d30cfc3d75167806e02828b2c52301a91de63bc80c0a2c703043b7886f0eba01d28b0c05f02d6053a8afc76f0181457614982e6a1d743ac1275159a2b2030242cc87310b21b328adc79f03b901e602f8078a20b05ac06f82b70f5d43d61e382ea8f5f017c882882d0f5e0934007800721e9441602f87650f1a44123d3c7a704a545663ba87d3909e1f4a8abc7890f311dc600980c10ee21d123d8c82d0f61455616686ac8fd3217c3f4515384020aba88ec1092239454616686b6a29f44fc1e7514d882e409a8a5d11903b9452602f80d9013a01cc8a3c7610ed94516082814ca28714d42df8594a28316fc6aa513f90ca1f7289ec53121c91d5e3ab8812a277419c2f851398dde1c5289bc879104321cc410486590ce21923bbc777018144d640e883910f9203e439880ea267059c193513189ca4422897c2d30d7144b686a8324a2571be42e28732a2530bfc1ed512785fe0f62892c32522471f143f1886d0e2d21d643b887521ad448627980d4a23f13fc2f3511d80d20d440ad511b90be1eaa88cc79f0ec3217c3b047bd80c61ef288bc0610182440c0a95115864a440686a87148303012c0c047bd807201c23a8c75104261ef419250fd81ca44223b5c8710ed51fd615d91088f4f44043d5474d81ba0a6c17347438f4e1ebc3a1874d0eba1fd487e51138ee6030287ed0fd00e94446060844b0ee6443e42f87f0a21b1ebc41687f4a2171ee4173510981821dbc3a187b305cd441e08290fea20b01c4002814c85c7027417187b58ed621c43da50ffa1fe03023c4c85f0f11440e3c4910190be1dca87fc77520a205323dcc74d0f7143f6004844a8f0b21bc3c2479b909e1e6a3cec7ed0f3943c687887a6a1f7071c0a650f990de1e9a3cbc8710f2d1fb643787ec8ee321c43b850f78f3a077a874c1dd018243a43ce47ad8212056a3c5c78b109e1eb287ac14d00e243ce3c290f190de1d723bfc8710efd43be17f83dca08f026482350ed8e9a1eba424c873109143ae3d780c10e9a1dda0fcc1f9049943a6437876ea1cf405c389505d846e417280dc6ef20351f3e374841f0b6e15823acc7590f9d41ce2dd9072a1cb155c871c8130e2e1d5e3ab886aa1c31bbc86b875b8eb621d286fc2ff21bb1cf435f50db82ae0d9286cc6f10cf61c4a86bc6ef0e65435643190d390e61ef2868c8630e2d432637590c8a19f149c06a475390ca1d4c3ee83c8a13342642f74817902e1d6e3ad88610e2d43363a188050a1d432e37e84450ae543261878330a18f034c2f450c58e6a1c1c84450c38eae20dc2f850c18e0e1b9439c83770e3d1c7637287350e3942fe37287350e3542f63658326a1771bbc38b50b9a09600ca85bc5f10a5e20d485ac8110aad42ce41b875721631f7c1e550af8a621652856c6fb0e650e260998388a15707641e550a987960d14853c7d90f8f21dc3e343898dca0c441c48330a14b17bc40788731065428e0f090a1826a06da84fc6e90a7a16e409a85628f7f1efc1e587530fb9427643a88770f75426e2dc872aa133140c35b5097860e0c9a84ac0850929424e2d6872aa12305241a2508f8e0a423639c86e5071a1c7a42dc85b0d99204643388108f271d5c3c9508b901a207e43b881ea1131b9438d508783d61822842c7530f960d12841c6cd1046219c42d5081901a41fe43b8816a0fb0e7c1d0831d052141ee43387be85e30c0c17880d4a0f300b40178626a0ef16ec05281e9037141d610782d3052141ce0f380a5037141c6380906f829215d2836c6d120450b3e1678290a0d716dc21484cca0d317bc833c86510ce20d231fc6e70c7d419637d83ad0685418e29785548407080c10083a2a0c30e7c1d1809704020b4414844a987e212a282fc09909ea0fc4258505d8dd60dfc197505b9cde11c473447238e6e1c8a82cc00700020adc127905785ce41563d3886f0f65414e03684610e12117a0c0c06701e606040435051909e1e2a827c311065d413606680d10065412e10182050dc5412603684f508bd411e27b84b0a08b01b438d87030e0a119a821c6b70d7e0b34820c4ff01a940fe2d984d0a07b1b5c36e8586a0771ce439147218e061c82414c86f105140e62d984d48b171b9439144a9813213d425445858b161b642c250378c0217fc39550358bf217dc39550338dd608dc32250318b0e1614384902ea05302641f59028a05f13bc036848507d21182816c5fb09e2179a815c06701ee122c0435029897e13b42545027848208b401950258da6408e2dd872a907721cc41d50218b661caa80fc5cf0b361394397501d8936166280dc71520331cc480bc861202b21dc43a50138de61c5a808c6f50e2d403e2a085430065403638b86c50649402e10382cf04c940262df90078a6a164a23fc44508fd) (ReplayFast.packedGroup 6 0x221e2d785ed03a62824377819f0372014438b811914121bbc443808910c6218440790150aae1574399852d074e169c1cf810d063a00cc25284bb12f1492e50485f10b7a170c2e289c5136249262a292478b5e49160cf85a2a48742ec50450ef8e7a43ba3bdc40f0ef6201a920c73d0e5548fe4198835101e21942ab86c30e2d48f60ec85f4a46f48dc193523b827e159a91cc6210c3e00ca91bc6c50e2d48d628185eea467155c2aa811907fa48c60de84d5245f074c28185f4a45b14fc2d0522b8dce1caa914c51f0d6d1fc617687f0a44f074c30252258b322712911c6f324431c5c89fd13f0795487e0f480d4a43b147c301521b82820cd290cc1350ac5485e11b832ea423023404885a90b62484290ac08d012216e42d79210a42725e43498a00a42327148fc8994a41f0e9c1e5520d93da482e3488a00a413236434a8a00a40f0b4c902c20105210f6617983d8a40716bc3955201a28647fe41191fd90ca1c5a8fdc4f10a5203528fcc5310b3147de04884e5107147d62d685a6a3e712b425883eb207147c61f2847523df112c866d0cd00e945ee07d917aa3db00f4070847b00e947ae2da81bca3d3433403951e78bc215142d051e582f21ef28f1c6e3209600cc30f8242a3c30f1c0e18804a3bf073419f814ca3bb15142d485dd0b4146a61f4857f2351476e32e86630dc5476631386e2a3af1bac39551d587ea0fcc37151d38b66133203bc4750c9a01dc878824ea2fb05f48be51d1a1d610ca8e7c4ef08c147360a185b90371472e29e8560a21b443412851c9861e0cba8e3c5fb03dd47168a3809ea3871d9c4058512a3831ac439551bf89be1dba8dec06901a946ee259809ea3731ad439551b781b200dc03851b5a06e14aa8d9c5b70e5546c61e18317074546be29e87cea35b04240b1511780d2445a8d5c03500ed410616c9040a21b443422651a989f6117a8d3cffb09d63fda8d2c4ef08bd468e19290d30fb60f2212ac78b04a946860a7919fa0a21d228cec4ef0a55466e3ae871aa3330fa421947a1806210d23b1c7630f42077a82bc2b70c96415c12751978256089401950f7907243da8cac3e908cd464e8258242857b01d487882bca3231bac3728392a31f1d3c3dd4511907214428c4c3df089545fe2778466a2fb40dc0f751678a3a1afa8b0c02d02260cc4121506d884241b431f515f85b203528a4c76100e1442e0df80391009441607884c9016143ee1f48436a1eb442c3b250f38fc20f2a875c3ef07da1b8a822c07121e643ea43bc2d9078517f62fe872a90e71f1c3dd48718e6a162a437c8370bdd0b8e06e804105360b8a433c531080615521b3c37303dd0d7e1af86db06cd217e129910d0895054e0e8815285c7022c171485d80c643aa3d3c0630f4d1d0e032874290b70ae487a48578116452242ac6e52089214e0e0918890a301b48be484f83824582426c1c12209211e045916680eb017c03a407180be01c203bc05f00ed01ce02f8072832f02340cb424d80c60932050c08b01410a260478288833302340cc444b80ca112a04ec08b0139127e048849e88930194224444f80ca113a226c06508990946031825084ab018c12a425380c6094a0a7c061029d05460308150829b01840a6449d8122127204fc08b013d173e37285ce86ab05f41aa484590ce216a41fc867107d206e433881a8fef219c3fb47cb90ce1f2a400c87310011d1e42f87468f4b217c3d2478190be1e0241cc86f22bd1d0643787408fc721bc42647e18fc61f823e2c7e30f8903ae41c80ea906f20e441b48279072209a40ec8391039204e41c8812808f2154023484190aa2102401c85510051fe642a87f88e9f21dc3a747d78fae214a417c7d7108d20b63eb882e90171f5c40547eb8fae1faa415c82d10a11f9e41688448f47213c41547a1909e1e823a2c8710e891dee43887e68eab21c43d146cd90ba1b323a7c8570d9903ae3bd80ea808f1d5402340138e9e004a3a5c74b00251d263a480128e8f1d1c00947458e8a004a3a0c7410025201606f805f10090af603182bca1f7041403090faa14716e485147d5837e1f528acc703211141d604b9074859f025c16747238dca1c8a390c6e50e4140ee372903a8163024c05846418dce1902199c6eb06650cd637583348957026425544af813212ba132c06b04c90a4604b82908ac71ba42b1446180da11820b0c06902c1058e0348162810f019c043415f80d2057a0aec06902b9191637386448c871b9c32145698dd215a22b2c6e90ac9158637485608acf1ba42b343318dd60cc219bc6eb066d0cbe375832e8e3f1b9438f446380da118a232c06d08c9117e036845ea23b05e488e51458e0642fa827c6eb209d41261f89048a01701ac805511785b244820adc06902fa056a402d14b00e11eb603481770f591f56046917e8f7b01a40ad471b81c21ef22e7c7050e350ba615c80e505d1172e0e48063067e4512174c3c705d11446402851082a7172c88b81530b9e1e341dbc3b70771172e2e685cb22b20ee2233c06d08cd1f462f385e90f5715142d343b7905a1f520fcc2c100c607241db81f90f56217c3e8518d839a1eba586c5c516191ffe3eb87fea3171474266479590de1e528c4c0ff02ce05328c3c02f08710d56035835502b546160188438822f055408b518388b21622815c04f2055460616986ac849f)) (q (ReplayFast.packedGroup 6 0x13f42304101820206629aec2bb01ba444a3fec49f0d4e20ac3fe535b80c2073c3bb53598a8e4d5e1fc86e2a6ab05dc0ae42a585920a941038290a6a704542be8162a3cf16b425191e6a6a313e41fc84aaa69f487c9a041ed80d2019c0f6818aa69b1bc4389534b8a7a4d2638686e2a68f1cfc395517f892645fc24b53458a8210d29a1c70d0b0d4c2636186c526114d062da8606a67f0dbc864533d8c3a18fa4bcc6410c7e016c4bc533b8e1a160a097c315025e0cd299cc033201e04b42b153378b86164a99ac0af055d4cce20b84270065461e00c9186a6630eb41e5532fa1a60ca2996c093012e08f4158532b845e0cda994c08505094c9e83f8574a64b408c9885323813202542d785a4a62716cc989532183da0f72366c6cd1026155298cc5b926314c7e2dd84d0a6231a6c988531d846e190298dc11d22454c663749240a247448c1935317a47e17c298ac69311c10ab611982aca3071c248c153138132024c28f84d0a6231a544bf530f8936164a986c5310aad42463809090a6171ba439553098aae4c1e19393058f8a20528e6c093004e005c04a91cd03694c0e0498097055d4c0629f85a6a5ff024c04b82b0a5df1cd497751f189c247c297ec093012e4bf297ad2f511794bf617982aea5f71bd497d5085a10a21ea97cd2f906894bee1a2871725f31d6443652f7902621ac80852f58d2a248a979c5c30b291eae04c80950f554bc604980950b6a07940dc52ef8e0a1c7a976c84510f54bae38292e98e721c7a973c05501614b9686982a106554b8e106820f0dc54b86392831d25bf1b8c10783a2a5bb402496dc5bf104220cc2f852d9895612c42d689c4a5af02442718838a5ab0b040e8911287e715f41f98466a5a73fdc2f68f46a5a31bdc39852cf89fa1192966c3cb201b1f6c3ee90d310ca4032965c04d010d0b2e0f7887707860b2c964c73b0d714b1e2038fde90eb21d443052c58cf6400c7ba86551fd50d260348348a587402c13f52c1a56e035404a83a2a57f44fc80851e9a3d2112295ed1370b290d26036858486830d043628348a577015c0a152b991c21a4c46351c5a38a01c28ddc0d9006e17ec8dd852aa56f025c16880d4a56b06c4395477380c21dca8abc1c7032e455c0a752b380b600ca958c705255f1cdc84452ad8c464aae38586e2a55304440b152a789f611924afc4f512bd4a962f78833106a203c432855d0aae11b43618712a54741ec3ee52a187764a7e18b839ca53b16ec05781bca53721e430a8858a533203494bd0150e5d4a562978556a4af14bc92b52938b8a44ac943c5f1106e21f292bd12b0aae204443d520b85e60f72504c38d20752816117832e93db16c439549db8b6215824e2c5450b452656210863e85530aa44ed85b524ad12f639b928885534a1c4e282a9140a2824046809111b2208c40884bd132a14c490589ed0e6a0aa450290890dae483631f83fd0aa912f62dc920d097a108c948c5610dba18fa947c53f0f9d4a3616883c2a50f16bc943528b8e720e3c38f44bd8552281439a84bc92bf0fc423044bd92be4a2c25e85b913294a2e1548a0525131b94395443b815e0aca218c431003a10ea943c2a9140a4a1637287350e55485607880b092f30fac2194825a1121b5c3204803904620442aa44bd897a16d44ed44bda42a0244045882510064a144e285ad12f2141c20184bca50b208c408872705522814298855507fa101c4f6863f0dae4222941c5c30be14a062d5853f0ac5490e0f2926a85530aa4906523186220e8a2cdc5cd0b35484e2979211901e1552154c2a913b61cec921886310420aa44ed92112455482629f8566910f08f419a42a98552484a400c0af24610aa690480912486218c410808d05522004443899523f2271493fc5ad015e49f60cf81ba910f282404680910116221c46c89c50b56159c1fe84230852257c4bc8507097949ee0ab92798e1a163293bc70d06c549d639e82ff0d7149ce29e8564a4e317142f8526f884615a2936c085032549ae39d85250c1149a618383ad0689499e36e86410c7e016c1f68432a4cb089c01952618b62496e29e8562a4b316f486b49058852190a154c1190552276c92c89c524b624142da9261132a498e374924aa4c32824377808d012247e4298882320f62194408832b0e2a156c109863507fa19144f6525f8a3e182292ec70d02ae0d8a92dd259138a04640a0924d1329496615489db0b52495e90589ed0dce492e39d872a93630e9c1cf42a9a496265408c923f02320aa49258995136249344e285ef0b7a491a4d8d24d138a282429685450aae26c492ac80f0b8a494a925c2a91412492c29f8887138a20842e19253906617ba928c70d02ae161a925c2a914121bbc2dc871710d620dc2f785bd0b8649144e25225a0ce1c5a459c4230c7d0aa61548995011648944e288b30b7a17b42d5853f0b4606a40d18e84927f188401948b3855226542818a090dde1c5c430886b202a20dc39785f10d3a04d435b88b30e7a076449f522594121bbc04680910b8647fc2cb4a018b72158246cc5c30b2d221e04680910a5a14fc91242a98a060464048808f249a27144438833101e21242ab855d0d8e0ff425d89790b5a280434786950d221a7446c89ed0c8a1aec15484d4910f046492689c5110e492a927c085092d4936046809123f242d629890b51045) (ReplayFast.packedGroup 6 0x4e9e03593c6a2934eac227816d01be00e49d391490f3d4e9e2f593ab089e05b406f81de9ce3036c04f4e6b869226e2733c5b924b5399601280150b624f6272fc6dd0acd27ae036806713d6397c73384771cd527ae4f58e6508d639c29d2c06d00d61c2433849eb88e227aa9bcc33f10991d8e0b5876300e12176271885c81430a6c05051698bae20b43c74edb901e15623d7c1f30499157e03680690dba1b5c2c6444f889e16d42af844f08d2034406285bb0a55157e227846900da009400a8edb27b64eac7f384791fae157c9bc444f8ce601a49d287af08ea3c74234844f27ae4e949d387af08de11d48b493e10b7a0d247d193df206e05ac7a6516980d63dd23d7c06d00d63db403680691e224f5c0368f99089e4f5c9d293a700da1ebc0b58e19206e3d0a3d7c2b7274a038422781cf27ae4e9c3d79169067201b470c8fc50e56033c39f83c2a7bf139c02e81cf0ae2220c9eec0e1056e20e43b9875d000a01c29d3c46901a2031429584b300d601a402e93dd08ea4f547d18f751e3a12fc26480e1056e073c7fc93a71d854f7623480d1018a14ac259806d00d601a402e8f991e223db49e980e1039e0adc25f84c91fc63abc9d3d2d7006e1da404f53a5889e01b40338e6900d238fc2b8806b1c9a361c2de83491cea19344d793bf0cdd3b6e03693a5274e3b6a9ebd3d70ce54f6e2fb85f8a7af4f5c39291b8a7af11a4036872b252e4f5c9ea8e188ce717e42fb93dc8bf301b4033905b1ce917de23984751ff9113e2348673089e17e49ef847308de4f8c9ed8fdd0bee3f6a9f1c44f0bf24f7c234846f24964f8694b8e10a7bf19cc22785f90e764f7c03684691fce386423c8fd727b61caa9efc44f27be1cec03685f71c321caa9efc06d1fd14f7603693cc8bf3113c339806d00ce17e4734806708d2361c737846b1cc64f6c925487590ea44e29edc025002a157c9ecc5b3086517e622793910bee17e40338d870e554f5e0338d86a75f440484b5297804a005437486e7086d264e0cf9364889f4ebc4c9844f0caf11cc23a8657277a276232bc06b0cae3dd2227c44f13263dec4f18067252e276433d8e74a52f03449e085e92721195e7bd89e30cae19543898861252e279a227d3af00ce4f5c2278ee39cc611b473a444f93263dec4f1898d00ce4f5c73993af08d201b4012801507fa10cc227905b1dc5113e2598067097e39b403580671c9a39d4227864d13b14f5e4c98f7b13c64ebc2378475131a3b8e7718718a7ab11d42378fdea7a73f5c23d8feaa75f264c7bd89e300da3fac9d7867b13b14f4643193cfa1a6425a9e6cfe708fa3faa771c863101e1572339c6731dc64e929d3c4731dbd4e960338e3683fb07f40fd874ea54b1d3c43051c583a6062a730c9d50d2227724c9c5eb238a01b403389931cd127ae2368e60932747149d384691ef60344062806b00ce39bc7398e4d274a14ac236864d0966398c25f8e6d089e280c95289eb0852264a9d2d1c527494f2e30e864093d719ec33e89eaa7931b7436b8588a78f019c13f53c5a3ee1d729e1c2c122d14ed6437872ea38b4e9c8e293b5277a4eba9e0c70927254ef623480d1018a11bc7ef8ffd200214ac25984bf089e3fe29dac475275f03440368fe90bd21c2476651c5a77a4ee49d3846901a2031403693b5275e11ec8e28e191fae3f9c7a1852b030607bc2639240a38b037c23d846901a2031403680691e223f5c7f3816b0a5612cc2648eaf006e47129dac46f08ea3f7c7bd846908ea034406293a71ffa14ac2638e2b00d63dd49da865520064efe357872aa76b4ed450153bd8ce63b8e23a8ee2893b434c195444f87ca138406886470bd2179c2b5858f093a113a339c06d1db519be33986d70cdd4eee2db925aa77301b49dbcfb508ea3efa9dad0690e314ece0b58ecaa7631c249b853ad8dde1cba9d3d3ad08fa4e9c9d7c06d1fd54eb69d393ab80ce01b473453a9815e13529b4c1f326d14e9e2398471274b019c73a47fba2761c6224ec7fb09394e8e8698324a743059c2f84e35818a05940f78e34a3df0dec9c640078022001c8f7539f83a6062271ac06900ce38d29cec11d0ab94e6e1c88870a7331c1c1b89374a3470c1c8d14fef80da019c73b86551cd13dee7bd8fee9d9b034403680690bd23b342f35397874e0da29cac06b00d2019c7268ef502d63cba9c9c06d00d214f42c44fef9fde0e340358f7300d23c6c9c88fef019e03149c981ef1e9605ac1bd8893067e0f0c7e6539387223fba9c8c0671ce540160ec8f4a9fdf3ef47bdc0d100da01a42f485e70e0a3b362a285889c6b3b247668e3500d2019c0b38e389d9b01a476480671c813b26766816b02da3b22766cecd02d23b9a7bcc16b1e793dbe7f78f791ede19247bd4fefa00a3fbc3258ff0a00b193432a9004a71f1ccc437c86f10f94e3603580690e0e0c5c1b2538b875a42b49c4c3c9270f1f8443f53858b5e067c0db5383a1a60c9a9c0c21326ff0b7413f537d92a6225c0ec892aa6f71cac2dc93798b7610ca9bbc06d00d2019c77e8e5302d63ce29bac06b00d20c3c1b2537387520d0a9b8c06d00d61874338536f8a5e432c2f7936da0fe20c2840c52f26d64204838536b823a4a529b4c2b710b91d0e3a1824ea153071c0e490a8a6cf1b743708210a6cb0c5c1cf536383e64d86161824ea6bf012407680868333))) (q (q (ReplayFast.packedGroup 6 0x253604f894ca78330bc9dec69118654eee3488c84a7731acc33653b7810a062a9d5c033275603f411882b2a757135402d82f585ea0aca9d4ccf70d2233ea9bdc28b01a94d865c28691170d4d767678edf0bda3b829a5d0bd0aad2d3604f89630d22255a3fed0111699139627287fca32f08d48cb51618212458299fc4f925b14c562a29250a5ab022c9ae40a180c64b52020c04101414bae9ea93d2a5af1ba49a55157820a455a2cdc5350b3545e639d9178a21705b4885485b81ca216a42bc03710ad416e2d7905a910716ac4414441a4c21102738c03f1ce14a962dd93a8a4171cf49055297875a42b28f2c11123c9214e0308852908f0364423524586220e728fbc69b262947a6099933ea3c30e3c9754ff99ff2452405851bb80a6090a8dac4ad095614fc1f58566a33712b425583f72489452600d801d21cf0a4406984aaa0b7067c2d25035833e40a62d186e107453fe606380c9052200c42554ff389fe0b4c06a49b5812226d480489c89fdf23644e44fe58db60e727eac1eb2681220e0cf88829f370c5c1b040098e064232001c009000600348f44f138212006401784371e1f4eec21a4ee3864a1b2c2aa4ec981c2001a75ac6e106c90b2e1e982ca9d6705b401c91e08e870c441cf4007800e1d0a756cec91cad39de2d885629ae31bf437986f91ae13936386870b08c53926385861d0cd517de2fb905a9b6739d42fbc5f72799220e29f85a2905b1b8c875878f8c4a00ca3c6c6ef21ce1cba3b1c3e923490b3e39e86bc840f081c167475b89ee167c2f3471b8b6a492a339c1ff04c9195e95287148bff19549b0409f80d21c6c04f85ff08ea3c722ffc06900ce38fa2fdc5bb037917e62db85668bb71b4c367858c889f14c42aa4443888621aa123c531242107b63ad872e82a70704072877282a34a5c756409f8e364f6c38d8247089e027c0a884751e9a17ac01c876282a3091c38d809f089e05a42fd834902a222842b885f882a3113c08c824703da17ec1a481d30bd61c6c04f816908ea03fc759805d0bf2073c27385711b66054444189330f1e20b438c85d70bb621b43f083cb079e0eb41d780e102a517e638d8475200105462b88150848f113c04f81690e363acc12385f90b7a15c41a48151114117e638d8247013e4f6c7bd846908de4f8423a847301a20314035852b0b761cac7ba93bd0d5e280c32a9002848f1c6c12385f90cae027a2fcc5bd0ae20d244d3424788d2034406286730a5612cc38d809f08de4f84227816908ea11cc08c806b00ba1c64435883727aa3dd47cd8ead1ff23b0c27083e5048e17d2220c06900da16140688440888720dc2fa4441a502179a0a8c3911371027e22780ff0e360464234806900ce17fc04f8e43031607040a884db088611042708e6f116222840a78e6d27821e1c7cd889d0ed6398c2018045113239c42618e3282a317fc033844f0232027c7218d8700d6393438d846901a2031402e85f91cea11b47318f9b1d5a39b471983e5048e12cc8f5852a813f1c6c9ed85ff00ce361c38d84691d6a027c39e8f0e813f11a406880c5089e1c6c2ff8eb50a5612cc03580671c9a03fc7598ee31c6600fc789856b02a21e1c3c6876b21da027c06e8e4f0d6639dc7f7827326c639220a8c06700d6393406791df02a2396c19c83c29e27019c38d80c50bfe3ad423480d10a563b8c71984b30a06074c78985e91ce53c4e227803f01fe1c6c2b88db3134e24cc3c3876b013e03741e785f5106e1f7a771c0671b0e11a47568ee29d6b019c2fd83491ce615c40f288a08bff019c6c38eb30e36113c08c8469018a05940b38e431d6a398c2358e6f1e2607bc30085ff0bf615a41a48e730ae22624201902312d53c4e1eb81eb1e1f034406290230a553ad6033844f02ce390c0b28d871d6611a40628025002a3ad40f783d726f53ad62348e6500ce361c925476d80d23bfa3b4c33f1235091e01f808b01fe070473880db0eda1da43c487471072091c0a64eb380ce4ee472b4ead81a20314264852b0e7639943954db3839e15c40a7471ba75601b49db8db32756113c0368ead1f3211a475a92971b66113c9d5871b00da11a406880c51d6646d49e6471b9e1e0464234806d279a3abc7cd816901c20344062806d00d601747b68fe3056e1c6c3ae875f0ed646ec7898fe89f37009400a84bf20524a042194f13839e4b5a787c06d00d23c4275ad3ab00da4f4a756cead00da046423480d1018a009400a8eb5279a4f4c2958433086a17fc2b186dd04e6190275ac06d279a16ec8dc4eb39fe64f32756c06d1c313aa623d8e0c9b6736cc0368f429d3707349e14db39b6619ca73dc5ad09a1205e37988170ae51d8e0e080df0ec536ce74d81c100d201b40e28f131b664eac227903500d201b40b680df007211a406880c50a5612cc78a847b1e1e01c4264875f1cf61dac7384e9ba756113c23480d1018a452429593c71faa3f942dd84b302da037c01c806d00ba1cac8dc86af1d6611ec038875d0ebe1dac7388e9b1d6a3aa415b84bf23ee3ab2759c16d00723acc7cd8e71228e1c6a7f2c1191fb31ca40de4fd581a20314234852b00da132426184cb1c3205b406f803900da017439591b90d5e3f641618fe508f63f549e280709fcb0b0c0b680df00da01747f28f9b23ee466a9e3c06d00d63db27f9c4c927a53f667ec847b1fe5) (ReplayFast.packedGroup 6 0x5246a438af6a91f1c2c7cd4af7a91e1a6434b8af6a91f2cbc34d8cd2a91b2cec34d8cdea9171cd4a44c4ed09f21adaa43c6930d221a5457954859aa2520e34c8b26a1cf00b401790e6a9034524a0c84ab282e4132a28cabf0d362dea814d451205151b6183946ca8ff1a4c60e547d8d261a44658534d85ee0aaa9a5c67726993f9699d8fe4a6134c249a54fe58b060f0c7f2544f85ee513aa3dd4791aa21a5c66754798d261a446655477a8b6359aa3ac6930d223352a39c6930d223092a38c69316fd51be01783f912f20264999863f0c8a0fe411f8032a8db084c192546b89da13e435e54698a9a06842d1546789da12aaa32cb790d262eaa85ed0bd0ab5518e34b8cb2a8c332c43498d00a8bf1a5c614545d85ee1afa85bc5c5216d516e34b8cdea8b31a4c61254578812418aa2ac3172559502ea058bb8a8a71a5c5bd53ab87e213d425550298b5e067c2d190290da615341fb828d24821cac255873b0192413405481bb275606e2a28c5ad100240d2879d0f310fd513e11982aaa89b027c4a9512d860e44b2a25d00f0ac151264318821201103f607e9441216a16dc1469444a88f4fec38b54458132403c2b0856307d604b40194ff18d3e3fc286ad0d50e3150c62db9430a8870bdc35d54418b6e007421580ad287f12c428b84d4a87b1b0c39950678be2419c389543b8b8a3442a1cc3eb0ac103f62db853f01fa168aa1bc5b7085648eaa19c6ef23f903f625184a5013250cc07e5435813e259aa19c53f0f9e16dc5a69431885215829f2c09f12c924ae04f892aa57f0eb495f537b813e258a4d9c9b30b8a284207ec1a1051a14fc2db937b0066029c21584d50ace03f49f2542f81a612c2929c82124a55006017801d02854fa629893c1815e49ee9198718a43b1a7c69f4329860e0ca28b2c421254942d60129400a04b074c1e54d398a8e00ca400d02510020a3414585bb26c2459469c90b5278249ec9f486912856487467b514fa29e1c5aa15c6ef015e16ec24c85c30e2e218c4358821106e23642f8819503a606e29f4c6ef015e12642dd853127d14f5608e913ca4f749ec3488d04a4f702bc82f85310b761a4493d921d1aa949ee919871720221bb437886f3261230146b28d2b023a19ac55286dd24f54f062dd928527824f543488d02a7ab459434885bb250a12649ea941f1aa54f562989430a7831a446b550b585164f548b2828d26c24f04a1990b50d2233ba85ac6ef216a02bc3488c491a6a50bc38b821310c621b491982b321a61f8436582dd064e50ac1e753d5a2ca0bec9ea82cf004a12c2a19c6911a894f062dd92850d22350a69cd025051645942dd80af051a4d84942880120be126469c94331a1a342c4cb93d51a0216ec9e09435243a33eaa1ac5c3286a236499b81950d9606ec0dc811903a60c9c86187c2a86b208c413886510fa44e494b867717be508c6835433a2ca16ec82f921d0a6216ec0578499286650d437793e8a86b02bc6ae92332022302c38b86f1284635baa19c5310b764a1424c8d5b1ae650c62e193371046208440888330be2155ca15c1d302324a7269cc28b22ca16ec0579285100233cc6a58d490dde50aca1790b51a7150be38b88632466434ca16c6cb064950ae109942985ee0acaa13c6fb075a1cc2a12c6f50e29508e12f866ea2cb026427c84b1004a0fac8b292a4a84307840a14801851a4d8440053e98e2e218c40788210aae47e408c819503754d862dd86e70e5602bc920873b27d2106c9b0940181a212c29f4d2a509da18fc9f3c3f9096148ce2dd9232a6c316ec04c841b085a12c401980c9033606ec0dc812503dd48ce431886b101e20dc9194801815e16ec24c9361280220043488baf250a2eb437793e727d22e84a0fc51f27ef1cec35b53e98a6216ec9fc8823104220444199232a7cf126434e84f927d22e849fc85c3104e21f43974801a8022eaca0f8499100242d628f873b27f920065dc85bb174a4fdc9fc90b507fa208408c883310014f5605785bb01320bec9ea82cf097e4f9aa0fc0af093213e425893e907d64fdc95284070a3a2db2a00d4011739195e30a86f10cad50762d9921d8e764872a0dc4b128330fe41f5863ea82f083c1008640a82b1bbca09d1ff27f150460ab8584a81f108499e540d87fa18faa05c3ad1695420e30a9082a6971c5c43190d3101e4d2aa04c21307fa190aa03d00921164a52a02c5030885500e8968718a16b42d49fc4ff18b9a3fc2a00c69117314ffe3488baea10316fc8404ff1888a3fc2671c5c30b8a338a9fec2f70d794fee24e8862a7f314c499b4db38aaa15cc23585ee8a93152437145f78bee36ca401c531100647e29fbcb9d174a2ee49fac53110064cda40ac8150fc20f229f9c54902b249e29f8d015252d4fbe3488c2ea7db1a4462753eb903e20c29f4c51f23e54f9e8b284d4859f145c27c82ce85f30be415952f7921e23e447792f725294f9602b82b2a75704c40f750258132129425180af0b5a0a2c0cf828d24fe49240dc85a3021e4d5436986d90dc240949d59241073e1cec95b81ef00d60f0c0c18364a7c7111432c53e18c2a1a7c34753df8402190a9edc40720c5439637990e4a7a34f4480853d9902a1f1484b53d7885a08fc32153ab818a029c9d553d585f60b3a9e9c21306554f36326878c91e3027c47853c7846619129e2c2330c81)) (q (ReplayFast.packedGroup 6 0x159a143d02906460a1ca3582cf1766342a167d02926c251aca0c84b1059e0c8c143902926c251ac42488011a0e1bc4a0c84b109f2034c679905f093230cca74873b19f634342e194bb17be0f0c1d688751f8e19247e954bb862e52d68fe94938b86208c43d88d92913435c0ca89b0a8d70c8c1438d0128d61a645835361a0520c8c1438cb3095e0fac1fc86970c7e3402143d361050e506e39a93df8dca408a9b0c28720522c5a99bc6e5062e1c1c3714287a0520a1c9b09489283212c4167c2ff059d3f969ef829095ff14d457e47538ea61c52143d02926c22bfc424828695ff1ceca74484989da506a143d02926c252241438801a0be1874873863f09f2106c2584287a9260c8c814905f09322004a0c84b101a61a545808b0515fe170ca37887910422124804933727c22bf429682871fc9524e191880129955226a0c84aea6c31a449b054498d3a0b7435e5361a6c240a4594873b06461a4ca708cb0a6c31a449b0542ba0d244e21d2c3170749468e1d691a2a7f3026406984a100660f0c18f839ca6c340a4191947d19de34146818cf70d2a50ac5814d6f85ba5292604c3f70b052c96a248712864740a4592832295934ff46a04323a052302439d94e9064630248148ac91add499608e85569adf1cec59494e115ed2b265648c0898c716d43014c09864640a4a3593610dce5064257902320be4d84a0c84af0962145c27c90e701a642d404c84990e4e1cf46b792650a6252246ad8c631ada4fe42e186f71046209c408887d252e1ccc60483a7062e0e742aa829107fa4f7e31093dea9131bbca448c530d760b7438b80990932218c43688210fc247e41e481952925522624c9414a4cb2e746a48c4d0dde4c2438b811910da1f8435d82dd079e074c0db81bd033602ac932893e9adf026424c8d4b177235cc6b78c650de24c2438b811910c621b441087e123f206540db94d520f94d8624c936129e25224a7994850dde4fe42e18827104221f4419949d8e5e52742f75489963a1a646a05361a6c253bca4494830d32505459d54898d322c72a35d02929f6504e25684ed09f2510a9fec69719894d863938d411ad252d4a0a8d50a53f101c2aa4323864640a45924bb3a83212c4257851709f24522592c7350dca408c58bd48b09590c8e81483230e7653a4814832316522c5c5924b2989da53d2592c73b29c2521a58bc32315931cec8148ac90a3e4ff427c80af23e52b8617b917895ab016c21b4ac98e7612b417b946a864740a4a0986e726c250642578323144b16ec9204323a0be506425884f9095e145c873832309322894a808ac90d2a2ca2564d3f90b86209c43e946f0d2a2cda512c4991766417c5648ad50d2a1bbc9ea8b25144a2c5c43191390cf642545704b178c2a14c4410884910b247e4a6d93e095ab1a5458b4ac9a82a1a543778ad51636185434f871710c6218442490150d1e509c398828715920e9c94f4bb3a91252ec9fc85c3282a209c5d9887d28dd52ee34a8abaa9131a5455c4323a83212c4a44872720be13e4257851721ce034ca5d94c529fe14c404c84990d2a2ce456e86150de24c2438b811910c6208442c91f90646065483e81b7074e540e0e992cca9ff1a54590546f8d3e1bdc3975361a82640a485a8801095e00c4a374801a0524d8440080af04560ac2a72c30710b24342a47c25f291d504ea09902909325394a7f94e7282a1a4459155018d2a2c7aa7fc69129fb1a5458c5413a05253f4a7d849928ea51e437794130d221a4c66054fda9be53ee40094f6a9f3047498454f785ee4cd2a7ac51f095953ce59d86991acd53c66b494ef8d322cf2a76c697175553ae34b8ce0a9b70a1ca6d54e9a832522425854e78d2252aaa72c69129c71a5459954e18b66180aa6fc6910d26335aa6ec6cf0da219aaa6dc195060a0e8a983d3070ab953662e2872ea9af111433d94d6958f1a5456354d78e2e21a44208658a9ab074c90754818d225202a69c3070dfe1d3aa68c699157d4f8e30a869f27c5533e61994cd8d2a2b4249fc6450c8210b449f54cb8d2a2c2a8aac691160d45468a886be9b67455435f481d906e207440986f91b6553269ab829d079136ce29785c51b6552be2d694690946067c81a85a30dba1b84830839f0c860b4421694af0521531e36f9060a98b1a5459f54c3862e1c2c1b254c18c16084c32054bfa7b24a52a5ec705217d52ee5618695177152e636f863ea677151499d54b78dce108426a863f0c8a1b7436b805323c552d69428d66a967086ca58d12d202144961839124a9031a5456b5029a90240a425185ad28d2067c81a85a30dc20e7c1688291003652be0119421256d525e0cf9496a84302940dc94210375318e39e873518c552a610394a8a95b4c1c9b546078a3e181aa55c695166152a61b98f9a96471a5459154a7a93e2afc34c8baaa94b074c1e75177860245daa51c70908b2160aa50c51d0d6d527e3488abd8d2a2af2a4ec5030d3a1adaa4dc50329331a7435e5481a90240d2a4ac21b26af0c1c192508d8db6423281ac5af20694d561fb9356a3371a4c34a8af8a2931cd435b50e7a79619bc13386ba894f1a543498ab2841b439c8a48ff9040e02648cd819f249206e406984a7209a168c0dd907d041a1b640a193550306078ca4a54978b461b4c395549586ca0f0aa49c3a720f9520681490e72902) (q (ReplayFast.packedGroup 6 0x3d8c72b8f911dae3eac160833f02d203848c647fd8b7609842f287fd050e462a3fec5e50ff923ce37786f50de2301a3fec2610b761b9c143924109a6024c055863f0c8a1b7c310861f20c254fc0d481a500ce01a4067944d03160a441ce809f074e4df44a7929312cd09862dc92852a4a1ff42178423083a10a42dc826106220504a9b8335045a54eca9f81d3013e252c4b1895312a2496c24d92dd129d20d647f88fd2a7d0986a9282610ffb16e429f8883033e169c27b952c84c30984a92842f0846107421485b90dce4904aab88f30a7a427c8e688352a922d043fe8ab0906b1b9c9e593b10e12412ca9f47fd9682141c8cd8a370bde20d443287fd21b2545a51bcb7d28e2170c5a38a3711f62d5a5becbb90b862e725a0cb7d16fe28c45a08b5111f7076495f48f38b721b9c9209525083a10a42578261085e108c2f295492aaa5534aa7819521464734a9c8ff711f6242424d88f2a14716e409a90a325ce06eaaabc5b90dce4904a92842f083a0c5caaa853d213e1c34a8391cd291a54fc068954aaaab0984a92842308525524aa781952aa7542caa8d4170745553eaa6954f1562141caa88b8b1726126c9f54ab18d362ac2aa8d2530d362ae2aa7c4a716f5494e8a185bf24a54fae2f793eb0b2d5536aa68b9f0b7e2e52aa6c5c50b862e2aaa5c5e70abd55265bb86931749551e0678290aa8b542c0db81bb0036079c0585543873e0e8404b9538aa83025404b83a0a39b030c0f791ccaa7f54e4019953d8336542aa9dd537037a06dc973819b018a00caa9cc31d063e00caa9bc095012606eaa9ac1ef037154ce0db81bb01de07baa1fd43f09a554c61638290aa5f0e7483a86e284c316e4130853f1106067c2d384f70ac254b6214952187d612aaa63c6ef22455236373831d0c421b8a130d52104c2278421494c693c32784349869515f5278659e869b19c109864f085b92a4a10a420e8423085e0984942919a84c316e437386ef291a1a4c34a88c315de170c9208acf0e2e218480a946f252e2bd41308ac4a91b1bbc2dc924127f21c5c431886110d6208480a907f106e543c37785c30e5e17bc94b90d70be20b1426f83b101ce0764a46952d0d36141c572552d94e6427c65f548d8ad614d48a189b50aea441e0309106a337466ca46552b8b8a21bc9d6548b8b72522aa94c1e707b5549e385825f0c3a19b2a92c5b92521543e58e869b1989531e2dc84d30c7e191436e86df2a1e4182a5cc63f298e19129e9c5cd27592c9e08c93d293c3548459389e127e31a543498af084c30c5c37393cb0c3a1c2c83095070dc60254807826120d719c433684fd08bd2c9e2dc8321085241ac269851d01265134a5c49e18642277459389e127e252e621494b90b721b9c21484d3015618fc32286dd0dae41840cd91e2aa435484a91c4f70bcd548619080fcaa3f1b9c8115389a84e0eb49c4551d8232448aa8dc5c50f195436211933ca9e7084c88a54ef832a1662a54c3bb25421c34a5454e78232074c0db54b58fb60f3aa42c29d26ad504e2d79035295e08329f8c69b199d43561f584ae9fe3206c41148498dde1bd46054801a1aa0caa07ec28729de200442480fd29de504a58acc010d2e2f5207ed4ef109212bc07e941915ed212658a884901fa0a1ca7794f11fe253cca228499290a1bbc9f8869915b62c742e1871710c2219480a9493252e0c5c56653f18dde350462c94b50b860c5c38b8c0127e22182a5bcd270d322c4aa5ac6ef296a3502a45c1350ad12126a778849050e10a4952950ca8831a7435c543b8d2e3542a1cc69b15c94fe6614869b15b54c2e667869b164d2cfe34c8ada962f188431f40fd967e0a1c07e8ff1162d498e2e1943a9fe316dca4584b107ee50e259fc2870b5603f439a930a963f0eb489548018b621cec594860281fb53bc40080fd095e5064a3a480190022c5614394ef288216dc85a926290030a1c07e94ef27f21a44a7782870a8212c427c85170a7a150c37080fd162a2004a554b15850e53bc07e85b7216a417c04c94ab296e1a5458f8b3f166e2c547f88ae6a7f34fe4a73542f8b864a5a9fcc84927f20c74a1755198e161894371542f8b6e10a4a17856709aa06a41d14d218b9a170c69055178dde2d745d18b9b147a54562e1951383b253faa87c1a90acd542e1d1839f05a20a429fcd4450b6e42d42148849283250bca8584d509620c5c05593f8aa1716dc2148849283250bc26a84b1074602ac0cd904ca9fb0c1c89154458dd216dc92040fda9de03f4a228286a9ef141c2f75445895e16e401890b5003a511207ec69101f9498ea22828d29ed03f614380fd0b6e498a07ec28729fa03f4a7b54fda9de0a1c2db90b50932542ca86950f0856511418e94fd1645544684f8c80aa1f16dc24c8b230ac21b84a7ed0bb10ca524ca7e50c383b2430aa86c5b70852212426a85610dba1b844829061035215a2a85d4e32a1316dc2149290a85f5064a178fe4aa0f0c5c96b482d805a0c74416839d0e160f0aa82c5cd1a3553fe89d8716a9f716ac29f856125020fac02c8434a9eb046484b54ef91060a1aa74c621044e1902a70c53f0b5615829fdc71704264feaa6dc61529ad532e38486e2a98b0de4a4754bb89f21aeaa35c3cb270e42b29b0c119250140a63498bd29fa71c2c4164fc78d2632ea5d9c5ab0a7e0c8e02d82cf80ae) (ReplayFast.packedGroup 6 0x28dc113925325a6008c974d3992535495692a90810d2650e2969c433204e190a929c54724a54a6e1888a370066428c06783c32489420625990810b86278292ac4b31c91494e3738705044e1b8a860c13d04820cd2852d25520c52ac61c787392a3e478c39c83830b150e3e130832103fe4a6c39c951f1562067c2d79413071e542caa2801b005a40ec0a1438f8b5e067c37086db063e169c97484f7071e12ac00e908d828603ba840c4030a0e42942274ab1a1020c840ff929b0e72547c55886e72182173c2f280fd0d3639243958b13211a069c0ca9253096e4b4a860c6932101420e37c85c529394206130832103fe4a6c55887392a3e4304373908319662f54662872b211a06ac0d385cf21024aa41c7818ca0770e3c81d50838e72547c8468195228a43044f08e4923ea4bdc34a8b7d0a621bec183908315e952be02a81baa0e314d42df9070a10332fc8408a72a53707fc94d94ad8b5e4a129fcd3330c7d4a6e0ff914503fe4a142dd93f91562098486289e11c9247d497b86930d2a170c29883070df62b3c57a929b252d4fe655893f903fd26ce4d98f7aa7f3098494285bb218a278472491f527f24bdc29885c3060e1bec94b887921a62164a609356a51b0e8c946839ea94b0474a56508da11a554aa46c2e105be0302558cb47283607fe3f2826103fe2ac2a0cc3c320f92ac60cf85af1562504c7f286e10b4e5064a38c4f709553f961d1839f05a23f92a28c717224621b408c87e1294a06daa1ac40320c52ac6558863f2aa6109c20b86e1063a0c7c82684ab0b4d504e0cf85af28261692a0bc54520d51f960ff87e523c54ec608e930ca617554ca5c831d063e4cca3f2c1ff0fca466a86dc2590ce140b61bc90da8fcb07fc72481ff205a4ec2207c7410fca103a816cb47261614c418b902d13c2170caa9819516fa208c41088111066155425d85eea05b0c5c81689e10b8650543439553275a065443c940990422df2816c31719c21bbcaa9819520594fc638584590ce14c2e97b86f52615438e37a90e2a76309848fa52f7a5ee1a6c3498acca61714c4183871710c6434c4078859064a113c3059408a5ef2f54979c69515894aae23b85eea1c7438c22751ff832e1e6c3a45069a0d21c5a8fad1f50d361a4c58351f599661a5457551e3894e5142077c1b7037603bc058501d8a6240727f2cfe50522463600d80310865416e027827e848f091c72450318dce1874955502da3fe2df2724d50f0d261a545774b7d8a624bca5a3d3f126152d0611c864492c7188430f953e9297106c32141ff8b761b9c92081fe912f16ec00e80ab085a50fa3d6d5011a910a1e18386f50685089e0cd819f012a188430f904d2a9654fa0ffc1ff0b761b9c143841b085a089c4a58ab10c82418437086db062e258c216841b0b76225c26481bb037240b43d6903095631b7c310950a92c749242a287ab12c61b6c386928d0745258e3718ecd2a71252e1cf83a126ba0c7485148978b761b9c371948d063e0e5482684b109a2024ca9c80cf2361089e0ff8287085a108420d8095033e066c44b894b044e1ff4a9f494b927e157c3204897812a179c0688b7d20990a1ea5c85bb04c2067c14385e70eb613c42664287833602542dd86e7050e134c055863f0c8a1b7436f86d70abe478a0ffc5bb03fe098444b819f0bd2252c21684a323ea153406880cd083600cc3709550929713c425184cc912f52bc82d482d89ee17a23fed37b013e1a5445f454f813e225a0ffc5bb0dce490413087fd084210b420d8b410a9e07fc18b894b146e4b9c478839d105a54fa0ffc54f023209845a087fd1562258c0ff4ab1a5ee23da4a5c42d08360c5c51b92e70746066c0d18143129617de03380690321153e5a087fd085a108420d85bb04c254dc973854f11e254e4a9f85f7073a20b61a9918c8a9f2d043fe84210a9e23c42fbc2610ffa10b420d8e488a9f1ff420d842d0b7654dc97385e504c20a1c5a08421062e0e8c2a78b4712962ac447e454f84c2106c21685bb2a6e4b9c18b83a30336153c1ce83c108421b9c47881bd129654fc41684c926be057423185f71d5a28ba9aec095003e550a973d41721454b767fe8f4d0bda40028c6c02d0a9e523286cd53907390a3e0118211051e0352851d5472a7d2d0613087fd084210b45a090a3072607fc010806700d2031404f814303de3ab444b41ffa39a09843fe842d0842106c37395392a7e00b4310854f0dc61c3c49f941703fe0e74416887701a6117c33750a39682179413082870ffa10844b18023003e033ca2683c305224f9483e839d286a2ac418286ef2a39258e216841b1c92428c4b1953ea147025406583c32a85258e092841b00520c744b14e498b761b9ca9b95392a7e00b4310854f0dc61c3c11393ca9683179413087fd084210b42dd8b411c920084062944d028607bc0de84c926ba253404f811d112d392618b8a370ffa10b420d953f005a106c5bec227127d2d1e2dd81a503de148c2684b41862e1794130951f050e1ff421085bb1296008c036937b289a542c55881a909a2140c3578e49013e25744a7896512ce1a7ca954ab1832a01a403385bb0316069404f84d1129e254428192529297252c18b8a37083604944b1c963127d28de04a80292a15258e216841b20c20254113953e929710b420d85bb2a6e53a4a9f48ff9dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac80a883721ae17c41d381d322514c9e40784a6919f1a44a684225844a233c1039254a59b16e4920512786e6420a467c225119e4952846c51d21bd420e39e9126957344aca19887a919f16bc56186d32481089684188cf0e1a0894374853d15ce067c92a4225919e420c1129255156b42340cf8545249216bc1cf950b0b4e17841e0801b004600c425594212581233e97488cf24aa41cc377819f0b5e0e7c1d386990d222c4c56d85c5156a18d443a4ab5a59a539ca2348cf844a2ae44674ab1a64e2182467d2e9044a233c112819f0b5e0e7c1d38699156e2ad494994e71561420e92a9061833e4a3255cc8cb119f1a6455c420f84360c1c8414207946e067c830950b0746081c10748cb8a7e2b0a112c22520e64ba49cc9154844b050419a9061032a4a1c46785b9146e496c34c838f11960892467c141066a41840cf85b9146e1a644678225846a08948078562a813089411a8032a73317044f59254a6171c2c12f862308a619c22e0c6ef033e0e7c83083a7066a046438b886310c2203c80a85570b82435a980d06103460cc297bc4570ce14ba60ff901ca0e73f940ff928725550a3e18386fb1089083e0cf83a3041e00c42d792490a8a17842d3828f20e612aa0bbc38b21dd03be2d7819f0dc21b6c18b831f1586491c2d387ab0bc2506406780c7210204c425593ab003a03bc0588177037140b6386902ca5cf151c31194caa26f170c5be9137215917062de83e38a5a491a10ac5312612046c08f86f520220c1c933886310da5244869880f10421f842dd9357089e0a7410a83e3079e0f24a28874703b6075c1d481952226170485752df8d2a3162969c20704fd4aae59886951acd4a8e08c9294a53702142494b3b8d322cea943c6991fca2cee3488b3a8feb03a43fa52678dea539292ac6990d222c72929c3010a4e1aea8aac69922a9480681194908ab74c142ad518f90e60c9a4d9c53513661652591cb231aa11e8e34894828baf03043d185d6a29b4d5c5d350b58df214d42e692bd0e65428e4079294a11b00b4a9e4d3d97da0eb469e50838e02463c9ab41318b5e067c25281312a7142060f787e4a0bb0c1c08e8326a03b1a44a785019a9c635a257bd02315ed3fc694387329fcb07fc724d41b2921329e2dc91ca991f0e4438e4b0d8b862c325a3d297213a4d5a541c5c30b8a2a0a0bbc1770b112b9e96f950a841b16bc0cf820d0b492b0e2d7819f105b491c41685a6826304c405581ba95632b0c92b8ab69423101c2274a0ba1564a8c19349c7883e522a4d9cff10ae9265e27c9355096126162dc819f260125e60cf953292d304642ae49638b7e17c244bc6bf04ea124241ad1d508cd207e00d802d21191f960db81b900a2050a113d21522f606e20ffc2270b5e1f940ff4803819217a23f2c227033e0c44aa941ffa50a07fa39cd0190e2d0e3e379920084c304540af4227903e089c38887e5071e2d1c11387110fca207c130838f8b7610844b14261844e1c443f2881f04c20e3c5058997138e27ac508438f84c2089c38887e50622430451b881f1416554c0118025032a428c92283a71c920e3c4c289a309364074401882307fa47f499e86f1140d0e3e2e189eb21ae25a443c849b104223621c1d295274215d2113c81f071e0e0c1138ba513ba282a113c383103e0e3c39c84212a3e225c11389790fc91ce61c1919b1c92207c130838f0e6a173c4d98a0b17722e1c4868b9326160654a0484a6844f1ce411344a7906621e48414383903e0e3c1c184a7112e20d43f289e315cd20d6a8f84210e7252e431f80950c42187c92a8834894f2d1c1c1cab10706547c39c84a687072ac41c184a78fca0c4482e438395620e3c253831107060cbc1989061035706ac9424ab1903e0e3c55885bb0842225c11387e512c7147426690b51415089ea5c863f0c8a02540cd861f044e258c929954d1ef52ac68cd838f094e0c445584a0b862228dc8608963261618fc5058640978713dc2564ab1870e485a505c19b229923a62a386e2903f23a4558881f0fca282c4ee8ae6941723a4558881f0fca2b9c34a88d091d323a4558881f0fca09844a68ae691d32ac440f87e511d2282c5e18c8e9417282c5e18cac941727ac4bcca0b15cd23a655887e5103e23a434a88cf15cd23a64bc869511d22b9a5e1c09f15cf0c44aa9819b218228dc4b1863f0c82106c813497993d61a544bc8ae693d7170c37791fd104621ec5be90d7032a0e9c3a149798b860c448608a372aa606545be882310422044419844f0bde0ff423c85030c7e27ac4b1481f968e09848fa826115621f941888fe5032a25e472485311786203440f8b7d13c12f0e18890c1146e15541fe863f26f6258a4bcce4904c22ac43f2831121823f940cd8195146e278429885c316fa208c413882110ca204443e883328de25e484085550bde0ff423b933d2272336a4bcd26712f231bc635901120622f0a4bcc5c30936329c30e929b12f217947fb4ca7a82a329a94dc61d0dce1c249d286e30a8e4b4a558d41b1561495697383110746066c929904f127e0dc4011929aa4a708b4974902695632d1c13091f51c920e3c8f18ab124aa098497b831124a63f942f2819513c2170c5be90011046208440888332556113a97bcadf0d2a31b292ad25509662d1a92ac4b304c249548fa5253862243041308fe50336) (ReplayFast.packedGroup 6 0x338e2e28d16950b338c542412f825e0cd4189803293a3279c4e885bf13794abe3268f72a50f14d42e690caa4bf16e499c4ced815e4c7a19bc133066d33967d58f91078e3cea542cce50b9a33b2541ca83151e17345425201952e16fc546400380ca000a8ffc7cb10f50436086810f0dc542de08e90b6a36b03240f7515586360d82879c1e101a943962dd84d2a18716bc2d0507d8d86164a839c6f11a5d41be1de80d4946f4c0419745df802a0094033806d0872124a0f4c0ef0b6a07a439f81eb24bd07a607785b520e60c5c51b85df0e76147c304860303d241bc0d2950b0046410a83bc4fb0929177e18b85dea0e703bc2da873b0a3e408c30486030daa177c94681a520df13448f984a1208d207e013881ea03b1c243364fe58f7a1622724cbbf14aa05246204b03833e169a103c2070dd22c0c0774b3d818e0f0a597c21304f52c8e1f48462963b146c29492c0961b0a0c965827c96071cec9004aff8df24e5a57bc5250929233e2e688ce95b723cc389420d86fe43ba103c691040e1b54077873b15ed081ea4882070d22455455e820d01de1cec28f901d0dde1a6455f8b1d27aa14c438b8a292826079456d4ae783a62b6e2de9340841b03bc39d85df04192af60778ab58e7616d48eb48fba8120cba46ac3ad0791233e29a906e897b102425e481f802e050ca9b42d1a90628fa113c87b284d083607785b5033e542c00d839f07460b440118a37103e08340f282270c11184637c92e90e5d177e077873b033e177c011950a8bbf16d40cf9497073e0e8c83b85df256d17061d690f3284d148638192ae8a2b1be42e68535257a1cba25ec40718dd0c7607782258b6a12f210ac53115fd081e7248b3a83ff148428a80d4839316e42b140ef81de07fc59181ff1fca03bc1128d67040e1ba42dc81c91a82085418b8c010dea1c5c92088611ad2184462c421583fe03bc1128207039235042dc86e91fca359c10a8d27213e2a846b486ef0b861c5c920886b2186316210ac1ff01de089410381c91a823f946b386f30b7e14d4a198d68839316e40ff8fe501de08946b3853f033e220c2d384f7236a05045d581c929e22b9a103c1ff1fca03bc1128d671a0235a437788cf040e300418b82151a8214c48394215862e170455a420783fe3f9407782251ace35a43778d01165e27c44f98215119e07fc7f280ef044a359c6b486ef1a022cbc4fa819f0b5e49242de85c1175652c4183829d0e2e514418e820718b1170618885c0919f07fc7f280ef044a359c6b486ef1a02349c29785c5119e0c5c46a94331a8123564678317044a03bc0ff8d011a4e14bc6b48fe51ace067c2d7839f074e4a4ca7390e4919f07fc7f280ef044a359c6b486ef1a022cbc4f889f31802233c10acd4113d62eac9ea8215154252e462c48cf8b5e2b0c36986e12482418218ec6e10b5e067c2d38311063e21844359015106e1ccc2f883a703a60e8483e87e50372033c8ff422583fe089418e86d511a90c7618e86e9259a089218ec225119e52a411288cf040e0c7407781ff157a07fc077831d044a233c1038b3c91ab2894a434225863a03bc0ff8adb06220c5c11288d5157a427c47d4abd8d2a527c5818acb16662c642988b0c91ab0c5c18886e1157a16e434a948711f6235446b9437026a5274a9c4abd957a1a545818acb16662c3c58c852f161b5054345926695b72b6c18e80ef03fe2c34573909f29021a545998b19144e1bbca8a48fba9021a545658b3311f6289a586cadb063a03bc0ff8b0d0d2a2c0c5998b190a621bbc839c5c328652cf634a8b03166627ac58c4b0d833e151483094e32a160e8c38686eb25c52b6e18e80ef03fe233c573869516662c3c58c8b0d11bb1bbca1c48cf863a03bc0ff88cf0d2a2c0c5998b0f163214bc3778b0d2865233e0ff80ef033e16bc1cf83a70d2a2c0c5998b0f24ae539c94947a3875a42d218ec1ff01de3f94a5542258dc20c7456140ef8f46089434880ef119e4a1c0e485b9062e1b540ff924110921c5c80e869910c22c7456d8acd0c234054a1741c98b720c5c18286e1033e491c2d384f7236a0464424912281df089418b90730d22212446780ef0d322c7459e88df11ba2c1c56685310b86499c38b86110c26218c430880f10424054227855716fa435c205811b039103be11280ef0daa49562d79240a3ff04c47fc40ef919e089418b90730d222124188830501de1c5c43190d3101e455419292550c72113a0e4c1c923fd233e1128311119d545e0e9913aaa1f1a5c57754198d2e2dd25a7c67d169d0c7618880ef0622427c8e685b9062e0c7c18e86e1033e169ca999419027e033c063803303de129405881b8a36b16e42b381bb098a46d2a80c7090dc61e3e311878ea317107c8c550db8c4a436aa78c20711954e5e83f90150a6a17342ba8733028a4e5a573c6e90a7e067c4658ae70e1a4182112c2250f4553960cf839ea9c72ad483054d18b9a504aa60c5cd1f79527620c8566a9071be40a4929725d344d42ba4225844a41cc34892e9293a520aa5cc1e302ed52762e194898dde44a68948716a907520c2e186ef0d322b6c38b886b282620dc29885f122aa076484f8a28a907170c3778699162650e629a9433a8261c5aa10c5312827218c4308821202a52242ca438390c62184435880f20fe20dc1c1539981ce1dba894c73d10c2)) (q (ReplayFast.packedGroup 6 0x3d92171c00913c60b8c48f85d90bfe23f4183809f12a61ac44ea83a90cae2772358c00913c61bcc2ec82e3123e17fc47e830700d6019c88a8213043609fc17b88d08bff01dc171891f0292229c03580670bc70e141408237045e275434c88d08bb301dc171891f0292229c00489e300d6019c33b89d50bb223f411b838505011766171891f0012278c33d89530cee27541d4856b0de60c1c38b886310c2203cab2860b0e9d0ea62978535131a55744e042e380ee00244f186f30ad601ac034806705c60de41b9836d013e229c49b88fd12a6404c431886d101e1f841d4867713aa559436f86d706d20e9c1e483cb05ba059c9fd827e87530b8c00489e306f2229c809886d0fc2218c40790d306e624dc1b688fd013e254c06281ef00ee1bcc2b5806b00d2019c1d485d9074e20041938213060a09fc1b482f70dae2344ab2821b13a917660b481671c8d0ea603580670ea60f2c16e816704fe084c40042e386760b8c035806906be0e9c033828305ba15ac17b88d107521a644ea43a9926e513440a9564867701ac03486df0dae0d92171c06b00ce0bfc14141f580ee0e2c1b988a70292247a0eac0e101be0f3203bc06d00d23c443b681d5070a23f41bc891f060e0e2c49b800902ca1ac44f186f300d2019c71f912525f607cc01d83a900ee3c720eac76d013e1ac400489e30de615ac0348067114e38fc17194f11dd638dc06f81f506fe0db41968937123e3bbc80981d503e600ec4308075202a41fc0a0875d131a43e4414852f227a17fc2ba942709ce17620fac06900ce00244f188a71c7e15ac358876d05c63bac06f94f1013e1bcc44288fd2026448ca2388610d9607d401d907f00ea15d43ae876109ce279c87c80a10bfe1ce2171c06900ce38fc453809f110a034406281ef07a60f141bf837307aa3c2447e891f1df20cec16080e105c63b2c08e8039131a01d494087610bc63c6c27380a085c7074c08c81af02de39f43c882e3265d1c7e0348067026a063a358c06900d63bd2004c06b00d2002477a8f7b0b7a0d244d3800900da01ac2b88f6c80130024862891e801300247bd85bd00da0d244d385710292229c1c88fb48013033c0348009114e47bc48f89e7207624dc1e183ad1e11002600488fd070e01ac033828300da01a47818efd0c9a276438195610d621c7a004d1ef123e00241c6893702ca03140f7891f060e033c034806713ce0f0c37d83ad24d238ec77487c902da4e0a004c06d00d601a403382811e063bf410989e70c9a1bec4ec8873001224daab3c73d05f61ae2ab2c9a70c7e0ff421190631319484e9098862aac701b403580690e1654ec36f8368aac301b4035866eaabf397c321555d88465382594cb2923e5462e0b3955ca1cb02bc8724b038b5e2c0a7eac5b72315037639f8fd48083037402049c58b522712a71c5af28d143fe03090fea15306fc85454518e1a51441b2812529c555760e0950aa96b013485c52e5853e4b94a5a555b8c7e53a4999512181f6448289fd13f0e2945c616691709b6736cc35b531d8c3a4c72aacced71cae05a477f55578b8642b217cc0a305f1030e04a80930185555629595352aa702bc1199428aaa3024c04c84d2a5d7025404c85a6a39f4bac73191cf1ce9553e0ac8364a8734b04a1c554b812a02643e89322aa9305541b2535d85de1aac35d442d885a2d028e8c095012e032c8d8935c8a5753a4373953504660bdca2793cb0c8a190415980970dbe1b5c30f805501461c6c8e8852b0042497a076c70b04be41aa058c0ed0161551e30f841d0c7d10ce32286410c3e10caaa2c42f168148662dc9218aa3f16bca8f46658cca1b8aa9fc5bd0c0954f600a80250865091e431824723e946669e5861d04be54ec11c9198aa771c2c33855358dce54b638d80ee9e7b10bc79e51cd8b7254dc09a91ccaa4b188411586409a77043c0dd4d2180b2050a671cd2119c634eaa8fc7ab293a00ca839c6210c8123a6019819b2a85049638688e8822f049408b4d719ae241ca4e2c5dd138952ee3498acea44b04d494045498e1215227eec095012e0e8a7e1cfdd1f853dfe7bf8f91052e3a8a061c0c32a693df604c92249ea704cc0f081bc9ea3066c09581ba9d27145ca5d4e879d0e3df474f82991ea53a1e743829505363a4a743ce87052e3d42a8ec4f10bd13f767ee872d1fc1505e36c9416a69315149a4551580b618fa9d9c31106611ef608887bca44b0fac0194ecf8dde489271bd4f11d9e4ecc71b550b81fe053aa78d4f11c7e05b477554f182ce05a472154e782ba0d923dfc7bf0649538e0348032a95704cc0c754a985b21ab2230c4fb08c14af67a68e751f463c744268f74a09b1bec9344fcd861e4d227d0cf4b1f9a0f1c7d0452ba09a00cc29580cf2579473e2368e688333473c0cc86baa93b16bc2a6819d293a51c42d3549d8b5e430c2d184ab033a4132439d35710e649a2980c6bf26021ae297cc6ef25f242eaa43c70b25821b8aa28c365022b04543714f559f223d5414a8f7ea8731c342a454338c821b7c30f8621066a50be0958032a7bb0c4c18a80329e7b107479e52c186324b02882c05522094e5e06380c90d594ce68018fcf0e5a4002980c4f30a554b0618d8032a57b1ab435d47398dde1ce20f6c6ef03d93e4e03193dc8d871b0c2aa4f3d828204ba68bcf651cb23e4c780884d1e79) (q (ReplayFast.packedGroup 6 0x1c1c3818705078617644d789bd075a3f147b4864d1f9d247648e8383001215ac2ef493380da01a47da85711dfd247600485c5000a0e0c426806d00d61c0c503891d07223efc7da864d1ec5247638380090b8a24a42b580c500d207bc2ff81d902923baa426c009128e3dec382884c910b171449945e3869224ca1c1c0050bc60e0c2de80090692213649985c51291178e1c185bd00121bb436b86d90bc61c5c43190d3101e213449e89d1123a16fc442935712d6084c4c4844f07fa18e432189aa923b21341c180090bc6027c4a1895313a224f4376871710da1f84435883710c6208440786db0db201a403389a5123a254418391230232062c004806d00ce074c1e5921912de20a683188290be927462de834892a722942e188ba92870e0c426893d0dda00242f1871710da1f84388800500d6019c0b281d9079e0b741c98e3502322cbca23493d8e1a1ac2442c06d00d2161448d484d92a60e0a2f1c383122a16f4004806d00d217142c288f887070e0c00286ed01a21c5c43090150bc615ac442870b0bd2213449e894928de250a426c3390dda1c5c43687e100d601a403389d107960f240e982dd1a2e0d4c7b58e5d109a3c2a4e8c06b00d20e9c1bc835e93171c5c435883710c241fc43188210a6a0e3c80485ef0aea023426c9106910b0024376871710d620dc04f838300d2019c44288f1122e0c1c8918119238a17c2497c86d0fc221ac41b81db0be622d607483ce912b03fc29c8574910b0024376871710d620dc2f18863101e0e0c36c8885116a486447b488580121bb42f186d907061c5c43588372432218c407806d00ce22544428918912b002437685e30e2e21ac41b8863101e01b4033888500121bb42f1892f0db20e0c38b921910c6434c9ab821310da1f8441086db00d6019c44a896f874e0e7c0ca819f2286262a497c5e30706002400286ed0db225bc90c892e92df24ac38b886b106e218c40788b580da019c442d063105217ba2f1c5e3000a221436d80d100da01a42c290610bcd2216376871710da1f84431882121a61b6c36c806b00ce23e4499891b26ae084c4b58989110a22569bf83c8910b0e9c1cf8195033e42bc4d245e381a21c3444285e913a10e0e00480050dda0344062806d00d6019c0f785e30706027c45a896f0e1a24cc2f4889492df22d400485e3000a0e0c87080c503de1c44035839326ee25bc3848f3b03b224f44bcc8fd1ec525be49983ad123522d60028383018a07bc38880d100d2019c2b585e9116a0e4c7808f791cb122d62f1870b0706001406281ef0dda00240f6809f01a215ac2f4806d00d6019c44a893d0d3e250a44ad0e103da0b140ec8f311e8a39148a784e911fa3b221c1c5e3000a225487083ad11261c2c1c188b0910b1c344de470f8b5e25e22f1c00500121bb44a49513117500162f18004870707b434f88b4800b275406880050bd225bc442800900d2019c010801502863b8478d8e7302d222ec44e88a10e1e1c2c1c149d581a200142f4896f07163ef24e8c06d00d63dcc7f488fd135e1c2c48d90e1138301ac0348f73067e3c6a3cec3a721c11c3e036806b00d2019c010801502863dcc78d8e731fd23b840b488fd11610e0e388870f0c8e0f1437687170a5e218c430886b0706203c80a907f106e207483190d7275a15cc2f785f107be070c27480e703ba1e7422549a7a29601e24c6c10701fe155a4b5c09f129e1f3c4b5898d29ea15924c6c09f129e108c4c648999132108c34b88ac931b1a5c4d5496f800a1ac44a9c5bd0db2491a49bc52f0ae5247e0b585f091fb19549e648d1a1c20cfc5589012914f037c0ee8073a23201ca442c0050bc628244dc899d001203442f48a150bbe1db6297806d00d601a40338f731e363fa43b6887910fa203c41b881d0aaa17bc4b2882987fa2056281848e8edb1bb4399872f067e1954492870b14051ac600489d10b8a170c4d245ff9176171445045e38d9e4b322efca150b8a26e22ecc91b0b8a24a2171c69713ed07d62db8560800b07d400242cb8e7a0bec35f41f581a20d242f385ab0d9e4902002c70501a20d242de85e7000a243c48a86db21c201de1d394e4800b002403b81f5069216f42b583c50dda01a403382cb29fe027c72b80051dfd0b2e1a485bd0dda0e2c89488ba83eb002403b83490b7a1bb40348067004200540b281430e2e545c71b407781a20d242f3870d0e0a1b6c062806900ce267403b81f5116e047471b8ed7059653920fac06900ce078c0c5407780d2019c01080150286078c1c58190800b037c0e081dd0f3e1d843c48073000a053a00fc5c328410026171891f00ee269c386800913c607d44ec86f100da01ac0348015003e008c9e4858927261b4c3708545131a51444e0837906da229c9ea88fc85c701dc4d3806d00d6019c04f89530bb21254171851d04fe178c49b85ff11fa08dc19684410bbd17fe1098077134e0d242de8b4713cd178e1bf88fd04260024a5889e28bb301ac033828305c70bdc468809f12a601b403384950a3a1a6c4b741f580ee269c38493711cc101de035806700ee0b8c4ec81f511fa176448f81490bc6229a2ecc70b06da4dd20face6105c6276403b856b0012278c068806d00d61874337953b0d3a247c4f385e9060e07d419f873883eb01dc1d481f5126e509c8ff9064875301b40358f610ae2) (ReplayFast.packedGroup 6 0x1c745598307127a2be437988c51182404c97d88610f8e0d1c160824f0f52499c29b85390e890d8e38e8ab3127a52c457c4155930224f457c871d1566230c463808502aa2b3c17f838b05060a14109836315e619dc4a18af486c70bfc042838b050a0a0c99e927513560b5c339415592a22bb449e8af9130202144688af1202605545628861202a2c7c57d41558e3a2acc4a88aed127a2be44c08085202621b43f086f31186231c1bc815515e619dc57a870b04be0a0c16e83c9074e3e6a0aac379010a18fc5a094e90c8a1b7c36b861f0066084c0aa944706c604641d39503031126ae042837905fe1cf493a86bf05060b5c28c90ce930324f457c898115ea19dc579842315d60ff44a88aed134b418c4d1c7572025260638e8ab3130224f457c89a3158a108c57986352961268e4c08415084a230c463870b04be4b044d18aef15f62544576893d15f22bfc43090129347105421288c711864b0438586e90a7e16ac7e986e31112042c940498187fa2604575498b80b64614121498192a22bb449e8af90ed22bea4a8c93d15f225443848af50cee2bcc36b864104261c3456286ed0e3a4494559495192a224f457c8adf0cfa14ac5794951927a2be44a88af50cee54d4579496f89b2143a4a8c45912a252424b5c527010612524a9c05b0485254649e8af90e3a2acc30e93cb0ce2084c4a1c25f29622b1249ec93d15da4ac457888710e3a2acc1c8837b071a287c5628acf060e2bec1d68a0b023204747338aea927b21c438e8ab3127a2bac1c8837b143e2b1408e870112862bea49ec8710e3a2acc49e8af10e6e422436c86ed0e0e2bec73b8ac50232250e1838391071a287c5678149231e49a249ec8710e3a2acc57d90c5158a0c1c1c8838d143e2b3c0a483ad029d24ce354866c8e3b1c7457c87350e3a2be41c3858a923b1b7c320471d8e3a2b1448e8af50cee19ec5798adf206653a41fe8427082e108c5758933127a2bb21f7c38507dd24f6461901110c6203c227951f15dd24ce909901086634f7401981270661247e29293f691fb0c4451b471d91fa2be4383871c91fb0c3c1b6891d11fa2bd248ed31d29211c761b8871c922b188c22d867091fb19dc90b8af291a3149424b43ef846e53a4819864106660fbc02c812700652266378869f0e5d222636e85a30b4e0fe4a384873a5da1cca426c5b709a920c617f873d27961afc35c864509e61ab49cb82d704fa09fc1c5804f0916021a1b5c36b219120a61b591c88fe70bec3cec73d07b51db602d8f7c8ed3484c85d46b180d2550c08880328bbf1bec43945cb856e3b22224c6fb210a42b21f2d47528ed0f8e8bd84ef0b050f4e14580ee86fb017c8b1437789c20f9422442558dd2426a0fecf63067e3eaa0e6c6431159062e20f889883070e9cab1414f8df24214895414d81a217a40048183029a01a4033818f2ab217fc7de414d830603442f4800900da01ac034837d06ee1bbc85d8861202a053c2e2912b27223fa47b98f1b1dc22704160856f11fa03fc0e68169029a07f412a414f86ee0df485d8863101e00240c180d10bd223e40a786b1250226240c588a1023a0f8c2ab418ba502262404f894f217621ac41b8863101e01b403480670316074c2fa8503091e0ff41f18554829f027c036806b00d2019c7f48f731e3639cc77081ed21c223f4274844d01fe07340b487f320a2053a1bbc37d030603442f4806900ce172c47c89b91ef61ac494089890722228408e8ecb1c6e031403588a103de04741e983771db21da476845cb801201b4035806900ce01742e286f91ef64e447f48f731e363b8444480390ade05a407f88b70316074c2ef899d2502272c2f888331062208480a81fd2012450c89583e5233e172a2efc56f0df217142f888331062203c80a81fd20c644ac1ef919f23bd0df60c1806900ce24541be818b03a6177c1c88a148bbf027c4b389bd001201b4033901310c621ac40788370be21ac4940882913450df64de8009018a01a403388bb1c6e074c0f7838d142a404c431886b101e20dc9b589a325021ac42f84183800a060c1be81351176177c85f8a148bbf26f406885e9001201a4809886b110620dc3589391123e3c6a1bec183137a0464002800900d2019c01080151346050c94a8813101e21ac419837d0322074c49985f086fb26f406885e9019e404c50a8f7b25160df435883c3248e067c1b3c6e1073d060e08c80d10bd200240358069004200541b3814302ca177c2e293911ef63dcc78d8fbd03063d2c06f81c12786171487092571339177e010801506ce050c0048119000a23e44c4876d2612323c2ef476d9ef64c244dc436781a217a4002876d0d623dec1b388f913721e7448d884d0232435c9e78878909b1e744e0891a8f3b01ac03490e1074e0c5c1b443678eda1ac406885e90f3a03442f493911ef603140348fbd026a22dc78d814902d624941b38f4a8f3b1be4004806b1ee601a478d806d1fd215bc4689391026a1e740b580df0382229437c90e10582262a3cec0090df253fa3b6c0d10bd2220a171c7cf08460b8c4c043838f3a0da2002c93d000a0e0c48e80d10ad617a47bd8a150012213436c80c50eda267490c88b703de401249ec0050706213448e8f7b121e01ac03389b90e1a249450a938b27022d1a48ec0050706213400480cf00da01ac2de891d1cd6)))) (q (q (ReplayFast.packedGroup 6 0xdda2d8c05700a606ea1bbd0cd06ed043e0878d3882770e142d8813b0ac61b842a085431ec14e1e8c094a907394e0634b86931ad14dfe91c823d0c850dc61b890c8a04f15342a5902696331a6c34b8b189abf338c6af53778c9215ca19bc385066d4dc61fc84aea0431cec81049ed8e7627b2998c6970d22331290ecd45243a3502950c13d25414cbe1189428a64f04f488152ed8a7a15040764b41aab653a491c9333168142769ab909d284d0dbe9ee833486670c3c1b7813706654ba622c9422a59b3514965c6911a9519ae38c816f0f2621aa311c62308b619aa959c22f143d4a8611d9102a51713b426184aca503026427b80d4a4d3449423c8e689383270479d5243862a04ac44352318b5a475a459c6d7116523762e688dca42f14d4a6852138db24862900c19b07460a9c0da51f79eea0cfc78e51ef8db22b0a8e9c3a70e7147461fe8768a393503caaa51c5860e19cc43190129abb1a446ae519f8066403c8ccc4190ac9463e2dc80ab0856134a1b0c6df0dae0d828c4c233279519a60728668a21b130c90a801d28cd440e1888334a1e30fa422f4ee1a386440a42fcee1007643c2334c2bb22250d6e26d846b23110826104835b04c9199625884ab0b5a168a330c6610cd21b8a32fc65f0cc9004619f864d08ea15c442f80112219461623e80e309ba0df2226c571089945c6071837ca2df199c233c4fd08cd04560898114a1e343c403a516380ce03d406a514b83860ae441c5147a1d64aca894c03b2205003e007824ca207038c03a459d89ee16724d7c4bf135d136604884d9220544968928e6308e63f6a892c46b08de39ba88cc69716fd3c0e17b8f028b3316646a2510793823cda880d011180943ee2dd84cca1b7016c21c44c580aa1b9c37483eb098925be25a896ea19f3dcc1584de39bc6192c3268e1e9bc7378c3248dd89c8f015472350859dda11c423e8d809f370fac21b4f798bce3dac06a4f61a8120cca46bc52f099f4c9c2aa42ad91ae555446b84cf1ec20ab47bc4f6191ae133c7cd48d791ae3d84842509b8b6a490a842c6910d322382802c141200927d634b869112fd235e7b088d70d2a27d281dc25f050540162dc95369fa7005c01482431ee64c0a7d6c6970d2627d2267c51d099d3dce00b80291ee53e6e17b8f79a62247dc0aa491392264a5a7b9c2f704853db604c809309a1133e04c80930842133a7b5c0cd2a953d9e39380c29ecb0bdc35c4f6185ee4c0a06cc0370d06036441787669e9700ac00b91d0874b09fc9e58264855b024c04b82ac8197032c04b8095074a4a848d847ef8196033435647978fde1e5c0cb4f458db6160a798c25f0ce21b7c1b04f0b812e02549184e5f845e0cda482c5b70852397c48241a183420a3486c41a180660684aa14f09883212942694f03845e0aaa776cd891dda3892423d147108d3c0607992ca9dfb025406a4ef58e4a1afa776c4731c391b2641d93a30d9218ea774d16f0cd907ee0f981fb06493b860f982509db31bd488093569daf18ec36483249da30bdc8b34c678d2e319a765c2d922413b260f586049cef52643974e73899210c2262c4c5087139c630694d29cd71c9435c4e6186f237fa71ec6f5227d0f8e71e86cf0da60f8c06a4e5d8e4a1adc8a88e3d0d9e1b4c82180d509fa160a723c6e70dd243ea722c72509e2410a71fc6d51fb938f636786d300d201b42c44e3b85de096c14141cb83961ada71ac5270d7d345e35586b895072a0c9008a9c965f1c2c1b44afb9ece3c0c19f8fac8147028c159459d87ee1674258410d821a00ca57cc28d07451e8600d87a095eb50e401941cb89fe45c20e3c27d04fe02141c941bf838e06fc0e58eec95e7017c03080651c792bc62e193ac95db1be49748732813b14bc37c912b0b8a4ba201fc03f01b6027434d8e70816316e4a254049809202c2575c05324292b3e93085b1158b01642b04ab38a6a4c3a558c7b705cd28de26180512429287e1b691c893ef147c8e949e78e5206da4f1c2c104a5217e32682c110bd277638490db122a00ca06cc0d900e927660e180e70ef11196277846493ab0dcc12f827c93971b2c2bb4913a70e4cc2472c9fb11ca086c48949c19cae05ac77f40078c9a001a4dec4850ec526be276952093571ee442d4981947228d42e28a4292a304440ae49438096050a49ec0f303dd13d627a83f108cd234627584df0bdd231e0308063068d23069af827a8a6f1e243a385372a151c76084815e8ce704749c1436382ae06420aac93d15f2254457686f30e3a2acc0aa8adf0cfa19ec5798af5267a18749e58213224a2b1407695472331055649e8af912a22bb41b18acf202621b43f0815515e219cc16e83cf03a616d4935467382aa45e45784155930205541b18673127a2be44a88aed143e2b3c809886d0fc221ac41b879310c6203c38e8ab308d207649b590ab079e2bac15c88c112c62bbc2d58567023205d401d88c581c243d403a48c182aa260433986dd0c7e18d45794673927a2be44a88aed143e1c7455986f3288e046408e8aeb0c5716e42b443639302230c46382ff0e7a0d8c57986e70c7e49d435f86dd0dbe1b5c28c852720de54ba1b1c2ff127a2be40aa8a1f1186231c33b8af506c62b141b9825f0e164c2c141827d009a4b041dd836086c724f457c86770e3a2acc1b1821d042e18ac4a88aed0292) (ReplayFast.packedGroup 6 0x1f6c3ee90d310ca48da144c689051144963488c76a1df29ec3488a7ea1cf1a4467050b998ba1a44632508fa7da314a823c793106e05d423e85f49faf00149c94fcd813e4df2784d02f27913b3e08981629d9314d42e685729d6b1a445f24beb8dea1bbc5f54e5f8d22326209ccce31a9904a6094813900651136273844c9c6b1be4a6c4d718b563c2203cc0e100f12eae0168baa991340148e64ba58dba2e92103c629040d31f623e912898131cfc76446238e12188a49ec3851cbd05ee0bd893c922b1c2448a4b878e222e1a5dcc5ab24592b3e29e8ace8feb019ca5a4131813204c226fc4df0fe92ede1f88c0897631bcca6b4bab803252725d2c54b282d233e37c88ce973b00648b04b938dd63f325c3c6ef1ae12dee18c951896db1cd4a504b5f8b5e525a5a5cc7d192617146444abfa2d2542a3b1d0490ec6134251fc4852339015e02b90b886bb0d748ea400f8f12446c00791de9217167c82347838db23ad23bec5190d52115c8734741a24a49a47eb452b827e04b43c742d195421a6451440458a562e945dc80450b862e742d7852b174a0b445db8783177201142e28b930b862e742a2835b81fa1682022cbb9008a14ac5d285f105a23b3c5db404585a22edc1ad8b5f0a562e940ec8a3f177201143a0877d2a2621d23becbb905a22edc02287830a561df45d240459772242c1688bb706b614ac5d28b930b8a01123a0c52b174a0d6c5af81d9147e1d045d582d1176e19f45b680850cee2ec43c1890b170e1164a518493282215141fe8b4b21c62e72485c52b174a0d6c5af81d9147e427c5c987411756242c5b689c728a5242e2958ba5177217141ad8b5f03b228fc16892128e830d6c5af852b174a076451f8741170e1fb62dc813524de55523a0c741172614ac5d2835b05a22edc2a887ed0089241e2f785930a06126487d4741957e2ec44838861202a14ac5d2835b16be076451f909f170e242c40782d1176e2ee43c18b7b24a22d2ca0595570e812dee29686dd24192afe2958ba506b62d7c0ec8a3f213e2e1c485880f05a22edc99e87090f0655541fe84590aaa14b42c1490b85a22edc4319476920f0b445db86f10e2d12de297923285a31cd49ef8b7b0a562e9448394bd17260b445c386e51772171425b92031739241e2958ba506b62d7c84485cf0dda1c1c5dc940b172617149c742d1920e2e741ad8b5f0a562e94a5e90bf17261b643838bb92a9a14d490c82d11695241e295853f297a2b0a3e7c7cf0db242fa44ac7cb068519ae0a4866a86070c0c71a4785aace43bc165435b8a562e941ad878517261fb62e28bb88f0b0d6c2de852b174a2ee43bec5c30e8349245ce435b86b6423c5c9435b8a562e941ad8bb90df24ed21adc52b01dd048689d9012808b2e1c5c9852f0de614ac5d2890712162d7c38b94ff10c6218443581d903b6075c40787c720fe20dc94a90630aea15cc44a85ef008a0f7c09084db0efa1fb43c2874110720d6c4298249061a4dca3c0c52f0de61c5ca7f886310c221ac407907f106e4a548318575112a17bc02281c102ce0484073878122b51e0e2de8bb90dde1e0a4f6c497232a12523c1cabf0a5615ac2f28783147e27b45db91ef217d27b62958ba5177247844f68b5ea3c314ac5d2948917711e0e0b2852b157e15ac2f28ba51772241c48591e1217e2edc55c901303da218c430886b058a203c83f8837244a2e1c297876929fe4a542f788d10aea070c07f804501ce1e0c06052138a562e945db901310d620dc5dc84692aaa2eac40e8b87026a14ac5d294f716f617c40e9869929d9478655f8bb90dae484c5c391e127362eda8f0c52b174a241c4858ab90ed2404c0f694ff07fa218c43582c5038618fc4078837103a2eaca2b85ef11a24e6255fd46b147e2e4c6478abf176d42662128564957f42645af946b147e2e4c8f08abf0d32478c5d595032a27502c9e6c3792799540e2958ba517724e3c2819555249f108492751e18a562e945dc82f723c14f361d393cca3c342ec0f6886b0d3a20dc91a86baa13351ac51f8b930a562e945dc873d23c242629dad56705961a7428193b4a8d72e4ca35908f8e7a2ee42958ba5211e42665db90bb03da21ac34e8837213151ae2958ba517722d7c0ec89ed28d62eda4f6c1d913da540aa35cbb9218a2d2ca05946aaa07076485d81ed10d61a7441b86bb29eb140c2f950878b6a421a764c5b51d9153b694e8abe93db0b748a7452b8a562dec4f6955529d914ae295941ca8ef42ec5dc49ed8a4a14ac486c73b18c5242637489ec8c0f1cec2d986068a572424292851f16f614aca7649098b6a1cec484890d28ed5346214933ca933183433c8658a8ef072c3045269a4d23f9a1ecc73d07b10b5616a900b073951463848588967f1a4459f544d838a070c43a544b803a46928afc23327964604a2750ef89e6420c87780fb22bd072e0e586bea87303e40f753fb8b1204247f24c8f8e0a323a1a3c149068d4fe67968ef102d6392a16ac2d504c9422e3488ae4896f14d425b84bb0b26422c83150a7a14e0d0a9e7c3bb279b0c5c92e479d85e21e729e1c6df06360c649fc53a38e6a3d92282c5050b8e50aa8c6c4210c89445633b86f12229117e8ea845e927f00b4018918d127e10da9c8c13d02561e3a866c32d25751b0e361871687030e049d94f6182be173c1c94d3988de)) (q (ReplayFast.packedGroup 6 0x1f841e782dd1ced008e03980cf00ce008c5a681cd04660bdc1d241cd80e61ff20c8c69126f501ce001838500e609cc8bc802083171b7436c806d00d619c2039c07303130bdc9d34073a13603ba02ec6c70c750086002806d00d205347668584802b01b40338af6800717fc036805d05d2005401085ff0006062c44e405d802a000c010889d00ba11040a08fd680bb008400a8003113a05340a093b280430174010800900061c7c0398989202621b43f0886b106e178c00a806d00d601a403381911f6a3bfc72b8f6303a615c42f980e31d360f2a039c0210e3e002400185ff00da01ac03480670b0a17dc9c185bd03a6046409988f7000a16243c18919212e1f0c41b94f50929017600185d90e3e2672001c5d9000601cc4878015125622da001c0150bc601ac0348003031201741d3835f11260eb445d405d83be2284809886d0fc2218480a9223110201ac034805d039a22ec86b873905c617542e981d521ee0b0c1d441df869207362de90e11175062600180210011000e0398015000606240e985f700d201ac1af83a706761e0c4468b9311422ae445d41898bd603140c481ef1e750626034806b00060d7c1d380730bc6077c8f4922311f1000e0398189000607340ef88f902664eca0efc06d00d216149c185bd02324c5a0e6c003031217ac2f18015018a01b4035806900ce22040f788931dce3ce47968e410dea404419f94ff10da139c0e787e11f260f32001c1890bc601cc00a81d303b6075c2fb888d112640444318861101e40543e3800302324eca001c015112617fc23485e3019e01b403385570d9622ec1e19297284e171c1d690651ca20b0c0018fa6831301cc00a806900ce404c2978863101e155c08c81cd03a606249d9888c839b404c431880f20c60ff443588370bfe01b403388150be901ce00a85ff0bb2178c034806703fa0464039818f0642001445b814d039a16f40ef86ef1175077e38b8861202a077c45d41cd80da01a4376858d0abe224c29685450dea0c1ca589011114a084c43190e310b20ff431681cc80e7047c08c807287530ea477842e380da01a40338e390ae2394a0efc06b00d2438494b83a705c501ce2f5846900da01a49c188b700e622841a493c90b7a22ec9d281df11610b8e1af889283bf01b403589791f6901ce03480670de6404c77f8e5710da1f8417181c101be01cc0ef42e380d601a4033914f07960b741d388fe83fb4c240fe402180d2019c01041fd8bc617642ff801508d201a403388b70322063c0e981af1cae3a8c9728856804307940c8401580d2019c010801502ca17f40fe85510ead07f60b285ff0bb20314034806703fa267450a89c103de0b8c442892485c701ac034878305c6276a442c5e3019e0ce41d683c31f5507f62fe806900ce22144e080cf00d601a44778339078607f477f48ef80d2019caac81a3023217f448d88ef12521bbc94683052245246e03481d300d60d7c19d83a72a0e530c5c392210bc522160b2806900ce008400a8757828655622fec06900ce17f44e046ed80da01ac034878324f117f637581650bb203140f785b50dda1d5c2fe89b88eaf176444286ed133a251c08c81d30bc601ac0348757029224941af83a72162204c94a475783a605bc85187908ddb1bb419c89470346033c1e187428ddb03140b281ef0b6a1bac37685fd8bfa0d22376c9470232074c44285e300d601a43ab835f26ea0e9c37692208eaf4e3c48d89190eae1c5a4a3c06900ce5562442c06900ce0504aac47578eae4a522ffc5ff0bb24f942f181d3013e251c4428916928f01ac034835f06760e9c04f806d00d60f2c3ee88652a761c5c378895c910b027c95f89668bff01a403381911382153a2ecd38d0bc6033c062806b00d2019c1e1872325de00247bd85d9110a17fc0f781d927f2441c19f8ee6910b2214495c06900ce52aa442c72325de05322f1c9491256002444289470bc645a2442c009297a22147bd45e38a061bbc83485bd0b8a178a495c92b0a4a45a60339168a7270164a57538f8de61bd448d50678b8a419a9c1c06700d2063a571cc9f0d2a2b8a948c42321121c9c94853738e6a2092982c02f004243248cb8a1ea5571c9435b5251aa9a49445cb52778e4a0f72888cd430b86354a73fc08b012239fa5f5cd531a52340c92b8d6a95eb1bcc5f544e9a01e159a1efc3df09d104960928af489d3019427491109e431b8c2a6c54d1e4149be0f285b5036d3c862a58032837f05140e081bf039e3c82934c5bf1f79242e1f5890a85d31494246400f867e0ba415c800f0f6d3fce04b8ff2a0b30adc0709059118943d607090f523d9136623e84d8a4a32e9c2e68b8ca46f54146aa51b38b8616fc643503d8dd246ca80bd011202e509a230c0fd17710436230903c8097019c025810c9dab15142c34ed39cf23b4c14b8ed4a45b54e494640718072037c0b68070a32b4654a929332a1930db486452138dc215042a194092435483636d86df0cd947be057943e96772cec95551e18dee170c39950a7a14e0f2a3dad30526190d8e04283628e9b055c1bc9276808301043da874c8d8b1b149c151df8c16190a8e6d43d0b2946568ca863e9823304433e8c4888c311849e4519d8d2201128cad239047e19128b4c06d092a24aa8b0c223046200ca8adc53d13b544ee2348074a253074ca9f46898796) (q (ReplayFast.packedGroup 6 0x1ba429f8b7b0aca109420f8415175600ca72ac3a71325394e0968032800704b40014e51a01a0f22722d2df15ad39060ec86890796046408e87dd1a0a21942dc901324b634aa71cc31713260e7c92e8d3f032a0e3c6924d6f954a2ae439c8a870d3a4ba25cecc5d157230f2414d0bb18b908d6827823525661bac18b82ad0e16097c1b28b9d02a21e3c8ea953a86d70c3c1b5882902120d9269dd53b23aa03b263fc25f27e10cce11a833298f317140f648298bfa20a25e2d427289223525dcc51f087633b4952805b1f352e4e65183ad163e555c6408b4da492322a5a0c10f299526e61c589b8940b0c441bf8a04963b0a4c0f44af7a12e0112574c22f0875297e0cf8311251929760f2860885d30ba46504a15a44e4afa304c73b0a3e16cc3044a07897a1ae2501cb4b0b86173463f49ddaa22297a4edc0af0b7606e24e8c691195927062de860692371a445e4414f8292053a39fd005028216e448d41eb8e7e07ac1ed49b98e7e4c821d2c5bb0749268e34e8622933b0e2c3c2491b9236158a4c4c53d117d008e2b380230a86150411d8229006525e607191f092cf084c4a748b18b7202bc0dd819b2a6e4a848818229116125969ab9097042604644a74009862200224aed4371161255ea7d8bb8929f4a746b7843a929b09649b34949828243224a3c6dd25d924fe4d1936a89d31a4460c4003800613a2495c0031fe524a60018efc924b000c790454d80061532092c0030249015e00180569237000c909491980064582094c0030251245e0019194921f000c916452b800614aa47fc0031d95072e00181ca8f0b000c3c248fb800645da09dc003027523e600193c286df000c1b748f78006409a478c00326fd0fbe00183ee91df000c94048e9800624fa087c003021d230e001934e8f1f000c3c748bf8006540245dc00327211e76001879c916f000c8a3476d80061db2458c003233d068600181a0915b000ca4348a5800648e2450c0031ef122760018e448163000c058489380062772446c00321b1221600191208663000c198488180062d0242bc0032a3d205600188e88ffb000c87947f1800650ca3c1c0031ef91d5e001906e8e3f000c92f470780064f72376c0031e7907fe00181fe8c5b000c58e412f800604ba2ffc003258104c600181308bfb000ca0445f7800654e22f9c0032665178e00191728bb3000c95b45cb80061fc22e0c003243d157e00191fa8aaf000c8bd454f8006465a25ec00320810bc600182f08887000c82140d580060352019c00300651106001900e87db1bac81043cd8de647f217ec69705f907f60fe8c68875318e43199402874b02bc87281bb093253ba1c3cae306931a6484541df86fe0bcc11781de867702bc158430d83b2140c0a642e385c631a417ec69118d90ba63488caa85c71a5c0fec693193d077e995828503020f720eacbcb29662ba20c8c1192205062e63c84bd1941060e950811482a3000c47d414da16617d209ec28d0b7602bc09e83ed07ee134a09ec00311d200cc1cc8d3a822b000c81a9247051a1532067ca5d192e53145e2409f883207d2035c003027a50ba033c003015e10ec17682fd0b7606ec77e851719da13dc88180fc804304240ae4015822a0572001c0031412000c17f809f00ce00540104067800601ac033837f0505027e06793e500d6019c13f8003013e0dcc48b837f11e2034610994b0819f01ac0338282818b0c3442c402380460cd2039c14124361b842b2406d9c8239642f68e5480d316ac90440258dce1c6a011c6e10acd004618386fb075a509c43c887b0b82434c3e5913306890026117921a800b0764090400380e6008c001809f00da019c002800912ce281c45d8493092a0054ab086b3135e0532004c073013e002400a93e512ba01ac036866f0d3a027c2f190170e72060c48b400980e6008c04f80c500da01ac034806703de00249f2854f1f9a257433793951e9a3bac7218f430d3a07b439c84e700210026004807300460344036806b00d2019c01284950a061474067866f09561a74359814d116e062ca28952b1141053601180c503de0024039809f0bc607640368067272a390c7a18f471e6a13842e540cf8bc6008c4588a0303b2110c85d4005813e45144ae8015000901ce001809f00e61cd48448705019e259c00a83870299033e06780730e6a422438383c30e0a008c001809f0bc601b40358069000a00542a78917129e0eb40a48ef31e0e1934786407380e6027c4b2801502a1062618394a482a3008c06281ef0012178c036806b116e07640ea4005a17e0e1c00240738de243440a88023013e434c40780730312153c4ab863f0c8a077c81986dd042623c44ed832b023a2532039c15107fa1bc4011806d00ce01cc2a788ad092a0054211850300122274831906913a22282039c6f10046178c062806d00e607f400a800903de07640c8939483fb253448481df8046027c062806d00d64df40f781d59e5e06467a1864d1e9901ce1fe85e3013e154438b81910e760054a9e8e650a3e507430485bd03a601cc4b3419180460314034806703de53c42ae415182a206240c841cd85ee10ea0c4c06d00ce124a0a8c6770c1a4d2c431883b07fa18ec34b86990d22084c04f806d00ce054424a937a82a3062445f8151285106260c4851d1185008e0018379004501ce430886d202a) (ReplayFast.packedGroup 6 0x1a7435585c1126601fc03e835f05ca117c34e82ad0d5617042ac890909d1275633e89d08ab316d439d8559126754fc0f6445f84be1c2c906866d0cde1b4422f455986420484765867d0ab2321a172c2e506bf097c040807f00fa14949ae82ad04a316d42e0926a81031aa422b866e80ff097c38582ad06e60bfc3c289d52076013403f808104a23c04106824281030dcc17f903b13aa013412f870b055a3b3467280810f1e0efc49980d480ff01341b9825f0e164c2c042836b04a2090a03ec25f00fe01f42a7823506c20d7c295454f8a9e0c12295cb690cfa2e821b0cb670cfa2e3a1a5cb650cfa2e12182cb6f0cfa2eba03ec07f00fa0c1411a834b16b108d61b682348697097c1af8b54860b01f403f854f16c501f603f830500fa153c5c6407d80fe14ac182930b00fa1c2c12f82ad0a9e2e0c85d8ef306c2218434e8aff0e7239545cb430580fa01fc2958a65060a153c5c08ef306962ab634e91d2860b0c142954a65a61601fc385825f055a0de4766808520760a0417b85fd294d14ae03f8a650a56153c5ca4a658a9e2e9a295c07f14ca01f4809886b106e4c2c38582ad0a9e2e2452186e906c207644b18b9f0a7e399429586e294cb4c2c385825f055a0de47668085050217f49ff8044947f30f433e8c0e82f7313c33e8c1280ff01fc0bd895d987a210e3488c4082f705ec03f908f060b097c1af417ba17201fe03e807f02f6210c377895d0cfa0c14638495d8dde0c14673484384be0d7c421867d1cbd210e03e8cf7128e1ba415685b90ac614aca2a80ec86bf42ec430907f202a1bbc55c8e350b8a0e9c1af482f9aaa19f464d4305928e1ba415685b90ac60464295912301da0c1495644e998f619f46824121954a19f4532407f80fe048403e870b04be05ec37790bb10da1f841a583a706a21ce41e583c90d3a074c16e9253284619b435d86dd0a3a28fc244827f0426511c08c94f10aca43ba1afc69d2846483421e8b2f028a15e20bdc12106be0e9c3fe8d5d02f6404c43687e1215613a23fecd551c822a92274c69115590d7e090834b8e16097c73b417b8d2234c203fd30b02420c84385825f055a0d7c1d389e300fe17fc1b2895102f6057401681090d8606d413e91bb054e06dc8d887271a2d0486090834b07be1ff433e84e88ffb33941d3837904be1c2c766807d055a30546278c3d185e171489586e9128e21f441b8b7b29ee3094319c13512b90f7e60d867d18b90d2e1bc808520760bdc129cb3f1c89048642182e480fb097c38582ad00fa04841b982ff0f0a275481d804d04a2153c1214251805a0c64a73412182420944129834b06da2d3c1ef425384a2048403e82532176218c40786330cfa292c9b58c0e8c6720bc528425384a63172128c12104a20d2c1b680450d220f7e5d78ba116d62e3c85d881d10d50d2e090825f046a34ec33e8e4a84a3048403e825f0e16027485d886d0fc2094473b83a706961ce41e4869d05ba19b433786bb0da213bc22f425180fa027485d886d0fc2218c869825f0c8e0ce47b1806303f6094488d948f074e278c39c90e107960f249af84eb038a4b54751409d813a53e4552425394ae15646224121824201f4129836d233a097c38582ad1cee0e9c1e0809d0e721a7492983df28450276a7c835d151901f612f870b055a0de47668ce5013a0efc17f903b010201f406a878f12650276421833319ca0de412f87fd0cfa34ec3198c13181e027460d4d3b96d22dbc04e8b6699cb0de412f870b055a45d4798920d09fa1aac06a88fb010240ea3fec84306660de412f8d3b05ca392a199c37904be1c2c76682ad06650b96172863386f237f412f870b1d9a0ab41d389e300fa1e3c076953b062e4752172c37904be1c2c15691751e62483427e86ab0ffa23ec67242538c66097c32383391ec603bc14982f71f220adc129905505c918ce2a7812110864c2c12f870b0c8e0ce4156835f074e3d8c6fe86331f2240ec13e82b700fe094c2ff911b06ca1edc00a817b0dba3cec8c980e522b918ce16e863293c7097c81d828105ba084c728435f84be1c2c8aa815d06bd210e1bc808520761b0e17b80ee8c670f243ed87dd101e219431986c287bf115c06a41218a9e0f7ca7c8ba1171e2d6c0ec81210b8a2eba417c93f18790f7e3238469105e2a6454388af14a2404c379852f10c62184407907f20c62a946b785c518f20ebc1d88573125e0f7a417c64708d219fc4178767108643e412f82ad06f2021481d828105ba084c69d89e31c972ebc5d0809d171d278e0428379261611a412f870b0c8e0ce472883a713c645d472591ab0bfd34ee6278c3d013a3172199c6eb061e0ccc3c78d3a9db71c5ca23912310c618dc3658eda8ab314bc08e86f32026218c40785588ed353549c245598ab2511a1aed01310c6203c77f425b8c661da2104c2ad04b6095c1048033082a0d74249409d8a5e1714385809c9dff18cc83143618b721b842ff84252475027677f86df06c20d941d3814501393bfe377870b2a7619b421e869d0ae644d49d64efd8b8a0012779c5b904be1c2c156866d1de31b7429585628ab318dc2ac4eeba7aa44f45d4811921913b9e2e686f3202a41fc9d686491d913b3618d95489cef0c5c73b839e9d9753e45d74e7792a20da22a7c70b23d20c3c15690c9260a0db450f825f0a9e0d9448a815c9ccb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53e4855807719e11a263488aa68b07153c33b83dd006a160c6188689187e0c5c33b83dd006a42ec55c83a71326485c6254689806a0f7433b86888b0700d433b820907ba294c33b83dd006a53e42c1482fa49240541d392588feb46bc14146c3a35e1a5c5384689a35e1a5c613435d95523424a7c86888413153c33b80350f0a0824697835d1a12271c141c69719b9082601a854f0f0a0de433b82091a3a0a0c67c92250bca530469b42838cee34748f48ba32026218c40786ef062e237476d94571a6e0464666927f01dd08262a780350f0a0de404287f50dd204d4a459219031e10942a182090d860a0a3fac677006a1e9c18b867720262ae412d83a71326485c67847a78d2234b23c2c31706f2021471d82ad24ba0ccc84a845502e64e5c9294689976a4acc34c8b388b071a645ae92b315b1153e01a86770cfa0f7460b8c971952153c53081d9217621ac4368317106e1f849418c8d241e53922a7c31706f200d433b867d192e42ec2a78c8315720e9ca7292171919153e92e83a721c216f42e1931519190ac60d482b087770eec89344d9a4c617c21eed275224e0bfc39e86bf055a0dcc17f873d11fe0f72255c53d0b19117e651867b1ac90f7e91b8d34877f48dc90e42f18e7a1a7435486ab0e720bc406a83a72a510e0e39e82ad05e2345c06a436b877e0cca1b2c6e90a7e1b8a199c5190a4e0352172c3fd20c508d69c08cd682f70a3415541738782035206bcc4f15e23122067c5b91de1020629e8f0f0ac901f65628562809b1cec15680ce806b1c2c156825f00fa2454172803506e60bfc1b5878504fa40ec02685ff04860d94312885d18fe3c0493b9192806b01f4172825f0c8e0ab40408035046a01fc06b817b0a5607641c1869d0d520c1485d873903da21ac1d383b1075e16f43c98837062e03f4597814510ba0ccc0b988fb0bea377c6f78e2101c213621c1c07d05ca02040bd8235006a097c337845d01ae01fc29581d9055a153c47d90bb280a1aea0bdc2ad07061aa435588fb08bd035e517867d1475033e28f804ba83a072c304403580fa0b94040832104be2454385803507be1bbc03d804b02f64834337845d019e12ac8ee8c1127aa035c1ad44ab8e7648a4255417b864200d4025807d05ca020403d83df0dde097c48a870b055a1a740f685bd02f630449ea835b0dd214f4567915b0bfe22fc789858686b7303433e8c2e82f71aac354873b138a4774255916d060224a2025c08107be1c2c12f807d0102012c906866f019e117480e817b055a23ec35d85030ab20d6c60845598dde170c834435b8a521b741ad45298e4e1ae203dca510cfa292a025c08102f601f485d8861202a1a740f68af10b7a30442a286a904be2454355870b055a161c47d80d50ab217fc1a6807a806b00d4025838384be01f4337845d0e760ab447d86b8809700d403e82e50102097c48a82ad0d3a1aa4355804b03da16f41c1845f8e760ab406a85290d7d0e0e39d86b31185012e354873b055a048447d916d00960d7e567843522b5012ea7c84e8806b01f4040870b04be012c906866f08be033c06b8034819f16f42bf8382806b01f412f866f08ba407436886dd122a1c2c156858702b223ec01a83a706a2278c3fa827c806b0ab403e825f0cde117480e86dd05ca23ec35d85030e16161c0ac878f06be00d40a290bb10da1f8443190d30c8e0ce47e180cf0b063da47ca90e10e7242ac1e582c303f6039427581c520ae1e9c34c89d68b0742ec43587930dde0ebc2c1914f02de05cc08e847b118a31d458e8c66819f42ec43687e110d620dc43190d3019e3da47ca90e10e720f2c16181fb01ca13ac0e290570f4e1a6445740cf8b0617d4067867d1531160e0e983c71f421cb47d2445f80fa097c025866f08ba483417280810e1620bc09094f903b213a406b857f06d20e9c34493610bcd035e12f866f08ba407436e870b055a161c0ac88fb0f1e0d7c09f9272809701f412f82ad0d3a1aa4355804b0e7207b485d83a707620ebc43190d308be2cbc06a88fb10ba035c2de86a9122a191c19985590962160a42ec6dd0afa54ea2c1cddf1c4207ec048885c8ab3151499d91db0e4a1ca435f85a10a46519a22fc07d0d3a07b42de825f122a0ab437085ff00f60d349a1404b8d52020403e82e504be0ab409094f909d21ba429e804b0ab2476c88f8583165e056422f88928b0720bc09081d9074e1a2408c870e8ab31aa412f8915055a17fc88f845f855a2ecca7088fb20b5012e03e808105ca0484a7c84e9009614f437483338e16476c2c1431b80ae159a025c07d01020b9409094f909d214f412f89150e160ab436f831b063217fc2dc86e9055a0ccc1af856700ae012c13f435f80b6416a199c2f7286e524203dc6ab0d520ab406a88fb00f640ea040c07d04be0ab422c92e901021aac4b580d485cb097c0ab8379298501fe5a78b5a80fb01fc172835f066608d4182807d0e76097c2ac870b0d3a1ce41d38e76866701fc03e835f0666117c28d93f686670b941af8333060a2ab467242e580fe0d7c17283df00fa097c51f825f0b7a07b434e866f09f6117a51fd0bb10c228fc3858a65241a19b43378aff0dba41248618c1094cb1cec15686a90d56230c499c52901a915662ac845e85cb01fc03e873b05ca1aa42acc51b0d6d0b9603f807d0b6a0d7c39d82ad08be) (ReplayFast.packedGroup 6 0xc043be80d4871f13fc301431b803210bc18d838e82ab055466c869b16690c6eaa386e7055a18fc36e86d706350556349869502a90dae00282ad07a253a4440801906d6108c220812d0ac90dae1e88005055a2204017801929d20f641b580ef278e0bdc11985390a9e122c35f86bb0e4e1a7440a819b2a660e9c08c810905ee08cc29c93c707fa0f745c3871710c62184436880f202a1f84398855d150230dc8558cfc8a9f0ab413f8285069e205229cc08506f20a121eec2f7278e4f1478486bb22be13f427f93f286d70ab41b982ff21ba0dac84143d987a200141568881003253a41ec88f90dce4cf4385861d2a4e462463f83fd124a1a74818852d07ba278226cc4232915119e23386b688432a0c7de42638e161aac131866c87bb42ec0f6886324222a121ecc2ad11f21084a078995231a147436b888121f6125c246827704d6553c27a43d1aaaa00121e6c69300890ec6a3880fc875f1cf41d383d128821ce21c7c2ad0c8a190421788a486bb00cc452832f883618fa187d20b055a07f6ab382cb11fe0f620e5c61f021900d6291851701a900160028909006a072c0028ae12921072e0268004813b49ac0e58602806b02740fe830f0cf6328c63a8c81006a4acc57140358cf600d41ee820916d6404c430886d1dce1f84645930902321b0a187c1fd006a0f7404e8209000a359464e8cff1a4a404c4318861101e4054a1a82df19a107f604e830f0cf6001402681fc861f1c3401a809d000a0ab46b28cff0dde0d74375836d061e47a4982832f153e17f47758d3f26b247721aecba929f24c2454f811906f2055c0f2818c85bf1bbc39d941f22da147c34e82dd0e5e2b9c8a7420998ae19ec60a409d8cfa00d433b8005009a1a5c635407d8d26334203bc6951ac101b634b869119b100161568077041219ec002806d1aaa325403e8d1b2026218477388cb1a6901b600282090de219ec03b83dd055a01b46518c5d013a2a940ec871710d620dc4a48baf0ffa0e9c03e8d2b12c6264c6a2409d80ee01b40028379213e34ac91285e524d23512036c00504121bc433d8077055a01b416f835d0de21c5c435886d106e1f8404e81d921560e9c4c984d8813b0274543435d8ad601f44ee871703b221ac43688370fc24a0c8558e5519150b7e00282090cf601dc1ee82ad182a01f41ee8c3d173a20a41d3886113263b9c624407d8dd21c3403e406d800a427c1bc807700d902762e286f10672404c55c8c7910c224bc1d383af07621a8c324907f1dce264c40b8579138614e487f406da44a17949318fbc800b0824378807705be00146aa8d1b2026218480a8ee71a6a264c1d387310d3e3542002c2df00ee01b40028d05013a34ac8098baf10c6432440792a2800b01b403b82df04120e3c0028a7b1dfa339a002c3dd00ee082416f806d071e1bc42c183cd0b8a0d740028a3a879b2a1c5c781d906da4acc47e8f3a871f0f745288c2f187a24fc5ad835d86da0f32036c07705be0824378867b07ba0ce40b2837900da328c62e8d051a56021429791e9175e1c5c984886110da046408f907f0fc21b0c2f28d450b7e0e3c4978575208a3962036c07705be08242a7806d19ce404c55c8861074e3b9c344406d862e0de410486f10cf601dc8f4806d16d62e3c042835d074e0e7c4c98195071e2e62036c31706f21bc498487170232047c435886d106e1f8436185e524c6136487081ed20d2508464589c303a6075c1d786a30a0645c4042806c8d871da44c9454f862e0de4378867b07ba30546178c3d010a0d741d3839f132606541c78c48879b14bc2e286f1276604641e6929510f6203471a907f26ed0d762e2852f15da495c7f88119028a4e7a16fc2090cf601dc01a82df192a1e1454c835d0a9e2e821aed4f919ed0b7e16f807706ba2a9468294f90a9e2eba1aec35d05be0824378807707ba160c2a78a3b03b253fc2de85c324922e622c1c3170e2e21ac43688370fc2160c53d81d921564a0c1d38689932633ba2c1d4f926120464387801f15210d7616f82090de201dc1ee8c5d185e0d745ad854fa56603ba1aeca5127aa1c5c6248861105e264a16fc317041219ec03b803506f21e1492e8ca3074e43842de85c316990ac651386951541082603b80351aca353c1ee8c57041234942e282b1000a2a7a158c37915720e9c71c4209841201dc01a8d651a9e427c54f83dd006a315c0ec90bb10d621b441b87e121564a0c1d389931a7d082603b80351aca353c1ee8cff04122ea41b693b32566046459691e918ae1bbc4f482a9153e076485d923f229e53fc34d886b0bea0b8416f85c90b8e411c3b74209a9f22a7c1bc8e39074e2ae48708d250b7a170c9248d3e80ef00d41ee8677041201dc1ae8d5918c22aa40ec854f0fea2e1c697871710d620dc4b188cb1a8d01f629e82550b72496c8e5807d025a105438f805701de4b8497182b080ef19dc01a80770d22355a03bc2090a9e19dc01a858300ee1a240ec90bb10d620dc94186c30be216f42e288831a251b0e34491af03b242ec4358837250621b43f090ab074e1a5c4c98cc28d131b0c544831720262ae41d38993242e2a4a03bc31710ba1a240ec90bb10d621b441b87e1250601dc37794ff0d32171458892b31721217618b868903b242ec435886d106e1f8494180770dde53fc2de869924922e6c9598b1a80ef)) (q (ReplayFast.packedGroup 6 0xc3c17b86e90b721cac15680af08764cbc111871f08320b7c26a86af03d90c3e2dc82ad2a4a0c6caa3871e845b08b422042f185e2020402694d1060b0c1456f869315c90c1634a869b18d90bc6040838683ab08dc19b408183aa020439d82ad05ee1ae435f86a90d5624ca040c1d523120754040822f01020134188921a83431ba44c440d7a6be09fa040c1df0cfa0754026800501022bd438b886310c2434c80a81a104260bc4a238119060a1a7417393ad01ae16f423042e7a6ae301206bc739275a035c1d682e6860b088c156823108820bdc294856285e300145a48b5b060a14ac58f836085bf10646b882df09a506860ea800503be0bdc02687110566068409442e7a4c62fd216fc5e501f9068617b82ab051a0acc0d085412431068615680a90e3d02060ea81df009a0b7c111823103da02040ea82310446013429e870905ee00143888393034200bc22d8fe4834314f438486e9055a17dc32f91db161a2cf40d086b1223e12aa040c2ad0102116c48a826904d63ed423a8e5683db0b7c11882230a7a0bdc0028711055a188c29486bb123217dc0f6839305ce10d42b3810b25190b9e3b782ad00690b7e17b80050e220acc84f812987264d7c1424081825202020f6c12924b5077e98c804c83ab55540ef867d03a9077e02694452921048638b8863101e434c30e863f27960ff41098ee2821f1eec3e3906480f71a54022404daaaa0132028c3ad202e01ec870404d800a014457a804d03da043c6518bc7061e30541738716821f07b40268051000a077c0878bdb09d2339c1ad82f7075a405c55c869d259233da087c051009a07b4002810f1a56301417b901110c6203ca1a8cd705be2ba409042df8f6e24f4182410f80a201340f681df05be0a4c0028af505ee1c5c431886110d6203c80a810f103a50d41789017252e1a7435c873b1aa2275c4e9807a85e3313c12d8c24821f30f44d489ad021e349a16fc00517ca0bdc809886310d6203c40e943517ea2f4c12dc73b22d9077e187873d0f16077c09041ed8cfa0134028800503da246c12d84e918e2303417b83ad202e2ae434e92c918e5096e33e89d100a2096c33e93ba83db19f4026805103da449433e830f190e32b4502852f0c1e499c5b741ed8cfa00141878bca809b1da45718769009a0756178901901de1cec2da8e45075a43842de8a14809b0134106837f11f9013600280510e2207540f6839305be03bc7d8804d08610b7e23d846d08ee395c7da8fbb01ee512c04341ed8ed20754028800515ea188480c871710c24054431880f01de07940f6836106962d6ca1a929713822de20f6c0ef29fa04648f5873b055a524428f8607014b029422141d5855a0bfc39e80ef0d12302484383bd0abd04860028d2b09d20c1409091c51809043e80b929700f71a840f6405185be01ec37581d50e120014156822f05ee0acc9af827f04b20c448818051021e19849fd42e7875a218443690e1202a1f842de90170d3a23545c982dd2592325216fc1d5127a01ea0f6d01110da1f8480b84eb257e23540e290fc80f707b403d84e9060a048416f800500fe301216fc0050cfa2f2c03fc6f5060e4c6a03dc1ed03aa01ec16f82e72176218c86988610f8e29ec5c2830f00fe0d6a173c2df21760bdc4358837061e0b9c51d8b5b202e1a7435c86bb0e76140c91e852a85cf42ec43687e110c21f1c80a886321a60a4c2b58785252e417417342df800a0bdc37787090e220ab45a48a4517b604749ea944717de084c2a282ab05660a2c9af828504fe0e4c1d7956705961fcc354866701e246f42ab858c80f707b40ea867d2176218c43090d30f8e0b7c03d834b14b60c3c606807fa12e41340b392be80f7001433e90bb05be218480a871105ee0a4c187839300f6405c94b84eb0b7a03f47c88fb9257e039415d8091038a4424348896080f701ec03f811d0bf907b60ea81ed060a1ede00289d5180a0bdca588213087608d23c5c2ad13390b7e33e8005123507b60f681d5061e0b7c85d886d0fc221843e3901510c6434c0b282930ad61e2c94b82e7a02e13ac95f88d5038a039415d82e70f6e1e243f18903120244223f1d0972a1641323c5c1d505ee07b418782df00fe1e1662c94b104261df621d945885bf00145de8b4917b6300485d886310c2434c80a869326122f4c08c806705be02bc1098bf5285a48ca0f6c1d50526191c002867d061e42ec430886d202a1f8448d81ed202e4a5c27592bf11aa039415d82e70f661f8c353c6910d4d07b633e80052176218c377835b00fe3064183860f10b214b42988c1124922c0c83085bd026207b44d183b0861f0ab4ab382cb061e0bec39e86ab075e22141ed41d5957a07523b7c0c704ba2c32178c0050c41075617883052032001433e81d48ed319f41a446498d5249d2178c7690c8e0d245b582f10c911da6323867d05e2529c324c0050dde188418391231c8a192495f83ad02ce4bea344c1eb01dd0bc615682f124e9192685d88610f8e405443190d30ad60c1ca5883271c8a509c94b904d20ca073ca85878b26c518865658695180117f618394c688bb1aa422e866e8b075514aa394e90e3d153e37393490c42215a246c5b5268d0f76305940c87b31a7c39c43d1846e287a1b5d05f09190016002836b07a245e4292891f055a1cec8a883d90e7636cc27f8c6287b3) (ReplayFast.packedGroup 6 0xf7a1e9c6dd07a504ae0958073a00a01ca066c51f2071032606480cc88a303ec8e3444d805e2eaa197c61f065d10e60468e7e86b30d6476744218a824662209c06522d50fee0838536800f11d400343f9807a34e21f1c31f24010f7e00d88e887b303948a543d387f219921dfc0fb07c50ebeaa086b0874b1c145db43a1a65a23c2066c0cd11390e1660083838d322b32198c71105eb0e4c0118fbe837f04640ba418d804633ec5ef8a7f03b219aa095d0050dd90136198893d0099041605382f480d702b402c943e809b0cc41179103140a0c4478592b30dd6191c0119327025622ec026871d070611a40c6806b08a6297c57082f7056617940d481af20023c747f58f2b037e1134082879687070cc4959822f22061bac7858311264e04ac45d804d0e3a28140118f1d05ee1c6c1598a5f0bca4d7c0d790011cea3d340b58a82809b2d0402688be839b08bc0e64331a63a0cc2025c51f2626012a198c0ef0e765244a0f931322da1aa447d431b8292272c848430f99d2052453f4151870a1c1c0a84259889e418c5c5418d84b20632120c3fd074904562d7938524fa074c05485f10b7a0452116c38524d90546198802d02a101ce0a080730aca090411642118d3e405a0c6c28d042104be17989b8813b108c9e34083954a29141d68a50809b0a344a64023809a0ab404e8083031a16e40a08023084a1054117812e85cf108c322418d81064c6404e82f7031a020c02680050e220ab422c82e708b5082615b88c4831b020c0268051013a0bdc10486bb0d5201341658ae10106001422c830f060a0ab4111818d0e3e11043c78453082a0fec56184ac861f0134041809d08b20bdc15682ab051a0b6e16d871e85cf088c22081c9025a246416dc415016108260419319013a020c004809d009a14642938208850f147467682f7266a1aec74991808107020c026809d0a3a4a94209800505960ab417b843b031a2462041c09d050e0b2c041800505ee08bc35d82b310ee1d0c0d49102850f013428c85270a4a020c04e8f03055a176412e426ba4c60f7a12ed24507a603520c6c02f0032066c4874083813a0134002871108b207b40c685270106494c21c939683db0bdc8c48233278e513c22d900b0596122c13f418d813a11640268ae105ee001438882ad031a0b2c35d869d03da116c109826b000a23cc12e871684d704540cf84ff10ee46041d0425d90c2405412e826b008a4ffc80b8b5b0cee2d72135c861202a44b412ec00506360c3c5788bf10cee2fba0f6c09d05ee063435d82ad26ba1aa406a418d813a013417b82ad0a320634ab381ed0eae46043f983a1034a0aba0f6c1ed031b063404e8711000a013417b825d08b6088c109851908b22b8415680d5051609ac81a85af20c2215c0cf87d1063e11444d7929b210109ae00288f30e2e218c8698503009a0ab42f3826b074e0b6c143804505ce19dc5d18bb50b862e6a173cbaf07b22ea2143c3af000a23cc38b88610f8e405443190d305ce1ce490e8559061e313c1438d4e84d720541ce854708a23d120c6c09d009a14640c6845915c20ab42f48114831b013404e8ae104ba001403b871710c6434c38882f708b6084c28182ad031a0e9c13582dba0d243848a6830e84d7001403b871710c6434c92883af05ce1ce493183be831b0bdc28c80d505160abc2f4838307420e740b181a9035a069436a872b0d5e0b6c134826b031a3ab4210445b838e402c155425d809a146404e820985ee001438882ad01aa1aac12e828b041248340e384530746066c48c445981524cba21cc495092e114c21c43af8cee01b21c1c02f0032223414580d486d7245c11e8315024e0cd21b0c23b026e440a03bc6f100ed0d6e18a90c1046e1fc218ac6df06260c542f9863e813b013415680ef0a4a1cec2da809c869714c4987430f800a0c3a19bd3ab135e124a18dc005180a19dc603430f97ee19dc5fa4287875a509c34f864b050e0112182c5b9213e1c2422c853d27f6496a178d4b116b10b7e373924084130ab433786bb04ba0cca0f6c6490705055602894908103020456586911599020634a86991801014628e841f1faa4a3c1b5404d80a21bac02680812a5904f63f886410dbe4302040c00500fb3c0c11782f720160acc13f827d070a4d7a03bc6f30dea2f9a028c07700a2013403e955505c61c442dc82f70dd2490400282ad015e10ec99a932f0446402c09e871f005e106431992a50726148c586407d80ee0c1403e950900a101f61c3807780a20134156867d0cf601dc2c18ba880ef19ec33e804d00ee55546b0867b0cfa0014aaa8bff0dea1c5c43190d300fa19ec33e800517fe0bdca36843a80ef014403b804d0cf65514a7482ad08820554a18805080ef19ec33e804d00ed014616f808100a2013439d871b05ee1b5477a86b90a364e1a028d5550526013400282f703da0bc433b8c9f12b225545e3845f00a20822178cca50d22327216fc0810cf619f4026830f05be0bc45d4430f8cf619f467f82f185ee08cc21d82b3015210ca16fd5550cf619f4026800517fe358437a871710c6434c98493570d260464109806719a107b6ab382cb0e7a4e5c279930123024cd2040c08103bf03bc2da873b24560e1a040c04d2aaa19ec33e807780ee2cb2026c04d05e2002402686e90e36020402682f1061e0b8c02682f103be))) (q (q (ReplayFast.packedGroup 6 0xc1c37a92ff12ca51f4a3c8cbb0a5e04543a78cc10d1640220a5c3ab02960d120eac009121203bc4848c8908b248642a180a50881060e94a83fd0232060c321413b860e04ea0e6c3ef046e24720c8c23d06c2440c08c81270aba0ff41d041838dbe221a0bdd32d06d502a628e924e814b00c417b891902f501ce00480a503aa01cc00480a5004602a4aaa413b901e14bc83183dd10b102a605486f505921c5408c886321a6203c84b821081530754aaa86f509b20b240e68b52814b002403981e5004602a409d82c90dea1c4c431880f0306181c989851f0e7616d405281bc8307154434882e48277046409986f500461c5443190d3032102a603980090046087c0c1822d015204ec1038c2e82774bc409d422d83ca08b20c1c023001201cc37a821f059202a4389886321a624240c140a983ca4a7416881e50b6a06f4054929d24324d1431542d185a230ba164c5b503ca4edc95481b6843f1bd408c813502664ebc5a9407380e6555416440738592008c37a80730e262184004821f185a30ec29786931846503c628861529a62d640998312843f0b2401186f500e61c4c435883710c6203c00482f1043e0c3c077431385ea03ba187d165245e4a72178c2c900461bd4039871310c6203c004821f28fe1a4c0c68c1f125a245c297844d02420bd4928878082431bd4183812105e10c160ea800885eb4cb411e9243110e1b7c18985f30c850bc632b8c2685930b2484742e5985e30f460a943518490b4634b8c1c8593008c03994730d2230bc61e852f2782520210fc11902664f445a98211a52a2d52039c009042204d4164821f08522414039821305e10b2601186f50e2621ac41b8863104204d410f8429120a28040398069042614b4a588b5716aa16fc483421f8d260634496807c8423423c01186f50e2621ac41b8009026a51cc3488c5d01de4a7493f81d3250631220e6c119275d06fe348902883231a4484b8b5a827b1a4451d412ba8c63402094c44d033e1f9203ec5b92aaa0b9c48b84232a4a08fc0014077aaaa245c0cd831f25190136952878319d900261988ab500120cc40268077046e190436f92f509d101de0048081009b0bd40048331009a008c117807d05ee0acc21d8adb10c24054431880f0622297c881811903520e7c1d38077261a2fbc34b8bd080ef2f645ee8be123c22f5a004c009157a002401186f502561c4c43190d300ee011484b81191cce04a4a4a953505c904a6514905d160d002609482f700461bd4095871310d620dc431880f0e22064419886eb045e10ec004871b027a440c52f8119261a2b2209eca7f19f6343452f81d9250633ca094c12b14aa01dc01186f50e26218c388813d009a0114183812929f230ca094c3050ea204a209ec12b0e22064462c82f718be04f4117843b28bd04f63888045027a0c1c1099114831b1a54a5d412b831a04ac8088863101e0cc411b90330c820ff436f8969066904ae0c6871103220cc40959555059247d20c8c23323120a1c09e418d83220634026869104a61a5459682111665063601186f50e26218c8698191031a1a4434a949f20ba289a0c8c331045e0134348819105ee10ec3498cd7042233420c8c18d0d22064411782f70ef9064601186f50e26218c8698a5120ba2d6a09ec39305ee116c09e418d86620bd402693ef0d2233fc1088d04830730bc568949516a504a617b8129056504f617b848a80ef087c1988077027a555411b8923062904f61988077043e300434b8bd5039a0e0a03bc0772aaa087c09e8183162601dc19882c90d3632fa09ec33100ee08dc10f82f5027a26941fe8644827b08dc4cd813c83070cc403b804d00fb12ac03e4077843e01dc16880230a3652da03bc331045e013403b821f05ea008c3898863101e060c0c681bf190a349c20381910ab906fe17a821f066201340c1818d004601dc3898863101e148c53193db1541063601180770e26218483f87c710d221046808a7f19d231dc683830f088a526418d85790e5a34320c1c2f5043e0cc4026822f004601dc3898183031a008c03b871310d61e4c431822f05ee3c0c570900b04fe3dd403781611e3a0cf419f8fcf06b60e545458d1f066a07640df435b8a5e052442c8aa70c1a2a820c6c22f19d2440c08c8ae10319060e430907f10c6203c03b8c331c92310429785750b7a440c0c18119261a3132172cd0120ba2a82143d32d0279087e10f8abd0661087e198804d00fa008c1ad8331009a087c1438081059308dc8c6428786b60a1c3498bce850f008c1ad8331009a0a1c10f80770e26218c40782e50101087e1908293045e0bdc781900b1eba3dd47d181f3056e09343d487550d22087a143c331009a0d6c17a82c9050e2b1a164c69317990996164826486b70cc4375835b092e12ac11b9033084e1fc455a88cd1ece4c9224bc04d0dd6125c143952c892f125c1adc2f50662148c8088863101e0d6c172901110c6203c348929502321a54881822f144d0d6e44f835b21dd0c5618a84e885cb0b9481945298d2a2862291c0230a3705240b08f1c89d343043f844aba65a490c48b44978d223f1a17ac7110e7e0bd224ac5b90c86557c58b861f027e394a095c2370255122e15582b320162302230c69325e5117e34d8acc839718740e542bf828222c20c1d32303050a2615f828888a71be476443df8052) (ReplayFast.packedGroup 6 0x1f44918bd50d2e300434d8077159901f6095800900e601f452e81be80fb01cc004807d022a03440938695117a0732068c0730102034408a807d00e6002401187190d222fd45ed832102a202bc25b8eb4822b0454095c07d042a002208ac11500fa01cc011871910c621b486987e10d2202045de8bf516922f6c9e093090d9604644b38324822b01f4a8480d180fa01cc00480230d2202045fa80d1213e2f92068c71910d620dc05781350bf630140e9927080fb0024039807d01a208b423040d18e2211840f6955480fb06fc039c07d004a01cc077407d80e607a4a48407380e61bd4004802301a21c54431886d21a61f84120807d12ca4a7402281d303c207944a78e3d045208ec1d385bb015e06eca9b819b04ba145c026407d801201cc06886f500461c5443190d3048221b43f08861202a20840b2807d24de17ac0ca811512fa25ec0cf8cc50256427c6598ce10a620eb4a139297203e174446a83cb01ca0aec87b412b80e60454004807d01a21bd4011871510c6434c120926f032a067c6628cbf0f46338208ac6f500461c54431800900fa01cc869824124de203c10f86971212426c0cf812b05c6219c6a0407d822a002403e909f00e6008c388893d008a3b6410993cb032d0456004807d213e01cc37a80230e2a218c8698241026232cc09b8045199e427c659897f0dea008c38a886321a609044358837022a2b244f58ce0826f333c4bf8cd30dea008c38a886b106e0c1c1d490e302f504c6039943b001201f403986f500461c5443190d30482427c0958131008a1a5c7d6886b106e045456489eb1ad104c634b89f113e63eb437a80230e2a21ac41b88631042434c76c90970236047c08a8ac90a62438c93383ff097612e40fb87490bea47e43cd87d480fb04c403e86f500461c54431880f00e6002409b8d1f030604ec02241378dea008c38a886321a609044358837101e06440228ed90426063409b8d15136e045209bc52f026e418a129c5af033e22220c8c6f500461c54431880f0321090608c813315ed05ee08a8ac880fb1bd406880230e2a218480a8073026201f467d8ce9163e343203ecc8900f904c637a80d100461c54430901500e604c46678ce1163e32fa098c6972702349c58f8d5081a301cc004824100e60024068909f18661bd40118c530e2605ec61480af246614c40988c4c82f701cc38880090d2e3164aaa817b03d90346039800918820344120c1e5043e316434b86091851034603986f50012008c6298713048230a405780d1096e30ca068c135057e019c0688044848301cc0118c53128a2504004816518ca1bd4389886b106e218480a85c5225638d4a1585f1076a0ecc468850921d1063629890e3026f499c1fe91de82434c342278119048101ce0048121042a0024090807314ba03ba039c121026e008c03980090dea1c5443687e110c6434c4b2869102a3297484f80af0b7604c40a886eb02663d4c7a88f0b06c2440c114804d0a2e46e412e85d9266905465c28ba127d22e6209bc137060a063209bc2c904a5049e99682d1026e049c1d0841b02a10b4611e833505a21b7c4a542d1847a4cb419a836f0dbe4f5a164c009127a0632108c53d03e904c62a28b03026241820c6c00902420854129812100120854011800900e6048484f8a5d031a1a446278c4927d230ba0c6c2590dea479c2e5843b04261c5443190d30d224d5c5ad4121831a0484004909b2aaa5242090c2110242008c0c682c90011096604b809304b10b2639d86f50e2a218480a81e50b6a18142de929729bd096686782ae842355540c6909b001106360778009127a0024039818d213e1c440f68210832f08cc10882f708b506360048073213e0634808886321a6008ca3e86930d2251e45bc83071db2425c021811902361a444b9897512ee4044435883710c6208443086f5022a3304298874f0c32186c345874723f21e648548196831b0634090d47300120484116c13305ea5552090c023001201cc84f9473045a1a4c60e8b51184214c409040a3a5fe172c05180d4845b11342d787ab03ab245caaa4073845a01cc1f681d4830708f40c1422d801201cc49e80ee8307060c83141d583aa0c1403941d5a922002449e807383aa01cc004821fa13655520eac0730012075410ac0a92aa9075603981d52aa90846119821e83ab01cc10881d5042a1bd4011871510d620dc431880f0d26478c5bb8b7111ea2dcc5ba929504b2245c4b1811907fa074c1f18644842b1134aaa869323c623d448b421180e607540118ed9042608442d786950d260854077821f88b210ca10ac2130e221904305926703da0852108c07303aa008c76c821320e65554320860b24ce084434a8693043e085610a8aee843f1c440f64211889a190432286dd25d617ca0eac0730fda0022039c21103aa1bd4011871510c6203c00480730d222e3ca4f8b8521362daca1a8b7905ee2ee2039c69504221bd403980230e2a218c869869110da1f8443090150e76087c28f8965178a2cca10fc6930012084437a807300461c5443190d3212e046434881e503aa218480a882128fa32ec937852f032a499c342868b270a509c2cc42118d220754011821117422e3c5c2852f0d26527c9e08b7884231a440ea86f500e6008c38a886d0fc221ac41b88631042434c4308ed9042603bc34990970232)) (q (ReplayFast.packedGroup 6 0x63a274c3170e99136694e8b270875134e14582ae898f35b434986950d22336c59b95531ac513062e2886f1c6912e60c6804481ab13c406a44b78d2e28c225ac0df134d12ae2c785e483cf1e740f380d4892f549c00444958292424422487cb0b7a1f74812860488b716d48ee85dd08b6180a248c6fb068647fc8564487860e0eb4505442d83b242da20fd0d3101e107a212c2f3046610b220fc3270d9649921f0d3bb2aaa32021c6c38d02550e1627c88fa84d7139c0034251896a25bc1f0877a821706f40dc810b128507d601180cf871e1c2c067818d0c5604643488045070a2002067c41f071e097c0fa80cf0cda54ec27e826307d209ac4a38425090e1c7c12885b90dd2470413f822301dd09ae31486e9071e033c12f953b04d60fa4456441f83ea27d2067c18d0c52033c7e992ff292109ae22c949083eb0e3c0fa9319019e4c4c64441f583ea107c20c950701d907d6374825f03ea1b8429f89471faa265c33a4191832209ac695446788ce1242245d531225d11862e2852f1c6a184443c887d101e20dc9d0929488bf41242328b230999001e07082b7000d0646135819088b71304395402f803200ba08bd18d022d113e2d7882c885f001480d442d8876091a214c73d20d90d76a74842d06b9109e34f8044824b00d4268405b8c7e190402d8124859f090c4a982ce883b328c2e18c8a882f00d426a43ff8f0613421fdd2db22850fbe9528ced07fa12649fa415d802a41e40ae43eda6aa12ba16dc3dd05b50f8e2dc813f272615921eec13f21310f4e29786fd0d990f46824876309a50ea62d583a8875700a401943a98a7e20b21d0d1b909a100ae27f86ba802f005c01584372aa10c66016831904ae539a1c7c17b0011000e1118231000624621c2c6391fbd05ee0c6802302f50dae04f871e82f705ec39e85bb1c561caa1b1c1090fc905ee98c873d29720dac89c886302f60d8a1b5c69129d50d8e407836b23390a1e3e490d30c6a4d5a12ec62904b902961bc8362805300a4052423d847a0a1a1c1c4f907a5027e2a0809e86ff22cc94841c7831a071a1b7c06107f504a62d7812886d71a4434b933114e64ec4659433595e2526c2ac417b833e2d7c90185bd0daa26c443a415182a205ea173c0950132169211dc23b0d32543a123d3cb022f20c41b79555022e108c6448494822f0dbcaaa824725fe245c226907310620cd4011871910c6203c32283fd0c821b7c36e92ff122e0dac0cd83a70782028c1998117236a0bdc35f86bb0e4e1a7488f81b7203604642ae92dd19f9091eaaa82e70c8a0dbcaaa842707fa008c32090730dbe1b5c12386e7089a16bc7b5830e848f091c38c436f8b6a5554292873b0d6e0e3c6d94077885e107403b436d8bd2547427f86bc86d7109c20b881486c316bc16f435b89e6460219ed10b1e510cd64188008831f211c8db416382c6063a198d3870b961aea18dc6e72692187c2a74315839e2afa189cd291a86359c5598cd4862343ac17a430f914a2492182c0290056189a17ad04b23b108be2dd91ee831b0634862822e85e300d435d42e583fe40fa0c6c18d045e4acc1e88b3a85a320642bb41cda0ee27b20c5c1cd03150b263d090eb0c4d0a167428e9f1c663a2473e93791d4d06360c68005050a3efa0c6c18d00110a160c6836d0011099669e8c46845f063455e822f05ee0acc881831103524a3212ed47528b50906a3a8d6684772c6466042378a3a107c426414d83b20532116ccab18de126c6484229a59e119435b421fa6a6476a10ac0d3078508363488d4883fb00ec4bc41e98df61cc444a887a839b07340f48d0283ef0a14132828083db4c4495c41e98806101c66a41cd880a101c65a41bf80122cea0cbc695155506468a08d44831b04dc846818d045e08dca48418d86fe413a09ccce31abe04e42df8d32830747542c4417b99ee100c6654151880a101c657402f805e10da09dc407214904ce099813b08ee11e473a413b9cde11ec7fe41378e7a475c2da85bb0e7a083417f81e7260104d67e791f7257904ae095920a82673f7c7ed847d1cc504c602c843682574bf40fe4127898e10c208aca03169646cc64d40d79a52350c2e68d6a81a31be49f140a9a6da41c203ec5af245501de45285ff25ad01ce37994da80bb0bdc12f80d705650026004805d043e01dc02e85b500120794039807d070a02bc28f8607019a06e44858cec80bb01cc03e8bf9022a049c5ea805d1792555403e80730012427c5ef8023180204ac2038133181644e4431883b101e1a6494f8acd0d8e019c109863a80bb01f4039812717aa0024054807d00e6049c5ea851d17f2002408a909f17be008c600812b0266302c89c88631076034405792a500ce48cc1fe821300b904ae039807d0012427c5ef8023008a0e1498493c10232212436594f300cd049e039807d0d2e3004aaa807300fa002434b8c01024e04cc17a845e824f01cc03e869718021c440f6845e822b01f40398be90de6008c5fc871310d604545e4812717be2074605412780fa01cc5f4811517922fe40048135024e2f540958acd0d325424600412b8de6008c94e8c0b03a6419a093c6f300461c4c435883729ee1714605411580e601f4004811517be13644e38b14822b1bcc039807d00461c4c431880f0012418c1fe80770a3a4a94068cacd0d3202a4600407780e6) (q (ReplayFast.packedGroup 6 0x17648494bd00ba329c211818d213e009c29e81c9023200245d68c5b1546300c6a984871ad50176a5e91af04ba009c0044059806617dc57c402780ee0164013818d04463f4c16d402780b201dc29e85b906461ba438683172096009c18892d7060a02c2013c05904621ba438680590a7a412c02e80c3004e0daa061c05d0b6e0c5c37481a11eda46e4981405d8a7a0c5c37492ad0e1a016484f807706be10d42dc8567025a015c97e80c280b3427c03b83170e1a14f4374805d00b20c14371405980b2329c29e83dd082a399c09683aa80bb016429e86e916f64bfc16d405980ba043429e86e90e1a01642108077062e4b5c31392e32699043602c853d0aca01dc18b870d0dd20b2496b405983060c5c96b80770396016418b92d70306189408641cb80ba189a0c1c31700b21c34374818280b34bfc03b83170e1a14f43748159194e0164875843500664b8c19d407784664bfc0e5815900ee19120e5c31725ae02740e544cf800a1c62130cda70e55057e130815f0dc5132e27d8854896f100c9ce44a582b6044c2a444a1a1b645fa20ec73528b90ef694280fd0b5e2f0a1c9d1790a4a1c8c2908279039a243218fc18d0725019e85e811900ce084c76b407d800a1c5200fc6930d22008c2f580ef077a29bc44d95550b06245c03e8a6722720c7c00f8a6a877b17ac0778691004600d4aa98a910b8644e43c688650d0e5054a498a7b062e4c64004407d80fa113439e8f67122d0e1e5318387073b1a4402643878d2a1a4c50e955314b10dd6379871310d620dc938951b0b8a513435286a3273217ba1adc7b5212d0d2e3798b2482bf044c0af4117a796045a172c375279d00a601680288307151c0c1428daaa62ee20a5c701029507ae0a786cb29050376012804c80d7001489c404d870e013460a806b071a3282035c04d182a0bec39e8ca3193e008c89c88631042095463a828d0daa0b942de806b192a07ac06e83bd0c590b9643090151946435ca1083a729ca322a146c73d04aa31d49018a25051a322c1a58c68851b1c6c0358c94809b01341e2828d00123282146c04d178e4a1439a8ca3031a0bdc9d18b6b0d7e1a7484e821305c6132c159404d877630548628ca319421bbc002871506b6218c43083a7104240549b28195009a1cec64a8c9f19460b8c01a8c8b083a165c3438af0809b0d6c1d39365032a328c37780050e2a218c41082e3009a00d481e8c9519162df463a406b994617141f085bd24921072026c04d06b60e1a026c3a719460c5c00286ef0e2a21b43f08387073a0e7c0cd94e50b6a256c146828b193e1a4c63480af03fe0b948f984d5009a1db4250806b129d0d6e65184ff06b6325448482f717720b8a1adc5bd19462ae420e924907c10a8e15186b906b61afa245c2cb2ace13cc8af4121901e2084090444f84664dca03dc07b008a1a443498ba12aa62dda03dc07b15750b6e29e82da85db0bb426943f586e604aa173cd891c3a11bc70a413d94562b0408e8b08815302a44b140c5831a01ce5218073233a28ec01283f5018901ce521813d1462113c03982e71482467451d80252a1a260425242e794620dfc173413d808a542409e444f896612dcaaa8a3a88531cd412a43f5a33a28ec521955500e752f4039919d147610a41e6c3cd146103165198a39146a2604297844f09161cd41fa8a3b099e1cd4234852f0df2223c4458401081610245188b6d094e1a744078e350982184494a887b10fa263440d8837126e17c426d80e70a1e20243c4874710a6184c06243f5946a129c407906307fa4cf43228a3d07ea0114281869f0981122e520848b094b28f401184270f19122e520919d147628d48e8933c889f28cc51a8981147228bc40e886b089e42ec520444f903a21f471a869d228a28f49b7835d8a064522173c697147501ce0398a40800f3f3c7e48f951cb63f147b484e1000d080e3ab81730011057e1a6815e814f54543204035806a029c39d80ee820b024427083d8814f029c01a819f2a5a1b541d140a7814e128c04b810511f6096a082c03501dd02b62458290814f480c3698b02806b16b40568105245648c412c82f7006a0acc15580a7051624ac1ae4035806a16b4082872b245648c412c80ad04060a2c153851684070bdc36a8259055e0e740538a06820b00d42d6873b1ed61c940578578806b02b42ce84a50946167c04c85ad24fe276c2e5843b266a080c2d8828b0bee00cc2e08035025a042408283312306113a056c55f0b5a51a417385a10da6152c2bc80ad075515e62d68e7b0742134c01a455f831a03f22aec5e1249114a60c68b4482174d7c085446783b622d42fa443daaa614221aec0350d7901ce0228529004644e4430901510d221043778009008a22442338691147646241198247022e28f4517869f28de196403985bd087a0d7451a44678c1e185451d918914790fd635f82750c7e225c1fa8466824314c40904243a9f2341200ec031003a090a1aed3f306b915462a88b0119f64ea43499553195d154634a8cfa8a9f05e486640c7818e0b3477443d990b60f643d9454381c6470a087c307021e425a29bc023098d14ae26b88fa807f1d7c3b5803e8a4736bc395451b87fa439228bc0351cf51426119824689ff001443a430f845608fc1874105aaa64a94676802f07d6128c48c833b087604142f1418f82d2) (ReplayFast.packedGroup 6 0x163c6f381011e4a02340be803f1e65045690392d282270a4c7f18f9902263abc14d82971eae481c7c141138526443200ac09109c6139c26e84d70b7a3c6400a8fe707e63fd427a85811f763e7c71181131e920f1c7e5911d1dbe01c43ae87950faa3ca41cb86e326a200d49f341139c460a4c05686e320ea0e0c7c481a5052e3b02056c34d0226056a00ac4d71fea3eec7cf8fe71c46198c32e80ad01663f2c1e38f4902fa0052059c35106b2087a056c3f10cba388c2be91db069a12947a483c71f960e5c96c40a78c8e008c340409189ba1acc2718ff5011f135c04c88fa807f00fc038408d8f7a25441a69348805b0e440428c8f0e42058c01681f6811700941f2408981162aac348869301122a8a045c19714550226aa98a7480fb04841f78833246901ae09c8f6f098d01a608a85e520023fdc011822c801b01ac00680690d2e25f2034c69100d50036035869100d6003403483c50012008c03e869913be237c38c8863104202244cc8027006a26d2044c00d00461c644318821011a02448fc8035139101f603e8863016501f641085b3011a024401a89c9249647e4374899880d7022403e808d142601a400683c5001201ac431882113e6024401280351fde277a044c00d00d20f14004807d011a284c0358863062e20844f986e7004602240488247004a277c46c89c9033e264c226952d1e4e0d4c187407d801a008c03e884b10ca1c6203ec0ad055201f40c1800d00d20f14004870b00460244045808f0dce18749e58263062e029c1f68f871d7a0a9c90240a78c3a029c99e93cb0dce003403483c500121c2c01180890122023c18b903121d6249447b83b104023e1a03ec00d00d20f1400480ad055204fc30586c100fa218c41091c9011a02444ff8035138647e42cd89912a0e26b209fc00d00d20f1400480ad05520244047868f0d3a04fc4ff814110c601aa0a0c08d0122208401a89c323f223644c8890913ad04fe0068069078a125a056c091011e4f844ff86950d2623acaa9898680d3003409f80ad004601a40a09425124101a6006817b00d10506006813f00d627fc056c00d004601a486f800d087a068493a808b011e02b457592071d2d02b6034927521be13cca74800d0e7a10f40a08091011e0cbc25880ad1f0d068600680910116008c1238645097e441475e4141827e01a4006814100d606841b089fe83431a641b9812b11d5050609f8069001a05ec1b089210dea008c38a800c827f01a409f81410e7a0034044808d0122022c04780350b5e067c9208d8d16be1b546dc8db709ee53947fc8203054e0be20c1c69312e905064318821001a05ec39e808d0122270c8fc8255132104fe006812d887a54d2034c12d004a01a449d412d928a1a4449d80b310c6208400680090112023404880ef062e160caa98931048e47e4115823f126a0c6c2a68ac281670034011871880d31a444a2400d801a283400680b300d2238a059c00d016501a634889f92aa61a4c4c1400d801a0894034410d823a121a05dc11d0aa101a603480ee8173130c90a4069a83652b403494bd0bc901a694280690122022c05d8ebb011e3a3c21c83991d4a069c086818303423a0a034c06907120ef2034c141027e52b405d808b011e2f0c03480b91d2a12b405d808b1cf2023c27691b5042a3a440de8e8106e217b42dc85511152047403d40b9873204b40da4069817652b40a08bc30952022c09f8e790dca4dc486a84af095a01a41fb84f9236a043499b83a5036a068c1cd83ed0e060aa480580b915062a1408e818d24a1068e045808f1d323a543968e8c828302ec0a041a18122022c3968ebf09e63adc2f689710d26277a0c1c0bb0116024421c808f1d1e0e6475294ad0112179c75d92850b9604340d38e9d1d060f1c49a85c312710506048808b1d7104fe05d813f035610e209fd4ad017604b42569371095e0fdc99b8215035606e43a185b9280104b68da84ac817702ec057812d027e25d4348897c827f1a4c34b89f2825b1cd4057808d0122023c11e83bd1e460a9c412410d930e1a4c50940bb8e6a06b494440698aca01a42a084ae81733a2c76386551d6100365048a0d001a1a444fc400d804a0032059c69514190036048808d025a043450489cd2632267c8fc882710fa285c09f88b9001a26ec17289272aae0e9c0f187f301dd0036086812d14120504048808d139a4c644cf91f9104220cc411881b102214c409f88b9078a02cc00680bb0172145437c940720c64fac4b18453136604642358381122207743cf910f0f12112c429864f051d0506096810d141227342e18a16827f04b450489cd031a244409f9319133d04fe08e924c825b28242d78a0d0d220b7c4fc410d9412279206dc1d92505030e89c886b106e1714a7b886120fe546c43a82c508a60d2c94380b1887e139202cce670a7a280402e909f01620f8c0a0812d004e555498c825900b20fa47f286db251902c617b8e670282095439d80b10eb603f2058ce67035201dc1579319004e095402e8293213e1cd418f873b073204fc09680950066068c0d487bd0dd20e6c97382d51ec602c49cb8b0c8163002418f80b101b63c147a0833f0185036e00484c7063e192c79f831f15f6030e5e08a4903b22fea058c0631df63a847d48f8f1e6e3ebc0e0808b01b60adc898405da632017203bd1530565))))) (q (q (q (ReplayFast.packedGroup 6 0x9a43888629050a001c09a805508d203647278e431cda041473440558e6a1ae48a28025272e209435f84f32952422436b863f0fde08e4a74930108362052015c18d0033015424580191e964624a2782f704660a2c02d802b0661016e27880a280ab1b7c9e24019803201a43739525062e032c02d861f0dba4f1c17b8233056601541d58159268501a600c95250916462422793c7289e0bdc9e2823320161b7436b861f038e0aac1598199051601542c683c3075d00669e286df00323f7430f952508b2205200cc6df1fba01a400c81d480d301a403582552aa6187406986df1fba22940cd83a3054610cc199945c80d701a407e87270e6a01acaaa84fd0dba168424582150c3a009402b84c702723ef47f49001069e4aba035c0fd00d201ac277944280d7140428c955480d31b7c7ee861d0dae1b7407e9525091600943739387106a072c39387350b42172c35d806b078205cc178833301e203dc159863d239e01a2035c00905aa01aa0e5c61d0dbe4e1c7b241bd806a548c07e41b9aaa611340ea41b3836606b63d38d252aa606b208ad427252e13ac1d683070fc21f143ac83c907964d5c83280e5038a04520d6c1ad162106ce65e86931a5906b634a8d2c816f03a426e80b68357533c0d593bd046630ba0d5c1ab186a4ef46179553048d06ae9de8c2f1866113ca66400d801a46fa0d3c00d06e9069600683d8834700348d041a1801a19a20cbc00d0825060e00685d682f300348b84163801a46120afc00d13b1056e006836e82a700343b84141801a0df209fc00d09bd045e006948c822b00349b44113801a054a088c00d0a210426006935a814300340504101801a1dca009c00d002503ee0068744818300343bc40bf801a030205ec00d107102e60069112816f00343bb40b3801a1d2a056c00d2211026604c818d1212467410d869115ca0bdc34b828d18d902660c6809910c6133a04cd19d0d22127408e890918ed024629785c510e5023e66086931a8102360c6941880af08cc08b402d811e35340468c93005a0dfc6a287cf00ad00b60478d4d011a324c67a818d173e02445f98099152e323c68c94bf0232046c08f80ad26ae084c01640ad801a14bc0488bf30e020234965818d173e0c1c4e787bb0f86204c8318d4b0e9e186430d8693081d02660478d4d19ea06345cf809117e60c1ca5294bd1a31024604790c51a99023e0478b210d2a352a047d2cb1a8a554c96585091a8902362349555259901c608e841e80af1a5c664405380a60a6414d8de480a7371414b8dc6802b005402980570d66138c0388fb91c423e740468eb9012603c404791171dba3f247598f4702fa06c40d290370e560f5ca99408f811a3ae471081b3277d0236149829b052e3d649038f8480e3139c2718113017a01c47158def1bfa1b44149905f221a26bc6cd829b011a481c6e7407189ce138c08985bd011e199c038408f82024eaa038d05f00e21b849234071a7561974331905f0dc614745d240578b7a13ac27384e3234e3fb482f80352755014e2758f1f09c63c5c00a806f05261acc08a8ef8802b005426e8f1909c6139c26e84eb052616f47dd8fff1fea3f9c71183f100a615f42c0807100ae3b7c047846912be476c1a680ad0f7a0cf47a440578132388c08480571eb60244371834d23ca4cfa048c29320ea0e0c7c4829903523b02047c4dd1c46138c7fa84eb1ffe02dc2de8039011e3d2405686e320ea0e0c7c481110f7a0d5419c82bd1ee1023e01c80bd02da229a038c4dd1f7605940be81791e92137476f8039017a2012029c4e709ba3f9c2718ff507e2388c2758fff1f7602dc05e904909ea02cc8b784690c8e198c32e8fcb1ee2014c0b2817d096a3d22029ce2312a2057c794833903f2217c7c492071eb5005626e84eb002a3ffc00a83c509c6139c27580bf09ae0a4c2de80911c5a3fec7e08fed07e2023c82490530afa02e4772807100a63b1401f8f4f01f605f405681ef0dc618049f3845b275501c61f8895f20a641242be80b91dca3d7c09f807102224b6209fc2931f1a0a648868ec480e315f471680710cc20d5413683951e9e3e941e38fd080e33d7c323806f1eee07cc12790f90eba01c47a780fb0bc609fa05cc0991c5a0a4c0848a3700ae3b147af829b05323e947c692e32a61023e27384eb1fda3f042718ffb078a02dc05f829308d212147f0803d00ea1d7487c808f021205e451b8ec501723d7c14d8fa5031a09b47bb86b50f5e0ce47b040b9865a4aeca70905e811f13ac2718ffb1f820f141498ee5011e014c762803f1e9e03ec0be8774811f13ac05b846909ce3fb42428fe1007a01d43b287e7200601bc7af8637011e3e9414a867f0d063e3432380052585023e27584e3011e3fea048c01509d63c7a00ac06f09c60a4c048801501723be478b8115822a3bdc14b82951cfa014c77740b9802a024403784e3027e0a4c7dc81151efe3d54029c053017104fe00a809109c6135c09f8f9d02823e1404b82d3237a03ec0788f471d720f1c01f8fc9223a3b720a0ce21078a0a5c75c809301e2445c7e483c722fa3d1a09fc293221a04fc74f8fa3135e008c7cb847b0d32036209fc4e709c6044c149829f221a26bc9d58ec31d56008c23d91ed0eca1f9c3408647020314744af408d81363a1c14b8f8129c247b43ae8795011a3b4c084854e811b) (ReplayFast.packedGroup 6 0x26c01080690e4a08a404d80310042009c37386e500fa378c17b84c70cfa2cb203ec0c900fa01ac0118d8880fb026c035802100d21ca437284c7019e117c03e409b8da21b3c336809b29b9033e03580210dce1b9437480ce813701a4010806b0e521b9c37286e904de099c6c58d891aee008c04d83d1019f10c40c58d7e8137008c0358069004241246c186e70dca391c1528d7f1af618dc3468d6680d701ac010872900d2033c1e88e472092133404d82f701b9033e37382f7292101ae7158021004e11d470c40318042009c03486e70da21b3c37486eb052600c400e827515aa099c835846301e100c6149803100d6033c6c380dd804201a406e89bd004e03de70880f588f638aa06ec0cf0042009c06e910501e30b9c0788ea91b0103c623684751afd03766ce8d9708ea35d2067c26f04f2024c36786d10ce21b946ff86b31bc614da049c26f004201a436886cf27721192035c09300d6022613c8dfa80d7024c018806b0042009c0448d851c2e11d47124093806201ac1498021004e012484280898042391c0108133004d012601080690e52012404490491c8e1332044c2791bee09e4010802708e237fa035c021004e01a439486e70dd236640358d9508620f442688d9707d611cc21b804f1ae901ae010802708ee3672018c06b01360a4c010802700d21ca437386e9011238ac018802f07a210c404980d9019e35fa06cc47b08ee3612049c6e70dd20084394806901360a4c03580891c5600c401783d10862009c13c8df508ee388a017c0270e521b9c3748e1708ee11f4706802f1b0100c670c82c7004201a48d28031052102260108027012611d423780891c29024e04980d39b12032613c8dfe805f10c401783df009e0ffa049c021004e11b47088089858e008437483df052101ae6f382991b9d008671f802104f2361c0698dbf0192034c010806b00d21ca40b5816d011206dc4a88d9e81130324069802100d605ac0348db50e521ba4375895106c501ae71586e50112001417f919080431b940648dff01a601a40358093004209bc7b180d9098e037447d40d9804637fa049c0c90dca024a035c0d30dca03246ff806900d60084049c023011101ae04986d10d9e09bc97b9162804336ec39487251afa01ac0b6802104c1034e36886cf01b237fc47d80d30c8e115c6fb867129ba099c13784f309f237246be8dfb03fa37e2069c0f901b203243728dff004623ec26b80d308d2131c06e8f6304ce09bc6e48d7d05fe0ccc0f78dfb0bd6150c63e40dd8c9a192c6fb84fd1c01036606483d5287209b436886cf01b2024c33884570b81036637280c7098e09b42f5827904e611a406c852501ea03c406e8d790c9a192c07e88fa81e3370c326864b1b9603c46e940dd81c631f43b3880b01b903d66ee864d0c96385c71380f1859a13f435640dd8a56144a06cc46901ba362401d88fb05de0ccc26b8e2501c63b82064c2ff019200240118e6081931b9437382f71675031e0118e2a80d701ac6d8409788ee37d2034c2ff0dce1b9403482f7037d024e36886cf01a6031a034c0690e521b5437486eb04be1174816881f11f501ae6be816b1b7501a637386eb05ee01a404b8093055a3dcc6e88de91b3a0a643f788e111da236c34f8e3080d301ac07a80690dca0bbc13c81051bfe37dc7b180a38c9a14da035c0690dca01ac17f80d90146131c07882130502464407b8de11b1200ec6c482ef0da623ec26b80c91c5e04e470e92790caa0d447188e0b0d660b040e88eed02f2389207bc0690dca036405184c701e20bbc07b8d79007604d447d813990a213f495541358ad637646f184750d6637740718377070a376a07bc2ff00d601a437280d90146131c07882130502464418082ef0c9a192c07b835111f6032407e803b020a387c7028e1b0d660b040e881631c2d04164288e5c81fb360427e8d8a81ef1b9406c84c70c961934034806b05fe0c0405180f104260a048c886cf0daa0da407b8e1f097a176a07bc0d901460bbc39280f710a21ada07bc0690daa1b3c17f806b0dca036405184c701e2084c140919106d20c0436984bd0b0d03c606e8dfd04e6370c326864b1b96374c27e88fa81b3036401180dd9ba209cc6ff40d980d201ac17f8213050246440028e2a80d70bfc03582f70dca1b9c0df40cf88fa383a051c2f70dce1b9437582ad1ee623946e8407d9af2360432a8d8a80d701a436a902c80d309b46fe404d8b8601f2013c04d228a009a026c069009a01ac3488ca480d7077c035838d004d01ae0138007009a01ac04cc691097101ae04c80a303be009c00393a3009a1a743488bc912c201ac60c40a3995a01a41ce4099a18a009a035c3ad060e1bdc30692d1213a21e443d887f043a085c31a90d310b21f2c41f87e10cb2425c081904d07960f9c0b3856f0382068a034c007004f01a401380dd0c520e3c03582e2804f009caaa804c804f01a417e83490d2232641c7818d008a12cc2678863101e434c41d8023015e009c63b9309013249ea013ccad12c20e3c0118027019e0f840d38ca48133154c033406b809a026452e838680d35554174405b83fe230c9a084f9256a4c7a02ac01d0941001e0038735104a09cc2c540078e6a1afc8a290890dae18fc817858b104a09dca5e939b218a1ae40b08af3004a4e5c50481ef135e13cca54844f220a)) (q (ReplayFast.packedGroup 6 0x15a471b902b1e31022602f80530112023e2dc9285005d0226016808700fa2f5c2168be280cf52f4017405f80be003c017873720464cc4033808e810f021c18e802e810f0254535955315221a4454a407d860e0eb403e808714f202243e487db10f2413483283c907964a5c58f82b70b8e044c4c680ff27b102261d690d326ae425c04481190236074c04983c9053a288c94e8a6b012b1a4c54a409383b6075c18387dd0fb21f7c3e59015106e41348329427163e234416181008113425c08d93570086084c45183ad0df60c1c48990a725260f2c2e481fb0fba1f2c82681a30a660a3c317861715224f2c5494087875a00bc85587d9202a509c34e835d029901f61d689bf0aa22a3c0c4905d023a1eec869810f202a1f6ca13929707920f2c16181c509d601e6072818280eb001c69a4067805e1cdc025405f800e00ba029d0c5005f017c029800900ce1a54007806900ce1c6c348802f00d606340de406b815e0bb42dd80cb024901a6007952c80cf003ca9680691a82019c03493fd009f003c0578237031a096438d81bd21ca463c20c804e80cf003c38d806900a6133c431880f21a620ec002806b1a82063402281bd19e6146c033406b959201a621e805280bf014c0bd800f00d20a4c02f8d41144a00ba034c00f00be289411d405f804a014c21280ee80a7014c66386931a91014e1068d432aa61eb2027c00f045e02bc38d85bb086e013c15f81bd074201da027c22f0e3e10da024c3ad0f76434c80a87db252e44a41e54041880e009a01fc00717dd00e607280ac806f01c44194031800e3442017c69315de00ac6604021831a2eba00dc7d71056030408480630681005e07281c50159003e0078088802b005c0ba400f818e37f400a800f04e2006a007c00f002a1224034401b9bbe38ac36886cf0dca38643388030802f01c43c8400f805e37f400a80370042005c13882ab052606140bf8165003636fc6f78db51bbe003c703839913cd00de13b8014802f009c06380210dce1b943748039006e2cc458484071c22005c77a4037803600546fe802f030a1ca40db838b018e373c02480211bde00dc14a83991bcd00e600a8dfd005e061400d8fd8805f00bc00dc0c71bfa005401086e50dd21bac079818704ee0604043935f0036013c1598039027a014c16982908073008415987290dce1c9437285231b4236946d48e790c6e0a6c59840378042381c6f783c71b7d00be00a87290dd21bac08540178dce1ba47394015805e005c01087290e4a1b4c35f9167002a0cdc2d340158042005c8bc87250d72447c00a402f806e0054017859f251600bc01b84c5007e123c00b4037802a00bc2cf84f716521d6a017c02f012a005c00a80210e4a1afc35c852705a60352017c03f0da21b3c02086710dca00bc6c08d7901463622017c017007e010400a809508d2008439486e70e4a1ba4375803700d2149c28e80d5056a09fc4c58293055e06a402f88c50072368c291802f20b100de0108ef5007e1b4436780410ce200dc01086e500d637b46f980a31ba901ae00b8525002a54742b5803f008203840358dd91bae0fe46ed4037807200f401b8da903523652035c0170a3a11a4373820905265242020c01700d21494293801509e20084394872511420b5c35c403f9b0e005c01f8069090a008439286b9002e149c00a8e111bde36d471591ed01c20ab43b284bd0f72381c15c885b05d636fc1e2855708a20b5c0b28e9b1bbd00fe0108ef5002a15fc00b80210e4a14941b640179b0e005401086e70dd2005c01f8def1c2210c472383e9235212cc6cd813115aa36d46d6806b1b9d00fe07a8026802f386401f8026802b361c00a8027002e386401fc4751c55005e00a80271b0e03dc02f80151b0e01a439486e70dd210c426483e9137a12cc00b813115aa373c6cd8dad008200fc15a83bf1b7d017e0108dee802b01f400a80690a3a11a46fe8d8700be008437386e90dd638a46f78e071c32038415c81d109ce02f43ae84931c56461c03c826b00ea065c0d281651bbe00e42b88dbf1a420d546cf4089804239aa03ece2b00fa01a200ac069002a38ac03ec0210e4a1ae416c82ad066500567038069090a38447158021002a37ba02ac005071d00566c3803d00d2005471481d10d9e1b4c2c3851d0a4a11a439486e70dd21bac07082b923da43d40a087650526138c3f380a700aa13d46e685a10c6e064200ac0210e4a01a435c84850a4a149c6fe8d8700fa00546f88e131c5e382407082b923da1d943dc82eb10b60f146e0817d03dd01f671f9116802b01a46c38dfd0a4e149401087250d7201f42428519002a380c6f58dbd1c1603848f6817d055a1d940f781e70f720f1415a82ea802b01a46c38021028a11a40e88089007a37bc07082b9118a00540a04089890a384203ec4851c2200846f78e2b055a47b488b87651356381a035c29b031d01a60108ef480931b9c37286eb0092316a029c02100a6364c6c782951b21012610d8b6080631934263402f9b5619346d1402180d20084013806b006201f401784fd21e201246bf86b301b10126017809304f237ec0108069006200bc13c84fd21e201f404b8026805f01f4018806b00420bdc35980891b02385c13a8049005d0226018802100fa1acc035802708e202246c2407d80d6034a018c06b006209bc1368d7c8063) (q (ReplayFast.packedGroup 6 0x11418b8005099e218c34b886d0fc2434c04c94f9064a1b2424e86cb06160c24205840102321b0c0169217282617442e1896d14da32e40d181571e3902f6348809928c502de05b80990c5210c40028fdf017a026405b8027080a1a4465940bd8c52001405b809908624b1c01340b7840e026405c818d016e2b8417b82b3017e031c05e802c817f026405c818d099e21ac41b8863101e1a5c064802d261a02fc348811d14e5032604c82070172063417b82b3018f04a40d7870e818300b422681430e1d02fe5bf807b079a036c5a840bd899e21ac41b80990356154434b8cb701b6299a05cc3f5040d0266103838f01320c8404980c0816f0bdc29c400d801a039ca7f40b18b4200b2056c2bb0159029e430907f202a218c41093d30b9a029c16290d6814f14d422990cb0162401a052c0a500a7078c00480a7099e218c407909f03ca1544029855d017200b422a80b7004d02e602981e5213e15440ab81e303a615740168531017216f42c240b7942202da05cc317099e21b43f0886310421654a09819518aa483c9b2405383c607847a58052816f079405381d303c6133c43687e1189e4f341e540a783a6079484f81e3014e133c43687e110d620dc00283390bea1fec26e80b7017a27f462e83cf079603a405c40bd83a6133c4358837000a1fec2de81570e1a02f205bc4cf10d620dc0e980050ff616f40ab870d016e02f69418ed5005902de0f18005099e074c3fd869910d620dc2fa84dd10da1f8419c80b711ce2b741e78467079602e615c81d1017e1f4c1dc40b7800a074c3fd85bd02ae1c3476a84cf10c61a5c016812121cd029e0d58551000a1fec267886b106e17d443687e106720f2c1e782b903a2029c4d083b7016d029e267886d0fc20f2c1d3886b106e4a0c4c9802c80cf0904033803118b5019e0538d6b01722cec6b580670092031a033cd6b1a521be403380d70e6621e443f90d310421f841e583c903a60b7426c831280cf02f40338c5b1ad602e602480b8817b35ac05e8d2900ce316c0c68bad1aa6031c064912b0b8a300c43c891321a6074c84b8119270902f62d480948173032c0638d53017203bc05e83cb0fb61f641f28821202a00d40358733005a126483e40bd83a6031c1e283e5017a276a065cd53180602e4065891303b22a8a065cc03213e340c0b2856b018e354c05c90ad122621e443d81d321a620843e5818d175a413484b9157023242bc9c2802c8193031c6a98d29225621fc3f080c921562a8a064cd53018e34a4895887f0fc247a45d683cb03b6074c064802d1a5214d46a9912b10f220842e290b5200e065406585b92141032e6a98d29225621f441b8879101e17146818beb103a047c2aa82510bdd03260638d291aa644ac43f87e1033e1b0c1d4811917d5031e0c68b3b075a300c1f280c1837a01aa05ecd5318b616ec0ca89fb033e066c05c802d01820f2416e80bd166202bc176843b082e01dc3b6812481831f6c3ec8821202a473205ec293167502e62f585bd0b8a44449248d28814f06345d640a390c62184410901520121a1c71a405b92ba001c02d88432aaa30f202dc95d1886015c56986951881003e007805a8137003c0ae4097801e0bd204ac00f2495024e0079020811f003c45b408d801e408a043c00f237101fe007872a80fb003c37140759e961c7a02fc701068d014e0b984e8808704743629446807f5554011402f80a6218443690150f8e4f44a588043060e1bd446387e1257e405c1d690e125f2045446a906509d60aec0e286510492039405c815b24cd008e0048027004600bca5c931902f600fc6028aa500fe341201fc17b05621bbc0bd805310c621ac41b8861202a2084033802d27aa2f6c4c793d1007e017c2a84067801e495202fc5c32aae2bc42ac928329ee0ed41d988d10a16057c05f87ff0f361f5446c85950d0e14ec24f4053a176440201fc00f091900be01780318b76003c920402f804e008c024817b005e30146aa8cd70dea141c38b906910c6203ca5c85bd19ae009c55284b71a0a01644ab8190805f003c011804902f61bbc39e94b9240600b438b8861202a41fc0178bf515324f54467855100b2346a011c13702f62ebc01180452272218480a803100f6003c17f873d175e0cd4349802d21262de2018c1370e7a05ec0259464805f003c39e82fb066a480c016c02f000e00b40298031007e009c02f8c210a0e0124623405f801e00bc39a9022805b014c0188c49001e00c4029802d007e009c0338c39011e06ac09d871b188d014e504802e807f00bca5e802f072600bc5048053005a17940188c39188e2eec2e2803f149a05240b08f1a8063017c018802f031a001c5cc405f801e00bc39a902300620232024c00f0e3500c6018803fa73600ba018c05f0d32021c01f85eb005a00bc0248307075a01f4243814f0b72046492d80308093014c04a403f8126014c04a803f0b72024c0168087005e0c1c1d680750e6e012424a909702324984018407580ea00ba01fc09300a600bc04d8007007e025c677409b80a600b403e8bec812f00bc39b85b5010e00b4024905c812b00fc01740938d32017e033805e81130c1c1d687be80bf00bc862805f011226fc687802d010e0f145f68265060e01f40a490910b7211243e487590f9605842ea90d310fe1f7484b942707920f2c08c813f03a6) (ReplayFast.packedGroup 6 0x15601280b080a717141d681ea809f00740128562809b11a4286404388d21032013c481004d00fe2418026806b11e40134031888a009a016c5a3005900be2d3802c805316bc01640258b5600b2011c5a90059007e2a2802c803301840d1400f8a0e009a001c18d0032003c3488002801f00fc0118029006a007c027800e80471a5c001401f801e007c2c18004801f003c0168023006a0032011c00f005a007c0dc8035005d003e00780310046009401f8005009a00ba01fc4b900660c8400c403381de00c604980308007000c03340318006022a017c00307c900a60018cde804b000c68540238006356a00fc003141d003e0018d72801b000c8cd40098cf2009a002cb3b0007007c0498023001a03bc644801f015e003402c8009007e000c21584190bfe001400782f70bca10ec03b83a9033a023a002c00d000a01640774005800a04b402a801f1a36349c34a8031161d00160068009007e00142b5801f0006106407680050006189400f800d083210ac0118074800b007c0068003083210ac0968055000a27bc07780290e3d00162b5800900062c8c01384451fd20034004803f003e000c21584190b72133c43487f907fa009c002847f0a0604b42b58b23088a3db42ff848101c601bc3798055001e210419c819109ba14fca7183652186025c019860b0416128c0f88bb10cb623ec161827b049a0de4876809b02123c42007c01f001a002401f80030832393438580250d3a4e5c3f7802f0e76147c2219151001d00be004803f0e1a04b400f84cf10c240540138055005e010c2228d1b1a562bc401a802c808700fc0028fea805f002401f870b0e1a04b400f8055035a359463c8d4e804b0154096800d001200fc00f800308323934385870d0db2133ca0f8025035a35946a78d6101462b0c0164025801200fc3868025025a00140138055005e3edc2228d2b0d3e349a017c03f004e0d5c9624025807e00148014003801a007c108801f004a000c87d84990085000e001802e808700340048a010a7e00b4296812d00aa00fc2678863104206442c9402f803e00342dc95510012280401f802f0156110412b808704fe09f41bc935e805f003450085b9003e150429f943e804b0034a45801f0012009c28f80cd13ee4d7c8248740803b14fc0164003825a007c0068009007e16e40c6802522b6522c001801d005e1b6429f943f23760c64139825a805f06340968025000600740048027001a456c02a801f0b725544109803f099e21a4420886321a60014a1b82cf0bf217fc102811900fa0cac3858b8f175e2ea406880448007003400f85b92aa2027c0014025803e00342dc955101de000c2a08a00803f0034004803f0b72007c29f82532a0e0254561401f80125554016800d001200fc002802700aa524402c8235003e1a4c69380c3009251ea00fc03f099e009c02a80a71975002600f8ae1004a00b4006801f013a01440118009099e0c5ca3d806b01310096006801f00ba232a00fc01f02aa003200fc00d00a207b42c1800d825a003402a8025154a2a8400f804915310096024802f004a0154121402fa176218c017806908b2008c004800d21760634a3d831700d60302017c069004a0bdc21d8213008600c42a8402380d20bcc39e802305960c0c28c873d00fe4bf43ab83db03ce06c41764023877600fa006c069087a00340348023099e218c05c8119005e16ec05781210376012e0cf802c805f003401184cf10c6203c869837900d20094017804b0aaa1b2c02983248097008c0178085001a02e408c83790096064a029c2f704264ca2025c023005e029402484cf10d620dc0e9804b099e21ac41b80550d2612ec2fa8d508097015466b80b7199500be024800d0046133c435883710c6203c1bc8055004e10c401781d300a6012c7d8943502a249c466b402f801a008c02480b9023200ba025c431004e015465d84031f6100be267806900aa0c5c9c2802d28f601ac11a4023a9720022006c069087a0154006873b00965182006c069001a0154011805705ee30bc1bc80051a0a263c01385510a0a00bc9e680050dde01a4149842f09fe44fc3a985c903b602b202bc00d00460de403482f3025e1544017805302ed00be02a8023000a009c6828505099e21ac41b898f19ce2ae493881a51f210036034800d071604aa006c06915c201a402b8055185e3414377898f08d205942a8802f099e02944358ce71a021a4c41b8c790b8a2ae493886a120d2070c006402f80aa01a402b8d05004a00bc5ed40b9a61200960c680550172009405e82f715c20a34a3240bd817200940c694a68173063403d8055017203bc0189464817310f407740a790c240544318821014e1734803868727a502de9388cba8133015411a406b90ca01542e192172926508403580591976126c693406b9a02126c658403180aa00c401a8009005a133c18b806b10c6219424c81bd0242524c15f8d0480ab1a5c05c80b70132081c02c81f5263201546158c1f184e44e443090151212308c2e28899185102e604c90e7016e242402a8099016e081c02c80b9013202dc10383c500b2002405e913910c620841d39365032a1a4465f8ccf2286261401640bd817a0e9c9b2875b0abd02f604c80b98d2232fc55c8cce816f0e3c0c680490d2202e404c86971852026434b869119c202dc05e82130d22)))) (q (q (ReplayFast.packedGroup 6 0xa40108bdb01162914049807110660294024808d17ea2f4c007923c805301dc34880071815009600080108043024c01580250042023488c4025809200ac03e8025011601cc03d8077005214a45c783ad0d322adc186805c8053023c012808b00e601ec03b805316922d0c23086990d3a034455740278196034c043402580564674056401d832a012a00dc3ad212e1eec86990150f8e1f6ca139297209a0f241e5800109d60aec0e780e500361a9a00cc08f00d607640548015805e005200bc31700cd005601480568027023c84b87c310261e4c0a4816f016201242a8400da12e434c3ed87bb0f8e4054826810f252e509c1d6814709d60b0c1e480790795002e0ec8035247900260ec8014800b076401b85f080031a74068802b00ee0204000818d084d000600680090caa192c000860d060e0ce437b864700261cb419f800510b220642bd800a800b024c00c852d000a016c00e8535004a020c0138f148027003418386f700261f2443c834500fa016c00b856d0e65005e0068001002621e437b830700fa016c3068e710f76425c19281190c7242b42e686cd009e02fa009c001001a1bdc183860d10b2434c84b81190032001402d8535009d003600480630026000430683070d461a9437b83ad002e41340a28085007216f43ed88590a5a15b402280c90b0d00260098001060e1a8c352800920ca0a1c006400980020c1c0168009017e002c020860d07a50026000802d0012183418386f70c8e001402d80310cb620f442c852d0a6a00940418fea805b000434f869d019a1a5c05e401d80b614d429780bf009e00748d68feb0ade3c72013d1ad009d006605f852f0015004e34c80018d3e000401580c2801701f402d400180020c1c35186a50dee015403186510492192c32a800b209a00fc83d87f7108a4d5c84b821900864e2c00c8167002500662b681cf020e542c00c87870a661dfc0914013875a0f243ef938b039e16f49ab8219020e14b484b905d02d20164016853b02a603ec009869b054203ac40387eb0822013401340438002015401f907b290900fe37b86a50d46000403186510492002c82686550c960eb418387dd10f60f2c1e49297038a0b8408b81a120a21fa434d829d053e0c943e087bb0ff21d3c2b681070202462c42790ab0222060c01f85310a76010c023815280170eb40054055875a0c1c832800b8f921f2c86987dd2991000634e8001005603440514001860e1a9437b83ad00aa0184000800b016a231c2ef87cb04421f743d28ab10791015634e806500aa03241d683070d461a9437b801720ca41343288145010a16f401c87db10b214b42c34039879600e41e44065860e1a8c35286f70d3a0192042c91300724e2a032c02b075a022c0688a2711a6005c8484055805603445874045860e016c1d686a30d4a1bdc34e8699008a192c1a1801701a22322022c05b0dee0eb434c860d060e1a7402a83c90fb6434c42c83270a5a011408c811d01a2072457e40558d46016c37b83ad0d321a940068063002e413401c8913039e0c1c1e587db21a60c9c3068859011204fc34e8045029a025201cc1c10071005e3ac87cb10fe1f7439983cb002e0f22006c60d060e0eb437b800d068612440e287cd0f9621043ee865b0792019401c40458056024c02d808b031a03440398a871442086c35c82dd2345001e02a8085000e18a4040400780aa025c042818d0d22034402e869d0a06291c02280c100922fe4260923d17d220cc0028071000d02ce049808c812b13ac34e856d0206087410d82170b7a02542c8853b01661ec414493391e560e647c5409582320c5408e804f0129036e12582bb03d1036630683ad060e1bec5a39297092211244398913042e086c10e88790496070407290d3212e44cc0ad8ab081634dac05840d78126235a001c0290005019e1cf8067032a0fea05bc60d0126016c05b80bf0a5e216425340d5812628847688a688047032c2de85cd004502c60ec80be8107412495380b080d301a40414003a50a000a069c5cf000503469d18002819f4ac400140cd96da000a065c737000503263828002818f01a462840c380d23162060c069177d016e034805a817f01a40d540bd80d230a205dc069189d02e60348a50816f01a452740af80d2295a056c06916b502ae0348a52814f01a462b40a580d22ef2051c06915ad027e0348a1a813b01a462e409b8006173c0e64099a28a000a04bc3910005025600186910d2e1cd40468cb2800f000c0038bdb0d222f7a025d1370095015e02580568047008c301402f900600ba049c735000501564388002803b000c012801d0ac210540029159099613d402a407f8006001c6aa807f001245146ac407f80fe023e214800281174e6c001407f8006001c6aa85510082063403d8735218a2ff418386991656107403f808b153a0e440938fb28117154403d806b260d021e1c98002810b0dec001407da97a000a03bd0c5000500d601a801480b316f42e1802d805200b2017c059095600a4025839f0dc200ba03ac041260d01ae05d807a80d32824001406780960e7a00ac11d0029017620e800280b3431c4774055803a0152028c6f925324a52019c52f0df21d3a016c04b0059003618386fb214d0016a5e800d00b20012006d555297a014402e800c8007000c019405786ce00b2015c02b00d1) (ReplayFast.packedGroup 5 0x5e011802503b2014c9498019074e005a00fc02b001a00c403e8029011602ac54f801f000e0312018c00d005f00bc0598282805f00ac6b2402981162a6a00dc00b01321494014890c800f001c0058307075a1bec34c869701aa171406b80910c622d1a00ac01b000d004e0158011831a000a006c18d0001002e0c6802b01320004005800d0116007a006c00b000200340078003004201dc00c80110d3a034434c8012801701dc04580210006000400a802f13d22a7c5ff811d021a0d6c005402f816600040364015811600840008d65180e0054554402d811e01aa014c0930135009604785508047023c05f401f811e29f200ec08f1a0d00660478bdc8027023c582400f811e33fa006c08f1a11002ea5f800c8007024c046800300161a4405e400b8d2e000e0008099014d0006047800b001e022c0108013017e0064540804900024e2400185510b86036200cc08f017e024c0128697011a32da009c00b0026003c020860d0dfe008418386cd0a62000a00ac11d060e01d2009c08f00161834007808b0042004c00a801d017e2a0400c85350005007604780150126034c30686ff060e022c00e80af016e00cc57087bb292a027a00ec0150a5e183437f80190a5e0c1c049808b041e1b3451684091da229da00cc001051e089a00ac09301a6022c546805b0002427410d869701a9004e04980d3001e0084009811d0046016c012835b00320e9c01380148033024c069805b060e282c0438d228027023c04980d3001600840078307017e0094675801321221f243e590d30fba52548558b0b15c21542009c08f017e00841d380490032004a005c08f001e024c01580770116008400580d3003a00a4011801e805334ac012805a8047047437f83070a5e052433987910f9220640b8816f2122017c2ba857701be111c0508761227600ec01e855b0651007604786ff060e29ec55280b9115601a454380012712509c0f480db0a5e21e443d887f04920a3c86987cb10361f8430b8653212e052c1e58573023e046c07285d302a5002e005808f0042003c183802b00ee022c53d8aa5017201a4000909d2712509c0f4821305ba21e443f824521a61f8413f909707964d7c08c81d3036a00748f58a988017023c007802b0042002c00fc0bf004a3412005c021001e0c1c015811d0046007c695809d019e01fc98380711066002a00fc02100e200ac010800f004a008c02d80cf0176000437f88790e5e170c00f805880471bfc183852f029200c433982d0801f00ac03b802100523014000800f011e01dc0158c05014a2f6c0458a45023a024c0698be5085a2fd4292802300a1003e04780770056)) (q (ReplayFast.packedGroup 2 0x603b801300560634000809917fd004e00780190026043400b401981320034015808b153d003e0078017831a0082007c02b0642000400b8099001d005e19080010d22026400e400580de026400d800d0062007c03e81b3002e00140c680158056031c6a78021005a0052002c02b0b8a063401080050005) (q (ReplayFast.packedGroup 1 0xbc00a802880030034000808b031a000c04c8aa8800300040c68002800300ac008818d004201f4000800f0116001a001c02b000a000c0108009001d) (ReplayFast.packedGroup 0 0x99001a063400580270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32722 : (runProg 6 (evenMask 217) (s32722,get4 s32722 0) p32722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4695 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5495 u117 117),Z1720,Z1720⟩,⟨Z2500,(R Z6566 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u84 Z184 84),Z3895,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4867 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1842 u44 44),Z5674,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6934,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4289,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5270,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2024,(R Z5775 u117 117),Z2024,Z2024⟩,⟨(R u57 Z3034 57),(R Z7254 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z583,Z4546,Z583,Z583⟩,⟨Z1432,Z5373,Z1432,Z1432⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨Z3415,(R (R Z7663 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4775,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,Z5600,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R (R Z6658 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z4014,Z270,Z270⟩,⟨(R u54 Z1095 54),(R Z4890 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1898,Z5696,Z1898,Z1898⟩,⟨Z2840,(R Z6992 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z461 u14 14),Z4347,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5291 u127 127),Z1288,Z1288⟩,⟨Z2071,Z5800,Z2071,Z2071⟩,⟨(R (R Z3121 u108 108) u116 116),Z7304,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4585 u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5397,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z6114,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R (R Z7727 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z4797,Z910,Z910⟩,⟨Z1770,(R Z5621 u117 117),Z1770,Z1770⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4209,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R u57 Z2939 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4453 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1362 u28 28),Z5316,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5824 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7452 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4622,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2403,Z6338,Z2403,Z2403⟩,⟨Z3568,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4844,Z958,Z958⟩,⟨Z1814,(R Z5646 u127 127),Z1814,Z1814⟩,⟨Z2655,Z6858,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R Z4240 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,Z5251,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R Z7167 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4497 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1389,Z5350,Z1389,Z1389⟩,⟨(R Z2183 u108 108),(R Z5853 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z795 78),(R Z4660 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1666 1),(R Z5472 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,(R Z6442 u116 116),Z2438,Z2438⟩,⟨Z3619,(R (R Z7814 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4707 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5504 u117 117),Z1729,Z1729⟩,⟨(R Z2506 u108 108),Z6590,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z194,Z3967,Z194,Z194⟩,⟨Z1046,Z4871,Z1046,Z1046⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,⟨(R u54 Z2723 54),(R (R Z6967 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4298 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5275,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,(R Z5782 u127 127),Z2045,Z2045⟩,⟨(R u121 Z3058 121),(R (R Z7261 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z593,Z4554,Z593,Z593⟩,⟨Z1436,(R Z5381 u127 127),Z1436,Z1436⟩,⟨(R Z2239 u108 108),(R Z6022 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3425,(R (R Z7678 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R Z4780 u117 117),Z895,Z895⟩,⟨Z1755,(R Z5604 u117 117),Z1755,Z1755⟩,⟨Z2560,(R (R Z6690 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u78 Z290 78),Z4023,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1114,(R Z4897 u127 127),Z1114,Z1114⟩,⟨Z1919,(R Z5701 u127 127),Z1919,Z1919⟩,⟨(R u120 Z2857 120),Z7009,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z470,(R Z4366 u127 127),Z470,Z470⟩,⟨(R (R Z1312 u28 28) u58 58),Z5296,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2076 120),Z5805,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3205 126),(R (R Z7388 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4597,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1558,Z5403,Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6138,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z7735 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z4811,Z932,Z932⟩,⟨Z1787,Z5626,Z1787,Z1787⟩,⟨Z2619,(R (R Z6802 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z4217,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5214,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,(R Z5731 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z7043 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4466 u127 127),Z503,Z503⟩,⟨(R Z1366 u28 28),Z5321,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2125 121),(R Z5833 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R (R Z7479 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R Z4635 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z6362 u28 28),Z2411,Z2411⟩,⟨Z3574,(R (R Z7783 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4850,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨Z2659,(R (R Z6865 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),(R Z4250 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5257 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),(R Z5757 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7193,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z4514,Z548,Z548⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨(R Z2188 u108 108),(R (R Z5859 u117 117) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3372,(R (R Z7601 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z799 78),Z4673,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),(R Z5477 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6486 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3635,(R (R Z7827 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4718 u117 117) u127 127),Z859,Z859⟩,⟨Z1737,Z5590,Z1737,Z1737⟩,⟨(R u57 Z2515 57),(R (R Z6614 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3988,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),Z4877,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1867 u116 116),Z5685,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6977,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4307,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5280,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2054 u56 56),Z5790,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,(R (R Z7274 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z597 u108 108),Z4567,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),Z5385,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2308,Z6054,Z2308,Z2308⟩,⟨Z3433,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4788,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,Z5612,Z1759,Z1759⟩,⟨Z2570,(R Z6710 u116 116),Z2570,Z2570⟩⟩,⟨⟨Z296,Z4030,Z296,Z296⟩,⟨(R (R Z1127 u94 94) u118 118),Z5196,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1923 u117 117),Z5711,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2913 120),Z7019,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u78 Z477 78),Z4431,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1337 u94 94),Z5301,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7420,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4603,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1563,(R Z5408 u117 117),Z1563,Z1563⟩,⟨(R u126 Z2386 126),(R Z6194 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z4832,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1793,Z5633,Z1793,Z1793⟩,⟨Z2626,(R Z6839 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z329 71),Z4226,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u118 118),Z5738,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),(R (R Z7103 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z517,Z4482,Z517,Z517⟩,⟨Z1373,Z5341,Z1373,Z1373⟩,⟨Z2136,(R Z5839 u117 117),Z2136,Z2136⟩,⟨Z3331,(R (R Z7508 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z725 7),(R Z4646 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5456,Z1637,Z1637⟩,⟨Z2417,(R Z6394 u116 116),Z2417,Z2417⟩,⟨Z3609,(R (R Z7793 u44 44) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z4854,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1824,Z5663,Z1824,Z1824⟩,⟨(R Z2663 u116 116),(R Z6876 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4266,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),Z5261,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2012 71),Z5763,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4527,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1424,Z5363,Z1424,Z1424⟩,⟨Z2207,(R Z5868 u127 127),Z2207,Z2207⟩,⟨Z3384,(R (R Z7623 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4677 u117 117),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6522,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3645,Z7831,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,Z4768,Z881,Z881⟩,⟨Z1743,(R Z5594 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2524 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨Z1871,(R Z5689 u117 117),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6981,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2062 120),(R Z5795 u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7283 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4575 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),Z5391,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6082,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7714 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4792,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,Z5617,Z1763,Z1763⟩,⟨(R u54 Z2579 54),(R Z6754 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z308 7),Z4043,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5200,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1930 54),Z5718,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7023 u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z481,Z4443,Z481,Z481⟩,⟨Z1341,(R Z5306 u127 127),Z1341,Z1341⟩,⟨(R u57 Z2099 57),(R Z5819 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R Z7446 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4614,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1579 u29 29),(R (R Z5414 u117 117) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6270,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3550,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z4838,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,(R Z5639 u117 117),Z1799,Z1799⟩,⟨Z2634,(R Z6845 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5242,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4491,Z535,Z535⟩,⟨Z1379,Z5345,Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5846 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3339,(R (R Z7553 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨(R Z1654 u94 94),Z5466,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2425,Z6422,Z2425,Z2425⟩,⟨Z3614,Z7802,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3882,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),Z4860,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨Z2669,(R (R Z6897 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z368 71),Z4278,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R (R Z7244 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z575,Z4535,Z575,Z575⟩,⟨(R u84 Z1428 84),Z5367,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2214 u44 44),Z5978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,(R Z7630 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R Z6546 u28 28),Z2488,Z2488⟩,⟨Z3656,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R Z2501 u108 108),Z6570,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3939,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4868,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1843 u44 44),Z5675,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6940,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4291,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1228 120),Z5271,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z584,Z4547,Z584,Z584⟩,⟨Z1433,Z5375,Z1433,Z1433⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3417,(R (R Z7669 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4776,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R (R Z6674 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4017,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1103,Z4892,Z1103,Z1103⟩,⟨Z1899,(R Z5697 u127 127),Z1899,Z1899⟩,⟨Z2842,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R Z462 u14 14),(R Z4356 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1296,Z5292,Z1296,Z1296⟩,⟨(R u120 Z2072 120),(R Z5801 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7337,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4586 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5398,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6118,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z4798 u127 127),Z915,Z915⟩,⟨Z1771,Z5623,Z1771,Z1771⟩,⟨(R Z2611 u118 118),(R (R Z6789 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4210,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5207 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z5727,Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z490,(R Z4454 u117 117),Z490,Z490⟩,⟨(R Z1363 u28 28),Z5317,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R (R Z7470 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4627,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5443,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2404,Z6350,Z2404,Z2404⟩,⟨Z3569,(R (R Z7772 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R Z4845 u117 117),Z961,Z961⟩,⟨Z1815,(R Z5648 u117 117),Z1815,Z1815⟩,⟨Z2656,(R (R Z6859 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5252,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z5753,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7168 u44 44) u108 108) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4498 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1390,(R Z5351 u127 127),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z5855,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3355,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z796 78),Z4666,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1669 1),Z5473,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2449 u79 79),Z6446,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3620,(R (R Z7819 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),(R Z4714 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,(R (R Z5505 u117 117) u127 127),Z1732,Z1732⟩,⟨Z2507,(R Z6594 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3985,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4872 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1857,Z5681,Z1857,Z1857⟩,⟨(R u54 Z2725 54),Z6968,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4299 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5276 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,(R Z5784 u117 117),Z2048,Z2048⟩,⟨(R u121 Z3059 121),Z7262,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4558,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),Z5382,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2240 u108 108),Z6026,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3427,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z4782,Z897,Z897⟩,⟨Z1756,(R Z5607 u127 127),Z1756,Z1756⟩,⟨Z2564,(R (R (R Z6694 u44 44) u108 108) u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u78 Z291 78),Z4025,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4899 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1920 u117 117),(R Z5703 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2858 120),(R (R Z7012 u44 44) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4422,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5297 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R Z5806 u127 127),Z2078,Z2078⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4598,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1559,(R Z5404 u117 117),Z1559,Z1559⟩,⟨(R u126 Z2380 126),Z6142,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z4826,Z935,Z935⟩,⟨Z1788,Z5627,Z1788,Z1788⟩,⟨Z2620,(R Z6808 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z325 71),Z4218,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1368,(R Z5323 u117 117),Z1368,Z1368⟩,⟨(R u121 Z2126 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R (R Z7483 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4642,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5453 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2412,Z6374,Z2412,Z2412⟩,⟨Z3575,(R (R Z7787 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4851,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R Z2660 u116 116),(R Z6867 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z360,(R Z4251 u127 127),Z360,Z360⟩,⟨(R (R Z1207 u20 20) u56 56),Z5258,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),(R Z5760 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7198 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,Z4518,Z551,Z551⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨Z3373,Z7602,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z800 78),Z4674,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1692 65),(R Z5480 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6498,Z2454,Z2454⟩,⟨Z3641,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4719 u117 117) u127 127),Z864,Z864⟩,⟨Z1739,Z5591,Z1739,Z1739⟩,⟨(R u57 Z2516 57),Z6618,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3990,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z4878,Z1076,Z1076⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5686 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6978 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5281 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u56 56),Z5791,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7275,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),Z4570,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,(R Z5386 u117 117),Z1443,Z1443⟩,⟨(R (R Z2316 u46 46) u61 61),Z6058,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,(R Z7694 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),Z4789,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,(R Z5613 u117 117),Z1760,Z1760⟩,⟨(R u54 Z2572 54),(R (R Z6727 u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z302 7),Z4031,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5197,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1924,(R Z5713 u117 117),Z1924,Z1924⟩,⟨(R u120 Z2914 120),(R Z7020 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4434,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1338,(R Z5302 u127 127),Z1338,Z1338⟩,⟨(R u57 Z2091 57),(R Z5816 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7430 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4606 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1571,Z5410,Z1571,Z1571⟩,⟨(R u126 Z2388 126),Z6206,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R (R Z7746 u28 28) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z4833,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R Z5634 u117 117),Z1794,Z1794⟩,⟨Z2629,(R Z6841 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z332 71),Z4229,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u118 118),(R Z5739 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R (R Z7114 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,Z4486,Z519,Z519⟩,⟨Z1374,Z5342,Z1374,Z1374⟩,⟨Z2145,Z5841,Z2145,Z2145⟩,⟨Z3333,(R (R Z7518 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z758,Z4649,Z758,Z758⟩,⟨Z1638,Z5458,Z1638,Z1638⟩,⟨Z2418,Z6398,Z2418,Z2418⟩,⟨Z3610,Z7795,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨(R u84 Z1007 84),(R Z4855 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨(R Z2664 u116 116),(R (R Z6878 u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4270,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5262,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R Z5764 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7218,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4529,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z5364,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2210 u44 44),(R (R Z5871 u117 117) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R (R Z7627 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4679 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5487 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6526 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3647,(R Z7832 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4771,Z882,Z882⟩,⟨Z1744,(R Z5597 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2525 57),Z6642,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨Z1879,(R Z5692 u127 127),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6985,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z450,Z4334,Z450,Z450⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2064 120),Z5796,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7287 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4576 u117 117),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1490 93),Z5392,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2321 u61 61),(R (R Z6086 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z7716 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z4793,Z907,Z907⟩,⟨Z1764,Z5618,Z1764,Z1764⟩,⟨(R Z2584 u58 58),Z6755,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4046 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z5201,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1936 54),Z5719,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7024,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z482,Z4447,Z482,Z482⟩,⟨Z1352,(R Z5308 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4615,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u93 Z1580 93),Z5435,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6310 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3563,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4839,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,Z5641,Z1805,Z1805⟩,⟨Z2637,(R (R Z6852 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z336 7),Z4236,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,(R Z5243 u117 117),Z1177,Z1177⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4492,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1381,Z5346,Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5848 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,(R (R Z7557 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z778,Z4655,Z778,Z778⟩,⟨(R Z1656 u94 94),Z5467,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2426,Z6426,Z2426,Z2426⟩,⟨Z3615,(R (R Z7808 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),Z4862,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,(R Z5671 u127 127),Z1834,Z1834⟩,⟨Z2674,Z6910,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),Z4282,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1223 120),(R Z5267 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2021 71),(R Z5770 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7248 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z577,(R Z4537 u117 117),Z577,Z577⟩,⟨(R u84 Z1429 84),(R Z5369 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2215,Z5982,Z2215,Z2215⟩,⟨Z3397,Z7631,Z3397,Z3397⟩⟩,⟨⟨(R u1 Z825 1),Z4688,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5492,Z1706,Z1706⟩,⟨Z2489,(R Z6550 u28 28),Z2489,Z2489⟩,⟨Z3663,(R (R Z7839 u44 44) u108 108),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7852 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5498 u127 127),Z1724,Z1724⟩,⟨(R Z2503 u108 108),Z6574,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3947,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4869,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1845,(R Z5676 u117 117),Z1845,Z1845⟩,⟨(R u54 Z2720 54),(R (R Z6942 u44 44) u108 108),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4295,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨Z2035,(R Z5778 u127 127),Z2035,Z2035⟩,⟨(R u121 Z3047 121),(R Z7256 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z586,(R Z4550 u127 127),Z586,Z586⟩,⟨(R u84 Z1434 84),Z5376,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3422,(R (R Z7674 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z4777,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z6682 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4018,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1105,(R Z4893 u127 127),Z1105,Z1105⟩,⟨Z1902,(R Z5698 u117 117),Z1902,Z1902⟩,⟨Z2843,Z7003,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z467 78),Z4362,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2073 120),Z5802,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3200 126),(R (R Z7339 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4590,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5399 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2345 u125 125),Z6126,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,(R (R Z7729 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z4807,Z917,Z917⟩,⟨Z1773,(R Z5624 u127 127),Z1773,Z1773⟩,⟨(R (R Z2612 u116 116) u118 118),Z6790,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z4211,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z5728 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R (R Z7033 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4455 u117 117),Z493,Z493⟩,⟨(R Z1364 u28 28),Z5318,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),(R Z5827 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4631,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5447,Z1606,Z1606⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,⟨Z3570,(R (R Z7778 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z4848 u127 127),Z969,Z969⟩,⟨Z1816,(R (R Z5649 u117 117) u127 127),Z1816,Z1816⟩,⟨Z2657,(R Z6861 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5254 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),Z5754,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7169 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨Z1391,Z5353,Z1391,Z1391⟩,⟨(R Z2186 u108 108),(R Z5856 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3357,(R Z7594 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z797 78),Z4667,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1672 1),Z5475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6450,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3632,(R Z7821 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4715 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1733,Z5588,Z1733,Z1733⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3986,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R Z4875 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5682,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2735,Z6973,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R Z4300 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),Z5277,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2051 u56 56),(R (R Z5785 u117 117) u127 127),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z3060 121),(R Z7263 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4562,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),Z5383,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨Z3428,(R (R Z7684 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z4783 u127 127),Z899,Z899⟩,⟨Z1757,Z5610,Z1757,Z1757⟩,⟨(R u54 Z2566 54),(R (R Z6698 u44 44) u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z292,Z4026,Z292,Z292⟩,⟨(R Z1125 u118 118),(R (R Z4900 u117 117) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1921 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7016,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z473 78),Z4428,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1328,Z5298,Z1328,Z1328⟩,⟨Z2083,(R Z5807 u117 117),Z2083,Z2083⟩,⟨Z3231,(R Z7413 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z687 78),Z4599,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1560,Z5406,Z1560,Z1560⟩,⟨(R u126 Z2382 126),(R (R Z6154 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R (R Z7739 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4830,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R Z5628 u117 117),Z1790,Z1790⟩,⟨Z2623,(R (R Z6814 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z326 71),Z4220,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5218 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1971 u118 118),Z5733,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7072 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,Z4474,Z514,Z514⟩,⟨Z1370,(R Z5326 u127 127),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z5837 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5454,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2413,Z6378,Z2413,Z2413⟩,⟨Z3577,(R (R Z7791 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z4852,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,(R Z5659 u117 117),Z1821,Z1821⟩,⟨(R Z2661 u116 116),(R (R Z6870 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4252 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),Z5259,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2007 71),Z5761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7199,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4525,Z557,Z557⟩,⟨(R u84 Z1422 84),(R Z5359 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2202,(R Z5864 u117 117),Z2202,Z2202⟩,⟨Z3375,(R (R Z7614 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z803,Z4675,Z803,Z803⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6506,Z2463,Z2463⟩,⟨Z3642,(R (R Z7829 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R Z4730 u127 127),Z869,Z869⟩,⟨Z1740,Z5592,Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6622 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3998,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z4879 u117 117),Z1077,Z1077⟩,⟨(R (R Z1869 u108 108) u116 116),Z5687,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6979,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4310 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5283,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z5792 u117 117),Z2058,Z2058⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7276 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨(R u93 Z1484 93),(R Z5389 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6070,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R (R Z7701 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u84 Z904 84),Z4790,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u54 Z2573 54),(R Z6738 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4034 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,Z5198,Z1129,Z1129⟩,⟨Z1925,Z5715,Z1925,Z1925⟩,⟨(R u120 Z2924 120),Z7021,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u78 Z479 78),Z4439,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1339 u94 94),(R Z5303 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7440 u44 44) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4607 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1572,(R Z5411 u127 127),Z1572,Z1572⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6218 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3546,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z4834 u117 117),Z943,Z943⟩,⟨Z1796,(R Z5637 u127 127),Z1796,Z1796⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4230,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),Z5239,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1976 u118 118),Z5741,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z7124 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z522,Z4489,Z522,Z522⟩,⟨Z1375,Z5343,Z1375,Z1375⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5842 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3334,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3334,Z3334⟩⟩,⟨⟨Z764,Z4650,Z764,Z764⟩,⟨Z1649,(R Z5460 u117 117),Z1649,Z1649⟩,⟨Z2420,Z6406,Z2420,Z2420⟩,⟨Z3611,Z7797,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z4857,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨Z2665,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z366 71),Z4272,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5263,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R Z5767 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z7223 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4531,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1426,Z5365,Z1426,Z1426⟩,⟨(R Z2212 u44 44),Z5954,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z819 1),(R Z4680 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6538 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3649,(R (R Z7833 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4772,Z884,Z884⟩,⟨Z1746,Z5598,Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4010,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u54 Z1089 54),(R Z4888 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨Z2825,Z6986,Z2825,Z2825⟩⟩,⟨⟨Z456,Z4338,Z456,Z456⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5288 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u120 Z2068 120),Z5797,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3119 u116 116),(R (R (R Z7288 u44 44) u108 108) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z632 78),Z4582,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5393 u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2332,(R Z6094 u116 116),Z2332,Z2332⟩,⟨Z3469,(R (R Z7719 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z4794,Z908,Z908⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨Z2596,Z6757,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z4196,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1946 u46 46),Z5720,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7025 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u78 Z483 78),Z4450,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1355,(R (R Z5309 u117 117) u127 127),Z1355,Z1355⟩,⟨(R u121 Z2112 121),(R Z5822 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7450 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4618 u127 127),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨Z3564,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨(R u84 Z950 84),Z4842,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,(R Z5642 u127 127),Z1808,Z1808⟩,⟨Z2651,Z6853,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),(R Z4237 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5246 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z5746 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R (R Z7159 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4494,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1387,Z5347,Z1387,Z1387⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5849 u117 117) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z779 u14 14),(R Z4658 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1658 u94 94),Z5468,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2428,Z6430,Z2428,Z2428⟩,⟨Z3616,(R (R Z7812 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3885,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4863,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1837,Z5672,Z1837,Z1837⟩,⟨Z2680,(R (R Z6913 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z370 71),Z4286,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),Z5268,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2022 71),(R Z5773 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z578,(R Z4539 u117 117),Z578,Z578⟩,⟨Z1430,Z5371,Z1430,Z1430⟩,⟨Z2230,(R Z5990 u28 28),Z2230,Z2230⟩,⟨Z3412,(R (R Z7639 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z827 1),(R Z4689 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z5493 u127 127),Z1712,Z1712⟩,⟨Z2490,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2490,Z2490⟩,⟨Z3668,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4706 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5502 u127 127),Z1726,Z1726⟩,⟨Z2504,(R (R Z6586 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨Z189,Z3955,Z189,Z189⟩,⟨Z1023,Z4870,Z1023,Z1023⟩,⟨Z1848,(R Z5679 u127 127),Z1848,Z1848⟩,⟨(R u54 Z2722 54),(R (R Z6955 u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4297 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5273 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R Z5779 u117 117),Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z7258,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z589,(R Z4551 u127 127),Z589,Z589⟩,⟨(R u84 Z1435 84),(R Z5378 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2238 u108 108),(R (R Z6014 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3424,(R Z7676 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z4778,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R Z2556 u117 117),Z6686,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z289,Z4022,Z289,Z289⟩,⟨Z1108,(R Z4894 u117 117),Z1108,Z1108⟩,⟨Z1908,Z5700,Z1908,Z1908⟩,⟨(R Z2848 u56 56),(R (R Z7005 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z469,Z4363,Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5294 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),(R Z5803 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3202 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4594,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1553,(R Z5402 u127 127),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z6130 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,(R Z7734 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z61,Z3800,Z61,Z61⟩,⟨Z928,(R Z4809 u117 117),Z928,Z928⟩,⟨Z1782,Z5625,Z1782,Z1782⟩,⟨Z2613,(R Z6791 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z4212,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z5730,Z1961,Z1961⟩,⟨(R u57 Z2945 57),Z7035,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,Z4462,Z499,Z499⟩,⟨(R Z1365 u28 28),Z5319,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2123 121),(R Z5831 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R (R Z7475 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4634 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3572,Z7779,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z4849,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,Z5653,Z1817,Z1817⟩,⟨Z2658,Z6864,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R Z4249 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5256,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z5755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,(R Z4510 u127 127),Z547,Z547⟩,⟨Z1392,Z5354,Z1392,Z1392⟩,⟨Z2187,(R Z5858 u117 117),Z2187,Z2187⟩,⟨Z3359,(R (R Z7595 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z798 78),(R Z4670 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1674 1),Z5476,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6478 u44 44) u108 108),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3633,(R (R Z7823 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6610,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3987,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),Z4876,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1866 u108 108),(R Z5683 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2745 u61 61),Z6976,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5279,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u56 56),Z5789,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3069 u127 127),Z7265,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z596 u108 108),Z4565,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1439,Z5384,Z1439,Z1439⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z4787,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z5611,Z1758,Z1758⟩,⟨(R u54 Z2567 54),(R Z6702 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u78 Z293 78),Z4027,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5193,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1922 u117 117),Z5710,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 Z2912 120),(R (R Z7018 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z476,Z4430,Z476,Z476⟩,⟨(R Z1336 u94 94),(R Z5299 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5810 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7419 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4602,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1562,(R Z5407 u127 127),Z1562,Z1562⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6162 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3505,(R Z7740 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4831,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5632,Z1791,Z1791⟩,⟨Z2625,(R (R Z6835 u44 44) u108 108),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z328 71),Z4222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),(R Z5734 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,Z4478,Z515,Z515⟩,⟨Z1372,Z5340,Z1372,Z1372⟩,⟨Z2131,Z5838,Z2131,Z2131⟩,⟨Z3327,(R (R Z7485 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),(R Z4645 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5455,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2415,(R (R Z6386 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3579,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u84 Z1002 84),Z4853,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R Z2662 u116 116),(R (R Z6874 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4254,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5260,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2010 71),Z5762,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R (R Z7211 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4526,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1423,(R Z5362 u127 127),Z1423,Z1423⟩,⟨Z2204,(R (R Z5865 u117 117) u127 127),Z2204,Z2204⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨(R Z809 u79 79),Z4676,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6518 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3644,(R Z7830 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R Z4731 u127 127),Z873,Z873⟩,⟨Z1741,Z5593,Z1741,Z1741⟩,⟨(R u57 Z2521 57),Z6634,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z4882 u127 127),Z1079,Z1079⟩,⟨(R (R Z1870 u108 108) u116 116),Z5688,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6980 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5285,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u120 Z2059 120),Z5794,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7279 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4574 u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1485 93),Z5390,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6074,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R (R Z7708 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z4791,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,(R Z5616 u127 127),Z1762,Z1762⟩,⟨Z2576,(R (R Z6744 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5199,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1927 54),(R Z5716 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7022,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z480,Z4442,Z480,Z480⟩,⟨(R Z1340 u94 94),Z5305,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2097 57),Z5818,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),(R Z7444 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4608 u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1574 u29 29),(R Z5413 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2391 126),Z6246,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R (R Z7752 u28 28) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z4837 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1797,Z5638,Z1797,Z1797⟩,⟨Z2633,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z5742 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z529,Z4490,Z529,Z529⟩,⟨Z1376,Z5344,Z1376,Z1376⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5843 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R (R Z7548 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z768,Z4651,Z768,Z768⟩,⟨Z1651,Z5465,Z1651,Z1651⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3613,(R (R Z7799 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4858 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,(R Z5668 u117 117),Z1830,Z1830⟩,⟨Z2668,(R (R Z6880 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z4274,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5264 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R (R Z7234 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,Z4532,Z573,Z573⟩,⟨Z1427,Z5366,Z1427,Z1427⟩,⟨(R Z2213 u44 44),Z5974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,(R (R Z7629 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z821 1),Z4686,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R Z6542 u28 28),Z2482,Z2482⟩,⟨Z3654,(R (R Z7837 u44 44) u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z886 u20 20),Z4773,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨(R u121 Z2541 121),Z6650,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4012,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u54 Z1092 54),Z4889,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1894,(R Z5694 u117 117),Z1894,Z1894⟩,⟨Z2836,(R (R Z6988 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z460,Z4342,Z460,Z460⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5290,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u120 Z2070 120),(R Z5798 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3120 u108 108),(R (R Z7289 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4583,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5396 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2336,Z6102,Z2336,Z2336⟩,⟨Z3471,(R (R Z7723 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z4795 u117 117),Z909,Z909⟩,⟨Z1767,Z5620,Z1767,Z1767⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6760 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4206,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5204 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,(R Z5721 u117 117),Z1951,Z1951⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7026,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z484 78),Z4451,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1358,(R Z5312 u127 127),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z5823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4621,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R Z5439 u117 117),Z1584,Z1584⟩,⟨Z2402,(R (R Z6334 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3566,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z4843,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1813,(R Z5643 u117 117),Z1813,Z1813⟩,⟨Z2652,Z6856,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4239 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5247,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5748 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z543,Z4495,Z543,Z543⟩,⟨Z1388,(R Z5348 u117 117),Z1388,Z1388⟩,⟨Z2180,(R Z5852 u127 127),Z2180,Z2180⟩,⟨Z3352,(R (R Z7563 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z780 u14 14),(R Z4659 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5469 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,(R (R Z6434 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3618,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3886,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4864 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1839 u44 44),Z5673,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6926,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5269,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2023 71),Z5774,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z580,(R Z4540 u117 117),Z580,Z580⟩,⟨(R u84 Z1431 84),(R Z5372 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2233,Z5998,Z2233,Z2233⟩,⟨Z3413,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4691 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,Z5494,Z1717,Z1717⟩,⟨Z2495,(R (R Z6562 u28 28) u116 116),Z2495,Z2495⟩,⟨Z3670,(R (R Z7845 u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32722 ok32722)
