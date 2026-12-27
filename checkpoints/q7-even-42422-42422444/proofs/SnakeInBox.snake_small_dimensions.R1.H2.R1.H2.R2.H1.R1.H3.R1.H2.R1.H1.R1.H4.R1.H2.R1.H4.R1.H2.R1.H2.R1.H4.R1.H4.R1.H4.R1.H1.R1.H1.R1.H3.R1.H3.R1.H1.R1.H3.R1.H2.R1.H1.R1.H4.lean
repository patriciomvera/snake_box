import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21511 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900818886352912436) (lf 90117) (lf 90117)) (node (lf 12148170915) (lf 1080989263351119972) (lf 12148170915) (lf 12148170915)) (lf 15772459235) (lf 3342675)) (node (node (lf 647185) (lf 1026920777310109750) (lf 647185) (lf 647185)) (node (lf 21475369022) (lf 1130507970007253012) (lf 21475369022) (lf 21475369022)) (lf 69826438324303) (lf 12080734260)) (node (node (lf 118209782161559) (lf 1117019159478976570) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535388921925) (lf 16442392614) (lf 44535388921925) (lf 44535388921925)) (lf 2039929) (lf 119856968712216)) (node (node (lf 55528894275589) (lf 15435874380) (lf 55528894275589) (lf 55528894275589)) (node (lf 66526426882073) (lf 5682263784414951669772) (lf 66526426882073) (lf 66526426882073)) (lf 3162391) (lf 98967589650476))) (node (node (node (lf 1597579) (lf 1008905279020564532) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 16441966600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13208400242012121219110) (lf 3408231)) (node (node (lf 5435957261) (lf 981884782781349942) (lf 5435957261) (lf 5435957261)) (node (lf 1859779) (lf 1130514567211335702) (lf 1859779) (lf 1859779)) (lf 1080995317645164718) (lf 13422362635)) (node (node (lf 1253525) (lf 1008911876090331200) (lf 1253525) (lf 1253525)) (node (lf 1712335) (lf 138001460478000) (lf 1712335) (lf 1712335)) (lf 1941693) (lf 6715425576528734748700)) (node (node (lf 90068884532267570048622602) (lf 131955757547606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232909840411) (lf 8781559983183671934988) (lf 52232909840411) (lf 52232909840411)) (lf 3162407) (lf 7379562415175108132908))) (node (node (node (lf 10000375941) (lf 1053941277307781172) (lf 10000375941) (lf 10000375941)) (node (lf 2039961) (lf 16845045768) (lf 2039961) (lf 2039961)) (lf 2040037) (lf 3482023)) (node (node (lf 12013707411) (lf 1035933474257109050) (lf 12013707411) (lf 12013707411)) (node (lf 15503909071) (lf 1130517866014703642) (lf 15503909071) (lf 15503909071)) (lf 2056437) (lf 1053962166686400519)) (node (node (lf 1946378253) (lf 1008911878103760960) (lf 1946378253) (lf 1946378253)) (node (lf 123709085573321) (lf 134702925807678) (lf 123709085573321) (lf 123709085573321)) (lf 3195139) (lf 981870486714007580)) (node (node (lf 1062952877763674252) (lf 126459138850916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 69825498701903) (lf 882809985133166640) (lf 69825498701903) (lf 69825498701903)) (lf 3375413) (lf 125355869110316))) (node (node (node (lf 1155211) (lf 864791189114060854) (lf 1155211) (lf 1155211)) (node (lf 69823350956091) (lf 137998104920076) (lf 69823350956091) (lf 69823350956091)) (lf 9224444023324234498218) (lf 3383707)) (node (node (lf 99516339626131) (lf 15435874362) (lf 99516339626131) (lf 99516339626131)) (node (lf 50033081294923) (lf 138002668584996) (lf 50033081294923) (lf 50033081294923)) (lf 2007221) (lf 7084369463003828371480)) (node (node (lf 12953297041) (lf 1053952271081635912) (lf 12953297041) (lf 12953297041)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 119857237147676)) (node (node (lf 130854635823274) (lf 1035945570495938646) (lf 130854635823274) (lf 130854635823274)) (lf 1843297) (lf 3440961) (lf 9150611975841031946284)))) (node (node (node (node (lf 155659) (lf 1053941275965210676) (lf 155659) (lf 155659)) (node (lf 819754100241744018) (lf 1080990362862747750) (lf 819754100241744018) (lf 819754100241744018)) (lf 15504007363) (lf 3277145)) (node (node (lf 647199) (lf 117659958689846) (lf 647199) (lf 647199)) (node (lf 1581245) (lf 1130517865612050452) (lf 1581245) (lf 1581245)) (lf 110621361578709332299202606) (lf 5100748811)) (node (node (lf 963870386017198226) (lf 1117024657037197370) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 42336231399437) (lf 134706147213350) (lf 42336231399437) (lf 42336231399437)) (lf 25233924184) (lf 128653061865496)) (node (node (lf 56628540203047) (lf 1032268) (lf 56628540203047) (lf 56628540203047)) (node (lf 66526426767385) (lf 666609713886167052) (lf 66526426767385) (lf 66526426767385)) (lf 3326231) (lf 7084369473998944649260))) (node (node (node (lf 873787397950750852) (lf 123157382692916) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 135802505322647) (lf 134701583253512) (lf 135802505322647) (lf 135802505322647)) (lf 16040911075) (lf 3391851)) (node (node (lf 1187981) (lf 9150620988537844842550) (lf 1187981) (lf 1187981)) (node (lf 55530505183301) (lf 1130525562327777302) (lf 55530505183301) (lf 55530505183301)) (lf 202317723713616) (lf 8456339467)) (node (node (lf 50031738740763) (lf 117660629778496) (lf 50031738740763) (lf 50031738740763)) (node (lf 14966972619) (lf 138002265882672) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382) (lf 9150395794262824747036)) (node (node (lf 783720904639398026) (lf 125358956118106) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1126021967331803290) (lf 7674755343157132083220) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309863) (lf 900814488574951468))) (node (node (node (lf 73735) (lf 100060658876470) (lf 73735) (lf 73735)) (node (lf 1414164371814629402) (lf 138004682096648) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2040009) (lf 3252619)) (node (node (lf 14161207443) (lf 109956263641146) (lf 14161207443) (lf 14161207443)) (node (lf 126458200178888) (lf 16441983012) (lf 126458200178888) (lf 126458200178888)) (lf 2056439) (lf 128651317035019)) (node (node (lf 12684861595) (lf 1026926276613275712) (lf 12684861595) (lf 12684861595)) (node (lf 1080987069898670280) (lf 1130534361105285182) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3260675) (lf 7896071240443822080028)) (node (node (lf 3288719399) (lf 15301853284) (lf 3288719399) (lf 3288719399)) (node (lf 105784551419033653416149022) (lf 114355115524144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869) (lf 136350985551916))) (node (node (node (lf 42334217805837) (lf 8265006136212335362102) (lf 42334217805837) (lf 42334217805837)) (node (lf 69823216705591) (lf 1130514566540247052) (lf 69823216705591) (lf 69823216705591)) (lf 15906726117) (lf 3539327)) (node (node (lf 810731505810817156) (lf 1032250) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 58829979639883) (lf 134706147213348) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 10201022488)) (node (node (lf 15100747921) (lf 123158724870216) (lf 15100747921) (lf 15100747921)) (node (lf 52232775720983) (lf 138004682096728) (lf 52232775720983) (lf 52232775720983)) (lf 3178765) (lf 128653330300956)) (node (node (lf 62126769446929) (lf 8855464095949909688410) (lf 62126769446929) (lf 62126769446929)) (lf 15101321425) (lf 3178821) (lf 9150638997438796218412)))) (node (node (node (node (lf 548899) (lf 105565196386356) (lf 548899) (lf 548899)) (node (lf 169328347856916) (lf 1117024657439916144) (lf 169328347856916) (lf 169328347856916)) (lf 195719848542276) (lf 3318163)) (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (node (lf 5570601027) (lf 1130488178931875862) (lf 5570601027) (lf 5570601027)) (lf 132507192090799) (lf 128652189450298)) (node (node (lf 13745439023113) (lf 109964048269376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1695823) (lf 1130507971483648042) (lf 1695823) (lf 1695823)) (lf 2105595) (lf 8855401009271242670104)) (node (node (lf 10847144912193109417990) (lf 1053965465221333068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12691900407449987383320) (lf 7674512144379207122956) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244315) (lf 819749698637578284))) (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (node (lf 16711688375) (lf 134702925594632) (lf 16711688375) (lf 16711688375)) (lf 16712081639) (lf 3260783)) (node (node (lf 1543675923) (lf 9150666024534118629430) (lf 1543675923) (lf 1543675923)) (node (lf 125357748953282) (lf 137999044345882) (lf 125357748953282) (lf 125357748953282)) (lf 16175177937) (lf 15033171975)) (node (node (lf 85232590957989897410068490) (lf 126456722931776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16040845519) (lf 16845045808) (lf 16040845519) (lf 16040845519)) (lf 17249018081) (lf 7379517370382741323804)) (node (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 745549) (lf 855766398478565398) (lf 745549) (lf 745549)) (lf 3244331) (lf 900814491930394668))) (node (node (node (lf 79791760533807327459983364) (lf 1008906378532044854) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953559197) (lf 1130485979237498892) (lf 12953559197) (lf 12953559197)) (lf 58830516477995) (lf 3449251)) (node (node (lf 1220629) (lf 123151745384506) (lf 1220629) (lf 1220629)) (node (lf 44535120437257) (lf 16442064932) (lf 44535120437257) (lf 44535120437257)) (lf 2056403) (lf 7084324427007554584600)) (node (node (lf 2080595991) (lf 9150639008433912496192) (lf 2080595991) (lf 2080595991)) (node (lf 1080987069898621072) (lf 1103512763743715396) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3326211) (lf 109961632350236)) (node (node (lf 4228243499) (lf 15436071014) (lf 4228243499) (lf 4228243499)) (node (lf 123710025195735) (lf 936853182003937342) (lf 123710025195735) (lf 123710025195735)) (lf 3359035) (lf 8412697176895033917484))) (node (node (node (lf 95118293082253) (lf 8855301946572114755638) (lf 95118293082253) (lf 95118293082253)) (node (lf 96111964126363120197550110) (lf 1130485979774369812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676909) (lf 85765799510027)) (node (node (lf 30238650343447) (lf 1026940568519524410) (lf 30238650343447) (lf 30238650343447)) (node (lf 99740291233317385788735498) (lf 16442064934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798679) (lf 105563317338136)) (node (node (lf 123158188490896) (lf 131954818023496) (lf 123158188490896) (lf 123158188490896)) (node (lf 14967038103) (lf 107756703318024) (lf 14967038103) (lf 14967038103)) (lf 3162383) (lf 9150566931048665137180)) (node (node (lf 91882494649641645491191824) (lf 9150639022727563657306) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6913040483) (lf 3244363) (lf 1116987274044571692)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 137998641561608) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3424613)) (node (node (lf 113261375783050) (lf 12214845494) (lf 113261375783050) (lf 113261375783050)) (node (lf 14161584323) (lf 134700241125398) (lf 14161584323) (lf 14161584323)) (lf 1080995317913796814) (lf 12886040640)) (node (node (lf 1261056275853262868) (lf 900825487046672448) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 6375989323) (lf 138000118513706) (lf 6375989323) (lf 6375989323)) (lf 2105581) (lf 9150666008041444212760)) (node (node (lf 58827831877675) (lf 123159664394326) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586635) (lf 7453250294686092181516) (lf 6107586635) (lf 6107586635)) (lf 3195173) (lf 981879282807029804))) (node (node (node (lf 4630618117) (lf 9150566944242804670516) (lf 4630618117) (lf 4630618117)) (node (lf 1482905) (lf 138002265882632) (lf 1482905) (lf 1482905)) (lf 1892553) (lf 3375473)) (node (node (lf 3422773267) (lf 12885426234) (lf 3422773267) (lf 3422773267)) (node (lf 125357748953220) (lf 134700509560858) (lf 125357748953220) (lf 125357748953220)) (lf 811059) (lf 16107044875)) (node (node (lf 981870491076804746) (lf 12885934144) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 62128917192777) (lf 138004682096688) (lf 62128917192777) (lf 62128917192777)) (lf 17248821441) (lf 819740902544556060)) (node (node (lf 26941055082509) (lf 128657893703776) (lf 26941055082509) (lf 26941055082509)) (node (lf 630813) (lf 1071961172301299748) (lf 630813) (lf 630813)) (lf 3211569) (lf 1026915279751970860))) (node (node (node (lf 106507) (lf 1080963973643714614) (lf 106507) (lf 106507)) (node (lf 864795044384964764) (lf 134699569954828) (lf 864795044384964764) (lf 864795044384964764)) (lf 131407411962059) (lf 3187075)) (node (node (lf 29138736029701) (lf 14362001466) (lf 29138736029701) (lf 29138736029701)) (node (lf 1646789) (lf 134703328296996) (lf 1646789) (lf 1646789)) (lf 1728691) (lf 774702707247513624)) (node (node (lf 6375596055) (lf 1116998269160849472) (lf 6375596055) (lf 6375596055)) (node (lf 5839151123) (lf 1130525565817438282) (lf 5839151123) (lf 5839151123)) (lf 3547567) (lf 1026906483658948636)) (node (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 123160269373654) (lf 3211583) (lf 9150566939844758159404))) (node (node (node (lf 774704907479523466) (lf 109963377180726) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105565935550638) (lf 137998641709076) (lf 105565935550638) (lf 105565935550638)) (lf 69826572574827) (lf 11543085067)) (node (node (lf 84023517438318590189256710) (lf 119855223881786) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1053955576127045770) (lf 134703730999334) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577781975) (lf 109961363914776)) (node (node (lf 2886000675) (lf 14362001484) (lf 2886000675) (lf 2886000675)) (node (lf 66526963769431) (lf 104459510726664) (lf 66526963769431) (lf 66526963769431)) (lf 3293455) (lf 1026906485403975708)) (node (node (lf 3959857203) (lf 1117012562812010586) (lf 3959857203) (lf 3959857203)) (lf 6913024067) (lf 3244369) (lf 8043600170231632674868))))) (node (node (node (node (node (lf 155653) (lf 12080070708) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 1117018060370149476) (lf 12148170899) (lf 12148170899)) (lf 15369789635) (lf 3178841)) (node (node (lf 253963) (lf 1053942375476985910) (lf 253963) (lf 253963)) (node (lf 175926223028272) (lf 1103489670777962516) (lf 175926223028272) (lf 175926223028272)) (lf 69826438291503) (lf 864791188308672519)) (node (node (lf 118209782145171) (lf 126452293746746) (lf 118209782145171) (lf 118209782145171)) (node (lf 5436448843) (lf 16845045798) (lf 5436448843) (lf 5436448843)) (lf 206716307161176) (lf 123155503644696)) (node (node (lf 10773132750418740527108) (lf 15704342604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 66526963769417) (lf 666609713080860684) (lf 66526963769417) (lf 66526963769417)) (lf 3227927) (lf 8633886968994110799916))) (node (node (node (lf 1335443) (lf 98964502839348) (lf 1335443) (lf 1335443)) (node (lf 11437512780695877238806) (lf 16844619784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1892579) (lf 3424615)) (node (node (lf 3288473609) (lf 9150611981338590085174) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 1103496267982045206) (lf 14161633475) (lf 14161633475)) (lf 1076488969238724782) (lf 622599)) (node (node (lf 1269787) (lf 1035933474257207360) (lf 1269787) (lf 1269787)) (node (lf 14966989007) (lf 134703328297008) (lf 14966989007) (lf 14966989007)) (lf 1153058959936815292) (lf 810733699934355484)) (node (node (lf 90068884532267569981440010) (lf 136353804124246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610245001371) (lf 7010456383720266088468) (lf 122610245001371) (lf 122610245001371)) (lf 3211559) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 1080962875072053300) (lf 13221601413) (lf 13221601413)) (node (lf 1116998272919437464) (lf 134705073340424) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 1876169) (lf 3539313)) (node (node (lf 14161191059) (lf 1053947873035026490) (lf 14161191059) (lf 14161191059)) (node (lf 117661570236610) (lf 137999044771866) (lf 117661570236610) (lf 117661570236610)) (lf 2007267) (lf 119856096591962)) (node (node (lf 1946329101) (lf 8634103152771341254720) (lf 1946329101) (lf 1946329101)) (node (lf 132506252353743) (lf 138001460691006) (lf 132506252353743) (lf 132506252353743)) (lf 3219847) (lf 1008892084880883740)) (node (node (lf 129754989961356) (lf 128658162139236) (lf 129754989961356) (lf 129754989961356)) (node (lf 69825364451415) (lf 1071961172301299760) (lf 69825364451415) (lf 69825364451415)) (lf 3391797) (lf 126455380754476))) (node (node (node (lf 1269899) (lf 105565330604086) (lf 1269899) (lf 1269899)) (node (lf 35738356211759) (lf 1103486371706159116) (lf 35738356211759) (lf 35738356211759)) (lf 9224435015574619766954) (lf 3408255)) (node (node (lf 99516339626117) (lf 15704342586) (lf 99516339626117) (lf 99516339626117)) (node (lf 58829174317131) (lf 16442392612) (lf 58829174317131) (lf 58829174317131)) (lf 8523817079) (lf 100065759117336)) (node (node (lf 15100780689) (lf 109959619117128) (lf 15100780689) (lf 15100780689)) (node (lf 14698569923) (lf 134705073340504) (lf 14698569923) (lf 14698569923)) (lf 3260681) (lf 123155772080156)) (node (node (lf 35737416605713) (lf 9150666042126304673878) (lf 35737416605713) (lf 35737416605713)) (lf 6510338137) (lf 3473729) (lf 1026915281496997932)))) (node (node (node (node (lf 286731) (lf 1080962874132086836) (lf 286731) (lf 286731)) (node (lf 1482805) (lf 1117019159881777254) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 3162463)) (node (node (lf 647215) (lf 119858981978166) (lf 647215) (lf 647215)) (node (lf 2105537) (lf 1130525562193559572) (lf 2105537) (lf 2105537)) (lf 110621361574202983892762670) (lf 475143)) (node (node (lf 117659959230615) (lf 131949851967546) (lf 117659959230615) (lf 117659959230615)) (node (lf 5436448837) (lf 138004682096678) (lf 5436448837) (lf 5436448837)) (lf 2040055) (lf 131951596797976)) (node (node (lf 10846928735012479320070) (lf 1026940568519524428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12691900407449987498056) (lf 7010429357724455305228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3490073) (lf 7379517379178834346028))) (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161174) (lf 138000118136840) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577847527) (lf 3441003)) (node (node (lf 14026940557) (lf 1035927978309894198) (lf 14026940557) (lf 14026940557)) (node (lf 11953832472922519257092) (lf 1103512760656707606) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 202317723713584) (lf 14362001415)) (node (node (lf 85231410240267290920763402) (lf 119859653066816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16040714443) (lf 134704133701680) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310) (lf 810733703289798684)) (node (node (lf 1053937981860438154) (lf 126458467762266) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1126020317460381850) (lf 82469277958166) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326247) (lf 109962706092076))) (node (node (node (lf 188423) (lf 12214288438) (lf 188423) (lf 188423)) (node (lf 1414164371814563866) (lf 1103463281961631756) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1117024664420122824) (lf 3375481)) (node (node (lf 12013756563) (lf 13422362682) (lf 12013756563) (lf 12013756563)) (node (lf 126458200178882) (lf 16844636196) (lf 126458200178882) (lf 126458200178882)) (lf 2023651) (lf 128652189614186)) (node (node (lf 86322065875085) (lf 9150620994035402981440) (lf 86322065875085) (lf 86322065875085)) (node (lf 1008921229322158224) (lf 1103496271069052996) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3285391) (lf 8043645193033766928412)) (node (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (node (lf 105785658228184424664121374) (lf 7674728344649111994430) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359031) (lf 11543756844))) (node (node (node (lf 80999653353768227677749252) (lf 8412580088802280210486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 69823216705567) (lf 1103496267310956556) (lf 69823216705567) (lf 69823216705567)) (lf 15906726061) (lf 10200743943)) (node (node (lf 810733705035423876) (lf 981902372551442490) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 58829979607107) (lf 138004682096676) (lf 58829979607107) (lf 58829979607107)) (lf 8523800679) (lf 981868287690752024)) (node (node (lf 15101075609) (lf 125357748158536) (lf 15101075609) (lf 15101075609)) (node (lf 52232641470487) (lf 1130534363252768862) (lf 52232641470487) (lf 52232641470487)) (lf 3195149) (lf 131951865233436)) (node (node (lf 11215908654132681342992) (lf 8634112174264247173210) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 17248821457) (lf 3342661) (lf 1053936879261270060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633941016587685855284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170901) (lf 134699569741832) (lf 12148170901) (lf 12148170901)) (lf 195719848542244) (lf 3342687)) (node (node (lf 1433739) (lf 128655075131446) (lf 1433739) (lf 1433739)) (node (lf 5570650179) (lf 137998775910422) (lf 5570650179) (lf 5570650179)) (lf 132507192058031) (lf 105558217064459)) (node (node (lf 48929945346069) (lf 7896107289032050409536) (lf 48929945346069) (lf 48929945346069)) (node (lf 5436465227) (lf 1130511270018580522) (lf 5436465227) (lf 5436465227)) (lf 2056429) (lf 8855464059666025971736)) (node (node (lf 88859811120685952352403462) (lf 1117015860944044108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1794139) (lf 666609716570521612) (lf 1794139) (lf 1794139)) (lf 3277083) (lf 864785690750566444))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (node (lf 1499289) (lf 138001460477960) (lf 1499289) (lf 1499289)) (lf 16175128777) (lf 3285391)) (node (node (lf 1812111379) (lf 1080963974583681078) (lf 1812111379) (lf 1812111379)) (node (lf 109964384813188) (lf 134700509478938) (lf 109964384813188) (lf 109964384813188)) (lf 1153054011731837136) (lf 15033171979)) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (node (lf 1712209) (lf 134705073340464) (lf 1712209) (lf 1712209)) (lf 17249018049) (lf 819740899189112860)) (node (node (lf 26941055131685) (lf 14630764634) (lf 26941055131685) (lf 26941055131685)) (node (lf 745501) (lf 882787996242837526) (lf 745501) (lf 745501)) (lf 3260715) (lf 11543347244))) (node (node (node (lf 9740205138888510980100) (lf 1026920777309962294) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12685058221) (lf 1130488178260787212) (lf 12685058221) (lf 12685058221)) (lf 1630363545429098570) (lf 3473785)) (node (node (lf 29138736029715) (lf 128649974612026) (lf 29138736029715) (lf 29138736029715)) (node (lf 48933166948361) (lf 16844718116) (lf 48933166948361) (lf 48933166948361)) (lf 2056371) (lf 94568200896536)) (node (node (lf 4228112411) (lf 1053947874377547840) (lf 4228112411) (lf 4228112411)) (node (lf 1728595) (lf 1130534361507938372) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 8043681221830785957916)) (node (node (lf 7449468971) (lf 131957099724906) (lf 7449468971) (lf 7449468971)) (node (lf 123710025195727) (lf 8781587032269226901566) (lf 123710025195727) (lf 123710025195727)) (lf 3391803) (lf 8486484153190006341676))) (node (node (node (lf 95118293049477) (lf 9150449851752004452406) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565935550638) (lf 1130488178797658132) (lf 105565935550638) (lf 105565935550638)) (lf 1080994218402152620) (lf 864776894657298443)) (node (node (lf 47832447000599) (lf 1035947767908483130) (lf 47832447000599) (lf 47832447000599)) (node (lf 129207314800843) (lf 16844718118) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647) (lf 8265006119719660945432)) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 16577650839) (lf 114354578391048) (lf 16577650839) (lf 16577650839)) (lf 3211535) (lf 8412724189696705167388)) (node (node (lf 11216124835161333678096) (lf 1053962168028708954) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7181475939) (lf 3342667) (lf 819754092120686644)))) (node (node (node (node (lf 1597573) (lf 8486403092794760036404) (lf 1597573) (lf 1597573)) (node (lf 30239992635415) (lf 134700240912392) (lf 30239992635415) (lf 30239992635415)) (lf 61029808365607) (lf 3457381)) (node (node (lf 1187857) (lf 8412697182392592056374) (lf 1187857) (lf 1187857)) (node (lf 15235326147) (lf 137998776008726) (lf 15235326147) (lf 15235326147)) (lf 1080995317913796782) (lf 1053947873035026443)) (node (node (lf 1261056275853262856) (lf 12885524544) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 7449731147) (lf 1130525563669954602) (lf 7449731147) (lf 7449731147)) (lf 2105533) (lf 1116976278928293912)) (node (node (lf 58827831894059) (lf 125358687682646) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586587) (lf 909804095509233676) (lf 6107586587) (lf 6107586587)) (lf 3227941) (lf 1053936877918699564))) (node (node (node (lf 2483200005) (lf 981883683269722164) (lf 2483200005) (lf 2483200005)) (node (lf 2039989) (lf 134704133701640) (lf 2039989) (lf 2039989)) (lf 16175112393) (lf 3408241)) (node (node (lf 5570256915) (lf 981890277923356730) (lf 5570256915) (lf 5570256915)) (node (lf 14430101705) (lf 137999044444186) (lf 14430101705) (lf 14430101705)) (lf 679987) (lf 16643981319)) (node (node (lf 119857170497674) (lf 963875881829974080) (lf 119857170497674) (lf 119857170497674)) (node (lf 101553310987325458780586000) (lf 1130511271360757822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1157561459784024256) (lf 900805692213379100)) (node (node (lf 130303739125901) (lf 131956428636256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1826911) (lf 882809985133166630) (lf 1826911) (lf 1826911)) (lf 3244337) (lf 117659287601196))) (node (node (node (lf 221195) (lf 1116992771199549494) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 137998104838156) (lf 1564735) (lf 1564735)) (lf 131407411962027) (lf 3219847)) (node (node (lf 29139004465157) (lf 14630469690) (lf 29139004465157) (lf 29139004465157)) (node (lf 1712329) (lf 134703730999332) (lf 1712329) (lf 1712329)) (lf 9224480056518695862450) (lf 7084360455804573614104)) (node (node (lf 6375858207) (lf 13422395464) (lf 6375858207) (lf 6375858207)) (node (lf 12470404365078690807826) (lf 1130534361910591562) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3383707) (lf 1116978477548535836)) (node (node (lf 12819226795) (lf 16107159664) (lf 12819226795) (lf 12819226795)) (lf 123160269373646) (lf 3350935) (lf 981879285223211052))) (node (node (node (lf 774704907278172292) (lf 8043681236124437119030) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819284142) (lf 1130496974890811412) (lf 12819284142) (lf 12819284142)) (lf 69826572574823) (lf 1053936880133685292)) (node (node (lf 84023517546404981246148614) (lf 1026943867054456890) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1053962173398212746) (lf 138002265882662) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577781943) (lf 10201169944)) (node (node (lf 124256760709283) (lf 14630469708) (lf 124256760709283) (lf 124256760709283)) (node (lf 53332287348761) (lf 1071961172301299720) (lf 53332287348761) (lf 53332287348761)) (lf 3326223) (lf 1035913684658733084)) (node (node (lf 3557187619) (lf 1053965466563592288) (lf 3557187619) (lf 3557187619)) (lf 6913024035) (lf 3293521) (lf 8633895980591412068404))))) (node (node (node (node (node (lf 286725) (lf 981883680853540916) (lf 286725) (lf 286725)) (node (lf 12282388643) (lf 9150639029324633423974) (lf 12282388643) (lf 12282388643)) (lf 15369789603) (lf 3211609)) (node (node (lf 253959) (lf 1116992771199696950) (lf 253959) (lf 253959)) (node (lf 21475369008) (lf 1130514567077117972) (lf 21475369008) (lf 21475369008)) (lf 110620845065368920025317422) (lf 864791188308672523)) (node (node (lf 100065759912082) (lf 1080992560946430010) (lf 100065759912082) (lf 100065759912082)) (node (lf 44535388921869) (lf 134705073340454) (lf 44535388921869) (lf 44535388921869)) (lf 25233924214) (lf 125354526933016)) (node (node (lf 10773348923200854310916) (lf 16107044940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53332287234073) (lf 666609713215078412) (lf 53332287234073) (lf 53332287234073)) (lf 3277079) (lf 810742499382820908))) (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (node (lf 12282388631) (lf 16441982984) (lf 12282388631) (lf 12282388631)) (lf 1958119) (lf 3457383)) (node (node (lf 5435957257) (lf 1026920779055136822) (lf 5435957257) (lf 5435957257)) (node (lf 55530236715075) (lf 1130517865746268182) (lf 55530236715075) (lf 55530236715075)) (lf 1974385) (lf 1138764)) (node (node (lf 32437673631771) (lf 1080969471202000960) (lf 32437673631771) (lf 32437673631771)) (node (lf 16040730831) (lf 138001863180336) (lf 16040730831) (lf 16040730831)) (lf 69826438225983) (lf 98966515908636)) (node (node (lf 129204361732267) (lf 14362329174) (lf 129204361732267) (lf 129204361732267)) (node (lf 1126021967331868874) (lf 7231979442191768993812) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227943) (lf 9150449846254446313516))) (node (node (node (lf 13221666949) (lf 864791188308705334) (lf 13221666949) (lf 13221666949)) (node (lf 34638576050203) (lf 138003608223752) (lf 34638576050203) (lf 34638576050203)) (lf 2040049) (lf 3359091)) (node (node (lf 10403111059) (lf 1116998268757737530) (lf 10403111059) (lf 10403111059)) (node (lf 126457663258818) (lf 1130525562596212762) (lf 126457663258818) (lf 126457663258818)) (lf 2007251) (lf 1053968763756265479)) (node (node (lf 10537361557) (lf 8855464081656258527296) (lf 10537361557) (lf 10537361557)) (node (lf 132506252353737) (lf 1130525565012131902) (lf 132506252353737) (lf 132506252353737)) (lf 3227907) (lf 864776895462899740)) (node (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (node (lf 69825364451359) (lf 936856480001851440) (lf 69825364451359) (lf 69825364451359)) (lf 3424565) (lf 128654404042796))) (node (node (node (lf 1400971) (lf 7896071254737473241142) (lf 1400971) (lf 1400971)) (node (lf 35738356211743) (lf 1130507969470382092) (lf 35738356211743) (lf 35738356211743)) (lf 9224444022773874507946) (lf 3441023)) (node (node (lf 702645114753925252) (lf 16107044922) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 50032947060803) (lf 134705073340452) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495) (lf 819738703521300504)) (node (node (lf 15101075613) (lf 117661166649416) (lf 15101075613) (lf 15101075613)) (node (lf 14698569875) (lf 138003608223832) (lf 14698569875) (lf 14698569875)) (lf 3293449) (lf 125354795368476)) (node (node (lf 62126769446957) (lf 8634085152666482901082) (lf 62126769446957) (lf 62126769446957)) (lf 53332690018385) (lf 3522881) (lf 9150620983040286703660)))) (node (node (node (node (lf 286739) (lf 98964502691892) (lf 286739) (lf 286739)) (node (lf 29140480991253) (lf 9150666053121420951658) (lf 29140480991253) (lf 29140480991253)) (lf 1876069) (lf 3211615)) (node (node (lf 81605370723245044590002182) (lf 123157516910646) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1597507) (lf 1103512760522489876) (lf 1597507) (lf 1597507)) (lf 132507192090855) (lf 475147)) (node (node (lf 117659959222418) (lf 136347898544186) (lf 117659959222418) (lf 117659959222418)) (node (lf 44535388872717) (lf 134701583302698) (lf 44535388872717) (lf 44535388872717)) (lf 2056427) (lf 136349643374616)) (node (node (lf 10847144907794593103878) (lf 1053962166686400588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12691792317210438467608) (lf 7231790286609372577804) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162395) (lf 100067101294636))) (node (node (node (lf 872488965) (lf 126455917625396) (lf 872488965) (lf 872488965)) (node (lf 1499317) (lf 16442064904) (lf 1499317) (lf 1499317)) (lf 16711999717) (lf 3457387)) (node (node (lf 1712273) (lf 9150639002936354357302) (lf 1712273) (lf 1712273)) (node (lf 125907571876035) (lf 1130534358420930582) (lf 125907571876035) (lf 125907571876035)) (lf 202317723467824) (lf 14362001419)) (node (node (lf 85232590831888008332066826) (lf 123158187999296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1827023) (lf 138002668585008) (lf 1827023) (lf 1827023)) (lf 1720444884026638398) (lf 819740897981153308)) (node (node (lf 1053936882281627786) (lf 128657491050586) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9224371956382669815962) (lf 82469277974550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411) (lf 8043681230626878980140))) (node (node (node (lf 319495) (lf 963870381587251254) (lf 319495) (lf 319495)) (node (lf 1414162721943142426) (lf 1130484879725854732) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1925227) (lf 3408249)) (node (node (lf 14161240211) (lf 1008916274136809530) (lf 14161240211) (lf 14161240211)) (node (lf 1646665) (lf 134701583253540) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 85772107743256)) (node (node (lf 10537312397) (lf 1035933475868033088) (lf 10537312397) (lf 10537312397)) (node (lf 1080978823360086160) (lf 134703328460868) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3293443) (lf 8265006121918684200988)) (node (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 105785658228184424395685918) (lf 882809986475393086) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424567) (lf 9150548925446248644652))) (node (node (node (lf 81000833945388945089052676) (lf 8486367065097252634678) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823216672815) (lf 134699570364428) (lf 69823216672815) (lf 69823216672815)) (lf 16175177957) (lf 10200743947)) (node (node (lf 1237015) (lf 1080981565829988410) (lf 1237015) (lf 1237015)) (node (lf 99739700883462732043010058) (lf 134701583253542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800663) (lf 1053925882802421784)) (node (node (lf 105563586494608) (lf 126457259802696) (lf 105563586494608) (lf 105563586494608)) (node (lf 14967038163) (lf 666609712007053320) (lf 14967038163) (lf 14967038163)) (lf 3244301) (lf 136349911810076)) (node (node (lf 11216124835161333678124) (lf 8855473103149164445786) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 140752589668560) (lf 3162443) (lf 9150666019036560490540)))) (node (node (node (node (lf 1138821) (lf 864790092957876276) (lf 1138821) (lf 1138821)) (node (lf 12685058197) (lf 137998104625160) (lf 12685058197) (lf 12685058197)) (lf 195719848296484) (lf 3375461)) (node (node (lf 1695883) (lf 131953610063926) (lf 1695883) (lf 1695883)) (node (lf 1614019) (lf 137998775926806) (lf 1614019) (lf 1614019)) (lf 131407411994831) (lf 12885426183)) (node (node (lf 48929945346057) (lf 8043681241621995257920) (lf 48929945346057) (lf 48929945346057)) (node (lf 6376005711) (lf 1130514568553513002) (lf 6376005711) (lf 6376005711)) (lf 2056381) (lf 1026904286380720152)) (node (node (lf 1400875) (lf 123153758814284) (lf 1400875) (lf 1400875)) (node (lf 6376087627) (lf 8191020978444014092300) (lf 6376087627) (lf 6376087627)) (lf 3293467) (lf 900814488306401324))) (node (node (node (lf 1409392645) (lf 12080627764) (lf 1409392645) (lf 1409392645)) (node (lf 2039991) (lf 134703328296968) (lf 2039991) (lf 2039991)) (lf 1974503) (lf 3309935)) (node (node (lf 5570207763) (lf 1116992771602710582) (lf 5570207763) (lf 5570207763)) (node (lf 1026930679425286276) (lf 137999044362266) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 974947) (lf 15301640203)) (node (node (lf 85772310036618) (lf 131954281152576) (lf 85772310036618) (lf 85772310036618)) (node (lf 62127843418185) (lf 138003608223792) (lf 62127843418185) (lf 62127843418185)) (lf 17248952545) (lf 100066027552796)) (node (node (lf 26941055131661) (lf 125359358771296) (lf 26941055131661) (lf 26941055131661)) (node (lf 794701) (lf 7453250302382673575962) (lf 794701) (lf 794701)) (lf 3309867) (lf 981879282807177260))) (node (node (node (lf 9740205143286557491204) (lf 1035927976698921014) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685058205) (lf 134699569938444) (lf 12685058205) (lf 12685058205)) (lf 1630363545429098538) (lf 3506553)) (node (node (lf 29139004465171) (lf 131948912148538) (lf 29139004465171) (lf 29139004465171)) (node (lf 48933703852041) (lf 134702925594660) (lf 48933703852041) (lf 48933703852041)) (lf 1859795) (lf 8043555118842196099096)) (node (node (lf 6375596059) (lf 9150666030031676768320) (lf 6375596059) (lf 6375596059)) (node (lf 6107619411) (lf 1130517869235929162) (lf 6107619411) (lf 6107619411)) (lf 3482023) (lf 8265042150715703230492)) (node (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (lf 123710025162959) (lf 3473723) (lf 8634058105779951190060))) (node (node (node (lf 702640716170477700) (lf 864791192469504054) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886466742) (lf 134700106809364) (lf 12886466742) (lf 12886466742)) (lf 1957999) (lf 10470121500)) (node (node (lf 30238650327059) (lf 1053962166686400570) (lf 30238650327059) (lf 30238650327059)) (node (lf 129207314768067) (lf 138001460477990) (lf 129207314768067) (lf 129207314768067)) (lf 7986667575) (lf 8412580072309605793816)) (node (node (lf 2617548835) (lf 13422805064) (lf 2617548835) (lf 2617548835)) (node (lf 1108007568553951382) (lf 5905973256) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244303) (lf 9150593952646429409308)) (node (node (lf 1466419) (lf 9150666044325327929434) (lf 1466419) (lf 1466419)) (lf 6778806339) (lf 3391821) (lf 7379517383576880857140)))) (node (node (node (node (lf 1204363) (lf 900818889976905780) (lf 1204363) (lf 1204363)) (node (lf 34638307581975) (lf 137998775795720) (lf 34638307581975) (lf 34638307581975)) (lf 65428391780391) (lf 3539301)) (node (node (lf 1140957193) (lf 8634058111277509328950) (lf 1140957193) (lf 1140957193)) (node (lf 1663171) (lf 1130507970141470742) (lf 1663171) (lf 1663171)) (lf 8855513644349823500462) (lf 1053947875249963072)) (node (node (lf 10268893333) (lf 963875879145537600) (lf 10268893333) (lf 10268893333)) (node (lf 7449862223) (lf 1130534359763107882) (lf 7449862223) (lf 7449862223)) (lf 2007277) (lf 94568469331996)) (node (node (lf 90067113590792198824411146) (lf 126458199326806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107521051) (lf 7231979437793722482700) (lf 6107521051) (lf 6107521051)) (lf 3260709) (lf 1116987273641410604))) (node (node (node (lf 4630683653) (lf 1026919679543509044) (lf 4630683653) (lf 4630683653)) (node (lf 1581209) (lf 138002668584968) (lf 1581209) (lf 1581209)) (lf 1974501) (lf 3441009)) (node (node (lf 10134659219) (lf 1008911876090232890) (lf 10134659219) (lf 10134659219)) (node (lf 15503909065) (lf 1130507970409906202) (lf 15503909065) (lf 15503909065)) (lf 1666396739890462770) (lf 16643981323)) (node (node (lf 1286173) (lf 8265123235300205346880) (lf 1286173) (lf 1286173)) (node (lf 101553901283135817486237712) (lf 1130514569895690302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162371) (lf 85767007715356)) (node (node (lf 129754989961386) (lf 136354475212896) (lf 129754989961386) (lf 129754989961386)) (node (lf 69825498701915) (lf 1071961172301299750) (lf 69825498701915) (lf 69825498701915)) (lf 3260721) (lf 119858310889516))) (node (node (node (lf 352267) (lf 100064014319670) (lf 352267) (lf 352267)) (node (lf 35738356244535) (lf 1130496974353940492) (lf 35738356244535) (lf 35738356244535)) (lf 131407411765419) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 15033172026) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14027399365) (lf 138002265882660) (lf 14027399365) (lf 14027399365)) (lf 2040053) (lf 98966247473176)) (node (node (lf 12953297049) (lf 981894675969966152) (lf 12953297049) (lf 12953297049)) (node (lf 14698602707) (lf 134704133767248) (lf 14698602707) (lf 14698602707)) (lf 3178761) (lf 85770363306012)) (node (node (lf 16040452267) (lf 16644030584) (lf 16040452267) (lf 16040452267)) (lf 123160269340878) (lf 3375425) (lf 9150593961442522431532))) (node (node (node (lf 253969) (lf 12214435894) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 134700106907668) (lf 1581121) (lf 1581121)) (lf 69826438324327) (lf 94566456066055)) (node (node (lf 84023517546408279848181766) (lf 1053967664244621370) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1053962173196812426) (lf 134704133701670) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577650871) (lf 1080947480969445400)) (node (node (lf 55528894275619) (lf 15033172044) (lf 55528894275619) (lf 55528894275619)) (node (lf 66526426882121) (lf 107758045659144) (lf 66526426882121) (lf 66526426882121)) (lf 3195157) (lf 1116978477951549468)) (node (node (lf 3557187603) (lf 9150639028225121796196) (lf 3557187603) (lf 3557187603)) (lf 7181459523) (lf 3342673) (lf 819754096684089396))))) (node (node (node (node (node (lf 548869) (lf 1035926877187293236) (lf 548869) (lf 548869)) (node (lf 12282388627) (lf 9150666050922397696102) (lf 12282388627) (lf 12282388627)) (lf 15772475619) (lf 3227993)) (node (node (lf 385055) (lf 100064014467126) (lf 385055) (lf 385055)) (node (lf 1581247) (lf 1103496267847827476) (lf 1581247) (lf 1581247)) (lf 110621361578709332567638062) (lf 1053942375476805643)) (node (node (lf 117657945956498) (lf 128651317035066) (lf 117657945956498) (lf 117657945956498)) (node (lf 5167996997) (lf 138003608223782) (lf 5167996997) (lf 5167996997)) (lf 206716307161176) (lf 126454038577176)) (node (node (lf 56628540137507) (lf 16643981388) (lf 56628540137507) (lf 56628540137507)) (node (lf 66526963769369) (lf 6272559594774731063308) (lf 66526963769369) (lf 66526963769369)) (lf 3293463) (lf 819749694074175532))) (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (node (lf 12819292311) (lf 16844636168) (lf 12819292311) (lf 12819292311)) (lf 2023655) (lf 3359083)) (node (node (lf 5436219409) (lf 8855473083357955145782) (lf 5436219409) (lf 5436219409)) (node (lf 55530505150531) (lf 137998776336406) (lf 55530505150531) (lf 55530505150531)) (lf 62129856716849) (lf 119856096297036)) (node (node (lf 50031738724379) (lf 105561572606016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695947) (lf 134703730999344) (lf 1695947) (lf 1695947)) (lf 1720444884563640414) (lf 8264952078723155656732)) (node (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (node (lf 1126021967331868826) (lf 882786896731209748) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260711) (lf 864785694911365164))) (node (node (node (lf 107762072780933) (lf 900819985864540214) (lf 107762072780933) (lf 107762072780933)) (node (lf 1414164371814629418) (lf 134706147213320) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1974473) (lf 3391859)) (node (node (lf 12013723795) (lf 105561572507706) (lf 12013723795) (lf 12013723795)) (node (lf 126458200129730) (lf 1130534358689366042) (lf 126458200129730) (lf 126458200129730)) (lf 2007219) (lf 1080992560946429959)) (node (node (lf 10537361549) (lf 9150611986836148224064) (lf 10537361549) (lf 10537361549)) (node (lf 123709085524113) (lf 1103512763341062206) (lf 123709085524113) (lf 123709085524113)) (lf 3252619) (lf 105563585773596)) (node (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 69825364418639) (lf 107758045659184) (lf 69825364418639) (lf 69825364418639)) (lf 3473717) (lf 131952938975276))) (node (node (node (lf 1663115) (lf 8043645207327418089526) (lf 1663115) (lf 1663115)) (node (lf 69823350956087) (lf 1103489670241091596) (lf 69823350956087) (lf 69823350956087)) (lf 16175177963) (lf 3473791)) (node (node (lf 810733705035423890) (lf 16643981370) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 58829979623499) (lf 138003608223780) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 864774695634288664)) (node (node (lf 12953264273) (lf 119860189937736) (lf 12953264273) (lf 12953264273)) (node (lf 1761367) (lf 134706147213400) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 126454307012636)) (node (node (lf 62125695672337) (lf 8634103167064992415834) (lf 62125695672337) (lf 62125695672337)) (lf 6510288977) (lf 3547567) (lf 1035922480751755308)))) (node (node (node (node (lf 548883) (lf 7379562419573154644020) (lf 548883) (lf 548883)) (node (lf 169328347856932) (lf 1117021358905032810) (lf 169328347856932) (lf 169328347856932)) (lf 55531981545509) (lf 3277151)) (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (node (lf 5033730115) (lf 1130534358286712852) (lf 5033730115) (lf 5033730115)) (lf 132507192090831) (lf 128649974464523)) (node (node (lf 1253401) (lf 900825483691229248) (lf 1253401) (lf 1253401)) (node (lf 12248998395249496195084) (lf 138000118186026) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2056411) (lf 10201579544)) (node (node (lf 10847144912192639614982) (lf 1026943867054456908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12691900403601495359512) (lf 7453151215494289850380) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195163) (lf 8633895976193365557292))) (node (node (node (lf 1409359877) (lf 128654940913716) (lf 1409359877) (lf 1409359877)) (node (lf 1581239) (lf 16844718088) (lf 1581239) (lf 1581239)) (lf 1892581) (lf 3244399)) (node (node (lf 1204243) (lf 1053942376819408950) (lf 1204243) (lf 1204243)) (node (lf 125907571875973) (lf 134700509462554) (lf 125907571875973) (lf 125907571875973)) (lf 16175194321) (lf 14630871130)) (node (node (lf 85232590957989897477251082) (lf 125357211287616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1958095) (lf 16442392624) (lf 1958095) (lf 1958095)) (lf 17249018097) (lf 7084369465202851627036)) (node (node (lf 1053937981793255562) (lf 131956025983066) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 794715) (lf 82469278056470) (lf 794715) (lf 794715)) (lf 3195179) (lf 9150485875051465343020))) (node (node (node (lf 9739988966106397196292) (lf 981884780365168694) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953559213) (lf 1103464381473275916) (lf 12953559213) (lf 12953559213)) (lf 61030076604459) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 622650) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933703852101) (lf 138000118136868) (lf 48933703852101) (lf 48933703852101)) (lf 2056419) (lf 702645113209454616)) (node (node (lf 846763051944411276) (lf 8855491103254022799424) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8855446076609906933904) (lf 1103503967650562116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3318163) (lf 900805692481929244)) (node (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 105785658223678075989245982) (lf 8781532989073698357310) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522871) (lf 8265123224305089069100))) (node (node (node (lf 81000834017446539126980612) (lf 8633941017687197483062) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216672799) (lf 1130534357749841932) (lf 69823216672799) (lf 69823216672799)) (lf 16175177901) (lf 10201686040)) (node (node (lf 30238247673875) (lf 1008926169741606970) (lf 30238247673875) (lf 30238247673875)) (node (lf 99740291179273090748661770) (lf 138000118136870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800631) (lf 83571339903000)) (node (node (lf 123155772539024) (lf 128656283091016) (lf 123155772539024) (lf 123155772539024)) (node (lf 14430134423) (lf 82469277843464) (lf 14430134423) (lf 14430134423)) (lf 3326221) (lf 10470015004)) (node (node (lf 11216124826914795126800) (lf 8855491117547673960538) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1859683) (lf 3195211) (lf 1080958477025542188)))) (node (node (node (node (lf 1204357) (lf 900818886621462580) (lf 1204357) (lf 1204357)) (node (lf 1098981675319574676) (lf 134700106678280) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1099008066820260036) (lf 3391845)) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 13624713411) (lf 1130496975025029142) (lf 13624713411) (lf 13624713411)) (lf 131407411994799) (lf 12885426187)) (node (node (lf 48929945329673) (lf 8265042170506912530496) (lf 48929945329673) (lf 48929945329673)) (node (lf 7449747535) (lf 1130517867088445482) (lf 7449747535) (lf 7449747535)) (lf 2105589) (lf 9150638986443679940632)) (node (node (lf 32438747504683) (lf 131949851967564) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376087579) (lf 8781316788803793485836) (lf 6376087579) (lf 6376087579)) (lf 3178789) (lf 11543199788))) (node (node (node (lf 2483134469) (lf 8634058110177997701172) (lf 2483134469) (lf 2483134469)) (node (lf 1581237) (lf 134703730999304) (lf 1581237) (lf 1581237)) (lf 2040039) (lf 3342703)) (node (node (lf 1812127763) (lf 105558217064506) (lf 1812127763) (lf 1812127763)) (node (lf 125357547602052) (lf 1130496975293464602) (lf 125357547602052) (lf 125357547602052)) (lf 974899) (lf 15435874315)) (node (node (lf 119857237680266) (lf 136352327729216) (lf 119857237680266) (lf 119857237680266)) (node (lf 62128917192781) (lf 134706147213360) (lf 62128917192781) (lf 62128917192781)) (lf 17248952513) (lf 8043600157037493141532)) (node (node (lf 24741897609229) (lf 126458870415456) (lf 24741897609229) (lf 24741897609229)) (node (lf 794653) (lf 882809985133166628) (lf 794653) (lf 794653)) (lf 3178801) (lf 1008900880974053420))) (node (node (node (lf 9740205143287027277830) (lf 1053942375476838454) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12684992669) (lf 137998104821772) (lf 12684992669) (lf 12684992669)) (lf 1630361895557480490) (lf 3539321)) (node (node (lf 29139004497941) (lf 8456339514) (lf 29139004497941) (lf 29139004497941)) (node (lf 14027399365) (lf 138001460477988) (lf 14027399365) (lf 14027399365)) (lf 1859763) (lf 8633850929201975492632)) (node (node (lf 4228112407) (lf 1080969472141819968) (lf 4228112407) (lf 4228112407)) (node (lf 5839151171) (lf 138002265997386) (lf 5839151171) (lf 5839151171)) (lf 3514795) (lf 10469605404)) (node (node (lf 7449468967) (lf 15704506474) (lf 7449468967) (lf 7449468967)) (lf 122610245099727) (lf 3522875) (lf 8855419034664868462636))) (node (node (node (lf 774698310208405636) (lf 900819986133090358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886466734) (lf 134700106825748) (lf 12886466734) (lf 12886466734)) (lf 62129856929895) (lf 85770362912779)) (node (node (lf 84022336846697872777953286) (lf 1080983764853276730) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 981897982089117834) (lf 134703328296998) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130775) (lf 864774699795087384)) (node (node (lf 2885984291) (lf 981894678385999944) (lf 2885984291) (lf 2885984291)) (node (lf 53332287348809) (lf 882809985133166600) (lf 53332287348809) (lf 53332287348809)) (lf 3260687) (lf 1008892086894460956)) (node (node (lf 3691421747) (lf 1080983765792981082) (lf 3691421747) (lf 3691421747)) (lf 7181492323) (lf 3178833) (lf 100067638165556)))) (node (node (node (node (lf 1335435) (lf 12080218164) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578662) (lf 137999044263944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1612353545167495266) (lf 3359079)) (node (node (lf 3288473613) (lf 8855419040162426601526) (lf 3288473613) (lf 3288473613)) (node (lf 1728707) (lf 1103489670912180246) (lf 1728707) (lf 1728707)) (lf 1080995317913600174) (lf 13422362631)) (node (node (lf 1253527) (lf 981890277923455040) (lf 1253527) (lf 1253527)) (node (lf 14027448523) (lf 134702925594672) (lf 14027448523) (lf 14027448523)) (lf 2007229) (lf 8043555121041219354652)) (node (node (lf 90068884478223274941366282) (lf 128657222615126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909905947) (lf 7674755338759085572108) (lf 52232909905947) (lf 52232909905947)) (lf 3309861) (lf 94566456180780))) (node (node (node (lf 4630814725) (lf 1035926878798266420) (lf 4630814725) (lf 4630814725)) (node (lf 2040001) (lf 16442392584) (lf 2040001) (lf 2040001)) (lf 16711983305) (lf 3457393)) (node (node (lf 10403094675) (lf 1026926274868150330) (lf 10403094675) (lf 10403094675)) (node (lf 15503909059) (lf 1130514567479771162) (lf 15503909059) (lf 15503909059)) (lf 2023669) (lf 1032203)) (node (node (lf 1946378261) (lf 981890280339488832) (lf 1946378261) (lf 1946378261)) (node (lf 101553901350691461298454544) (lf 1130517868430622782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3187075) (lf 10469457948)) (node (node (lf 1062952877763674252) (lf 15033417824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 69825498701911) (lf 107758045659174) (lf 69825498701911) (lf 69825498701911)) (lf 3309873) (lf 123156845821996))) (node (node (node (lf 614411) (lf 7379562420672666271798) (lf 614411) (lf 614411)) (node (lf 35738356244511) (lf 134699570036748) (lf 35738356244511) (lf 35738356244511)) (lf 9224444023324234498250) (lf 3359103)) (node (node (lf 10182836929063844724740) (lf 15301640250) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1663051) (lf 134704133701668) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 819738698957897752)) (node (node (lf 15100780697) (lf 1008916274136842312) (lf 15100780697) (lf 15100780697)) (node (lf 14430134467) (lf 1130525566220091472) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 117658213859356)) (node (node (lf 16040583343) (lf 8855464093750886432854) (lf 16040583343) (lf 16040583343)) (lf 122610177982670) (lf 3408193) (lf 8634103141776224976940))) (node (node (node (lf 385041) (lf 981884780365316150) (lf 385041) (lf 385041)) (node (lf 175926223028272) (lf 137998641790996) (lf 175926223028272) (lf 175926223028272)) (lf 61030076833839) (lf 12080021515)) (node (node (lf 84023517546408279781031942) (lf 125352782102586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8634058124478159274122) (lf 138002668584998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1117028512710705334) (lf 117657945423896)) (node (node (lf 55528894341157) (lf 15301640268) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106505241) (lf 5534689831825006821388) (lf 48934106505241) (lf 48934106505241)) (lf 3277077) (lf 7379508371979579588652)) (node (node (lf 3959873587) (lf 9150666049822886068324) (lf 3959873587) (lf 3959873587)) (lf 15504023779) (lf 3277139) (lf 864790088797077556))))))
set_option maxRecDepth 524288 in
private def p21511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3c0ed81ae98e708642e74c5997b631623edc50f188a2aec0aa8c6d16690f662e78af30fb61c7c587817914c201640428c7503ae013410c818b0b4a169c2a3854b0aea16146398b2d07b2023404e8a2e98eb143c286831b18162ca21ecc50f07b2311455d815517d22cd2639caf30fb61c7c587817903ae013410c818b0b4e152c2c285a50a8e15d4530805901420c5c04683d9188a2aec0aa8c71166931160318c4498e30cb4637c50f18db0dc41ef43d984322bcc0268a9b18b2056461e86d5166a02bc05f83d914fe0d9c07d8113166131ae05780b7187a2ada634cc0b157d319e027800301ed07c6053831703e1319603581eb0ad6318e32d85b898c3019c18f809898bf160c2dfc6490ae907c604684a70af207c42a7c54f0b7d317602d805d156d316e05380a31479316655d81511535315e55b8151152d315632c8580989f013c3f6c08d0fda1572626c6330b2502160428c478a2a144c0de8c4383b615f2620c1c9009a023461f857504fa151c13a85a50432062a604c12504fa086413a42e785ce16825edc1470da92bae0f58c0903151f7e32c85a08fbb196c2c747db8a2a144c0e143d98a1e0f7c62783d88fb302342c786d98cb615ca36ac50f0cfb018c09b457d850e09da21fc0bd0209021638f8b1d010a2ce40d98aea8787161431985a686ab03dc02783478b020b9e32c855c8337196c2be4085850e09d4113850f03361f6c1438275010a1c7c58e825b155a1f7411a823309da1f6436a852917be2f6a0cdc19b04ea089c38f8b1d078609d428687eb0f3e021421f82e7155a1f7411a822d04660d543f887850db2139c5ed81f9068e192c330864483371c7c58e83c304fa1c7c58e879f0a1a1fac0cd867d00ba02146218b388e3f1434032871e8787311c13e80850a1e01741e18b6b188207145858b39009a1f7a620c27d04f60864585804d02f2073c0c585a10a7e16dc59c8c4103d50f0e02e83c3010a1ebc626827b04322c2c0268179039e062c2d285470aea0234620cc4116713136287850d0126025c6228c4c988f311c1e1c0850a1e2ab41e18b6b18ae09dc04b81db07be2c741b387dd98aa02bc05b87dc98af0f0c5b58aad00960214287827d18b207140ed8b39163a01743efc7df0f9b2fa45b043c3955a012c042850f0f5e0f0c31f805f07422b1c031813b0f9a02bc58e8c5504fa315c62cc22f04f5315e031850f026e02140e28b39187e027c0a38a6e98ab012c13a82770432071407f8b0b18a7161c0bc818b18a3153c2d4463f8a1e143431f4c4f812e059413b4c4d958e0e8417d8b5a9897198c314c65d0c5131262d4808d0a9e15e2623c22704e931162878c468f9b143438fc1db0355021e5f48b6a810b021456381510f722ab2042c08300fa143c0318137028a04f40a38a8f14de00d4035856b0a8616e4043807d010a09dc13e81eb167104960bc818a810b021c042850f0126025c0ed8c4916162ce458e8b6b02f20f7c1ed8367024a09d410c818b0b4e152c2c2871f158e04ec05780c5017e2ab454780fb02262da238fc151044e2ab2092c087010601f4287827d189607ac56385b70a7e16b40b2819d0252049438f443f8a1e10fc13a827d0f9a024c04b81c503b62c2c59c8b1d009a05e402e8c4500fa07ac2db853f0b5a06746248b6b07b6312c5638129024a059438f4c4b8a1e059409b4c498a1e05640aa8aad158e311e062813a988b09f4621c50f0fbe2d845f48b6b0f5e30fc620c0a3149130fe0f58c39811a30b62db87ed8cb215c23efc50f0a1a029c0f585b70a7e15c404683130c7d1f3621f827a8f5f143c28683190c7f302c5ad4627811e09ea2aac5550c7d156e2718c2d0a5110fe61c850d08821fa461c843f087a1fb221fc50f18721f643f8825b087e134426487af095218e42ad86270cbe14b429483bb078612d43e6845306ea0e8408187dd987a2b1a3d7c7af16d20b3c19c8b530fba10bc3ef443f887e1f2261ec50f1877018c09d4c3984b61f2c5f0c4e317c11f7e14a851105ae0b1419683ec8f73089c2e742e78a1e1f4428687df18162d6c17387b88b9f0a1c13a45598ab2173a60ecc1d0ba130de6138c2d985a197a61ac4e50a0530ce271852a983330642e84c31842230be32685c38cba170a2a9c64f0aa6178413f4c2d8ab6192c2834c2b89c6141a614c55b0bb9309e277852a984b156c2ee828098470a041108c218bba172e33085ca8b8b171414085530bc1307e32f8c1d8cc2170260dc1f70421162e07982208aaf155c2c54c198cc2192a60bc5530b9a088260ac6510b89304e0ed81a898230aac00985e90cb214f2607c52709520d4632f86610c710d261a4809106a130362778267043d0db600b80250565033e1b8836d019d2fbe14e8bee9817019c193829d05fd30262d08c078cb216da602c24f0a45300e319858498030b145ffc423084e136a5fec09500512fee27c832705892fe619382c297ef0cc404c4bf5899613541ba460b8cb2182a5f9c323069d2fc6286890697df019c19382f687d70fac2914bed94720e8452242d786420b5c5f5c29505892fa61f4832307b52f9e128852297cb14142098be38c9a185e32e8616868f0fcc25e434186820d1c04c4be18a0a14a45efc64b17bb198432f4bdb89ce0e042834bd993760de44d04bd789d2141a256c1e509592f560ff825d048d) (ReplayFast.packedGroup 6 0x315c6048a3298af143c62b8abd00c6311454e813b17b602fc5328a81013a04446358049009e157432c85a1024a2bd20a5c0630a1e052a635c0630a1e00b40178a651502052e05f814b0271315e62382770a1a1fee11782370ff5311e0ef8068988707fc1348248988314340ef8325187312bc24f465f8cc2197c6194c3183f20924617c5d10cc2192c2824bed956e113c55f43c597da287a094c31106560c941988129187e029c5af8b5507422b02094c129078a2b12604c069162b077c286832f129d2b76286894e959f0c9404c4a57863230e24a7c4a3086a127a3f4c22702091b6604686d90b5d15862b087e914b92106287850d18162c523c1c6490b491b5e08880f68c5f028c04f8a148ac306e40da8ace8a8f19242b04543809a1e0a29fc44f15f5024e025808d18be03fa034c50f0a1a024c0348c3887b3029c04641e78cc21742034c04d03ce024c034808507b20734287850d18162a8456e8a3902ea028c01885430a8e07bc23b818d0b4214fc2ae804f022a2d5a2a3c04d0b6e14fc2d08c730315150e0d881b30e3e2c520f3c09300d2143c28681e7083b302c55041e787b2024c14381e704ea0864042850f0a1a012c605805d039a2bec0bc81250b46150c2d78c89033d079e0f3850f0a1a302a10dc1db04ed079e6218b1483c7143c2868c7881270a1c10d86d7012605e4042844f009a0c6c02f83d9039a143413a8219046a04942d185a50a86151c2d7862f033e06cc0f181e712a2254c4a7848509c610f420d8be51285086e0428093089e30c436b831b00be0f640e6821b02a210740d981b515622f6c52b441d82f201340cf85ad0b5e14fc2a185b70b4630240f5421b82f201340e6850d188202340d985710aea14fc2a385b70b4a3164092841d0432086c13a827d047e08dc0f9847b1082283c1078627985e1412049c08507b201a402f831b0dae30c462380930c4e1c7c635804d039a15f4143808f012e09d410c823302da04f462b8bdb14ba06e45674c5780be143c62b8ab7011a15cc2ba85430a8e163c2c1812d01fe0e841b383df1635024e38f80928c4f1c7c3138c7518ad189e3138c4098eb1c7c61e80bf14f61b5409e804d039a14341438bdb04ea297410c803500d615a42b5853f0a8616842dc819103de11dc23d87ea98631b5c042806907b230c46218a969863017c0e685150a2614340ca844f02f2287454981bd014606cc63f819f0fd611ec2d78c6303dd1fa60d98a568f0700bc02746d7810a0f640348c4315de113c54a85150a2614341438275046608d41168a27037a2b2c0d987eb0fd21e6c36b878309c604440fc8c310a0901a663a80689873302c57d47d58cb615aa362cc3903dd01a604280690faa0f64287850d18161b14644c1b315b9320610c812480d31f546228c5d07b202142278069156a3204641c1b3156132066228179009a07340cf85ad0b5e14fc2a185b70b46049410c827504fa07ac0f6c0a3143d01a604287d500d2113c6408c71160d01a604287d5089e311462e806907b2096c20d8c8303da06cc1ce850f0a1a27cc23d89ef088a10f44f889e7082630cc643cbdd0c2932166388b5e83db05e4026844f039a1454289850d033e16b42d7853f0a8616dc2d18125043209d413e81ed08f606f43f54c83810a1f542278c818742143c28689ac8fab311462e8069010a0f640e6850f0a1a2bbc55b804d181631c40498b1516360c6c0aa83a1011a15c42ba853f0a8e16dc2d286270316086413a827d03e61b0623d847713e5189e0ba8ace80d3311404283d9039a143c2868c0b18e21b0463a8aef16362adc58a831d00be024c0268c7116360554034808d187e15d413e854704ea169410c819080d331c458d83a102aa017c0268069011a024e0518a2a80d306c402f804d0ae615d42a185470b1e17bc2d28191031a086400680110c4e09ec09682ed012604f4034807914b91b066388c45010a0f640e686c10d8a113c63f8ab50faa2c1a63fc05d009a05e462c8c7b833e2b9e2d189eb8cb616ba3eac08507b21b04362844f032a1454289850f0a1a0e840de87d48d8b0174638850d0a1e302c6228abf15f62d640aa8179063a31040518a388d830174638850d0a1e302c62281cd03661b140f386c1157e2bec5ac8155009a316418e8c488b7f16fc2d246c18a1e14342278ae713d6013463f86c093d70c6c573805d13d6151c2d28c59159527ae2ba808d02aa2ac2362cc71188a073463d831b089e121431785470b4a1b1458386c7809a3162362c50f0a1a1b1c21a86c5190227aa363c50f0a1a1b1c4f78c8198b231fe1d08ab498f706cc286850f18162b7263cc06705f531de2ba808c98eb076c113827a98df05cc0d74c5982f206321ecc7b907b11f6e1698b308a9706c403b43d98fb6026c03e83d9010a2bcc0eb804d1536310c5878179145e2f6c6398abb031602dc2d3854b0b0a03dc087811114fe0a1c0a6816c8fb70f640308af3010a31e46218b0f0afa025c3ed8c5918ed1f6e0bc8c7503ae0134287850d188a2aec63d818d0832302c3ed8b29011a113c2b985430bde31bc59a83a113e60bc423d828d13de31f622382c498f7311455d8c7503ae01342d285470aea02340aa8c6f166931e6286805b00ba2aec5878c3d03b6008c0d74c7798ea075c026808d0aea151c2d28c73009a14340c5812502e6)) (q (ReplayFast.packedGroup 6 0x2ab2647c15300b6323a64dc049000e014a12dcc830a1e143412d82fb80ce0ca417d425b9906143c12d8c9b062e0c6c5f48b549937096c0ec8c9980b6054c024808d0aea19242c18c830a1e2c0c1ce8c71065a32645504b038092143c638832d152a0f7c05b836701f204545814b5b80921bb45988a9b022a03f23e6c1d900b6054c2878aef18e20cb464c8a9684b7320c58c850f16b6096c18987cc84b72c2c12d8bf102a6016c2878c71065a2ab464cc3df016e08741b3809296330cc40a98c9318e232445778b19152e325e08a8c95843a0d52649c1cb03aa2bca648c50d03ba253a647c0b7043a024a641c50f0a1a302c6414b49843209ea042c085169132361f083cc9913151c2d84c83872e0e745ac4a61814602745304c7b8a2a144c28680650356026405581c298df106452d4c67864a30e628681dd187131765568b49016e09140984c57953a2a8400782ea8af715ec0464c49811a15c432c855d00a52fb603b8bed158d0bae22782f08023151c2fc400f83a20914007801102620bac0d14c2d8ae20232614cc0901193096287850d063231a2604cc2d03e5301e287850d0632302c59e4bf197e2075c0ec8af497e32c2c0ea8b4895af302c5ac4ad3889e23d2560c3750595296e624818c927f11d403448bb8cba191e32384bc8f37143c3cd825d04ce23e2433c50f10ce24fc13488ba920b01244824271848a09c23f6c5470b75015e3f6805694af0b4c5a14a53852a0b0a4fdc04900ad2416018804e918707440e38b20829700b40178a5b029629e2457c50f0a1a295a1aac049101218442d4818b001a00141aa4809809215942c38c668f5f0c743d745bf8b7e06423cdc50f11420984427441d8a1e143418c841c8ddb2c8410e8a9a8b6b18442da46cb958e091458e46c98ae6023234ecb0f048a2c8234dc2e505091a46024809d00d60144347c5470ad91a1e02e819c8cf7045c08a8a708c9f098413f45d382b2055c61982490ba3198c2d6c65d0ba515a631985b28ac317f42ed856e85cb07b42f0426b85b60d3212fcc250ba107b6328864e834315e40464137957a311454e412983f2084203bc077181204a40f681a1188a2a740258b210a1e143409d813717b6008c01280bf027a29945408059013e00d4035856b0ad2196c32c85730b7216b412f81af012e07140ee82ff03de2d2459e84a706362cfc0468be902b22d1212fca6500b22c8458881c7033e05e457a41a1988a14542898c8903422f6c0e141299812143455e825f025209f44fd856117e104a603b8c09157a097c0d085150a2604a40de41f18b5a301c0f5412998122af412f8129157601dc28681dd156a2b1c026867b13ae072c287850d04d209ac2928687158a07c45f48ac084bf04a455d8c09157a072c03b8219156a0134117825f03ba2b1c55d81cb0a1e143433d82e512a609ac2928ac517d22b0434d81f08cf72b1c55d850f0a22144c2868bf10a4a2b145f48ac10966129c48242e58a1a09844eb425f809a2adc62e817918f60492094c129156906862868a530f3504a603b81ed034209f4117823d025107b628a85130a1a019403081bf0cf504a60268abb18122af40e580770a1e143412f81ed115e1a1c44e8ad30b4219642db81eb0136029c04c8ac102522fa45638525158907b612f8c09157a01dc28a85130a1a09a410e81ed0fd5097e6048abd00ee1454289850d0f36215c10e81ed9522041401181af0379068655a804d1576302455e81cb00ee145428785130a1a07b45f888f50f361a4434788c304ce215c56985a90b4a08b411986110c922024376854d0b62068455b81af004e05cc0e180a902da053453982fd11a603640698abf05ca004a0f6cc09156a2aec55e807703da27ec10c804d0396143434e826104be1b2c56985a90b42184432c85790b6e07bc2528ad70d92023256bc50d0622026424f80ad158e0c5c5604ad3809a1434569469d809a143434e81eb0b7619242d28ad3824a062c6378ab694a71fac134878e93f714344fd825d04d2254a4fdc50d115e098443747fb84fe30a42e8456184ce215a03bc0770ac206c46458ad3161d15860d88c8b17b615820cbc1b315ad01de55d81970a1a1a440d887fb011e2ac40d981b9156e294c0d6801900ed22b60f984a509311fee28681970d2206c40d58c83156d0efe27683bf0a55065e60488ad164227ec4568abd0362322c58881970ff6174433085c10366315c63ac1f9041d27ee4568c75043227ec0d88c8b16222b5c0db8bdb14c9322e031850d191531d610c88ad157a27ee623827a915b06c428689fb115a0864134825d0d96254c63a8ab7035a008c55a821d047a04145484c758a1a1b2c0d88c4518ea322e0d68023187931d654b821d15dd22b63fd85d10cc2192c63a8261115931d64fd825b18ea31146454c7382e606b2456c50d115a08bc11a895310262542456c50d115e21bc11f88ad1027138c28247fb98e6096c4fd824d03fe07e46458c4518ea098428687fb0a1a204c116886e991706c42868ab700ca06b40d58019011e2ac455d81b900ee294a4fdc9fb156206cc55d49fb8a1a322c134825d13f6254a569c19517b6158453081b715a527ee287850d13e6018c09b8165075e27ea645c25b188a322428688929913134c264822a98eb134c264850d045622ba639c249049607fc0fc819718af) (q (ReplayFast.packedGroup 6 0xd32015c00f079e016c024833917e202342bc86110c6a15dc319860f0aea19242c1805700562c2c5778b0315fe0c845838c7b04b614941e5808f06ce0f8405d402b801e0f3c02d804906722fc404685710cb216dc0cb80570a1e143434e81e100ca0cdc3238097083200ac03d89f308ee27dc362844703620b1401381ac80f7143c286847d08f601ec47a402b832e016c024808d0ae219642ae802b05ae014c5a982d316d1078619c800f00ae143c0f08b1d16be1f3456985250d8602b404c469d8a1e1444289850d162e12cc5b0864708321b044f6464780ca02342b886590b6e14342df8a5b043205cc3cd81ad036207aa19bc065032e143419b463f835a06c436242dd85ba0d3219bc1af066e06aa228c049011a15d432485a50ae219642db850d024a31bc13388ac8673003c19c83cf82a62d5c652433986720f3c461819700ae016c024808d0ae6196c2c785af08a22bd41228131001a06740d98aca88a315d432485a5064a01242868c59083212bc24c43cf9186065c0078aff167e05e40a9864703662b8219cc197001e143419c832518ce32645888153195a0b34257849f011e0d3219cc197001e143457f8b17167e075403281dd035e06ac0a9833782e606c43234197832e01a40cb800f18822cb20cbc00f165a016c0248b2102a6114459c81d9011a15d42bb85790c9218cc30885830c1e18d41908b21167207640a9805715e60ce459a8b6b04b614945878367079631ec1f0808f017702ec252848905b6106416440bb86420b6c1a7400f80ae143c26984c90a1a003c188831706260f3c31f8ca3181631c459e8afb163208ac55080b9848a0874427400f817201a419b850f017602e45f881970666144428984b300ae016c024850d001e021457a869d094e32bc03284190d8a296c0d88c72801f02e45f8805b009202342b886590b6e065c19985110a2612cc02b850f001e129c4fb88f700f709840f9400f801e019405c8bf100b6012404685710cb215740cb8b0b0056014c16a8b688057016c024808d0ae6196c2c780570056000c002802d025a191c537813d036201ea007c0b917e2016c024808d0aea19242c185730cb617bc2d7858f0a1a143c02b819718160cdc00783df160632743e6837106ce323c62b469d8a1e14340428b11094e302c6554337865a3294286850f00ae02e419985110a2612cc0cb8c0b17e2025c04a805b00920cdc0428b3d094e27bc362844f036206ac588433780ae02e419985110a2612cc1968097012a143400781af035605cc0d8864716160cdc583464780b6012404685750c92169402b8c3f031608643cd400f80b6012404685730cb617bc2d7858f0ae219642ae83330a22144c05c84b300ae048c2878ad3066e18fc58e86cb001e329c47b833505d90cde28784a70a4a27da0cbc3330a22144c05c84b300ae016c024850f0a1a2c8459c8c6d02a6302c0ec8b29011a2bcc2ba86490b06191c19c8b350a4a065c19b43398a1e0f7c1b8836716b50cde0a9805b0092076404685790c2218d42bb86330c1e15cc32d85ef0ae219642ae80570a4a0f2c2448339066e234a323c06515e607640a9805700b60124287850d012e0cb40d78b3502e6149452d819793e611dc4fb40b9962a143c19780b90177054c0a88a9c81731144197805b0092143405c8af519220724588817918de126425281970d8902e6228847500ae016c024850f0a1a072c04685730cb6163c323824511ea23e409880bb0172109447983f709d6107c45d86208c8f11440e5832f192232b421282cd05a20b1414a8b1288a311d402b805b0092143c2868b2102a6302c1978c9116522c3c34e8af3192605e447a88f918de023422888f30ae613ac32d841f0b1e1884098865d017602e43234caf894e27b2656c05b009202342ba86490b4a15cc32d858f0ae219642db855d00ae14345778b1105d2014c20c8003000a1264098818b094a09740f94cab967a113c4f74ca9867e0ed419e4ca780ae016c0248ca698db143c286869d167223d447c847911ed27b6287850d13ee27bc23e89ec96d72c846368b3896bf0cb41978b5f16d6317c5698c6d8a1e091429288f896d70cbc1908b6096bf0c8458b4b5986620c945af4a9d994a31b454e4ad38a1e143458d8b6b181609145698b58994f04c40018052994b054c0aa8b448b7f16fc0464c9b839e0492641cb571689317e1908b3e927f0914007812f07720bb2469cc9b05d90f3e287850d062a0c4c56b42e9809202342b886590aba014c0028a5a84b714941e7405799060ba412d893f00ad096e469825b010a328c02b4b438a1e2fa202bcc8304b62d5c12d8057010a0c5c0348bf11906143c46983df06ce096c02d804918e22a745a180b702a204544a7c08d18be03e202bc8d30a1a015c0e2894e80af096c469850f0a1a328c02b8c0b06262cf2651c50d1943077c4a740579906096c02d804918e22a745a18151022a0b5402b4b578a1e2d5a64cc50d038a127c2578aff03922cb25abcbe9167d0bfe03382fe91a70cb4641425b9906096c174c0a3014a0b862878be91659096e641850f0a1a0bec12d815319060b846388aa116ae045455081d1192a2bea170c25b1932091428682e105d2234a64cc25b03a2326264ec50f065a0f7c1b38049193a02dc07c811516d1327e6428aa498df01246374c9d98e2) (ReplayFast.packedGroup 6 0x8ac001850f144e287451983c5017101a62f785af0b1e0e84001893f1465003e319857e8007000c623857d0007000c287850d001e2af4031813b004a01a417e8b3c80d3003c57a805f0006003c09b8abd0a1e018c09d80bf1502044436a813d03c631ac2a1855f0cb615ac0348159168a2d5c5ed8a65060a01b2034c00f1642000c09b8abd0a1e018c09d80bf150204440f185430aba19642c085710392017c0578049011a03e4188831906ce0f7c5a2402b894e0cf2007c50d0a1e302c00780030a1e14442898bf10106018c62286d5027602fc034815700562a6c5568aa1065a0f6c5f48bdb02be12cc5528a51154e129c182867b0df901a60078bf10106143c031813b017e078c6228337001e2fc4041812500d20c6418d8313010e2d82034cc8b00be143c031813b017e02bc0f18c45009202342b885750cb219242ae858300fe01ec03b814b152a01a453c407780be012404685750c9216942b886590b6e06c4001807703de11dc52d819102ea0874549407b80922a6c53f807b15e504962878063027602fc0578c45025e06b2041c003158e049455d8abf156a017c18d808302ae00ac6388a908107028c032800300ee0124286808d0ae215d42bb86590c9218cc2ae85a50c1e020c548821d0b7e062c23b81730c7d020e051800318e22b142928083017a29cc2a181171585020e0018083120a2ac2041c00318e22b14024810f020a041c10c836703160f345618005070a014a007c32f0006143c19c8063188a1b5409d813d017e2b740ee800f0106055c0ad802b153629c454b802f17b62fa45538a51193e19ec0da82d50d21003e197833900c631140f1850f027602fc56e81dd015e324c02482e107be0d9c1418aef152a29e457d805d022203e42c085850cb218cc2ae8577001e0232141c32f0a1e0ce4031813b004a14341418c7d09310a0e197850f05c20f7c1b3833900c631140f1813b017e2b740ee80af1926012420c828318b201740bc85a918de18442b28587001e2a8410e80fe801f143c1898be9001d0b86197833900c631140f1850f027602fc56e81dd192601241708aef02962a5453c8b0700ba04444578c4e85c30cbc19c8063188a078c287813b017e2b740ee802519260a0c1ca835505c10e5626484d115810d560bc805d009210646378c59063216a45548a8b0c2208740888808850729ec1418a968673324c001850f15762afc55a80a306720f7c1b88a911586055c64b43398006324455b817900ee017c55d80a30092143c286802b158a30946378451093212943628199072a23e219bcafb05c32a845428283843a04441aa41e397b62982007c00f15fe2a9454481110a8506b60248aad163a2c2c0ab821d18a601fa097c50f00c604ec05f80af188a000c03b804900be0c6c2278aef14f62a5c088821d01ee16143198577011a02745ed8a5c824b000c5f6407f80922ab45478b0b00f7087436b40698222013a015c15702b62aa46228ac48007000c04d80a3014a00ac5308b2d00c201a40ef8ace80af0a0c2f285e70c8612b2015c0570006028c052802b165a143c1708b2116722cd4292807b05ae2c9416d87db12ed01ee00180a3014a2cb4190809b05b610d41a6402b8006029405180570a1e01ec192802b16420914579807f032e213c376823d0dd6041405e8b31022e29fa03fc07b064a000c05280a300562c84122805701362bcc03e807f00b6012426984c9043208ac092822f023e0cda03dc003001f02940518b2c8007003c0348003001e14341888ca0801f000c007807b180e320a03dc1ad0a1e2fa40f1850f00ae01ec12281ad00062c1c097884f032e0874554823d0dd6041405e8b65022e2a2a097c24500ae2c1c044808b00b6012410c8125045e08cc2d486110b2a04bc056813d02d9078e0018311035a078c03d824500ae143c47c8003078223bc1e388eb063222bc0568339109e065c10e816502d608dc20e87410dd6201408280d7017a2a1219cc0570112022c02d804909a6132410c822b024a040411783378b5218440b68595027a04ba0f0c1b50f3106b603d8003001e015c28784d30992143459f824515fe302c5aa8319193e321410e822b109d065e3cd886680f7000c287807b0f5e065c043831b17d2143c2868ad6810f143c04341978006003c287850d16c20c6c6058b5480f7000c03d8b1110820c6458c8b1a80f70c44648402b965a30e45874003800601a4286800303be003c0cb802b038e01ec57f8325093e129413b827d00b601245a18b0702aa30a203dc1970056071c00181df04f6086413b827d001e016c024850d024a16a42d086110cb215e42db808d03e605542528b59093d00ae00181df032e003c620827b043209dc13e80490a1a2c5c032871f035e2bfc0d8817303922baa001c00f079e065c02b805b0092143c286833917e202342b885730aea196432d86490aba16dc2c785ef0b4a00ac0018b3f15ea02146058b3d18b20bac20c828f05ae2cea001c057001e06545af8bf10a1e143412288f503c6000c29f8b0a8007003c1e7805b00ae09140988003015e143c47c8049024a3164027821900f6043c0828c5c8057003c1e7805b00920ce45f8808d0ae219642ae819700562cfc62f8af5162231ec04781ad05ae2cec0198a5700a506b6032850d0832296c16d8173035a06c436280bb894a)))) (q (q (ReplayFast.packedGroup 6 0x19c03182e091872f7429448af82fe31d2456c4750a511a9e1dc83b30d4d219e209884188c2171a404c64d0a0920160fb80d704211f6e0308063029d1a061348be08cdf19342e18c748b1719d433780d70d0113d627a858a8bab11942ea45598442156428247cd87e6104a3d7cc170cc91e6e11085598ab2195a3ccc06700c60d74141457389d207fc108857304411d0627481ff04ba308a38fc5430bc20a0237ec05d038e06822f2c2950bc91bb607582fe8dd7017c18c84d28db307540ad8c76822b05d40c140fd822a03f21e6c3e507991b5e27585288cbf197c32546d5882a1b2e5f18504860b0c141808b8c8d870ec44c146c18c02115234ec4ab0aaa194a348c61117ad1a3e5c9811516fd19ee17b81e28cc302b40548b908cbb00b4182806c8cb71a3c0354659807a0372328c06503b60262324c0a3009d191e1d3855e8c8b012c4a7414b838e07ac0a586868c87071c0bb81b3033d18ae193862a84e7076c1394641982a178231fc269186d18de1f8841281d70d7419b40e781d6005c073463588f214a2319c4670a4518ae14e82c48a5f10442a0862a857314bc29142b18562006c15c449f893e083a125c261049518be29a85228c5b07dc13382208c4b0eec619462387760cda30fc40103c1186e32685068c3314dc2914613880a100c014461185ca0a02307c163013118260fc824c8c0f017c02e84568c0307b431545ff83da141a22bc3f308ad17f602f831b09a517d620381e087af0f5c2f9c35d04e1172606281348857055c10e80f688530d741e88270854311a42e4429f885210ac26d41d185420a7c26d40b980ba074412280b88bdf0b9c03b45ed879e0f322f5c3210589179e19682ca8bcb0b6416245db805a0b4418680510d1e01b22c2c1cf02f201740268c770f061612095c24502a604aa2ecc40705f9123e24780988baf0cc42cc45d383be2fda2e6c32d06e20b222e4c40105f916fe0fc82468b5f0c3403645a986420b0a2d2c20f0b86177c13f45a186420d2a1efc28307bd09de04782768b3f0a54159459b85aa27ea2ccc1df0941165606e8593801e0eaa2c7c295059516360bc87df0b0b062c2c1c21904e516062a380528aff0cbc5f5457d89c21374121457988d606f22bbc0ab0699067602e81b302ee06722bacc8900a50a6e264828085330a6c14c84da84f3077c13c45738b9617022b8c09f006e06e42b84075808201d20cec1c7033915c602c8c648ad7013452d4569809a16fa2a8c4e9186115360a885d28a972fec1ba42eb80be0baa12dc31d04b515260e78c7e80a70124029404f8092013a02ac04900a9014602480508257016c095418b809a062a037c05900dd067e02e819e825b016c096413180b604c2035c05900d50bbe02f82ee831f01340c74193809a064a0c8c04d032103fe02580fe81f3012c07c40fb809603ea07ec04b01f903de02580f685db017c176406d80b201b20d1c05d03450bc602f82f08a8b194431145438ca217322a0c6510c3114fe32e85f4875319241d4453d8c92181a288c6490b35134e32c8c2c874b19641d244d18cb217b2264c5e70bc912f62f385d6893f179c2e444658c8218b2231c6410c491186320861a878b19841e2445f8cc2187a1adc5db06b511462ed8636887f176c309441d8bb617f220bc5db0bd50f6e308863487b318442cf43c18c660f021e7c6330c1d0f2e3198608874f196c1d343c78cb616621e2c64509790d6e300835a878317fc1ad40138aa2004a1d6c54d00250eae2a480128753151400943a78a82004a1d2c53d00250e560268c9a86ab019460942f780ce0bda10bc4e1042d0be603382f88673143423041af80ca06ba0d4c06503510cde28783a685fb143423142e18a1e0ea2141c50f075509c628783a480f3018403c41f189be105a0f1c50d08c90786286845e826b018c09a413980c604e20d6c50f075906ae14e8bf88007000c5204075829a01d20cec1f1033d065e08f8104823b047421f418d849e06f20a5cc630b5d01d603080a900e9051602d8131026e068a09dc3db07ba0d741d541378ad2164a097c0ad069902362ed85f280d319642c6403580d2000c01a8a3880ff016404f81b9006e01aa01ac0031466017c36a8145027a2f6c62280030a1e28bc50e862f142a28640e5804b02ae00d4097806b0ad6196c2b9807f011a28f418c8be9148904be00181b1036a322c5154125804e0ada05cc6d9034501a60348003143d01a60348087800628ca03dc1dd094501a60018a390006289c02d8153192601a4287808717d2144428984b300f60c6c05c81250a1e2fa400184d3099228f42538c710456287410e885904c222ca092c003144e316c51e804d017f02342538c08810f01a403d8003078a2914292850f136501ee0018a4880ef01340c640698a261454286806900ca07740d581c301520cbc04c4069800628e4287807b17d2021c05c80bf015a143c5f48c9302a6016c0018a2700ee0f14522804d02f20c64034811f0cb6168c2ec81251902065a092c061048a054c02d827d04e208640828017015e04c42c986330b66152c0ce40bf848a145428981bf0006143c1e281e1142902e60018a2e810f000c51540838aee023203fc31307b101ee649815300b6000c5138a3d145628bc02680a7062609140bc808d0ae6196c2d7819d0366288a03bc4d30992) (q (ReplayFast.packedGroup 6 0xa541634c6b87e6114a634cbeb0a05319e133827e98cb11e434e8c2a98c7005407487da935b11dc20f46c38d8626b262fc1e5148914a6515852898bb099c57a8ad6967f2cfc4d84c5b86f2266a62cc3b510f9127e24f8412881713e426d84098812102a32fc4e30cbd17fe0e580a7187d0efe1df85ff0cc92f8e1da898894ff071c53f461b89d2186a176c31b05d91f362818be30f99315e1da86fa91870a0449b4639918618e2592c26708f22c92629c083079e0f22517c1e5145d312e23c8ab0988305fc62047bd875e1ef2558cab1188f0fcc22a461d83ee05fc30e405783ca015a622c641042125fe1da897e988307dc5194c39911e1c14079899a88e711cc2914c37808203a2560c4e715810e161c28972986311e44f24c2d8086053a614c47915ad30960f284aa98470ed440f4c1d982a26f260bc47903db07b45284c15876a261a609c32905f1303e1da8982947b11e451e4c098ca6118c2104c0788f212a2159c019004e0aca602c95b076a25a2360c6c10a092fee4df838312e92a262778a8897f307dc274821e97db2fb4496483f89ca20fa5f8c83310520e0c40c4bed87062442560c3f708ee2cc21bbcbed15820dda5f6c999137a0df44b4437793460ddc4b94beb89c613a427288aa97d30fdc23b845490cb13a4273886496d7079413f4b69852e0be25b2c47914a129165178528947b07944f2c69d1025265623d84a8932706cc25547cf8f9e0ec43db499182fe138c4c845a583ca05fc2d2499190261b565f2864d0972291225bc17f0daa28f424fc4b7093d26364c883b5075e26324c8c9e50762264249ec99312420ec449e4993875e0ed448f498f97c6140a3bac04505691dce27c84da8eb71dcc3ad83b50ee91dce1dc83b713251d663b983b5076e1d623bbc77712420ee43a64777876a0edc3a24773931e0ee43b9475d8eba26541dc87768ebb0ed41db875c96c31c8c410c82107721c9a391c3b5076e1c8a5afc47d162e312c36b4b5b91160ebc446475787621d5a5acc87d0762222a29bc46f0a6d1d8e5ac83af07661d8a5acc9a7076e1d822a9c5530a092d5e4958b558762246a5a9c9ab076226025a2c9b3076226225a1c2670b491b2e36588f4967f0ec44c34b3d967a0ec41d7897c967b25ec1da89a69677209c1d8881e96732c2c63c461b83ee22ec30d4b35903e0ee43924b3186fa141c3298463083d2cb60bf8b2987e213945f24b25945e2b5a433c86716312c861dc897e963b13942824b1b82fe2c660fb820e962f0fdc23e8452962b2c4c3ab83b50ec52c4e1db83b912f92c463b683b9130d2c3e48d83b90e8d2c2e18f83ec960f048c0754b03863e0cac2594aff853a0c9c17c4afb88fa1b5a57ac29b0cd12bce12781c28bff138c2ff469184ba1a42577c2670d210bfe0118025035e025c17f4aeb804a006c0744ae189ba14c42914add86be00a234dc69b0a0d2b5e27782670a512b4e29c83ed066612a252bc3f709ca295a565c261102630642df41ed83da1992563c6290c7612a2562c4eb08f6149a4e5c9d308f6272a561c47908fa2732560c3790706259255fc36109b52af617285048573137415c4abb8c12307463a4ab788ee274232fc65f0a0d2ad623c855a95631194333852883db07b44094aad88f61b5a554c3790dfd2a9e1348c43154b174429449f380b227ca31fc4ef0c7d02e60a980b894e300f406f46d989d629c21e6c04d0db101be18a83cc806f00dc0374a7b809a29ea4f7c15513dd045601881148b5f02842d745db8142176a175c31b05d5096e0ad825a95170c4c5454aa184ce309a54ec05b0a1a143c02f8c688c3f11a430f48ef84a623ba54dc43518f92a5e02d805d0c112a5619881dd01312a4e0558078893b0cac0ee845d093913b627884e709da282a548c70107661b3232dc02d0cb52a3e0ba81d50315102e20580288a6f14dc2594a8b851e0c041764a61884a286232dc09d0cb6013a3f4c0c50fd1192612b853514c1126e01786488933126404b849a951311ec29486650a86151410f84b908412a161e385a286f70dec1c089bc82df05bc47b816c91f313941f888f90a09295e52b850495030cdc17f4a7f8d0e16d437e457187b206122b6c1b902ea07242b88a7f04fa15b42888783022a062c1058219048529fe0dc806a850b07941424a7b80ba05e41d3406f837201ba2c4c3c9087e162253cc175031529ce0cc8bd494e311ec20f4a6f88f6099c36b484182f215aa20ac84108291b1e0e786c694cb197c40945b9878e16e2530c46f0a45296e3138c1a94af0f143254a5189c6149a524c261186529162e1820e94830fc42084a3d82fe10522e2c5c5025128e623885228b4b07dc2d24a33893e18da3f6c7ed03dd0f0e275847b181d03fe0c983c301fd28be13f8a2b899219a2513c1c90ad5288e0a881531845287e0ba81d700ed16062c085f8943b2ff41624a19865e0b1250ac40703c527de14b82f693e700dc0e98177036e0ea42d8819e93df0e8409849ed87462fba4bbc6110a11253e1a083ec927f048c124490590561d9406b870491f3193430b841091ef14e460248f587e61042479c2a9082114be1f9852f08a50abe23b83f708a50ab615682af005118f613382808bb3019c03285d88a83150431e461d87e6104c24fc49f0c3923be030806508e207022f7c5ef00a523ae19a84a891a7) (ReplayFast.packedGroup 6 0x8cc04a82cd021e286c16c82db016228d451d8a25144228b40538279001e300c1e58a710856339407d838f1462154409d8273029628a213cc0a702ea072426f84e10b4e16f40c5821d146209e452384a7138a20c40bf81ee84cb137426f888d137a26dc4da892d071a04ec47c86030796099401e8c550ac60bdc02a8a1a86970d0c25f84c507a90d0e09a809509ba278c4cc89a30872267458e864b17ba26941f18ac4826b0b3408784df09c20f840af8135012e0d0c1f482d908720e34301853d079631542fc856309260b2c4ce834b133620943af86ad0d560a3427283f101b603541d5817d17c9124e166810f04660dc42498a9f1546286c0528cd089270bdc0ab807d011227ec51d8a31145a0cfc13c84a7148d0d0e28b8166826b145c09a816785b60fb209ac15f02d213141968099198e1a9c33a4095826a05ac223813502ce12fc26285cd012a0d0c04c849307ab047c1ba43438a2e0f541a183ec8927173409a83d1077608cc3d784750926057c42684dd17e2149c33484c909ba343c4614bf189ba2772426c84d03da0ecc4d9484d83da1dba3d7c5170a3a12cc1f481348b9b0d2c4d282330f5a21345f084750a2e147425982c9886a0b22260c4df05610d2e26e89a2826b059c25f84dd098a111c1bb843506960dd4659862b004a04d209dc4e9199504d619684c1027617340ae81348b9b137428b851d0b4212cc23a82331a2632aa1a5c5170a3a0d2c190832f09650d2e26e8377020232ac21a84c50b9a18ac138834b08ea1ebc5fd8bf10d0232da5f8c4dd193e26f21a5c1670a2e14741a547af89ba0ddc08080ed047a13743d78caa86970d2c25947af89ba2fb42708bf103ee1ebc5fd40958042025454d416782d2111c0b3851709ba14741198cab015a12cc23a8d1389ba2fb462e8bfa9a230ac451a4d0f89ba225c4ee826911cd253e1ea894e9a1b13742708d0b90661c3406b876c8b17034428f84e10fb6162a684c3b513012f664bf89b48f5f099c3d749e389ba2f644f140bf814e02fa683c46b080e0ce2360c3f708ee1b02682c56d17a9340e0bf849e978f0b445e34d0186620ca42fa42a386ba0a8a2dcc0a3038e05dc01881b303d616e40c14b698a1e148a246c26903fe091a015c4070919001e00380a500a6159c20e8317061600aa567c3b9006d28ae03281dd159d23064a688c104d221b2164c32105911fee5ea825d0ff51cde515863c863f02b41f64299816e04b2124c31f16d108260ff8248817f073405f414b82ee06cc0a54027804e009410482988e671cdc1d8873299ff10640ba80768adf105c2b74cfd84ae11ac5704cfb818a041a67cc327053a0b2a67bc0ef0c19338e2348ce299eb012c026822299e712a45458c6a831b11bc0c64b0b817a042236ac3d3161609c224fc6d5096a127a36ac6d50a091fb605187ed00a533c60b2824299df0c4c19e43bf86f20efa266c4d9099a0dd23eec6d3070e1efa306c3c9025a1f743064ced88f61a02675c335055215062548541082133a623c86cb18d60c0425445ff862a056c2ff4ce788c6199a669c2f504e1321e5568c870c6d309e0538315187d11962328cd2958f2b1c22947af89de1ebc613402b814e00aa624c049189133960a880f899c7100419c4cd799ae177a670c0a300a5337e2b1805099bb2a8466dca2b18f124fe0ff893e99b306242104cd78b5a33560fc82488c8f191c0294cd3988e15b60ca81bc891b119c2464037813e00da04ec09d0ad916360e7858c99a30b440198050999f169c2b1804f000a01da666c2530a452b3e0568ace999718442824c45988a31e24b7cc7307a225bc1c189b8999301c40e14a4584c22912663c06300ce0a0a662c10319660dd265ac26110011b7e13086de87af0f5c04c4cab996a225a074c04501d12786655895889db13b44f04cc387a203aa581cb03006933060d9827e891b123419c4abf89f22afa5f1cbe3137d32e60338cb8997f099c1308786997b0ed448d4c9b84ba1ff2099c133193516be01c85ae997703140824cb9852e00a265bccb111b90bde05880f885470a8c17b4cb5911a0e0c43c439f8b5a22ec1cf82488947077c2514cb3865a0b12656ccad0fe118b6277862c9957243412e88b498f309841404c1386ca04cc63c8c13050531e6138833705f204cc5fe4b03960631e23cdc4e30f3630aa102c4fb040a136a42dc85b1955241e12e890699630e0c4654caf926e09844734cad941e066448642078402080c0144205840a081c014432386460d2a296c6f9070e25a2293c5270a5a13ac4808261129532ae462826910e50e16386838513793246648893686c313f41b0820709b52fee5fd89dc909b0984133884c97db2fb449b4ca784c2091a377c25d0ddd329645c826910c5216e133826110b5328e2a186648183030406184da994307e40fb88508cdf19bc4094c9f877a26c205cc179017132761308aac99370d9419b49e189ca278241fc505102620fa64cc26117c1325e1d886fa99270e043854c9192520e043784c8f88f2322e1338be09913185c47a4c858f560e243694c8392de0e243844c8187121bfa631c01d18c531fe3dd83810da531f64cf83810e1131ee3dd837d0f5531ce4b7837d133d1eb6488837d12510dfe4d1870d06fe25ca20ac415041d1ea63d483b10f5931c61f988f298df138c27488b298db))) (q (ReplayFast.packedGroup 6 0xa741938bef0726314c1b382cb0c42042c211801706ca0812310c04907ca029463b8c530a8e0da46688b7f021e041a0ecc31703b231da244c0a506662e3c1848313067502960528b6c890317945c64431843a2a3a1a3c34713f507163478b6c8327028c5b640ff86d22e4a025c32f059500365cb84a7062e029c20c81c5012e0d9c15e843116fe2e14004c157009608740048c7701261e0c00681928013002400580fe88630afc244434f972e025c0478317063a0c6c5c88b95171e0afc15e8b930862101c015867b07a20d3a218c2bd18160f445f9843117f612044b789d48c2b04145bf460586e22e52301c313062e2e3c5cb842519f117be16d85a88bd3029402945cf836607ba2e6c05d108105ce0e4804d0ad61b140b9817903620d545c345bd8002002c2f745a796fe1a3c64a459d832e03145c081530b9e2e2a244c1d9062e0b0c162836706e210645ca8b930a4a056c244806f079e18c22c0c36706e22a6c5ca834f063a14940ad8c8c8a5b0b645304385870a14b41c483830e0515de23781fc8ac324bc13088de8a7b2304481825d115514a6452894904ba23fa293c52710d609a445f452784ce098442945199182099c13088548937124c3c4879304d21e9a249ccbf0f2209743cf445f878e1bbc37b43c7878e1b92215c85b13c1103e3ee87c887cf0dcc26d43e38da61c7406b878086130f8c5d4830917210f8e1868301171d049605285810249003e007859c824b0c04677405189be00640924011814a0b5419f801100a10f562b0833c878f1b7c37043a584c2099c42843a3913223a412e8938871f0ee44c0438d83ca1fea1c5cbd718322f521a5c6af07621a921a1c7371541070603080650a32146c0e042e788d6176215dc06700ca285215cc1f918890a9e23782b88543263c47a427991b60ecc39f420f876a0ee43a1420d80ca019c15041fd84a606f20fdc2610a5231e206ac1fd01aa08420b3c26119ae31e20a5c4dd13b1037e05280a31655025627486271631015625c820e806f00dc26f84dd09c2015436e883310560e2404a405580aa00dc62b8055070e137460a805580aa00dc26e89bd0e060e242968439136e03640698b1d0c9a137c4da897d07e213744de84e50d621acc47c8be5054e08340be83ab11760ec41e0405580aa00dc06f814b0e1e137438688130cae13240b286f118f21ba20a5c055006e1374089811702ce277450d814b045e089c6578a3082cf03640698117071225d426f896b0d3e1a841588a351442103c15d414b89ba138467840df806e137c26e844701be1c14386870b08721c1c173870e81bf034c06c80df029610e44ce414b89be266c26e89a3163a19342d68b2902fa083447c83f109ca00dc6818c7f0d5a1aac28f851d037a06544bc82a70026236430488bb07360d6a06fc0370b16111c02a84df09ba10e40a589db1392274406f89dd1a06059c3e540df82c6037a0b3c4e50a3e14740de8195034a1b044eb414b888e137421c80d901a60b3426f81670d7a271c4ec838b139e1aec23d860509d60fc40a583a703f6104430a845f083d07ee1f884eb05221b6431086171176083431b414b89ba137c4e381fb0295059e21c844709be145c409864b17ba09e44e089c5158a0eec0b34279806e162c223843900aa147c28e899104f21f0c0de819511c22b2c0b289308577204c32686170c96138c2088be5041a05f41e28291074a004c2f4835b07620aaa13cc8130ca6118c27184c30a3a0fc416087c70576107c23a8ac313a60ce40d2860e80ab00dc26f84e1120a0154686838904f2035c3a88439088e1d9c3b7876b05cf0fc458e82c18ca60a5e23186d884f3343427084df120a025640c8439105a20d441f83f10ca6118c22386d91061015601b84e10dba00dc3668055076e1c0a02ac037012a09e421c84350a2e0a5c1f6831f00a90a5e1e88a9084f300dc366866d0cd6343406a80db09c2137c482870709ca0fc4282864d0c2e18dc47c820d02fa22ec1d9829106b6004a0b8c8f30df5037e28b894f0131025627086ff0ebe035c4124037847a00da02ac2c1069900de087803701be05c4260809504ca01542b183cb0466137c28f84dd0a3a13844b98819122225ac43c838d09d21414681864d0f5616b46828cb084cb0b4c16a8b4a812b037c01b84c1012a043c26f84dd04ca0b4c225842508322bdc5a88ad91646287c173849a84cb043c01b809501be05c402a856307960e341f0834883af075c0e48b368307072403b403781be060c51a8a21012a137c26e844b0832043c28f851d144a28b40e4817500ee168c2d387d5079609941678a3b04f2284c0e181b9006e0aa43e04279864215da132c4df09ba112c2128a47145a25c41c684a707c20d2451d418381be13020b8c4df005e00f4688414b82fa28ca09ac4df0a3e0a5c4fb82b7074630b206fc14b005e052c1a182bd04660254166810f09be138402a855f0ac6066c1e383cb071e2fac282864d0cae185c2648135105a20c440880df105618dc142800d030504d61a1834b06e20af411982cd021e052c02a856307960e3c5f581350a0a195c264864b0b9619342e1855f0336157462a826507aa02c407d827902e10f5616d83e7154509e60ab82f682e307dc26f851f0a3a088405880dd027a0a040b8820f125e02a40bf81c30f45052e1a1834b06e2) (q (ReplayFast.packedGroup 6 0x77c143858c803b0a5429640158002007c00a8021084a0b6c50e4001970a2db40008419011a086400e8b7f004a2934525821d01022e2c03e815902a203c45ca8b81065a0a1c06580cd04e62e1c36387df0aba033c4fd40818c4202040008419003a2dfc046821d171602245a4808c8113076c5c48b8703261732040cb6d003a1a3c052808101120c440008419003a2dfc31080af004a27ec16682c306ce03dc07c40a5811200745bf80af0aba315407c8367014a180c5c840a5804a0c440578089003a2dfc2ae8c5501f20d9c16d82c281272e2c3288b868003009404982c50192009404982c5059a00745bf8333014a00045ca8b6d0d1e031c044815702a22e2c5c08b8905b22e346688567083a03fc19e89ed061103fe25284a70bae2e5a07dc033024a27b45c740c7804a024c165801d16da1a3c05282c5059a0d9c5bf80af068e03e2000c0a5003a2dfc0ac831516da009404982c5059a0b2c1b3801d16fe188405780c701f21914601800119bd031e00e868e812700745bf8621015e0c44196832706422e545c78b9102b2017c0528093038a1912049c01d16fe0cb407f8b94811b00745bf8621015e0234188832d064e0c845ca8b8f1722056402f80a501fe024a046cb6d1712064c012808d058a1064161801d0c421a3c06380f79806333c5c2408d970a2db40468c030ac6161c62882cd0c422e24062cce1000a062a046c2cd003a2dfc046807d011205640a88b951702032c0668b6d170a031c06280c985b62e42063c01d16fe02bc1b3868f01f503165c48621004a293452582cb08320a7c0c88b970b56129c20e833f07c20f72046c01d16fe02bc0e280f6809708740c5401d8c4202bc0128a4d1496031406380c91702016c00e804b011a2e5c0ef81dd17122e2c5c38b8503260914026810306822e541f38b8f13de0c643ec4103811a06b45cb408d97122e140c9808d172a0c745b6804b018a2e0402d8621003a025c06480c7004a293452580b9019f0b3460040b985d2312420c803309010236012808d062e040c5c8408d83262db402580c51702016c310801d012e00941b882cb0586106416682e88097007404b80c517020324063802502aa2e545268a4b009500760628b810192031c0128a4d1496023400e8155172a012e1b88bff0595007600e808d013219840258b971712129c18b809b01722e2c5c280c51702016c067817282070dc42f740cf82062e3c04680c51702016c0638621004a106467c82c5019e0b342f282db17262e545c68b91040a2db2081c0b9171604c4081827a8263012c5cb831b05be00740468099013602e45c58b85018a2e040648621004a0b2c20c814507be2e52025c0b9171603240638025149a292c0d0813109b609ec081804a826302e40988b8a835b292c52680c701920a7a0d0c08d01722e2c06480c7149a292c14f84a2828b016c0aa8b490ad1012e203804a826308a413d408d970a089c0d78b8702f20c4405c8b8b009a03145c0805b019203b431080af065a0c9c1978b95035a2e3c5cb8155074217f422781a10af6096c2ae81450b0a31440468395026208dc22088370ae627c2113cb6d01462e220d7c0b9171606bc113859c835f0c9c0628b81170a0cbc05c8b8b004606bc12dcb8f0622016c310804d0af6023463b8547089a187c09883a1065a2e52098c311004a005c178828f171a0ad41668b6d0b3227ea05cc131065e04c406480c7149a292c14f802502620d04098825b018a2e045c28025018e032422c82f9189a02bc0118a4d14962e5405c8b8f13de09145c381af08b6136c1b9804a81732e04540804d089a117405c8b8688b329345258341172a0c645c783e7809611641f3434186e2012a17cc13104b603145c08153170a013402d80c9018e188400e8a4d1496020c188809905f22e541a08313171e0dc414f8cf8868304c40628b8102a6016c3108b85009a096c041801d0622198404c42f9862a198212dc01d0136029404c8325172104c600e81310136029404c8321172104c65cb80c51702054c5c2804d00b6188409882f901060f3c1a08367018a2e041b88b9504b60e4c1d08bef171d0d060628b8100b618840a98b85009a0be42bd808d004a0d045ca8cf9058e17bc5c782d917220e845458b8c868300942f342f9818e031418e831b172a2e3c0678cf882632e5c5c2804d018a009400e841905f2132c27c84fb021604c42458311063a0c5c5ca8b9107ba0d042d4448b889a10645cb8b8102a6016c310802303420f6c2458525172a16cc1948d0103c611ac0d445b3803a02640b483dc826303145c08153170a0134310802302610be620c8b97018a2e040a98b85009a032406386210046293452584db080e04c60d78b8702f2091409881a3089e2e3c2e6802506220be2098c05b0c4202bc2d989eb189a1b24098831b0726302c5c74621970a182e0e48b8888b30cac22c86ec8b331ee434743c982b616741138b8a80230f9418a843f17de0b641c98b8d00220f22244c62b16da0f9418a80a505b22e3466880110aba182c1e4839317dd004616683e5014a05640aa815b16fe2e045c580c50b3233442b3841d09122e242fb82bd0021166608787e880230c9c01983e5062a004425284a70b322e5a2fbc11f020d081602483e5062a02945268a4b18ee134c2a385f719a21224087868f00ce) (ReplayFast.packedGroup 6 0x862348020826307fc45d412580720aac2b7806c80ab05fc30b85c300aa104a08cc3ef096a22b419c410d821a195a083c26109c6041c66d852a821b132463c4107877603ac0918166820707e420a40ff83a20b0a00cc01900460392047c08f02d903f607180e1081103ee3b3870701ae20b203cc0a900f103e623c8c4681ef06645f440c381862b7207ac4550baa091a078c61300c5033e0e882c6818f14d406340cd85fa0cac4fb40c984ba04ea063c50d0c6502fe58c8c1f15ad02ee248848e8173094c1038216815f142408c85570ca902963b580d71061026e3b080d7104d024e1bd8093070e2662049c37b134502363868aa90e0502261f885408103048c122828305be2d7a03ec2530406038410b406f89c23332033c4770951018e23881f0809f11d46714043891a310c0cf8137025900ae13481ff01e60e043cd4015988609a409186230cbd00460cc848c801b0c540ad84d28017094430c4009878e117c13382690dcd001e0218cb8800b1264250832b05f900065c2860b00020a1c0008277000900060008b8b000a026c5b68081170900065c98b6d000a000416a8660800300041b88b9517262db45c48b85000a026c04685f900122e4418a83e506760cfc0448305094e2e345c78b97003e10940034009815a0012000c0010bed00160058005065a03245ca400596da00143478b89170a002c0028b7f02ae2e2c0a88b8100c605645ca85d3172e00245c884a70ca22e1c0e48193002215942a785cf170500160068009172200545c48b8503922db4000810d020e086408780110aba1f7c1ca818b03222e1c002841900ca33e42c78099171e2e340ee80c7172d0046006800917222db45c48193003e27ec5c682cd14a500360048b9116da2e245c28193001a2e2c3288b870022106436387df0aba2e4c2cc859a802300345c5800b00122e445b68b89170a064c0158b7f02b22e545c9868f05aa27ec2f28010805700345c5836700122e4400a8b851712064c5b6837117262e542cc82d507ca12240468b8f0bf20cec0448304801b002c0ab815b0149002e0048b91002a2e245c281c916da064c000804f170e00345c6803305a2007c624855d00be002c3ef8b8f03160c9c10c8651171608740cb8b7e801b013c5c3806500122e4400a8b89170a07245b6819300920a540158c7700be2e3c193865101322e2c0ee8067083200342de82cd0355019e02f8b8f064e1792015c04f170e01940048b91171200ac03382c50ca202641618b8b03ba0032033c02b00122e4400a8b89170a064c1978327172e2e3c253805f00de0b1c20c806702e62e2a037cb6d00922e240c98b8503920c9c5c7832d172a1bac2db800917220cbc5cb84a703e609f40278b8706ce01bc10d8b8a80df2e245c281c903262db40248015064e2e3c02f857b087e0cb45ca800917220cbc5cb852500de2e4a027c009172200545c48b8503922db40c9804900ba05e42e686fd18ee10642da83db0a8e007c5c68295005618ac50c82c5171e2e5c04b844f094e02fc0d1848704fa09842c28b8a80572db45c48b85059a023200fc03305a217a2004c01f06422db45c48b85032601f40158651170e024c20c82d7171a00cc00485f10a8e1e0c02780cd0729002616d832101261064162828d00122e3c5cb807d005619445c38001149a292c1758393069a168425883e9172a05545c083eb029204e2049c009171e2e5c19082db00fa00ac3288b87089e2e1400a8b8903921b1c2d584510176121203ec009171e017c190801517122e140e4819300fa1734033809280fb2e245c281c9032600245c7805f16da005419080b9083201f45c94067802a2e245c281c916da064c02480010ad615a40028219043a313c0578b7e80572e2c190815702b62dfc5ca837107d20f72004c0cb08320b6c5cb802b171606ac00a8b8903262e140e4836700122dfc1b7829d06422db45268a4b1802019c66783cf0b01019e000810f044a0412015c32116da2e245c28651170e0b6c315841900561b1c5c687df0066157467082d3172500560338b91002a03c45cb831b171e032e16d862a80cf033c5ca8b89170a07240c98b6d019602045c5831706262e5c5c780670ba503c600a8b9706362e3c630831117122e140e4819316da032c0408b8b0ca20d3c16d81aa802b033c5ca8b89170a07240c98b6d019602045c580150ba5033e5c48b850392064c5b680cb01022e2c18a831d06322e445cb8b8f03be3182065c001023e041c1b88b95062a0c740658b90819b0864000810f01e21852065c01f172d00ae16e802b049103261e4815916fd031e19982d10612049414785e908ee157426882ee818b0f642b240af821e0412052c60516fd02360e481930002151c3c189fb018a043c34782190209022614a8193067e129c2968b9680232e3401982d501fe04945c780078ace15942a7855d18aa0b540e48193064e18ac67c85e506ce2e340088b9506e22dfc0408b8b01fe07cc13e80070112160c07e408982a203ec5c04007806615743ef855f05aa07240c9804903b6077c5c38b9700ba0e5418b84d3000e03d453d408196fe055c2d3407d85a60b5c5c64021880207c200fcb891726064c5158021170e157400f8b8480432db4192802100a600c45c1402185a62e3421285e4803f00043ef83950432065c5bf821d1716))))) (q (q (q (ReplayFast.packedGroup 6 0x30606080e487cf14e45f343e595fe10a21efcd09136d0f764dd83870e150f6e23881c287b30e0c4dd43d784aa18ba1b0c4df0a1a10041b043d389fa3312107c403041d0dfe1bf899a879f2c843b2438f933a0e0438342b7871e1d9a022c045056d0f2662d89b4878f325c38043bd934a0e0438743a5876a249a1cec9bb076a261204cc3d301310dfe1c0870486f731d4320864e86e709842ad436f928618d44a440c381861dca1afc35f08150d961b1897285970f44165436386560d8c60241a181d60d740d085f286c7059443c84e9034625d4465836306ca2fb448b863f0a0e0efc1dd83bd0c9a244c48a85ad127e03aa1b2c969077e25941a183bb077a026c583896686c7232c43c8975027a057c48886f9068600ac1f081ff09d2256c0fd874101360ec418e854d19ed068665d81a0869f11e41a3c19915610d062a48bf88677125424b8098835706ac2fa431986320cea19fc39d08ad0cee3a983b10e9d0cde39883b310f50cce19983b9076e257a199c755076a1d3a0b6c73b07722322048c09102d9053e61d814e85c30b84466432d921e0ed448b421b83ca086a00cc019042d0cae3a883b912b5035e06b85c4864f015431d432584ba0a0218dc19506710c661dc83b312b90c4e31d8c2486230b1c6698028809f0654027430988d6148a182c3f7135902be1c080ae85fb048c16142f988ee309217bc7df0aba3382179c3030a5d0bc612e8cc117a90bbe272847704350bae051869a80df14d4237806e85d30fc460442e1876a232216ec47704f309e425442d78a2e0fb2151c327054606aa049c05d00b2017c5cc408d81260232163c36506c600a2162c3b91309073e30b862911ea0c1c157419f89ca1b020bcc179039e067a15cc065152909e6180845284bf2f5c5ef8ad6848b30d43008be8841f32cc5fa41ad85e606b20f3c3b9131106be37188890702225a0d6c3d305c1068e48882d70745068631584f906e9059e0d181a0828b2bd4556412787e223ca065c1450501026e12e825f0585012e04d804b04ae1d8a04dc04b06ce095c12983e105e206bc06582e904ba06b40b3812705fa16b4104809b0ec2097417e85ad04120e5c1a1412782ce1dbc274825d05de202204dc1ff09d2288c093809b03f60d0c122874082cf0be44ee816706860bac1cb8770835b032c17882e904ba07fc0d7804b04ae094c10782f9042217040f38209057206b2107c0cb05e2032417440cb85e2094c065825700960b7416382f70e6a222c0938166835f032c0258257041e0b1c10782f10096095c1298279048210dc22082c5060a1b3c3bd81af0ef10c1612e82ef05fb177c14042ef8b5a082409389b284f323a4107c257049e147c28a851b041e0eec177420f85e20d0c06582f1041e0984425420f81960bc4025825704a6083c13c824101cd083e425820f05ef1fe41d98720841f083c39a42798096095c13c80cb0096095c39980cb049e09d402582570cfa2e8c1788253024e0ae43fc42eb824e26c2172c26104670a041728812819708cc02580cb16890ad6387876f01ae20d2065c25304ae0bc41748235056a342c06583bb05d50ad617482f104a6095c127804b046a146c17b83bb05690bde15c82f70e490be641c83b30e510bde13083b31072336c61942c5858a1caa177c2ef07d90bc6127825700961d1c1d983b9123d0bbe27b82f1099a0bba178c11f05690bbe0e882db086e17aa174c04b04ae09e216ec84f07661cb2163c8a107661ce2162c3b310750ad618f816c82df1d5c3b040cb84ae147c28a851b0a420c7c0b7404b8a36012c12b8cc30b920f44214835d06ea0fb427c80ca851b099c13087f2841f04fc0b3410799362032025c2b5049e095c129804b0eba1c8c1db875b0e7e041c3a3404b84a6095c4108257041e012c27e824f056a095c3ae892d137a22341d2828d077603ac091855080970b14163804b049e095c3bb404b8096095c1298b608097095c02583b705b9012e1ae804b066e0eec17482eb99b62922174c257041f083c46842d784c2232a025c12305ae0eec16382c5049e095c12982e9076e0ee4175804b12590bae12988288097012c46842e985d21c9c3a1874d009729242e8804a85d30ed43a2872505bb0ed4083873c85af095c2e482cb86ba0dd2163c2b504ae1d6a162c2570eb90b0e12e8208856b095c15a84f7053b0d7466183d105390ad612b8b1484e30d74138429f926211f44994245863a0912146c9bf19ba2232138c28d04e10a762e48374851b0d7407585c90a95076e1e886d503b509ee29385288097098466a402383aa012a00bc023002d09de1288cc8819f130c06742738a1a33f212dc50104b5005e00b8c1284b7138c276424982ae0dfa122c58905ed033e26584d7099e033a114c25d044902be07980ae844f095c153422583fe13d210dc69d0a09081623d8be083e3137c51c41df87e2107a0edc31f069a0fb20e2c17f146506be0fc851f0a2a1484519817f0f9623dc12b89390ede035c10885c30bbe0a0411a83a2835b27e4093877c8347068c503847d1419068e23c847b140906865058a1108ee283a0cbc5a30faa2b3c03f419387ae0bcc04c419199ce1b620c5c2fd03c2077425041738c7212a2044c47b0111055e0ab837d1901055e37c838112c9052611887a0828b308410f413988f6279209bc3b50f65) (ReplayFast.packedGroup 6 0x340c3c64077815e000c284864d0c2e21e44478c7110f9000e0d08bd70c96172c32985550c9a18a430b8501015e081c0048003023603440798229089601dc4708bd70c96172c11486530aaa13a40fa88e480ef082c0d8847103fa06540858bab175e2eb45b781750392045405185970a221f7c2dd8077033e07ba001c43d000606845eb864d0b5a02bc0bd845d11bd05ee274817b0541000e10380090aee0654001821d00de2c5210ec46f00062f5c326862906060f7c1fb845508fa2f8a103c501048507d61fb82f908ee1eac59887ba82f72f5c32585cb0c9a16b42808365099e29cc1f540d9877221f2057c0af1112139c0578447112a0364221888e81b314243268629054221f41838c6b08f22262057c0af0dfe06845eb864d0c2e18a43298555015e03640048447023726844ce83f705f2067c3dd819503fa25e423882dd11ea266a06cc0af17ae19342e188251632306c06c80d30236110c4cd411b8d5a1aac27483f3054205f430d8291002625e41d8835a815f06845eb86530aaa1934314861702f60024057844701a31c1c38583f705f2067c369819503fa1bec23882dd11ea1c12057c1a102f60024166844708862f5c32985550c96172c11480d1023602ba068c2530f2e239417c88e0815f2f5c32585cb0452238452b81f5042e0344057411b97ae192c2e584e909760d6467a811b0d6e27043e683a70541046e27480f317ae192c2e584bb04460d5c1ac86550aae046c0c386b9138a08743e6803105d6081a0bdc43903422f5c329846309d20b34223817b0e0e0c14385417b97ae192c2e584e90652046c35b817b1059046e0798bd70c96172c11486550aae194c2aa846309d20fdc15282f9033e11dc0338421030e1a1c2d880af0236151c01785e8865303cc418862d13b5068628081a10012090a0d0c92910ca140c194865308c60d2c49881a112690d2e21e892f126224441f98b3108fa24e2194c439088e24c41fb88650a06194c23189ad12690c0e27083d6857f11dc157830309510a961fb847f19b105ee32685c30c962c640bd8c1a84f70ee4430421d92ee087408d41df88ee077a107c3ff041d09362808362802f009400b40cd819a0ce2103c0490c8d0276016809c840705543064135865204d2082c1050f9103c647780f0834313c4182417b8076172c0fb8cf507f9044615283f50821042619a84ac820b1eac1c187be81fb1bc41c4891081871ba41c088d8801308e411b800881730afc1034009849a10bc21a822d08720424280836500120e141c483e5078d00262488275056214041b2825309c2142432686170c52002410b80e301c20d3c5a28b570696134c07e80b9018605ec0ca810502220dbc21f4111855203e44c1410584ea2f3413d8267081102e6605803480131244158850106ca1364101821308e602e41f281a1020a0e742298be30776002431f83eb06dd02e6129814f00e60afc05c4109849a10bc1168439083206c4129850106ca140412482b1041609d4284864d0c2e042410b8b0b022212c461c8bcd177e23d410e840b1105134e5778894821309d410582030426042400484b102232ec45d58baf175a2dbc0e5817509a20452004c275179a2e9c5d98b7d02220022268ca8500ed133615486fa8963142461c864b0552172c48d8979119e1bec114887c849b10bc126449189620b12239ccc70695093621a824c82e3320c1f7838907e605c2205c2a9081323d444943eb8552233a126c22d049a31bc282864d0b5a124444a43a7807e0e9a1d7c3890e150936116824c867f0cfc4ba434f8a1e1e641ae840a868f0e24387433f86fa2692126c24d067e05ac1d784e3068e223c425878d1126218c130834e868f138c1a389330f8a2af426b434789c611e41f58c8b11721e8c652834687d709ec5f043af91d2275c3e5889903320e340b58938867f10e42808365067e08dc2398c2b0cae13241d783eb10ae13e43c743af88e630ac32683af09a50dbe615864b17ba138c13d836f156a1022239c89909d2140c3268657075e13243f584d712a50fae239878c875f16b4268433f871232141f78c830dc61ba4387819909d209a4625424d847208dc58a8255087214041c284e10a760cfc2668b5b07d613a4281864d0cae16b431484c9075e2634126828511710ebe497838b11f60ebc47844f990de13b60f2864e89af079413f8c67120d134e47186911265134624b825f040111ce4318a3d11310cfe2878472849b07fc5398199049a0cfc49544cf8f461e5c3dd82290da513361f5898d0332236c1d788dc899711e461244b1889e12145878c8f08a10dbe13d836e8947328c31a43fd81a60e9a1e2c25f13910e9e2e580f309ea088c0ba81d500ee168c1d383fd06ae0f1212fc47904bd128660789b8892f275c474893914e61f2a24ac6fb070225e2248c9d313b61f1c00888e4891f11f412f448b95de276a100c2011271122664989a0890f22341c386e282df05bc1dc83b312f512163b483b9130512060e487ec88bf146429e445d911e270c3e08a73125d002e23684df0015116e611882888b321d449d88c7044a1bda229cc59111911460f3876e84031e8c45c8011126500661008018889f21f41dc8734887f22041d8889a858b0b143b5441f84ce18d220ac2671561104e0cc838a88131a4447e43ef87121c121f5c7bd0f9d)) (q (ReplayFast.packedGroup 6 0x98c06442a184922f32064c245079e133415483eb07120a84064891a854322144bb886084f709ec56189ca853f27044e4847b138909ee4ed8ab713ad09c65bd8bcf05a22f4a122c245138d09be1e8827084c70e8c652826104ce212a12fc00302ce282c4a58ad711510916154898684532c3c1d18267089d088e0018b1083bf077c5bc421d940611e44fe400583520012103ca090c6e28020f8c2a90f65039607281f105a60b545e241f196e60b3c5b840e581ca2dd20efcbd105a22f320e9c50d080e2afc1af802883a327dc0c541bf990a1f220cbc197143d06be2358af2818b031408a4005800a0ce2072cbc71791009663989d48037009400d80e481ff109c0e88bfd01fd060e0ba81970305061627e8101059503ce1ec89708097143c0f8400f89ca138c4e840038006003c025815f089d012e0078452802709a4556400f8026003c24240138006057c250800f802606bc00780f30095004e21e80030472004a079c4e90a0a192c5ee864d0b5a03cc07b8b4481e7330c17e8184802706bc025800302be043c1e78b35002603ca032c46f00ca01840df41af961e077c025411b85522442025c04b09d201bc282864d0b5a046c3df8a7311b9046e27485050c9a16b41da81ae8097000c11c8003001e046c087806f040e087423884e90a0a19342d6804b0a0225f41d889a71a0a074c65b421d8006043c08d800f040e14041c183b512b6074c59e4207840e116c00989b4840f116c009897e82372c540018239000604f4037810f023610f41ce825f17c5046e22d811b17b1074e238804b09be143c291843b0a7506be3d98a73119d06164728c2911d1003e0018239030a003c0e9800302be06ba0f7c9a106fa25c20d7c50108860dda007c00f030b0614248400f83be2c540c281d3081a06bc001810f027a07bc22d839d001e10bc1ef41ef84ae074c2388185085e0e741ef856d0489003e27485050ca6155417c800f0f2d061621e81d2812b0ed4467400f812a13a4282864d0b86306c01d81f70c96172c2d6841304ba0b0c1c58221016e05dc0c2800f01b9074e00181d303de2cd40af882506f220a20f7c10f00260f240af83ce83a706bc00181d3166a03ce08783cf09d2141432685c31836025401d864b0b9607dc67a8657099218a42d683f30542181c08d861d02fa186c1dc80d5076603cc1ab832512ee0ea413185b10be21a1c62382ed08ad074e0e981df82be000a0e9c1d316c2074c0d78003021e1d64589811a83a72f6409e81af0006043c22d811b89d21f34150803f0a0a1934314860707e6192c2e585ad0b8607dc60d817d0c3633d408d835706b216520d7cb0f0006057c037417184d22ad2037ccbd1259000e001806f112503de133813a80df000c49980c911c5000e00180f70a0206bc24383e516b1004e27485050c9a170c60d80950076192c2e581f719ea18a41f986070d9605f403788bb01aa0ee41d982910756004c1e0841706fa0aaa07bc4e901ee14143258bdd03a605c421e81de82e313a4282864d0c2e000c0f78171049907be0e980f709d214143258bdd088e077e387841f0e15074e27480f7000603241c485050c962f74280836511d2099c56b863508fa239421988e081ef14040018c9101fa24e445c8681057a0a7a037c03b0a0a193431483f30c0e1b2c0be88bb016a0a442c986588013143c037400380060024449407784f61cba004c003089e000c103800900ee077c634864d0ca6192c314855517ba074c111821d045203dc0f281ee84531e4424d8ab48447088c42c41d38f1221c443681d31089077e03b82070012000c0ef4223914e22cc1308afa83bf06c463486530aaa192c5ee81df112a22444258c9d1131077e341868510e205ec43a4077887a000c10381df044600243c68891111e212c28481990c9a18a403b8c46844714d4270864908de143c13a8b02843b1e1c265885c84030a1424941ef98ca22aa0efc00308a50686272855282f711e46328ab516ca17fc254400382f6000c25083e50d8505ee103800902f6068415b848f08a10296052870a82f705ec27481df0a06194c2aa81a1040e002410e820102f6077c0d08207001208740f7890b08261fba10ec25509d2140c32985550c9a16b423884431a0a088c12f821c84472bbc485421d93a225d423b88eb1311080612f87cb05f227420f7c48f139906860ef8207001207bc0d041f58f4624d449880f7117107be27485030c962f74329855508c606c42748939126a1a5434b893118ca2ad45b2826f054a309c03341df887a05ea0e9c199048905ee103800902f606845eb864d0b5a074c247849683a71f0c53988e0834313a4281864d0b5a08020bdc207001205ec0d081d303be270424789c883bf2f5c32984630c9a185c12984e918e226040ef898508de119423e898883a725b424789748343081c004817b0342111c1e289c483432f5c32985550c9a18a400484e907e60a84223848b04be262416e89d082f713a4497893107e6140c32686530c2e18a42aa88f5123631c4488844705ba24d208dcb1b01e700fc30383f309d207dc60d817d0c3633d414880b5075a0eac2da83c107320e6c63584570586074c34340038006224c00185090c96172c4998709133e08a447140af832a07f203bc47d1131000e00180af00ee10bc21e887911122244560889481a3) (q (ReplayFast.packedGroup 6 0x192c5ee86530aaa19342d68009088610bc07180c9009e20543c2882302122072071c843009e202a013c07309fe009c01440e1800a03840b2800281c30014280800909be11a428683e702be090a066c04f12ae0bc43f7404f8d02013c24640c9901a201c53787fe818f11c4309807315e5031613b8257032606940de4041931212344674005962a0014020847109be093c057816e800b10f458a82c5000a0104228848508f2204c0f686530776155456940c180122cd2047c1b30f6d001658a804108d2137c0028289015d001621e84690802110c01082b3085e0012020c42f087a023a015c3af12e10066284864b17ba194c2aa864d0c5200ac00c8040817314d45b440b7868e25d2057c53916d1026e0d380cc812f0e545738178810313a40ff8558801308b4004407d848a25ca002c005012e074203cc331031501de23d8c248083276c13d837311c900ae0fa8932803309ec61287970f8632743e540158c962f74329855508a22c3c16282b708f63274612879680231cfc1dc88ce801308dc0048011002a08ec215800308ce14341818228801300640608019001208ec44b4009802a010409e802b00120f8403b81ff09de0a0404d834303f617841cb831d0a86089411080ef040501de11d801911cd010600c8040805708e411d870d003300440048435003204ec4558611163900661198009801208dc11d8936801308dc49c82370022005400c800916ad00660088015046e000c2868467060601dc11b8011002a08e4001850d08ce0c0c45c86f1003200ac104812300f21d24661874b072e299203cc23700220054001850d08ce22e418180190412138409f8141018e0854000c079000100662718c2e802b08dc131823b183a08ec0088239002a111c1c24015962a006411c8237027a2fac283864d0c96172c30885ad002a24844a088bd0de621a41d8865f0ab600ac0ff8209063a1e6c05b8202802b16b403e83a5127a0ed41ae8861002a22da03ec459077e0ed448e404184762c4200cc435002308ec11b80190102000c0088955116228442778909085e059c0fd40118032110c11b823b0102000c21580190172059c008890d141e010445a8a0b03fe0fdc23880af01e9004611b80190476020405c80c904aa004403e83db00e6167c0784011800610ac008814501890326040823b046e088a008c00312a221cc008847909de2a92062c0031152097c3f28267145d030611d89dc817310bc00c40818032110c2178057804210042348046803708041404019846e08ec02b80b90006059c2158019141a281c4ff89551162284448483f716be13ac36b8ab10cc616b409882c306a60e6404089f4803308dc11d80b9000610ac13a805702ce126400c82cd0416006c0d88bb9018203144ac40c180ae08dc05c80030476059c13a842b0932006400d8bb903620b3410580c1018b2f0c5de8b7b03d200c40628052818308ec11b820b12a2252c4a384eb15622f0c2dc8b7a8037000c21581670036010406480c101c21f94502819911522814277841481c324043ce847b155a0d4461240c99296251c43987a5118a11ec5568c8703fe198c33385ad0aaa264c12340b980ae08dc11d80b90192273c4ee842b08d6094c4ec8aad0cc616b449b88e71a0a225a064c0b908d6094c02b823717d60324282864d0b5a24e44748d051131032602b8beb046e0324070847b04c62f82070c23700ae117c1198930819308dc49a85050cae132463c88e4817308ec02b82370172277421589cf13b20306556847b0cce1554255893703ca1f2205cc057046e2fac05c85050c9a195c30b85ad0992030407083a30191038610387ef1216255c17888b2819316b40648b2911d21f2c44c82f1127103264a48b6b0fc503064a687e71412117c5b540b984c62fac282864b17ba2f8405c8aad053e2ca432b84c90c9a16b44728935112a0bc43e340b9939a141432b84c9126209fc0f287c2811f11445f585050c962f7415b82c5161e29bc22740118006254443987a500222312020c0030fe224345088959116a32b41c6401b8006006c02089ff0fc2228c5018947145e2b5a043c48913b1015e21c80198476006422540478c5615fc0f04019856208dc11d804700ae0d9413a801904aa085c3ed81b10832082c0478003010d023e12a846b038601cc03880b9067606aa02bc019046e011c02b80030362106411d820b04ea0d94043c42b048a2ddc5db8bbb178204540ba81c909a1015e173846b0a1a0384071821309c207f40d381d301fd011e11c823b046e011c190812e808f0d942128275008e10ac12281df17960b545bb404781ca09d413181df04e20ebc07e81bf094e015a020c9471146099c501401b843a27fa00cc2a5046e08ec11c801906ca09d411482b1084610942138041000609145d28bcd16ee2f3c08b801a808308a413a808705760104023846b0bea06ac5f782f504dd011e1588365045209d415080c901722f345bb804705aa2a4c5e5404189c2085c26d8521054617d200cc239047608dc00c401b8e2e1c6423c871a80330854109841909c2006400d827506ca08a40438423084a109c06084db0082023c1228bb7179e2eec5e081971739023e00182a303c2078c235808f03510a9611b823b04720d241c282b106ca09d413181de8037006c3ba42a185620d9413a82a10193) (ReplayFast.packedGroup 6 0x12f43348c9d0d6e10dc35e410b8d72111435e409387721a2202fc67307721a4a02cc6bd004e016c02f805d022a09cc12b810b15c201640dd812d028e2ed202cc27300b22bfc04941198a62046202cc273021614c4113805907da0c7c056405980b2017c096827302162e6c113816307d20ae45cf8ba1094e1ae2096c27315fd046617d8b388217017c02c805d0a1e2a7408c8a5d021629a208ccbdb15390456004867f00b6017433c868d157605fc22086b4822708fc35e410b85fe30f2084c00910210416004881e82032a1c53e84a7151903fe01381650655030e0b280268017009c008815f004e00442808c7d092a0ef4005837f087a122423c816519223264061400b877a204c32985550c9a18a42718501049231f41f986cb060e002c58b808708660e3a07ac0550bbe0a12020c257008103ce004824281e3032455640ef84ce2bd461440a181421972056c32104d501ce056807281d7054414c40e9859a06fa072c35d0a62076a00bc261002d038e067896a81c300c417b8078819f1104066c00512e503261f88190818f13cc23d826718bd03160088d0a8183101c18d40bb8146190c018857480e70fa4191406f874204b2036c22f0215018e1ee89d8809702841ea806c804f009c025800908b6340c039404b80c6012c0378bd8812b11e412380f5097a12d4334863480df3074013817f00de171c2308637086e0f7a037c095115e009e013823f183a08bc0078072804f009c0378c1d012a0b945f140078872001a039c00517b1009e0138b3d017601ca04ac09511b901ce1ce8073094210dc1ef83f7046a114c5f1829709de199c31a826904ce22e2039c235088210dc58a80c1003711ac12b81c30af201cc00d40c187762f641ce845317c60f7c1e18ac50cc619a430b84c914820c2c31e891a8177009c58a82270a1e2cf2057c5d90675026e27282e91639024638f84f4811f0154189408189de128c10f407b996a203a03cc1c914f10196007800280c7002422d40178972005c08c403584ea00d202bc6d10db61bd44c886f6809f070c1f1404b88823072023c3f308f233aa00dc1a700350106286830880570aa448d402980f20782007c009001d006e099801a801f00645f18047005200ac00c801102ba0104243800f070e315a007c8130c9a170c60d870311ba044c00740419026192c2e5864d0b5a06c413e804b073a114c1da8041119e09a40b88ced0681012e409864b0b962f7432985550c9a16b4271888d194233d41ce86b311ba05ec1348ced06821232023c01908b500ae2238019002200a40158435008e14dc197807b0319011e0b085a080570044128802900ca0594223801102c202ec2d085368053006422d8d03004f04dc3df40259a061e5a00cc165002300640088b0f08a200864098657099231e4467401980320ee422882e50e7d00660088b0e802f06546534011962a08bc0b58005002e00441e78009166a127c0be8181089e121427481f707e6141452d816f0d961934329864b072618a445d85550b96181c05a829119ea0ea42f88cf308f21142008c005079e03046818009089e13a42828a5b0c9a0f8c2d6824f0af20654008848d08a1005e00b8c6f02d60024052889514b620c200bc16f086a005c223816b0a1e11bc47b84bf0032055c16583d1197603aa00bc435002d006e469831080332fac281864d0b86005c223823d08de093c0048005015e039c158801b00320ad454180071311006e00b818d032a2fac281864d0b5a113c246801080331c543bc883d100a229200bc447000a093400483cf166a0adc68181f111f100562748898801f09a4040400b88f209e2003c2a912e900162178443001614040028015087a14ec02b800704ae012c59e40078032140408280f317da09ec007821a800b110c0038005002e033c0314017800a31b2003c00b087a001412d85050ca6155400d801903de1eb413d8c2518f50016005843d0036005400283e5002e11c412b815f190600ac0de800716a5005e0af8020800b001421e801b002a002c004801908e2095c012806309aa101420180170386318c03983d3005100961f2825706da057c074814f00e6167a010cc8301fa00ac05b8a3d19090056005801504b610f4282864b17ba114458782c5056e32740084015962a002c21e8005002a009423880210802009c023809103a1011e27e829c804f0d842008021041a040427e84710596026c1568046802b002c00d8027009e110c00a404f962a11b4005800909be05bc12c80b8804f006c58a802587ca05ba00ac50104b600543d6802518f60cfc0f784790435006e2218056802b096c00a8502802f0404107400b845e001600280e108a5001e0ca819e800b038459e84430016001400d80170006095c02581c1018e018c23882b315e6001c03982c7028e0a0a00dc0e30016038400d8501000a095c21e853b0095006e280800500160084106850d08e2002426f80c5088606bc21782b306da009a005c0e30012038400d8005085e000c287800b09d2141432686530b8618a42aa845b16320e7425083df05de067c02781b3026d013e177819f057e023a00dc0e1087a032402784e90a0a19342e18b19019a195c264801b00dd033647284e90a0a195c264864d0b5a0332064c0c901c7038459e40c9800a094423484df05162da2027c4e90a0a)))) (q (q (ReplayFast.packedGroup 6 0x3406681210e1a2b440ba802702ca15f40a682190386063c54781a100ad00360158b2b145a2bc406f804509be147c26e851d09c229f40068051014a241468586dd1a06013a028ca5f003e157c3ea8547027a196c2ed80a103622c8c5938051026a2ccc02e8315022a0d5458f40a5814a0336008802b165628b406f8045003e158c1e584dd019900360158b2b145a2bc406f8013008a007c2b183cb09ba003405680a5019b1db41db8391165d02b600880a582be009a006ca7d008a1374270870d001a029415a8139087203ea006ca7d005e007c2af819b0aba151c024813d001a2a6405880dc801b29f40068cfb06ce00dc597400d827a29f40348ab9016602a43dc8b1f03aa054c006812b02662ccc58682b9166d011600f855f0faa011453e8117165d011608784df09c22bac073813d015a297c2d78045164502b608784e101570534073401f89be138400f8b230156014c4fd802f021e29f457580448157007c591803b89be00ea040c44d093101ee1588b4e807f0ac45a6402b89be0c8416d8013007e288457182d315b2294c14a877506ce00aa01fc03f09be0b6c0098321083201ec1a682b101560204042ca2d05a62c8a040c08105a628940c18a1281032bdc0c18a6680f700fc20c8b2f1602060c53680ab015900fe26f84dd05b6112a019c033146a00fc510405b87d2009a01dc2cd056100ce019803115b100ae01b8a748027004c21b802a802725b44ba8013005600242228971047e203c03d8144802700ac22280cf010a09a40fb8219019a13ac20c897108f6004c02d86630cca170c2d686290a862c6409485bf19ea087c110803b027e02cc0bb818902a2009c040839301d6010c2c883f7055e042c149813081030c6404087a8810b03343d580cf02da03d44b8847b04321064170808184ae020401584dd0a6201045708499047e068c04240cf819e03d44b840cf819a00ac067878b02920334067811b0f29033e23d84a50832020401584dd019e038c12b80410a4612640428235005608fc0d140e3810200ac26e833301de211c19b811b0a1e23dc42f40cf805614cc29882e102360cb2066c0cf019a00ac07181c503f208d442340cf801203d44b8847b019a13ac01587f51002033c118880e819f079452240cd819a033c4b580090056310407240f5888a00aa066c02b018e0332072c23f101d020607280ff0a42144c0158113054e11ac238897112d600244078801103a20bc40b80f501de1fd459281e908f2098427781ff1852016c55880810cc6288c0bb8629039e04b41718c6a81eb044c23880e50012207407f880f10020984290802b0a260a9c4b58971190e03d2089c0e500560024400877f103a111407f80e50012203c130802b12e2079413f85dd17ba327407ac4371035039601580e5088225aa072c02b019a039408987b101fe03d448c411b99b63272089c02b019a044c01582350235023e23d808e823703943d581e502fe2d0c43c411381fe2442072c02701ca03be11a802a81cb14840158513054e25c423580ff01ca21dc4b1896101de243a072c0e502be0caa072c9750df214840158513054e21e407f802b02ae07dc01581130762259407289668227099c04840cd888a25c2015c973049a08bc4ba8973019a00ac17288ca813f027c0dc81ea8223057c631410987f60fe42b8811281fb099c14d4089811224c4217802b961e009c497891b0056055c49b81410ca615543268629029e0224498893501fa24a42738009021224cc3658ce9000d0426408810904ae00ac0ab8937028219342d6869916aa24ac45c8579032a06943048123035a183a07ec92f0012053c49a891b0056055c49b81410c962f7432985550c9a14fc2d685c30c2e04240d8808912621a544088b57030a330c21482bd127222e437880fd02460b7c488811b0cde04a406981370c1223ac19a811113e60c3a0abc089086e24c2084c089126210dc0ab892f0f4624dc681810882af02242178930811302240ab8936811302240b04157811211044974089927200ac0a78935012624dc04484491221024e1f882c1028102261f8814f126a11ec0ae402b82ae24c40b3892f012624440a78935123600ac19a80891271059e0938441126d049e049891102ae24c443184f30a0a193430b891b024e0586002892e82af024c4888437126e0584497802b02ae1e8c25b810882af10dc49b886309d2004449c85050c962f7400181570776006c5ab4161886e001449b415d99d6246a049c4430125055e1318c328127112449b892f1272024c21c89308127053c49a886309d214143258bdd0ca6155434a8995158a2ab409c8315014e056c136800901262cb4408414f888e24442228937087a24bc21a8931005623e20a0c8130282141427389a482831414272881313a2204c0a085091026140415e8bfa82832d142848813030a0af405b413b8a0a139440989d0804b0094401405980b2304209bc05902f5003602c800c826701640ec412f80b2309a096c059144d045602c83cc81070164041411380b20eb2085c0590751024e02c8c3e80bf05fc433405d80ba06dc0dc8b0c80bb2b340da8ad080b713bc553405980b6016440986be80b7193400485ad0d1a2a5c33f405980b601641dc86a880b3016c02c867680b70164089805f00b2016c049867080b7042c02d805d0496) (q (ReplayFast.packedGroup 6 0x2f743e5862507d900be206864d0cc605040018027068a10cc29a8beb07da2c741dd89d108be14aa016c009005720d404482e51005009601581410cae13240048831106a022401284ed0f0100ae2068003001220c40158263040a10e4416402b902a007c3fe40238f96340c41a401f81ee13a4474825d199500060008040802f000405c401580021922009c813002a1412001c0090026008c01688130c962f7432685ad0c2e007c0148003005e00ac43e846b11e6005c425402f805a03dc014402d804602b400f80290022000c05b85090c9a16b444c88351a061f2c23582571a0a23a2015c0d10fed00a600f8088804702b400f801307de27244478aef0111007e06180108017007c11f8b5700122cec011800b087a26a2005c00b0046007c21689a8801700a40058b45135e26ac063888a8047008c017800b168a26bc04789aa8017009c016800b0fa2007c5a2802f0fa6008c3eb802b08f60fc467587b4805f10dc00f400b805a00a40058449003d002e0008013005e007c298800b008211140098b450062099c44f887f008e2272018c01f168a10dc4d780f116a500be000801f0a62002c0208b4513ce226c4c584ef04ce00bc23789e908f20cd40b9402f8002007c298800b0082095c13e8ae1023200d2016c441003d00ae2248012805308d400f4023888a007e00f8b57167e2d1417288da801b204c32685ad0d020034246401f804e0594005401d866a004a006c4750181002e4bd83b90ec1000600584470001002e0068013003e009c000801d07d2002a00ec5170a3a12cc00e8264803f007c02d800a803f003400980010a2e14742598a3b059e007451a400d947e137c01f801305a22d74039800b8046007c0068013001600a400084df0642009c1f082b100560b4c16484bf09c213141b38375006e047c5418aeb153500ae25780a3009212fc2628b67039a0c74164836706ea1ee45a0815b0a4a17b40414023801a004c26f8b2f0562021200fcb63001a004c00584df05a601ea006c01f0051002e0148001097e1314521800d143628fc1ba83690076002a00fc001068a009a006c029023e28fc51680010a3e137428e84e100160d9c01b8a17017a30dc50981c3144206e420780e9068a004a005c4dd011a0d141244001804e00040af8011001a00bc015801f00160004087802307c2137401684a705ae05a40f280df13f6158c1e587c90722147c28e804516cd00b606f89fb0ac60f2c1c88b5c8047000411e80888003002c006802b09ba13840008afd00462a1c073813d029a2b7c04e8a6a80470034015800115fa002c00f84dd09c22b7c070821901e6030c0624001803e004c21c800d005e129c015800b01be007c26e802d00a615742b287df0a9e00045848ae9039205d4070821901e609f4143809f168e008c2188101155601b41b3803716cd000606f80530abe1f542ae806909c200045648033006229dc03f813d01cd00ce564858b006604f403f8a590152051c55980b300722bb404080ba8073077424e8bf715f22c140aa806e8067137c26e84e1120a342c04d80fa8003037c02985650a9e157402484df09ba13840e480330072000452a8a75007a24146858b2901f500f605480610fbe01a409e8147155e02cc01e8acd03ba12745fb8adb15ca0554375403d89ba0e54095821915aa0a1c07940018392037c26e80e1043203cc13e81eb0362030c26e84e1018a000201cc1c900a615942a7855f0faa137401c80e1013e086413e80f2807329d40a180388067014c2af87d50aba1f7c26e84e101ce04f4019809d007301ac02e80a1093a2b6a019c4e101ce053426e8a5502ea038410c80f3050e008e27080e7023a0534527802314c500c62708a59015629da017c02b0016037c00f800d006600b402984810fda159c57e808b083a32a2016c02f005a00c453a807514a900ce0a584e11062137c4ed89911389002e0058a170242002c50b804f146a00ac51d84e101ce00cc5238317007a0c340254033803e00ac51d804f146a00cc0058a1709c2039c01c8a43002612fc26384dd147e021c031843906e205942eb822b0af9012e0a68a12807b00cc0068a25039200ac51d80a7003e0cf42fc85fb0f06153c51081f300f209f410c857c807304f418a814d14260c3401c804a8017007c009802b005210e4005402985ae009a005c0330986137428e8a3f006e27641b3800b19f200a2019c04f146a015c50b803d006600ac51d8051146e0c041478a25009a007c08f8a21143605d4058805880af0484019c02b1476013c51a8051146e0c04147801f144a00cc510809700ae285a04bc175009a138440f86fb01a6016202bc02b1476013c51a8a3706020a3c00680a7003e13840738075027a04945094051803e004c21c8051147e33e41b3803a80a3015c00f8013001a00ac51d8439094e291c24e8a29144206cc512857d0432014404b40579442007c009800d005628ec21c84a7148e127451480a704fa0674028c44d15fd013e00f82d90025011615c81bc807700dc0908a16803f137c166801f1a2200ac00f8a3b059e28fa00fc02b003e00ec1328b5c803f0b5416882cd09822d32006c02b09be13745958a2d15e2037c00f855d0fbe003416682d1164600742258ad103ae33fa006c02b165628b406f801f0aba1f7c57884df0a3e137428e84e1008a) (ReplayFast.packedGroup 5 0xc002c025004d000e00d80070012007c00680050016004c00780010a76005c001811b00420984008801508d616b42df8163032a02bc68340138032008c0018479005e004a00cc01f00060044002800d003207e412b84710ada025200fc01700060794016800509da0dec2f1817f0aaa00a401140038016000a00ac5df18f1002e00a800d0016006a00ac009002210f4011801502fe040c0024015888e10f400f400b8026009c1d8800b002900be1f9802f09522b1c31d8307191100be18582f2805b0024008402b83ee13bc0654029885e01dc010402582ca08fc00d400b8a1e002a001c00313b1008e00189c68043000c4e7401f800601f200dc003162100660018cae802f000c49b40138006261a008c0031065003e00189d4801b000c3e4400780062772002c8e70007001400189c9000e000c49785610465001e06183cf0007004c003801100060194013850d002a003c0068c6f132e24942828657099231e446a400d8026001c007801710c2249c001806508d622dc676800d1245005e00980070022000c032846b04ae005c44384e90a0a19342d68d0511ad005e40986570992004c00380fd18f22122009c017000e003c09380130c962f741d8800b0032007c44c40198022000c0328a490776006a00bc007001e049c42580f711d1001e00b81410c962f7432985550c9a18a400181b1000e2614351898909c6233c01089831862305c60384790c6a03e40e38c990031008601184750041008e0038017130a262404989810006233c0a0864d0b5a341c0ca80230b7e0412011c007119e262413080288043000c0038017130a233c4c486a30282192c5ee86530aaa06c464c8be114a212a44f281cb0033056c09740078006004412b80170282192c5ee86530aaa193431481b100120ec4005802702ca04440448025093e00640be80070d1623a4015802111c5001e00880090006009c0b2808904ae04441d8800b00460b9401081410c9a185c4eb800711e9008612b8020804b00440a0802702ca02240048657099220d463c88028047004406180890046238417289d080470044004800304ae050400b802702220ec400586530aaa23e418580190126019c4eb802188d6070c2bc801b00e2069404c401991ca0b944ed4017845e005c0058089076200844c440178006004412b846f002e009a001c0270032008c68180030049008e3d1802d0012008a016c2e50f2d00ae2718c31182e301c31a80f903d2056c18a8a7e80070044016879700060504016802b011100b60178055005900ae08687ca800700bc206800300ca009c1a2850d08ce10cc29a83030056015424d813b0c96))) (q (ReplayFast.packedGroup 4 0x3400880150042009c62e80168033001c001800d002a272400883f10032017c44c4019883211443e580011312275c13d802e802b20d4005882d00220054010800515ea1b5a00bc87d111e007400c40058022001423d800711290016002800908f6001c418400589d607dc00b83f1004a0084133871f0c5a03b41a182810776177c45d835306d60dd4002401788f6005c0068007003d005e23d80170036008c13381f709d61c7c606862d083603b41a183bb0502177c45d835306e9005e0fb847b000e003400b826701221c4a00dc007001a277a002c00509d6120c23d82671882006c38f862d030e0fc40fb847d05020d0c2ef81590b8616b445d8211016a001c00b88ed0e220e7c06b80428037099c0154015802a041c00d4003804e14c400140258a16000a011c4f700050016002892880430014044401f800a251200dc0051029006600280030a62022444a80190f1a0c9c2564019889e00044498479005e21f200bc24100050056002828d0111004e0f3801101b2000c00984450589004e0028003002200242208445086e004c04482b704ce29bc23d80c71512198c33280bf009a170c2a28c1b01aa1b6406d83f10211004e00280890fee20c4416882b019229ba008c2350005003e2248002801b1104001400b886e000a003c4450007) (q (ReplayFast.packedGroup 1 0x144e8889104ce270400a89cd04f616943e180030001003e009800b0ece00160088007001e22540108007001e276c0028c5c801f00640028007001e) (ReplayFast.packedGroup 0 0x24006800b001e00144e880210022224462e80070042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21511 : (runProg 6 (evenMask 217) (s21511,get4 s21511 0) p21511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s21511 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5328 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1270 121),(R Z5861 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2538 121),Z3706⟩,⟨⟨(R u7 Z306 7),(R Z5458 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6136,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2839,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨Z529,(R Z5579 u93 93),Z529,Z529⟩,⟨Z1925,(R (R Z6434 u83 83) u108 108),Z1925,Z1925⟩,Z3071,(R (R Z4860 u42 42) u106 106)⟩,⟨⟨Z884,(R (R (R Z5712 u42 42) u102 102) u106 106),Z884,Z884⟩,⟨Z2252,Z6885,Z2252,Z2252⟩,Z3422,(R (R Z5198 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5366 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1364 u28 28),(R (R Z5974 u68 68) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2635 u52 52),Z3786⟩,⟨⟨(R u7 Z338 7),(R Z5487 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6212,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R Z2876 u127 127),(R (R Z4475 u42 42) u106 106)⟩,⟨⟨(R u92 (R u80 Z584 80) 92),(R Z5601 u102 102),(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6500 u88 88),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3208 126),Z4937⟩,⟨⟨Z1047,(R (R Z5758 u42 42) u106 106),Z1047,Z1047⟩,⟨Z2310,Z7026,Z2310,Z2310⟩,Z3498,Z5235⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5414 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z6016 u68 68) u108 108),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u116 (R u84 Z2707 84) 116),Z3830⟩,⟨⟨(R u65 Z421 65),(R Z5516 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u99 Z1808 99),Z6276,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u121 Z2950 121),Z4633⟩,⟨⟨(R u46 Z661 46),(R Z5637 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z2061,(R Z6586 u108 108),Z2061,Z2061⟩,Z3319,(R Z4971 u93 93)⟩,⟨⟨(R Z1127 u82 82),(R (R Z5774 u42 42) u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2409,(R Z7697 u88 88),Z2409,Z2409⟩,Z3563,(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5432 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1557,(R Z6060 u88 88),Z1557,Z1557⟩,Z2767,Z3881⟩,⟨⟨Z472,(R (R (R Z5546 u42 42) u93 93) u106 106),Z472,Z472⟩,⟨Z1873,(R Z6384 u82 82),Z1873,Z1873⟩,(R u126 (R u121 Z2998 121) 126),Z4800⟩,⟨⟨(R u80 Z798 80),(R Z5659 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u121 Z2125 121),Z6688,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R (R Z5013 u42 42) u106 106)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),(R Z5810 u127 127),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,Z2454,Z3616,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5336 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1282 u93 93),(R Z5867 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u121 Z2547 121),Z3729⟩,⟨⟨(R u7 Z315 7),(R (R Z5464 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z6152,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,Z2850,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R Z543 u67 67),(R Z5584 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1931,(R Z6446 u83 83),Z1931,Z1931⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4864 u42 42) u106 106)⟩,⟨⟨Z935,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z935,Z935⟩,⟨Z2262,(R Z6890 u88 88),Z2262,Z2262⟩,Z3430,Z5209⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5375 u42 42) u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1386,(R Z5982 u68 68),Z1386,Z1386⟩,(R u99 Z2651 99),Z3803⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5501,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1724,Z6224,Z1724,Z1724⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4551 u102 102) u127 127)⟩,⟨⟨Z615,(R (R Z5608 u42 42) u106 106),Z615,Z615⟩,⟨(R u71 Z2018 71),(R Z6512 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64),Z4950⟩,⟨⟨(R Z1070 u93 93),(R (R Z5762 u42 42) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2345 u110 110),Z7158,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3505,(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5420 u93 93) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6028 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 (R u84 Z2712 84) 116),Z3854⟩,⟨⟨(R u65 Z428 65),(R (R Z5521 u93 93) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z6350 u82 82) u83 83),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2954 121),(R Z4719 u127 127)⟩,⟨⟨(R u80 Z681 80),(R Z5642 u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z2077 u102 102),Z6600,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3323,Z4982⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2423,(R (R Z7723 u88 88) u108 108),Z2423,Z2423⟩,Z3570,(R (R Z5275 u42 42) u106 106)⟩⟩,⟨⟨⟨Z267,Z5436,Z267,Z267⟩,⟨Z1566,Z6080,Z1566,Z1566⟩,(R u126 Z2803 126),Z3886⟩,⟨⟨(R Z490 u106 106),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1885,(R Z6398 u82 82),Z1885,Z1885⟩,(R u57 Z3022 57),(R (R (R Z4816 u42 42) u93 93) u106 106)⟩,⟨⟨(R u80 Z802 80),(R (R Z5665 u42 42) u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z2196,(R Z6700 u108 108),Z2196,Z2196⟩,Z3372,(R (R Z5017 u42 42) u106 106)⟩,⟨⟨Z1202,Z5825,Z1202,Z1202⟩,(R u80 Z2489 80),Z3632,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5342 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5872 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3756⟩,⟨⟨(R u71 Z322 71),(R (R Z5468 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1668 1),Z6172,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2855,(R Z4408 u93 93)⟩,⟨⟨Z548,(R (R Z5588 u42 42) u106 106),Z548,Z548⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,(R u126 Z3195 126),Z4873⟩,⟨⟨(R Z942 u20 20),(R Z5734 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2268 u42 42),Z6896,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3445,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5379 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1427 92),(R Z5994 u68 68),(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u116 Z2697 116),Z3822⟩,⟨⟨(R u1 Z389 1),Z5506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6240 u82 82),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u116 Z2916 116),(R (R Z4561 u42 42) u106 106)⟩,⟨⟨Z625,(R (R Z5612 u42 42) u106 106),Z625,Z625⟩,⟨(R u71 Z2023 71),(R (R Z6520 u88 88) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126),Z4954⟩,⟨⟨Z1076,(R (R Z5766 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7261 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3521,(R Z5257 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5424 u93 93),Z163,Z163⟩,⟨(R u126 Z1542 126),Z6036,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2738,Z3861⟩,⟨⟨Z440,(R (R Z5535 u93 93) u102 102),Z440,Z440⟩,⟨Z1831,(R (R Z6358 u82 82) u88 88),Z1831,Z1831⟩,(R u121 Z2959 121),Z4771⟩,⟨⟨(R u7 Z716 7),Z5648,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2082 u102 102),Z6626,(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3327,(R (R Z4992 u42 42) u106 106)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2428,(R Z7787 u108 108),Z2428,Z2428⟩,Z3589,Z5286⟩⟩,⟨⟨⟨Z287,Z5440,Z287,Z287⟩,⟨Z1574,Z6104,Z1574,Z1574⟩,(R u126 Z2816 126),(R Z4067 u93 93)⟩,⟨⟨Z499,(R Z5560 u93 93),Z499,Z499⟩,⟨Z1897,(R (R Z6406 u83 83) u88 88),Z1897,Z1897⟩,(R u57 Z3032 57),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5669 u42 42) u106 106),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u99 Z2233 99),(R (R Z6831 u68 68) u88 88),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3382,Z5034⟩,⟨⟨Z1206,Z5833,Z1206,Z1206⟩,(R u57 Z2509 57),Z3665,(R Z5312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5353 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R Z5960 u68 68),Z1341,Z1341⟩,Z2613,Z3778⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u65 Z1694 65),(R Z6190 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2872 u127 127),(R (R Z4432 u42 42) u106 106)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5597 u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u7 Z1992 7),(R Z6480 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3201 126),Z4901⟩,⟨⟨Z1032,(R (R Z5754 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u46 Z2300 46),Z6976,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3489,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z6008 u68 68),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u116 (R u84 Z2702 84) 116),Z3826⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6250 u88 88),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u57 Z2946 57),(R (R Z4579 u42 42) u106 106)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5616 u42 42) u106 106) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z2047,(R Z6532 u88 88),Z2047,Z2047⟩,(R u126 Z3306 126),(R Z4965 u127 127)⟩,⟨⟨Z1088,(R (R Z5770 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7538 u82 82),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3546,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5428 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1547 u93 93),(R Z6050 u83 83),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2757,Z3866⟩,⟨⟨Z454,(R (R (R Z5542 u42 42) u93 93) u106 106),Z454,Z454⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6370 u82 82),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u121 Z2963 121),(R Z4783 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5652 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2099 57),Z6664,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3339,(R Z5006 u102 102)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5786 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2450 u79 79) u127 127),Z3608,Z5290⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z5444 u42 42) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6120 u83 83),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2827,(R (R Z4215 u42 42) u106 106)⟩,⟨⟨Z515,(R (R Z5565 u93 93) u127 127),Z515,Z515⟩,⟨(R Z1920 u102 102),(R Z6426 u83 83),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z3058 121),(R (R Z4839 u42 42) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2248,(R (R Z6852 u68 68) u108 108),Z2248,Z2248⟩,Z3388,(R Z5046 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5837 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2521 57),Z3691,Z5319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1271 121),(R Z5862 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2541 121),Z3725⟩,⟨⟨(R u7 Z308 7),(R Z5460 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6138,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,Z2843,Z4317⟩,⟨⟨Z535,(R (R Z5580 u93 93) u127 127),Z535,Z535⟩,⟨(R u46 Z1926 46),(R (R Z6436 u83 83) u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5713 u42 42) u102 102) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2259,(R Z6887 u82 82),Z2259,Z2259⟩,Z3425,Z5204⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5372 u102 102) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1365 u28 28),(R (R Z5976 u68 68) u82 82),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 (R u99 Z2642 99) 116),Z3787⟩,⟨⟨(R u7 Z340 7),Z5497,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),Z6214,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2877 u127 127),(R (R (R Z4513 u42 42) u102 102) u106 106)⟩,⟨⟨Z599,(R Z5603 u102 102),Z599,Z599⟩,⟨(R u71 Z2012 71),(R Z6502 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4941 u102 102)⟩,⟨⟨Z1049,(R (R Z5759 u42 42) u106 106),Z1049,Z1049⟩,⟨Z2336,Z7059,Z2336,Z2336⟩,Z3500,(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5416 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1443 92),(R Z6018 u68 68),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u116 (R u84 Z2708 84) 116),Z3832⟩,⟨⟨(R u65 Z422 65),(R Z5517 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6280 u108 108),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2951 121),(R Z4648 u127 127)⟩,⟨⟨(R u46 Z670 46),Z5639,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z2064,(R Z6588 u108 108),Z2064,Z2064⟩,Z3320,(R Z4972 u93 93)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R Z5775 u42 42) u106 106),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2413,(R Z7704 u88 88),Z2413,Z2413⟩,Z3564,(R (R Z5272 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5433 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1558,Z6066,Z1558,Z1558⟩,Z2770,Z3882⟩,⟨⟨Z483,(R (R (R Z5547 u42 42) u93 93) u106 106),Z483,Z483⟩,⟨Z1874,(R (R Z6386 u82 82) u108 108),Z1874,Z1874⟩,(R u57 Z3019 57),(R (R Z4803 u42 42) u106 106)⟩,⟨⟨(R u80 Z799 80),(R (R Z5662 u102 102) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u121 Z2126 121),(R Z6690 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355,(R (R Z5014 u42 42) u106 106)⟩,⟨⟨Z1196,Z5814,Z1196,Z1196⟩,(R u46 Z2455 46),Z3617,(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5337 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1288,(R Z5868 u127 127),Z1288,Z1288⟩,(R u121 Z2548 121),Z3750⟩,⟨⟨(R u7 Z316 7),(R (R Z5465 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z6160,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,Z2851,(R (R (R Z4381 u42 42) u93 93) u106 106)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5585 u93 93) u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u46 Z1935 46),(R Z6448 u83 83),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u116 (R u92 Z3106 92) 116),(R (R Z4865 u42 42) u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5726 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2263 u42 42),Z6892,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3437,Z5210⟩⟩,⟨⟨⟨Z35,(R (R Z5376 u42 42) u106 106),Z35,Z35⟩,⟨(R Z1393 u83 83),(R Z5984 u68 68),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u99 Z2656 99),Z3805⟩,⟨⟨(R u71 Z364 71),(R Z5502 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1734 u42 42),Z6230,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4553 u42 42) u106 106)⟩,⟨⟨Z620,(R (R Z5609 u42 42) u106 106),Z620,Z620⟩,⟨(R u71 Z2019 71),(R Z6514 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64),(R Z4951 u127 127)⟩,⟨⟨(R Z1073 u93 93),(R (R Z5763 u42 42) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2346 u110 110),(R (R Z7211 u82 82) u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3506,(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6030,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u116 Z2713 116),Z3858⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z6352 u82 82) u83 83),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2955 121),(R Z4720 u127 127)⟩,⟨⟨Z683,Z5645,Z683,Z683⟩,⟨(R Z2078 u102 102),Z6610,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3324,Z4983⟩,⟨⟨(R u7 Z1137 7),(R (R Z5779 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2425,Z7771,Z2425,Z2425⟩,Z3572,(R (R (R Z5276 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨Z268,Z5437,Z268,Z268⟩,⟨Z1569,Z6082,Z1569,Z1569⟩,(R u126 Z2807 126),(R (R Z4009 u42 42) u106 106)⟩,⟨⟨(R Z492 u106 106),(R Z5551 u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1888,(R Z6400 u82 82),Z1888,Z1888⟩,(R u57 Z3029 57),(R Z4818 u93 93)⟩,⟨⟨(R u80 Z803 80),(R (R Z5666 u42 42) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z2202,Z6708,Z2202,Z2202⟩,Z3373,(R (R Z5018 u42 42) u106 106)⟩,⟨⟨(R Z1203 u20 20),Z5828,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u80 Z2500 80),Z3641,(R Z5309 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1317 92),(R Z5954 u68 68),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3757⟩,⟨⟨(R u71 Z325 71),(R (R Z5469 u42 42) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1677 1),(R Z6180 u82 82),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2858,(R Z4427 u102 102)⟩,⟨⟨Z550,Z5589,Z550,Z550⟩,⟨(R u7 Z1981 7),Z6464,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3197 126),Z4891⟩,⟨⟨Z943,(R Z5736 u102 102),Z943,Z943⟩,⟨Z2295,(R Z6897 u108 108),Z2295,Z2295⟩,Z3446,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5380 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5996 u68 68),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u116 Z2698 116),Z3823⟩,⟨⟨(R u1 Z392 1),(R Z5507 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6242 u83 83),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R Z2928 u88 88),(R (R Z4563 u42 42) u106 106)⟩,⟨⟨Z632,(R (R Z5613 u42 42) u106 106),Z632,Z632⟩,⟨Z2030,(R Z6522 u88 88),Z2030,Z2030⟩,(R u126 Z3303 126),(R Z4955 u102 102)⟩,⟨⟨Z1077,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7268 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3522,(R (R (R Z5258 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5425 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u126 Z1544 126),Z6040,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2740 u54 54) u61 61),Z3862⟩,⟨⟨Z443,(R (R Z5538 u93 93) u102 102),Z443,Z443⟩,⟨Z1833,(R (R Z6360 u82 82) u88 88),Z1833,Z1833⟩,(R u121 Z2960 121),(R (R Z4774 u42 42) u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z5649 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2083,Z6628,Z2083,Z2083⟩,Z3333,Z4994⟩,⟨⟨(R u7 Z1145 7),(R (R Z5783 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2429,Z7790,Z2429,Z2429⟩,Z3591,Z5287⟩⟩,⟨⟨⟨Z290,Z5441,Z290,Z290⟩,⟨(R (R Z1600 u79 79) u93 93),Z6108,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R Z2821 u102 102),Z4071⟩,⟨⟨Z503,(R Z5561 u93 93),Z503,Z503⟩,⟨Z1911,(R (R Z6408 u83 83) u88 88),Z1911,Z1911⟩,(R u57 Z3033 57),Z4831⟩,⟨⟨Z811,(R (R Z5670 u42 42) u106 106),Z811,Z811⟩,⟨(R u99 Z2235 99),(R (R Z6834 u68 68) u88 88),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3384,Z5036⟩,⟨⟨(R Z1207 u20 20),(R Z5834 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u57 Z2512 57),Z3670,(R Z5313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5358,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1355,(R Z5962 u68 68),Z1355,Z1355⟩,Z2626,Z3780⟩,⟨⟨Z334,Z5482,Z334,Z334⟩,⟨(R u65 Z1695 65),(R Z6192 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2873 u127 127),Z4455⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5598 u42 42) u102 102) u106 106),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u7 Z1993 7),Z6484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3203 126),(R Z4903 u127 127)⟩,⟨⟨Z1038,(R (R Z5755 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u46 Z2302 46),(R Z6986 u88 88),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3491,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5396 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z6010 u68 68),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u116 Z2704 116),Z3827⟩,⟨⟨(R u1 Z405 1),(R Z5513 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u99 Z1796 99),(R Z6252 u88 88),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u57 Z2947 57),(R (R Z4581 u42 42) u106 106)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5624 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2052,Z6572,Z2052,Z2052⟩,(R Z3315 u127 127),(R Z4967 u93 93)⟩,⟨⟨Z1112,(R (R Z5771 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2401,(R Z7597 u83 83),Z2401,Z2401⟩,Z3547,(R (R Z5268 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5429 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1553,(R Z6052 u83 83),Z1553,Z1553⟩,Z2758,Z3868⟩,⟨⟨Z457,(R (R (R Z5543 u42 42) u93 93) u106 106),Z457,Z457⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6378 u82 82),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u121 Z2964 121),Z4786⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2105 u42 42),Z6672,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3341,(R Z5010 u102 102)⟩,⟨⟨(R u71 Z1169 71),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2451 u79 79) u127 127),Z3613,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5446,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6124,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2830,Z4240⟩,⟨⟨Z517,(R Z5566 u93 93),Z517,Z517⟩,⟨(R Z1921 u102 102),(R Z6428 u83 83),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z3059 121),(R (R (R Z4849 u42 42) u102 102) u106 106)⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R (R Z5709 u42 42) u102 102) u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z2249,(R Z6855 u68 68),Z2249,Z2249⟩,Z3390,(R Z5050 u127 127)⟩,⟨⟨(R u57 Z1244 57),(R Z5849 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2522 57),Z3694,Z5323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5332 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1276 121),Z5864,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2542 121),Z3726⟩,⟨⟨(R u7 Z311 7),(R Z5462 u102 102),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6148,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2848,Z4319⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5581 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1928,(R Z6438 u83 83),Z1928,Z1928⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4862 u42 42) u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5714 u42 42) u102 102) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2260,(R Z6888 u83 83),Z2260,Z2260⟩,Z3427,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5373 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1370 92),(R (R Z5978 u68 68) u83 83),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u116 (R u99 Z2645 99) 116),Z3789⟩,⟨⟨(R u7 Z341 7),(R Z5498 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1715,Z6216,Z1715,Z1715⟩,Z2878,(R (R (R Z4516 u42 42) u102 102) u106 106)⟩,⟨⟨Z602,(R Z5605 u102 102),Z602,Z602⟩,⟨(R u71 Z2013 71),(R Z6504 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3231,(R (R Z4942 u42 42) u106 106)⟩,⟨⟨Z1053,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1053,Z1053⟩,⟨(R Z2342 u110 110),Z7137,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3501,Z5245⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5418 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1461,(R Z6020 u68 68),Z1461,Z1461⟩,(R u116 (R u84 Z2710 84) 116),Z3833⟩,⟨⟨(R u65 Z424 65),(R Z5519 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6284,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2952 121),Z4693⟩,⟨⟨(R u80 Z679 80),Z5640,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2073,Z6592,Z2073,Z2073⟩,Z3321,(R Z4980 u102 102)⟩,⟨⟨Z1129,(R (R Z5776 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2417,(R Z7707 u88 88),Z2417,Z2417⟩,Z3566,(R (R Z5273 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5434,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1559,Z6068,Z1559,Z1559⟩,Z2771,Z3883⟩,⟨⟨(R Z488 u106 106),(R (R (R Z5548 u42 42) u93 93) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1876,(R Z6390 u82 82),Z1876,Z1876⟩,(R u57 Z3020 57),(R Z4812 u127 127)⟩,⟨⟨(R u80 Z800 80),(R (R Z5663 u42 42) u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u121 Z2128 121),(R Z6692 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357,(R (R Z5015 u42 42) u106 106)⟩,⟨⟨Z1197,Z5819,Z1197,Z1197⟩,Z2459,Z3619,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5339 u93 93) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1296,Z5869,Z1296,Z1296⟩,Z2560,Z3752⟩,⟨⟨(R u7 Z317 7),(R (R Z5466 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1659,Z6166,Z1659,Z1659⟩,Z2852,(R (R (R Z4383 u42 42) u93 93) u106 106)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5586 u93 93) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1937,(R Z6450 u88 88),Z1937,Z1937⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4866 u42 42) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z5728 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2264 u42 42),Z6893,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3441,(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5377 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5986 u68 68) u88 88),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u116 Z2694 116),Z3806⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5504,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1741,Z6232,Z1741,Z1741⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4555 u42 42) u106 106)⟩,⟨⟨Z621,(R (R Z5610 u42 42) u106 106),Z621,Z621⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6516 u88 88),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R Z3235 u61 61) u64 64),(R Z4952 u93 93)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5764 u42 42) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2347,(R (R Z7223 u83 83) u108 108),Z2347,Z2347⟩,Z3517,Z5250⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5422 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6032,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2719,Z3859⟩,⟨⟨(R u65 Z431 65),(R Z5525 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1818,(R Z6354 u82 82),Z1818,Z1818⟩,(R u121 Z2957 121),(R (R Z4741 u42 42) u106 106)⟩,⟨⟨(R u80 Z689 80),(R Z5646 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z2079 u102 102),(R Z6614 u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3325,Z4984⟩,⟨⟨(R u7 Z1139 7),(R (R Z5780 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2426,(R Z7772 u108 108),Z2426,Z2426⟩,Z3575,Z5283⟩⟩,⟨⟨⟨Z269,Z5438,Z269,Z269⟩,⟨Z1571,(R Z6086 u108 108),Z1571,Z1571⟩,(R u126 Z2809 126),(R (R Z4011 u42 42) u106 106)⟩,⟨⟨Z493,(R Z5556 u93 93),Z493,Z493⟩,⟨Z1893,(R Z6402 u83 83),Z1893,Z1893⟩,(R u57 Z3030 57),(R Z4822 u93 93)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5667 u42 42) u106 106),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u99 Z2226 99),(R Z6713 u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3375,(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R Z1204 u20 20),Z5829,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R Z2501 u108 108) u110 110),Z3661,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5351 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1326 92),(R Z5956 u68 68),(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3775⟩,⟨⟨(R u71 Z326 71),(R (R Z5470 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6184 u83 83),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2863,(R (R Z4429 u42 42) u106 106)⟩,⟨⟨Z555,Z5590,Z555,Z555⟩,⟨(R u7 Z1986 7),Z6472,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3199 126),(R Z4893 u127 127)⟩,⟨⟨Z1023,(R (R Z5737 u102 102) u127 127),Z1023,Z1023⟩,⟨(R u46 Z2297 46),Z6898,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3447,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5998 u68 68),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u116 (R u84 Z2699 84) 116),Z3824⟩,⟨⟨(R u1 Z396 1),(R Z5508 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1761 u102 102),(R Z6244 u83 83),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2939 57),(R (R Z4567 u42 42) u106 106)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5614 u42 42) u106 106),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z2042,(R Z6524 u88 88),Z2042,Z2042⟩,(R u126 Z3304 126),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨Z1079,(R (R Z5768 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7337,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3524,(R Z5260 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5426 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u126 Z1545 126),(R Z6046 u82 82),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2741 u54 54) u61 61),Z3863⟩,⟨⟨Z446,(R (R Z5539 u93 93) u102 102),Z446,Z446⟩,⟨Z1836,(R Z6366 u82 82),Z1836,Z1836⟩,(R u121 Z2961 121),Z4776⟩,⟨⟨(R u7 Z720 7),Z5650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2095 57),Z6656,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335,Z4995⟩,⟨⟨(R u7 Z1146 7),(R (R Z5784 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2432,Z3594,Z5288⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5442 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6114 u82 82),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2825,(R (R Z4084 u42 42) u106 106)⟩,⟨⟨Z505,(R Z5562 u93 93),Z505,Z505⟩,⟨Z1914,(R Z6416 u83 83),Z1914,Z1914⟩,(R u57 Z3034 57),Z4832⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2238 u108 108),(R (R (R Z6835 u68 68) u88 88) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3385,Z5040⟩,⟨⟨Z1235,Z5835,Z1235,Z1235⟩,(R u57 Z2515 57),Z3672,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5362 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,(R Z5964 u68 68),Z1358,Z1358⟩,Z2631,Z3783⟩,⟨⟨(R u7 Z335 7),Z5484,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6200,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2874,Z4456⟩,⟨⟨(R u80 Z573 80),(R Z5599 u102 102),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u7 Z1997 7),Z6492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126),(R (R Z4927 u42 42) u106 106)⟩,⟨⟨Z1044,(R (R Z5756 u42 42) u106 106),Z1044,Z1044⟩,⟨(R u46 Z2304 46),Z7001,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3493,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5407 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6012 u68 68),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u116 (R u84 Z2705 84) 116),Z3828⟩,⟨⟨(R u65 Z415 65),(R Z5514 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u99 Z1799 99),Z6260,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4583 u42 42) u106 106)⟩,⟨⟨Z652,Z5625,Z652,Z652⟩,⟨Z2053,Z6580,Z2053,Z2053⟩,Z3317,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R Z5772 u42 42) u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2404,(R Z7604 u83 83),Z2404,Z2404⟩,Z3548,(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5430 u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1554,Z6056,Z1554,Z1554⟩,Z2761,Z3875⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u116 Z1856 116),(R Z6380 u82 82),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4789 u42 42) u106 106)⟩,⟨⟨(R u80 Z796 80),(R Z5655 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u121 Z2121 121),(R Z6674 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2452 u79 79) u127 127),Z3614,Z5296⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1606,(R Z6126 u88 88),Z1606,Z1606⟩,Z2836,(R Z4249 u127 127)⟩,⟨⟨Z518,(R Z5573 u93 93),Z518,Z518⟩,⟨(R Z1922 u102 102),(R Z6430 u83 83),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 Z3060 121),(R Z4856 u102 102)⟩,⟨⟨Z873,(R (R (R Z5710 u42 42) u102 102) u106 106),Z873,Z873⟩,⟨Z2250,(R (R Z6859 u68 68) u108 108),Z2250,Z2250⟩,Z3413,(R Z5056 u127 127)⟩,⟨⟨(R u57 Z1245 57),Z5858,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2524 57),Z3696,(R Z5326 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5335 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1277 121),Z5866,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2544 121),Z3727⟩,⟨⟨(R u7 Z314 7),(R (R Z5463 u102 102) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z6150,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,Z2849,Z4355⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5583 u93 93) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u46 Z1929 46),(R Z6440 u83 83),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨Z932,(R (R (R Z5715 u42 42) u102 102) u106 106),Z932,Z932⟩,⟨Z2261,Z6889,Z2261,Z2261⟩,Z3428,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5374 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1373 92),(R (R Z5980 u68 68) u83 83),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u116 (R u99 Z2647 99) 116),Z3801⟩,⟨⟨(R u7 Z344 7),Z5500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1718,(R Z6220 u108 108),Z1718,Z1718⟩,Z2888,(R Z4524 u102 102)⟩,⟨⟨Z609,(R (R Z5607 u102 102) u127 127),Z609,Z609⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6510 u88 88),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R Z3232 u61 61) u64 64),Z4945⟩,⟨⟨Z1056,(R (R Z5761 u42 42) u106 106),Z1056,Z1056⟩,⟨(R Z2344 u110 110),(R Z7148 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3503,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5419 u93 93),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6026 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u116 (R u84 Z2711 84) 116),Z3835⟩,⟨⟨(R u65 Z427 65),(R (R Z5520 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6292,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2953 121),Z4709⟩,⟨⟨(R u80 Z680 80),Z5641,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2074,Z6598,Z2074,Z2074⟩,Z3322,(R (R Z4981 u42 42) u106 106)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5777 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2418,(R (R Z7708 u88 88) u108 108),Z2418,Z2418⟩,Z3568,(R (R Z5274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5435,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1560,Z6070,Z1560,Z1560⟩,(R u126 Z2800 126),Z3884⟩,⟨⟨(R Z489 u106 106),(R (R (R Z5549 u42 42) u93 93) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1879,(R Z6392 u82 82),Z1879,Z1879⟩,(R u57 Z3021 57),(R Z4813 u93 93)⟩,⟨⟨(R u80 Z801 80),(R (R Z5664 u42 42) u106 106),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z2189,(R Z6698 u108 108),Z2189,Z2189⟩,Z3359,(R (R Z5016 u42 42) u106 106)⟩,⟨⟨Z1198,Z5824,Z1198,Z1198⟩,(R u46 Z2465 46),Z3620,(R Z5306 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5340,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5871 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2570,Z3754⟩,⟨⟨(R u71 Z321 71),(R (R Z5467 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1666 1),Z6168,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2854,(R Z4407 u93 93)⟩,⟨⟨Z546,(R Z5587 u102 102),Z546,Z546⟩,⟨(R Z1947 u54 54),(R Z6452 u88 88),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4867 u42 42) u106 106) u127 127)⟩,⟨⟨(R Z941 u20 20),(R Z5732 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2266 u42 42),Z6895,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3443,Z5218⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5378 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5988 u68 68) u88 88),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u116 (R u84 Z2696 84) 116),Z3821⟩,⟨⟨Z387,(R Z5505 u127 127),Z387,Z387⟩,⟨Z1754,(R Z6238 u82 82),Z1754,Z1754⟩,(R u116 Z2910 116),(R (R Z4560 u42 42) u106 106)⟩,⟨⟨Z623,(R (R Z5611 u42 42) u106 106),Z623,Z623⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z6518 u88 88) u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3301 126),Z4953⟩,⟨⟨(R Z1075 u93 93),(R (R Z5765 u42 42) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7244 u88 88) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3519,Z5256⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5423 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u126 Z1541 126),Z6034,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2735,Z3860⟩,⟨⟨Z436,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z436,Z436⟩,⟨Z1829,(R Z6356 u82 82),Z1829,Z1829⟩,(R u121 Z2958 121),(R Z4750 u127 127)⟩,⟨⟨(R Z703 u110 110),Z5647,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z2081,Z6618,Z2081,Z2081⟩,Z3326,(R Z4991 u102 102)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5781 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2427,Z7775,Z2427,Z2427⟩,Z3579,Z5285⟩⟩,⟨⟨⟨Z270,Z5439,Z270,Z270⟩,⟨Z1572,Z6100,Z1572,Z1572⟩,(R u126 Z2813 126),(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z496,(R Z5559 u93 93),Z496,Z496⟩,⟨Z1894,(R Z6404 u83 83),Z1894,Z1894⟩,(R u57 Z3031 57),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z5668 u42 42) u106 106),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u99 Z2230 99),(R (R Z6760 u68 68) u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3380,(R (R (R Z5020 u42 42) u106 106) u127 127)⟩,⟨⟨(R Z1205 u20 20),Z5832,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2507,Z3663,(R Z5311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5352 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1339 u82 82),(R Z5958 u68 68),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R Z2611 u82 82),Z3776⟩,⟨⟨(R u71 Z332 71),(R (R Z5471 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1692 65),Z6188,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2864,(R (R Z4431 u42 42) u106 106)⟩,⟨⟨Z561,Z5591,Z561,Z561⟩,⟨(R u7 Z1987 7),Z6476,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126),Z4899⟩,⟨⟨Z1025,(R (R Z5751 u102 102) u127 127),Z1025,Z1025⟩,⟨(R u46 Z2299 46),Z6900,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3488,(R (R (R Z5225 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5393,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z6006 u68 68),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u116 (R u84 Z2701 84) 116),Z3825⟩,⟨⟨(R u1 Z398 1),(R (R Z5510 u93 93) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6248,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2941 57),(R (R Z4571 u42 42) u106 106)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5615 u42 42) u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z2044,(R Z6530 u88 88),Z2044,Z2044⟩,(R u126 Z3305 126),Z4958⟩,⟨⟨Z1082,(R (R Z5769 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7531 u82 82),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3545,(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5427 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u126 Z1546 126),(R Z6048 u82 82),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2744 u54 54) u61 61),Z3864⟩,⟨⟨Z452,(R (R (R Z5541 u93 93) u102 102) u127 127),Z452,Z452⟩,⟨(R u99 Z1845 99),(R Z6368 u82 82),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2962 121),Z4780⟩,⟨⟨(R u7 Z722 7),(R Z5651 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2097 57),(R Z6660 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337,(R (R (R Z5002 u42 42) u102 102) u106 106)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2438,Z3596,Z5289⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5443 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6118 u83 83),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,Z2826,(R Z4119 u127 127)⟩,⟨⟨Z514,(R Z5563 u93 93),Z514,Z514⟩,⟨(R Z1919 u102 102),(R Z6418 u83 83),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z3047 121),(R Z4837 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5686 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2247,(R Z6848 u68 68),Z2247,Z2247⟩,Z3386,(R Z5041 u127 127)⟩,⟨⟨(R u57 Z1239 57),(R Z5836 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2518 57),Z3689,(R (R Z5317 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1363 u28 28),(R Z5968 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2634 u35 35) u52 52),Z3784⟩,⟨⟨(R u7 Z337 7),Z5485,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6202,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R Z2875 u127 127),(R (R Z4473 u42 42) u106 106)⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R Z5600 u102 102),(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨(R u71 Z2007 71),(R Z6498 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3206 126),Z4929⟩,⟨⟨Z1046,(R (R Z5757 u42 42) u106 106),Z1046,Z1046⟩,⟨Z2308,Z7022,Z2308,Z2308⟩,Z3495,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5411 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z6014 u68 68) u108 108),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u116 Z2706 116),Z3829⟩,⟨⟨(R u65 Z418 65),(R Z5515 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u99 Z1805 99),Z6272,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2949 121),(R (R (R Z4587 u42 42) u106 106) u127 127)⟩,⟨⟨(R u46 Z659 46),(R Z5631 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z2055,Z6584,Z2055,Z2055⟩,Z3318,(R (R (R Z4969 u42 42) u93 93) u106 106)⟩,⟨⟨(R Z1126 u88 88),(R (R (R Z5773 u42 42) u106 106) u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2407,(R (R Z7608 u83 83) u108 108),Z2407,Z2407⟩,Z3550,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5431,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1556,(R Z6058 u88 88),Z1556,Z1556⟩,Z2766,Z3880⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5545 u42 42) u93 93) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1871,(R Z6382 u82 82),Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4799 u93 93)⟩,⟨⟨(R u80 Z797 80),(R Z5656 u102 102),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u121 Z2123 121),Z6680,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,(R (R Z5012 u42 42) u106 106)⟩,⟨⟨(R u71 Z1175 71),Z5804,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2453 u79 79) u127 127),Z3615,Z5299⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5456 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6128 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2838,(R (R Z4275 u42 42) u106 106)⟩,⟨⟨Z519,(R (R Z5576 u93 93) u127 127),Z519,Z519⟩,⟨Z1923,(R Z6432 u83 83),Z1923,Z1923⟩,(R Z3069 u127 127),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨Z882,(R (R (R Z5711 u42 42) u102 102) u106 106),Z882,Z882⟩,⟨Z2251,Z6884,Z2251,Z2251⟩,Z3417,Z5196⟩,⟨⟨(R u57 Z1248 57),Z5860,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2535 121),Z3703,(R Z5327 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21511 ok21511)
