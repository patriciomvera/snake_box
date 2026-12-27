import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31272 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704908015599640) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 819754096684089396) (lf 97318390292645) (lf 97318390292645)) (node (lf 981902380672499858) (lf 16107913328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952545) (lf 6272640657369000624136) (lf 17248952545) (lf 17248952545))) (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857884217955877012) (lf 123157516599350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6913040483) (lf 8855491123045232099428) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7010528436916257636364) (lf 3408193) (lf 3408193))) (node (node (lf 1252047979033059346) (lf 12886179904) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 175926223028272) (lf 963875879145439290) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 1103512760522489876) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 6493992586751244533782) (lf 3424633) (lf 3424633))) (node (node (lf 15235063971) (lf 119858310627372) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 8634040102376557953088) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669)) (node (lf 900819990092513334) (lf 7674737337554715590692) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1597579) (lf 7379472332187444281368) (lf 1597579) (lf 1597579)) (node (lf 909361) (lf 8486367063997741006900) (lf 909361) (lf 909361)) (node (lf 16577650887) (lf 136354877866086) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 792708308187611144) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 9150638986443679940632) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 864791192469504054) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 1103458883646619656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 8191029990041315360788) (lf 3244363) (lf 3244363))) (node (node (lf 84122774184073) (lf 15436316774) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 1785914) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 1103492970118201376) (lf 16175177957) (lf 16175177957)) (node (lf 85772108652568) (lf 8781505945485701529622) (lf 85772108652568) (lf 85772108652568))) (node (node (lf 11611185315) (lf 109962706092076) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 9150620994035402981440) (lf 14027399305) (lf 14027399305)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053)) (node (lf 12886007872) (lf 855777394668585002) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 9463472261) (lf 8633895965198249279512) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607917) (lf 125356405981236) (lf 132504104607917) (lf 132504104607917)) (node (lf 136353804779672) (lf 1035945570495938646) (lf 136353804779672) (lf 136353804779672)) (node (lf 3162395) (lf 8781541966586139164680) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 963869286773473332) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 12214845494) (lf 1581209) (lf 1581209)) (node (lf 61029808136231) (lf 1130512367248523272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 7674593213570546450452) (lf 3244383) (lf 3244383))) (node (node (lf 120407060603027) (lf 126454307209318) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778560517) (lf 131956428636218) (lf 6778560517) (lf 6778560517)) (node (lf 132507192090831) (lf 1103489671985922086) (lf 132507192090831) (lf 132507192090831)) (node (lf 98966516621364) (lf 6494001599448057430048) (lf 98966516621364) (lf 98966516621364))) (node (node (lf 1368103) (lf 963864886713696300) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 8486466154184659615816) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7674512142180183867400) (lf 16712130743) (lf 16712130743)) (node (lf 14362402902) (lf 8781532989073698357310) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 145137145552900) (lf 8412580072309605793816) (lf 145137145552900) (lf 145137145552900)) (node (lf 12148170915) (lf 123157382938676) (lf 12148170915) (lf 12148170915)) (node (lf 123710025162959) (lf 131956026097776) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))) (node (node (lf 86321931657349) (lf 1053942378832674870) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 1103478675124649996) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 7674737328758622568468) (lf 3359083) (lf 3359083))) (node (node (lf 19327623192) (lf 819749694074175532) (lf 19327623192) (lf 19327623192)) (node (lf 1468229559387742274) (lf 136347898544186) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 141303419363505) (lf 134701583761450) (lf 141303419363505) (lf 141303419363505)) (node (lf 963864887586111532) (lf 8191246169420499304480) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 1450121) (lf 1035922480751755308) (lf 1450121) (lf 1450121)) (node (lf 132505178546321) (lf 9150639012831959007304) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056381) (lf 7010456377123196321800) (lf 2056381) (lf 2056381)) (node (lf 14630871166) (lf 8191291226307494019142) (lf 14630871166) (lf 14630871166))))) (node (node (node (node (lf 1161964990027153412) (lf 10470227992) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577741) (lf 119858847498292) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922480205844) (lf 15436873830) (lf 186922480205844) (lf 186922480205844)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 8855401009271242670104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1080963973643714614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459491) (lf 1080989263351119972) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 7305703363693911605260) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1053947876390813760) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 175926222913568) (lf 1035933474257109050) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411962059) (lf 1130494776001740822) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539321) (lf 8191102048734865047574) (lf 3539321) (lf 3539321))) (node (node (lf 12013887651) (lf 1080958476085575724) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1053962172457893952) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 1103490773510832196) (lf 2007219) (lf 2007219)) (node (lf 1035927978913873974) (lf 8781415882289246978086) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 7158066364012550996100) (lf 9150359763266782461976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516135) (lf 864790092957876276) (lf 516135) (lf 516135)) (node (lf 16711950551) (lf 15704506474) (lf 16711950551) (lf 16711950551)) (node (lf 3195149) (lf 7674701293364533772296) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 1116976278928293912) (lf 11879456905) (lf 11879456905)) (node (lf 12282405017) (lf 8633977046484216512566) (lf 12282405017) (lf 12282405017)) (node (lf 1603336999258325028) (lf 1103469878763061256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 6272613642368306118676) (lf 3342673) (lf 3342673))) (node (node (lf 1253527) (lf 1278078) (lf 1253527) (lf 1253527)) (node (lf 13624713411) (lf 15704342586) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999)) (node (lf 900803497418096664) (lf 882787997316579350) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 181426532737090) (lf 9150666030031676768320) (lf 181426532737090) (lf 181426532737090)) (node (lf 8523817079) (lf 6124949611188743929864) (lf 8523817079) (lf 8523817079)) (node (lf 1116998270033264704) (lf 891806191687614506) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 10000375941) (lf 864774695634288664) (lf 10000375941) (lf 10000375941)) (node (lf 16174686353) (lf 136351522422836) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066907) (lf 1080981566769725526) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 1071931485487693832) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 1035926880811532340) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 9150548930943806783542) (lf 34638576115755) (lf 34638576115755)) (node (lf 131407143526567) (lf 1130525561388253192) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 7305676346494193844244) (lf 3375461) (lf 3375461))) (node (node (lf 88521223397517) (lf 1117024659453182064) (lf 88521223397517) (lf 88521223397517)) (node (lf 125357748953282) (lf 1053967664244621370) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080995317913796814) (lf 1130514568285077542) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 109961632866376) (lf 8191102054232423186464) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 15503515811) (lf 1053962171115716652) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 1035951073020133448) (lf 16040714439) (lf 16040714439)) (node (lf 1117028512710705334) (lf 6124994647185017716744) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1835147) (lf 909831585313407038) (lf 1835147) (lf 1835147)))) (node (node (node (lf 13490004101) (lf 109961363914776) (lf 13490004101) (lf 13490004101)) (node (lf 819754100241744018) (lf 1026919679543509044) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123160269340878) (lf 1053968771675144294) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 5903633720499123699724) (lf 3522869) (lf 3522869))) (node (node (lf 702645114753925252) (lf 105563585773626) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362592311) (lf 1026920779055136822) (lf 4362592311) (lf 4362592311)) (node (lf 66528037642341) (lf 134699570495500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 8781587009179482718228) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 7896026213243641315372) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 8486403099391829803072) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731837136) (lf 1103489672657010736) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 819754097288069172) (lf 7010528450110397169700) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 7181131819) (lf 1116987274044571692) (lf 7181131819) (lf 7181131819)) (node (lf 1080978823360086160) (lf 1117002667207360584) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007277) (lf 7010483398720960593928) (lf 2007277) (lf 2007277)) (node (lf 136354475368568) (lf 1071965570348154950) (lf 136354475368568) (lf 136354475368568))))) (node (node (node (node (lf 1335429) (lf 1035913686403563544) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1080962874132086836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672278) (lf 1835134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 6494019600652427411464) (lf 3293443) (lf 3293443))) (node (node (lf 774704907278172292) (lf 123155503890456) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388631) (lf 105565330604086) (lf 12282388631) (lf 12282388631)) (node (lf 15369789603) (lf 1053968765098475622) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 891789699013197836) (lf 3211591) (lf 3211591))) (node (node (lf 1253401) (lf 123158725361736) (lf 1253401) (lf 1253401)) (node (lf 12953559201) (lf 105561572507706) (lf 12953559201) (lf 12953559201)) (node (lf 9224444023324234498250) (lf 134700241584150) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359103) (lf 7674611229068567592982) (lf 3359103) (lf 3359103))) (node (node (lf 55528894275619) (lf 105564659515436) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 123158188245056) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 134703462809670) (lf 2023603) (lf 2023603)) (node (lf 105562444922938) (lf 7674737338654227218470) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 2483101701) (lf 8412526029114077249560) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 8412616116499787612212) (lf 4362477613) (lf 4362477613)) (node (lf 16711868569) (lf 1035947775424774230) (lf 16711868569) (lf 16711868569)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157))) (node (node (lf 14027202705) (lf 11544002604) (lf 14027202705) (lf 14027202705)) (node (lf 16711688375) (lf 117659958689846) (lf 16711688375) (lf 16711688375)) (node (lf 1099008066820260004) (lf 1130496974085505032) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 7305631310497920057364) (lf 3490133) (lf 3490133))) (node (node (lf 1253525) (lf 117658214187094) (lf 1253525) (lf 1253525)) (node (lf 14161600707) (lf 1080981565829988410) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 1103496268921569316) (lf 69826572574823) (lf 69826572574823)) (node (lf 1026904286984699928) (lf 936831192845123606) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 12148056197) (lf 126455380754476) (lf 12148056197) (lf 12148056197)) (node (lf 129207314768067) (lf 14631370824) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 7305541231908302716936) (lf 8523800679) (lf 8523800679)) (node (lf 119860190306376) (lf 8781505959779352690736) (lf 119860190306376) (lf 119860190306376)))) (node (node (node (lf 13221666949) (lf 1026904284635545624) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 963869284760207412) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331803290) (lf 1035953273251348580) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178789) (lf 6051198665889813790732) (lf 3178789) (lf 3178789))) (node (node (lf 14161240211) (lf 100066027585590) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 1053962171786805302) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108016365720846534) (lf 1103463281961631756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 792714905257377812) (lf 3506533) (lf 3506533))) (node (node (lf 88521223348365) (lf 7379508371979579588652) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 1053968763756265530) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 134701315325990) (lf 1974385) (lf 1974385)) (node (lf 15033663627) (lf 7305766425083811184672) (lf 15033663627) (lf 15033663627))) (node (node (lf 1368229) (lf 1080987067414872108) (lf 1368229) (lf 1368229)) (node (lf 22549241928) (lf 8855464086054305038408) (lf 22549241928) (lf 22549241928)) (node (lf 25233924214) (lf 7231799291609604079624) (lf 25233924214) (lf 25233924214)) (node (lf 16644137080) (lf 7674737355146901635140) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1155211) (lf 8855337958876459368472) (lf 1155211) (lf 1155211)) (node (lf 169328347856916) (lf 9150666023434607001652) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321377) (lf 1080992568462671978) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 7674521151578461880332) (lf 3522871) (lf 3522871))) (node (node (lf 810733705035423876) (lf 15033663546) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8523341879) (lf 8855491097756464660534) (lf 8523341879) (lf 8523341879)) (node (lf 13282196226605860044900) (lf 1103473178103300116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3482023) (lf 6493974572352735019030) (lf 3482023) (lf 3482023))) (node (node (lf 1008894837687255184) (lf 8633895976193365557292) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466154191170060422) (lf 14631305280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153054011731607728) (lf 134701986414640) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 963869285364187188) (lf 7305703376888051138596) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 1053936882281627786) (lf 100067638165556) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 128657222615126) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 720650714149552136) (lf 69826438225983) (lf 69826438225983)) (lf 1053968765970890854)))) (node (node (node (node (lf 1335431) (lf 85772108546072) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134423) (lf 136354743648356) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 8191120055436793167880) (lf 3547567) (lf 3547567))) (node (node (lf 1695883) (lf 1026904286380720152) (lf 1695883) (lf 1695883)) (node (lf 16577388695) (lf 8486367065097252634678) (lf 16577388695) (lf 16577388695)) (node (lf 15772442819) (lf 9150666053121420951658) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 6493929535256949604372) (lf 3342663) (lf 3342663))) (node (node (lf 18143619751945) (lf 14362574934) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197630113) (lf 1080973869248479290) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224444022773874507946) (lf 1103475377931894816) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3473791) (lf 7305766419586253045782) (lf 3473791) (lf 3473791))) (node (node (lf 10773348927599370608674) (lf 8633941012189639344172) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512009) (lf 9150611986836148224064) (lf 13490512009) (lf 13490512009)) (node (lf 1859795) (lf 134704133898320) (lf 1859795) (lf 1859795)) (node (lf 126453166161978) (lf 7010555475006696325162) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 4630618117) (lf 7084369463003828371480) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 900818889976905780) (lf 12953460909) (lf 12953460909)) (node (lf 16711753881) (lf 8855464093750886432854) (lf 16711753881) (lf 16711753881)) (node (lf 3326231) (lf 8781532959386884407304) (lf 3326231) (lf 3326231))) (node (node (lf 5570207763) (lf 94568470003756) (lf 5570207763) (lf 5570207763)) (node (lf 12953493657) (lf 126456051843126) (lf 12953493657) (lf 12953493657)) (node (lf 1892455) (lf 1130507969201946632) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 6493992585651732906004) (lf 3424599) (lf 3424599))) (node (node (lf 1253513) (lf 1035953269090599012) (lf 1253513) (lf 1253513)) (node (lf 8338874188302428700867) (lf 128657491050554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960551) (lf 1103478676869480486) (lf 7449960551) (lf 7449960551)) (node (lf 1116976279532273688) (lf 7674701303260138422298) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 125906229502117) (lf 11543756844) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 128656283091016) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 7010429355525432049672) (lf 7986798647) (lf 7986798647)) (node (lf 1080973870792310856) (lf 891809490222497840) (lf 1080973870792310856) (lf 1080973870792310856)))) (node (node (node (lf 1237127) (lf 1116976278525132824) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 119858848055348) (lf 3959873587) (lf 3959873587)) (node (lf 23489134687) (lf 126458467958886) (lf 23489134687) (lf 23489134687)) (node (lf 3162407) (lf 7010429357724455305228) (lf 3162407) (lf 3162407))) (node (node (lf 3556974613) (lf 119858982518838) (lf 3556974613) (lf 3556974613)) (node (lf 12685058221) (lf 1035951071812173878) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720617126) (lf 1103472078054785036) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178857) (lf 855765300040679444) (lf 3178857) (lf 3178857))) (node (node (lf 846764701413228684) (lf 8412526040109193527340) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468220762355195970) (lf 1080992560946430010) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 62129454063665) (lf 1130500274902138922) (lf 62129454063665) (lf 62129454063665)) (node (lf 94567328596012) (lf 7674728328156437577760) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 1368201) (lf 9150611975841031946284) (lf 1368201) (lf 1368201)) (node (lf 132505178595529) (lf 8855473093253559795784) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056427) (lf 675614717875765256) (lf 2056427) (lf 2056427)) (node (lf 1080981567373705302) (lf 8191291225207982391364) (lf 1080981567373705302) (lf 1080981567373705302)))) (node (node (node (lf 1155085) (lf 15033630744) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 900819985864540214) (lf 12148170901) (lf 12148170901)) (node (lf 17248821409) (lf 8634112179761805312100) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 7305649320498383061004) (lf 3473723) (lf 3473723))) (node (node (lf 47832447000599) (lf 131951865233466) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886466742) (lf 1080963974583681078) (lf 12886466742) (lf 12886466742)) (node (lf 13282196226605860028488) (lf 1103490770289606676) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3539315) (lf 8191075027137100775446) (lf 3539315) (lf 3539315))) (node (node (lf 2885984291) (lf 864785690750566444) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 128655746220096) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 1103490773108179006) (lf 811091) (lf 811091)) (node (lf 1116991672963498036) (lf 855774096133701668) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1835226) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884026638398) (lf 7010501413119470108680) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 126453166358630))))) (node (node (node (node (node (lf 286725) (lf 819740904289386520) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 864790088797077556) (lf 97318390292621) (lf 97318390292621)) (node (lf 680005) (lf 16644784248) (lf 680005) (lf 680005)) (node (lf 17248952513) (lf 7010510420318724866056) (lf 17248952513) (lf 17248952513))) (node (node (lf 95117487743109) (lf 136349643374616) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 9150639028225121796196) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7305676342096147333132) (lf 3440961) (lf 3440961))) (node (node (lf 100615582834835) (lf 963875883843240000) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028256) (lf 119859652853818) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630361895557480490) (lf 1103469879702585366) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3449251) (lf 7010501420816051503126) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 1026915279751823404) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 963875881829974080) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 134702925938750) (lf 2056437) (lf 2056437)) (node (lf 12214919222) (lf 8191246171619522560036) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 352295) (lf 8633941016587685855284) (lf 352295) (lf 352295)) (node (lf 14430036119) (lf 15436071014) (lf 14430036119) (lf 14430036119)) (node (lf 3260681) (lf 7231979435594699227144) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 1053925884144992280) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339076) (lf 1103463281693196296) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342667) (lf 675621314945531924) (lf 3342667) (lf 3342667))) (node (node (lf 10805780631) (lf 15704752234) (lf 10805780631) (lf 10805780631)) (node (lf 5570601027) (lf 1835066) (lf 5570601027) (lf 5570601027)) (node (lf 16175177901) (lf 134700912672800) (lf 16175177901) (lf 16175177901)) (node (lf 774702707851493400) (lf 7305793441184017317910) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 12148056227) (lf 8486403088396713525292) (lf 12148056227) (lf 12148056227)) (node (lf 936859236700815496) (lf 1035933475868033088) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007269) (lf 5534653800828964536328) (lf 2007269) (lf 2007269)) (node (lf 963875882433953856) (lf 8781505956480817807402) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 10000343173) (lf 8855256894083166552088) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833297) (lf 126455917625396) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253129368) (lf 9150639020528540401750) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3195163) (lf 8191291192222633558024) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 119858848301108) (lf 10403094675) (lf 10403094675)) (node (lf 2040001) (lf 8486466144289054965814) (lf 2040001) (lf 2040001)) (node (lf 108203214782563847118798918) (lf 1103492968507588616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 8191102047635353419796) (lf 3277151) (lf 3277151))) (node (node (lf 85772310036618) (lf 1080992563899269226) (lf 85772310036618) (lf 85772310036618)) (node (lf 11953940559313576148996) (lf 136354475212858) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192058063) (lf 1103490771497566246) (lf 132507192058063) (lf 132507192058063)) (node (lf 100066028216374) (lf 7305658338692754096160) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 6912663591) (lf 123159933452332) (lf 6912663591) (lf 6912663591)) (node (lf 14966972619) (lf 8855401035659521736776) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 8191020976244990836744) (lf 16577781975) (lf 16577781975)) (node (lf 14362435670) (lf 7674737351848366751806) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1188989885655097348) (lf 8633941001194523066392) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 122610245099727) (lf 1035953273654001764) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 8191020978444014092300) (lf 3424565) (lf 3424565))) (node (node (lf 99516339658901) (lf 1080963976596946998) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356244535) (lf 8634103147273783115830) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642343) (lf 1103489670241091596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391851) (lf 8191246162823429537812) (lf 3391851) (lf 3391851))) (node (node (lf 158333969637400) (lf 7084369473998944649260) (lf 158333969637400) (lf 158333969637400)) (node (lf 127007083520195) (lf 109964048269376) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507191877809) (lf 1103512761998884906) (lf 132507191877809) (lf 132507191877809)) (node (lf 1035922481624170540) (lf 891800694129475616) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 96768164659336) (lf 1053936879261270060) (lf 96768164659336) (lf 96768164659336)) (node (lf 132506252353681) (lf 1053952272424058952) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105589) (lf 7305604282303086018568) (lf 2105589) (lf 2105589)) (node (lf 125359359058020) (lf 936857581124190278) (lf 125359359058020) (lf 125359359058020))))) (node (node (node (node (lf 1106053) (lf 963856092365504536) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 123157382381620) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 15705309290) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674593206973476683784) (lf 3195139) (lf 3195139))) (node (node (lf 702640716170477700) (lf 1035947771264024600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 1116992771199549494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 1117018060370149476) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 792710507210866700) (lf 3178821) (lf 3178821))) (node (node (lf 7896026202252887867526) (lf 1080969474155085888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575601) (lf 1053947873035026490) (lf 12953575601) (lf 12953575601)) (node (lf 131407411962027) (lf 1103475377260806166) (lf 131407411962027) (lf 131407411962027)) (node (lf 3187075) (lf 747680008495218710) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 1116987273641410604) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 1080983770222166080) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 1103496271069052996) (lf 2056439) (lf 2056439)) (node (lf 1035927979182309430) (lf 7231979452087373643814) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 1089541) (lf 774702707247513624) (lf 1089541) (lf 1089541)) (node (lf 909351) (lf 109963242962996) (lf 909351) (lf 909351)) (node (lf 15101255833) (lf 136355548954736) (lf 15101255833) (lf 15101255833)) (node (lf 3244301) (lf 8191210127429340741640) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 810742501396086828) (lf 14026940553) (lf 14026940553)) (node (lf 16711606453) (lf 8855337975369133785142) (lf 16711606453) (lf 16711606453)) (node (lf 1603338648727093284) (lf 1103472077786349576) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375445) (lf 6493974571253223391252) (lf 3375445) (lf 3375445))) (node (node (lf 88520954912905) (lf 119861130002518) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161584323) (lf 16107044922) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 1103486373316771876) (lf 62129856929895) (lf 62129856929895)) (node (lf 10201653272) (lf 7674737329858134196246) (lf 10201653272) (lf 10201653272))) (node (node (lf 12148121765) (lf 14631141420) (lf 12148121765) (lf 12148121765)) (node (lf 120410416439491) (lf 1080969472141819968) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495)) (node (lf 13422878792) (lf 8781541985277836836906) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 11074117765) (lf 900803493190123544) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607889) (lf 12080627764) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245001371) (lf 125359359737956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 5534689831825006821388) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 1080962877085319220) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 963870384271835190) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726941383) (lf 134699302060040) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 7674611227969055965204) (lf 3391845) (lf 3391845))) (node (node (lf 103914654638235) (lf 136349911859320) (lf 103914654638235) (lf 103914654638235)) (node (lf 109964384813188) (lf 1080989262411497530) (lf 109964384813188) (lf 109964384813188)) (node (lf 131957436268750) (lf 1103496269055787046) (lf 131957436268750) (lf 131957436268750)) (node (lf 1278087) (lf 8781397864592202580000) (lf 1278087) (lf 1278087))) (node (node (lf 15503646887) (lf 1080983768879988780) (lf 15503646887) (lf 15503646887)) (node (lf 16040845519) (lf 123158725115976) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 6272568599774962565128) (lf 2039929) (lf 2039929)) (node (lf 15301927012) (lf 936853183077679166) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 13490069641) (lf 981894680130682904) (lf 13490069641) (lf 13490069641)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 122610177982670) (lf 1080990369439416422) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359031) (lf 6051207673089068548108) (lf 3359031) (lf 3359031))) (node (node (lf 810733705035423890) (lf 109961632350266) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 69823350956087) (lf 8855473083357955145782) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129454227529) (lf 1103464382010146836) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375473) (lf 999880488116797460) (lf 3375473) (lf 3375473))) (node (node (lf 123705863938193) (lf 981884785868062764) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023109831) (lf 8855337980866691924032) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153054011731837104) (lf 1103490772168654896) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 98965375107124) (lf 7305676355290286866468) (lf 98965375107124) (lf 98965375107124))) (node (node (lf 129204227498147) (lf 819754092120686644) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898670224) (lf 15034138710) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007229) (lf 7231844327605877866504) (lf 2007229) (lf 2007229)) (node (lf 1035953267681312868) (lf 1071971067906293840) (lf 1035953267681312868) (lf 1035953267681312868))))) (node (node (node (node (lf 1597573) (lf 1053928084913078296) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1116991671687921716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 126459138850916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 7010528434717234380808) (lf 3449251) (lf 3449251))) (node (node (lf 1187979) (lf 8486529178191163850776) (lf 1187979) (lf 1187979)) (node (lf 12819292327) (lf 7896071254737473241142) (lf 12819292327) (lf 12819292327)) (node (lf 15772475619) (lf 9150666050922397696102) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 5903633724897170210836) (lf 3227975) (lf 3227975))) (node (node (lf 18143619768341) (lf 1035937875927810120) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557105825) (lf 13422362682) (lf 106115557105825) (lf 106115557105825)) (node (lf 9224444023324234498218) (lf 1103478676064174106) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 981890283426283564) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8486529200181396406336) (lf 13490512069) (lf 13490512069)) (node (lf 2056419) (lf 1103512763877933126) (lf 2056419) (lf 2056419)) (node (lf 109960223064122) (lf 891803992664358950) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 4630585349) (lf 8486313005409049673752) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 8486403092794760036404) (lf 7583703085) (lf 7583703085)) (node (lf 16711950537) (lf 119861129756758) (lf 16711950537) (lf 16711950537)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391))) (node (node (lf 7674638256168252833928) (lf 1035922482765021228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499289) (lf 14631223350) (lf 1499289) (lf 1499289)) (node (lf 1099004218327990436) (lf 1103478674856214536) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 8191075026037589147668) (lf 3539285) (lf 3539285))) (node (node (lf 10805780617) (lf 15034171548) (lf 10805780617) (lf 10805780617)) (node (lf 15235342531) (lf 117656200593466) (lf 15235342531) (lf 15235342531)) (node (lf 7584211047) (lf 134701181108260) (lf 7584211047) (lf 7584211047)) (node (lf 1035911486239457304) (lf 999881587628425238) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 15369412773) (lf 128654404042796) (lf 15369412773) (lf 15369412773)) (node (lf 981897982089117834) (lf 15034024008) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 5534689829625983565832) (lf 8523800663) (lf 8523800663)) (node (lf 123158725189704) (lf 7674728336952530599984) (lf 123158725189704) (lf 123158725189704)))) (node (node (node (lf 13221798021) (lf 1035911484024504344) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 1026940573888315444) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1053967671760863332) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195173) (lf 6124985642184786214924) (lf 3195173) (lf 3195173))) (node (node (lf 7748434236364146507923) (lf 864791194482769974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 1080983769551077430) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846502) (lf 1130484879725854732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 7231979442191768993812) (lf 3539301) (lf 3539301))) (node (node (lf 103914654638221) (lf 98967589650476) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953220) (lf 1080990361923141690) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856913489) (lf 1103512761730449446) (lf 62129856913489) (lf 62129856913489)) (node (lf 136349911933048) (lf 7674701306558673305632) (lf 136349911933048) (lf 136349911933048))) (node (node (lf 11208532105) (lf 123156846067756) (lf 11208532105) (lf 11208532105)) (node (lf 184725470322760) (lf 9150611991234194735176) (lf 184725470322760) (lf 184725470322760)) (node (lf 25233924200) (lf 7305586267904576503816) (lf 25233924200) (lf 25233924200)) (node (lf 119861129830486) (lf 8191246189211708604484) (lf 119861129830486) (lf 119861129830486)))) (node (node (node (lf 1269899) (lf 900803496814116888) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 1080962875072053300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025113761) (lf 128657893867626) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7305631306099873546252) (lf 3359035) (lf 3359035))) (node (node (lf 1237015) (lf 125354795368506) (lf 1237015) (lf 1237015)) (node (lf 12886466742) (lf 9150639002936354357302) (lf 12886466742) (lf 12886466742)) (node (lf 13282160193960349040712) (lf 1103478675661520916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359091) (lf 7010483406417541988374) (lf 3359091) (lf 3359091))) (node (node (lf 1008911880453062808) (lf 8855256905078282829868) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486466157489772093574) (lf 15033958464) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1153054011597390000) (lf 1103512762401538096) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 1026919680147488820) (lf 792723701350400036) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 128654337392778) (lf 7896026217641687826484) (lf 128654337392778) (lf 128654337392778)) (node (lf 712787) (lf 131955757547606) (lf 712787) (lf 712787)) (node (lf 1720444884563640414) (lf 6125057697579801018376) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1080990363735162982)))) (node (node (node (node (lf 1597575) (lf 6715389545532692463640) (lf 1597575) (lf 1597575)) (node (lf 401451) (lf 981890283963154484) (lf 401451) (lf 401451)) (node (lf 14967038151) (lf 15301853284) (lf 14967038151) (lf 14967038151)) (node (lf 3383707) (lf 8781415865796572561416) (lf 3383707) (lf 3383707))) (node (node (lf 1695879) (lf 8855473066865280729112) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 8633941017687197483062) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772442787) (lf 1080992561886003306) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 7010438369321756573716) (lf 3457353) (lf 3457353))) (node (node (lf 1261025489527685140) (lf 1786012) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9445602264933595480224) (lf 1117002666804314170) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177963) (lf 1103478676466827296) (lf 16175177963) (lf 16175177963)) (node (lf 3506559) (lf 7453340372176197894166) (lf 3506559) (lf 3506559))) (node (node (lf 10773348923200854310916) (lf 8855301941074556616748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 1026926276613275712) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 1103512764549021776) (lf 1859763) (lf 1859763)) (node (lf 136348770959418) (lf 7305703380186586021930) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 2483200005) (lf 7379517368183718068248) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 117659824472116) (lf 11879686289) (lf 11879686289)) (node (lf 136354475983048) (lf 1026938371241181270) (lf 136354475983048) (lf 136354475983048)) (node (lf 3424537) (lf 7674737322161552801800) (lf 3424537) (lf 3424537))) (node (node (lf 1812127763) (lf 819754098697355316) (lf 1812127763) (lf 1812127763)) (node (lf 16711688373) (lf 128655075131446) (lf 16711688373) (lf 16711688373)) (node (lf 61029942616135) (lf 1103489669972656136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 7305649324896429572116) (lf 3490135) (lf 3490135))) (node (node (lf 1269787) (lf 125354795581540) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 131956025983034) (lf 1613893) (lf 1613893)) (node (lf 8523735147) (lf 1130500274633703462) (lf 8523735147) (lf 8523735147)) (node (lf 1116976279800709144) (lf 6125057710773940551712) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 125905692565637) (lf 8634040091381441675308) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 131954818023496) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575)) (node (lf 1117002667811340360) (lf 7305793463174249873470) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 1368199) (lf 83571339903000) (lf 1368199) (lf 1368199)) (node (lf 3691405347) (lf 1026943872423198772) (lf 3691405347) (lf 3691405347)) (node (lf 192422991355990) (lf 1080992568060018794) (lf 192422991355990) (lf 192422991355990)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789))) (node (node (lf 10182836929063844724740) (lf 123157517402166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685058205) (lf 1080987068085960758) (lf 12685058205) (lf 12685058205)) (node (lf 9076870067985174806694) (lf 1103473177566429196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211625) (lf 7305793440084505690132) (lf 3211625) (lf 3211625))) (node (node (lf 846763051944411276) (lf 8855247897879028072492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229558448218178) (lf 128651317035066) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1657386792662138960) (lf 1130507971483648042) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 864785695783780396) (lf 8191237162221244547104) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 1450149) (lf 1026915281496997932) (lf 1450149) (lf 1450149)) (node (lf 132506252353743) (lf 9150620998433449492552) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056411) (lf 8781325793804024987656) (lf 2056411) (lf 2056411)) (node (lf 117656804900950) (lf 936856481612562500) (lf 117656804900950) (lf 117656804900950)))) (node (node (node (lf 147337511018500) (lf 125354526933016) (lf 147337511018500) (lf 147337511018500)) (node (lf 12685058213) (lf 12214288438) (lf 12685058213) (lf 12685058213)) (node (lf 141302345375905) (lf 8855473108646722584676) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 738667311682322444) (lf 3522875) (lf 3522875))) (node (node (lf 1252030384833749010) (lf 136349911810106) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1564854) (lf 1116992771602710582) (lf 1564854) (lf 1564854)) (node (lf 1925227) (lf 1103496267847827476) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 720658410730946582) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 900814488306401324) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 1130512370872401982) (lf 811059) (lf 811059)) (node (lf 98965107228724) (lf 8781505953182282924068) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 24741897609229) (lf 8486322028001467220020) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 15302606948) (lf 14430134419) (lf 14430134419)) (node (lf 17249018097) (lf 7231862342004387381256) (lf 17249018097) (lf 17249018097)) (lf 1117021359777448042))))) (node (node (node (node (node (lf 548869) (lf 864776900563173400) (lf 548869) (lf 548869)) (node (lf 103915460059301) (lf 900818886352912436) (lf 103915460059301) (lf 103915460059301)) (node (lf 679957) (lf 1785982) (lf 679957) (lf 679957)) (node (lf 17248821441) (lf 7231871349203642138632) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293082253) (lf 10201579544) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1035927976698921014) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 1053967665586847844) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 765688909446594572) (lf 3473729) (lf 3473729))) (node (node (lf 118209782145171) (lf 119859653607488) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 123158187737146) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407546245347) (lf 1103472078725873686) (lf 131407546245347) (lf 131407546245347)) (node (lf 3473785) (lf 738672809240461334) (lf 3473785) (lf 3473785))) (node (node (lf 12013854883) (lf 1035922479140782124) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 1026940574693621824) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 138001460822078) (lf 2007267) (lf 2007267)) (node (lf 963870384875814966) (lf 891802893152731172) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 1597587) (lf 8633850929201975492632) (lf 1597587) (lf 1597587)) (node (lf 516139) (lf 8855301945472603127860) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 131957099724906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 9150666008041444212760) (lf 14026940557) (lf 14026940557)) (node (lf 12953510069) (lf 8412616117599299239990) (lf 12953510069) (lf 12953510069)) (node (lf 1603338648727339044) (lf 1103464381204840456) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 7010456383720266088468) (lf 3211601) (lf 3211601))) (node (node (lf 10805780631) (lf 16107405424) (lf 10805780631) (lf 10805780631)) (node (lf 5033746499) (lf 15301640250) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 1103473179177041956) (lf 15906676909) (lf 15906676909)) (node (lf 774702708119928856) (lf 7674728322658879438870) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 15369281699) (lf 8855337969871575646252) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 9150639008433912496192) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 5903588682303826657288) (lf 2007221) (lf 2007221)) (node (lf 1035933476740448320) (lf 7674728333653995716650) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 11074084997) (lf 9150404799263056248856) (lf 11074084997) (lf 11074084997)) (node (lf 12953460881) (lf 128654940913716) (lf 12953460881) (lf 12953460881)) (node (lf 136354475868312) (lf 1053959969005453398) (lf 136354475868312) (lf 136354475868312)) (node (lf 3277083) (lf 936823496263729160) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 123157383184436) (lf 12013707411) (lf 12013707411)) (node (lf 2039961) (lf 8634040096878999814198) (lf 2039961) (lf 2039961)) (node (lf 108203214782563847118798886) (lf 1103496267042521096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 6494019607249497178132) (lf 3318163) (lf 3318163))) (node (node (lf 119857170497674) (lf 1117021360918298730) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907571876035) (lf 15033417786) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411994831) (lf 1130512369261789222) (lf 131407411994831) (lf 131407411994831)) (node (lf 100066028249142) (lf 7453232291282698944544) (lf 100066028249142) (lf 100066028249142))) (node (node (lf 1324114369164140578) (lf 1026940573351444524) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040714443) (lf 963880279876485192) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 666607518621007880) (lf 16577781943) (lf 16577781943)) (node (lf 1785995) (lf 891817186803892286) (lf 1785995) (lf 1785995)))) (node (node (node (lf 145140366778372) (lf 8855301930079440338968) (lf 145140366778372) (lf 145140366778372)) (node (lf 12282388643) (lf 8855464075059188760628) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708973774) (lf 1053967672163516516) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473717) (lf 666609717644263436) (lf 3473717) (lf 3473717))) (node (node (lf 99516339626117) (lf 1116992773615976502) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592315) (lf 8855464076158700388406) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243913) (lf 1103490769752735756) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441003) (lf 891794097059708948) (lf 3441003) (lf 3441003))) (node (node (lf 88521223381137) (lf 7379517379178834346028) (lf 88521223381137) (lf 88521223381137)) (node (lf 127007486189767) (lf 981894682815037504) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507057660081) (lf 1103486374122078256) (lf 132507057660081) (lf 132507057660081)) (node (lf 1116987274648551468) (lf 936836690403262496) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670280) (lf 9150666034429723279432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2105581) (lf 6125039683181291503624) (lf 2105581) (lf 2105581)) (node (lf 126458870685798) (lf 999907975907491910) (lf 126458870685798) (lf 126458870685798))))) (node (node (node (node (lf 1138821) (lf 119857237655576) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1026919677798334516) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 16107962480) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8191102041038283653128) (lf 3227907) (lf 3227907))) (node (node (lf 774698310208405636) (lf 119856969007128) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512780695877238806) (lf 100064014319670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772459235) (lf 8855491124144743727206) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 855760901994168332) (lf 3195205) (lf 3195205))) (node (node (lf 963870386017198214) (lf 105563586281536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953575585) (lf 1080969471201902650) (lf 12953575585) (lf 12953575585)) (node (lf 131407411765419) (lf 1103478675795738646) (lf 131407411765419) (lf 131407411765419)) (node (lf 3219847) (lf 6494019608349008805910) (lf 3219847) (lf 3219847))) (node (node (lf 8338730055520019054755) (lf 94566456180780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532530700077023300) (lf 1026943873228505152) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023651) (lf 134703328591940) (lf 2023651) (lf 2023651)) (node (lf 1116992772475125814) (lf 855775195645329446) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 909375) (lf 981894682009731124) (lf 909375) (lf 909375)) (node (lf 16711868617) (lf 16107159664) (lf 16711868617) (lf 16711868617)) (node (lf 3293453) (lf 855758702970912776) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 819749700650844204) (lf 11879587985) (lf 11879587985)) (node (lf 1581239) (lf 9150485880549023481910) (lf 1581239) (lf 1581239)) (node (lf 125909316706469) (lf 1103473177297993736) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7010483405318030360596) (lf 3391829) (lf 3391829))) (node (node (lf 10268876937) (lf 1026938373254447190) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 16643981370) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 1103489671851704356) (lf 69826572574827) (lf 69826572574827)) (node (lf 10201686040) (lf 8191246163922941165590) (lf 10201686040) (lf 10201686040))) (node (node (lf 11611185285) (lf 15033794604) (lf 11611185285) (lf 11611185285)) (node (lf 129206509461699) (lf 1116998269160849472) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479)) (node (lf 13422911560) (lf 7674701315354766327856) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 13221601413) (lf 10201022488) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564863632) (lf 8412679166894570913844) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1126021967331868874) (lf 128657894621290) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244321) (lf 5682263784414951669772) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 1116991674104348724) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 123159933534262) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805726941351) (lf 137997836943368) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 7010555462912068419604) (lf 3424613) (lf 3424613))) (node (node (lf 86322065875085) (lf 6715425585324827770924) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1117018059967332410) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957436235982) (lf 1130517866820010022) (lf 131957436235982) (lf 131957436235982)) (node (lf 1278091) (lf 7010555469509138186272) (lf 1278091) (lf 1278091))) (node (node (lf 1035927981061849222) (lf 119858311184428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 8486529204579442917448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161192) (lf 6493929528659879837704) (lf 206716307161192) (lf 206716307161192)) (node (lf 16107233392) (lf 8781587032269226901566) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 13490135177) (lf 8412616101106624823320) (lf 13490135177) (lf 13490135177)) (node (lf 29140480991253) (lf 9150620987438333214772) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321425) (lf 1117019166458445926) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 6272568601973985820684) (lf 3408183) (lf 3408183))) (node (node (lf 810731505810817156) (lf 1278010) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523358271) (lf 9150620988537844842550) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738633) (lf 1103469879568367636) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441009) (lf 1071938082557460500) (lf 3441009) (lf 3441009))) (node (node (lf 123708011454621) (lf 8412535047308448284716) (lf 123708011454621) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 900825487046672448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1085498367919390896) (lf 1103492971191943216) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 900818890580885556) (lf 765702103586127908) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 94569476931722) (lf 7084369478396991160372) (lf 94569476931722) (lf 94569476931722)) (node (lf 8855446076609906933904) (lf 125358687682646) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1941693) (lf 7305631303900850290696) (lf 1941693) (lf 1941693)) (node (lf 1117018060974129252) (lf 1071978764487688286) (lf 1117018060974129252) (lf 1117018060974129252))))) (node (node (node (node (lf 1138823) (lf 1080949682677350424) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 98964502691892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967038163) (lf 128658162139236) (lf 14967038163) (lf 14967038163)) (node (lf 3482023) (lf 7305676339897124077576) (lf 3482023) (lf 3482023))) (node (node (lf 1187975) (lf 8855464059666025971736) (lf 1187975) (lf 1187975)) (node (lf 12819292311) (lf 1008911881861595190) (lf 12819292311) (lf 12819292311)) (node (lf 15504007363) (lf 1080990362862747750) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 6124994653782087483412) (lf 3260743) (lf 3260743))) (node (node (lf 13745439023113) (lf 1080973872201597000) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460897) (lf 123158724673594) (lf 12953460897) (lf 12953460897)) (node (lf 9224444023324234301610) (lf 1103472079396962336) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408255) (lf 792716004769005590) (lf 3408255) (lf 3408255))) (node (node (lf 55528894275589) (lf 8412580083304722071596) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 8634103152771341254720) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 1103496271471706186) (lf 2056403) (lf 2056403)) (node (lf 1138746) (lf 8191291208715307974694) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1409392645) (lf 8855247886883911794712) (lf 1409392645) (lf 1409392645)) (node (lf 7583834161) (lf 8855337974269622157364) (lf 7583834161) (lf 7583834161)) (node (lf 15101141145) (lf 1080987070233444438) (lf 15101141145) (lf 15101141145)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 1080958479038808108) (lf 1204243) (lf 1204243)) (node (lf 2039991) (lf 15033876534) (lf 2039991) (lf 2039991)) (node (lf 9003074083391570215076) (lf 1130500272620437512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 720657311219318804) (lf 3359063) (lf 3359063))) (node (node (lf 10805780617) (lf 136354072854648) (lf 10805780617) (lf 10805780617)) (node (lf 14161633475) (lf 15034171450) (lf 14161633475) (lf 14161633475)) (node (lf 8523751535) (lf 1103512761596231716) (lf 8523751535) (lf 8523751535)) (node (lf 1035911486507892760) (lf 1071939182069088278) (lf 1035911486507892760) (lf 1035911486507892760))) (node (node (lf 15369281669) (lf 131952938975276) (lf 15369281669) (lf 15369281669)) (node (lf 1053955576127045770) (lf 125357748158536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631)) (node (lf 1026930675263766600) (lf 882802290967740464) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 7231862348606289805445) (lf 1053925882802421784) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187619) (lf 1035947773143072820) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 1080989269525135460) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 6272559594774731063308) (lf 3309861) (lf 3309861))) (node (node (lf 1220629) (lf 900819991501799478) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 119858982273078) (lf 12953559213) (lf 12953559213)) (node (lf 1071983720075411622) (lf 1103464381473275916) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 7305766418486741418004) (lf 3359079) (lf 3359079))) (node (node (lf 720662262378037388) (lf 7896017206044386557996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 1117019159478976570) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 1130534359494672422) (lf 62129856913457) (lf 62129856913457)) (node (lf 136349911965816) (lf 855771897110446112) (lf 136349911965816) (lf 136349911965816))) (node (node (lf 1450151) (lf 8486529189186280128556) (lf 1450151) (lf 1450151)) (node (lf 184725470322760) (lf 1026930674659786824) (lf 184725470322760) (lf 184725470322760)) (node (lf 2040055) (lf 7674521149379438624776) (lf 2040055) (lf 2040055)) (node (lf 123159664713814) (lf 891820485338775620) (lf 123159664713814) (lf 123159664713814)))) (node (node (node (lf 1400971) (lf 117657945423896) (lf 1400971) (lf 1400971)) (node (lf 169328347742228) (lf 1116991672091082804) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821457) (lf 131956428750960) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 8191075021639542636556) (lf 3391803) (lf 3391803))) (node (node (lf 30238247673875) (lf 126454307012666) (lf 30238247673875) (lf 30238247673875)) (node (lf 12886466742) (lf 1053942376819408950) (lf 12886466742) (lf 12886466742)) (node (lf 13282196222757368004680) (lf 1103486372243030036) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391859) (lf 7231844335302459260950) (lf 3391859) (lf 3391859))) (node (node (lf 1008911880453030032) (lf 9150404810258172526636) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486466157489704943750) (lf 125357211287616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974947) (lf 1103489673596534846) (lf 974947) (lf 974947)) (node (lf 1035926879402246196) (lf 7305766427282834440228) (lf 1035926879402246196) (lf 1035926879402246196))) (node (node (lf 1417261) (lf 981884786404933684) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 1720444884563640382) (lf 6272631650169745866760) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117019160485757030)))) (node (node (node (node (lf 1204363) (lf 774702702684110872) (lf 1204363) (lf 1204363)) (node (lf 401447) (lf 1008911881727377460) (lf 401447) (lf 401447)) (node (lf 16577716439) (lf 128658296356966) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 7231916385199915925512) (lf 3178761) (lf 3178761))) (node (node (lf 113259362467974) (lf 9150620972045170425880) (lf 113259362467974) (lf 113259362467974)) (node (lf 105015642742935) (lf 8855301946572114755638) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1117021358905032810) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 7305586274501646270484) (lf 3490121) (lf 3490121))) (node (node (lf 1261021641035644936) (lf 1835164) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1597507) (lf 109959619084346) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 1103486373048336416) (lf 15906726117) (lf 15906726117)) (node (lf 3539327) (lf 7674701301061115166742) (lf 3539327) (lf 3539327))) (node (node (lf 88255274414894044026257412) (lf 9150449846254446313516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 8634112159970596012096) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 134705073422430) (lf 1728691) (lf 1728691)) (node (lf 9060728890) (lf 792726999885283370) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 14631206964) (lf 16174686381) (lf 16174686381)) (node (lf 123159665246360) (lf 8855473100950141190230) (lf 123159665246360) (lf 123159665246360)) (node (lf 3490073) (lf 8191246156226359771144) (lf 3490073) (lf 3490073))) (node (node (lf 3422740499) (lf 900818891990171700) (lf 3422740499) (lf 3422740499)) (node (lf 1482905) (lf 131953610063926) (lf 1482905) (lf 1482905)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162463) (lf 7674584206371291693076) (lf 3162463) (lf 3162463))) (node (node (lf 18924920850) (lf 1080990364876013670) (lf 18924920850) (lf 18924920850)) (node (lf 6778560579) (lf 14630764602) (lf 6778560579) (lf 6778560579)) (node (lf 8523735143) (lf 1103486373450989606) (lf 8523735143) (lf 8523735143)) (node (lf 83571944439832) (lf 7010501426313609642016) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 125906229436549) (lf 8855401020266358947884) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 7305577260705321746440) (lf 16712130791) (lf 16712130791)) (node (lf 1117002668079775816) (lf 7674728344649111994430) (lf 1117002668079775816) (lf 1117002668079775816)))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (node (lf 3691405331) (lf 1035951071677956148) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195735) (lf 128657491214442) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440941) (lf 7305577262904345001996) (lf 3440941) (lf 3440941))) (node (node (lf 86321931657363) (lf 1026920781068402742) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992669) (lf 1117015865104990262) (lf 12684992669) (lf 12684992669)) (node (lf 62129454243941) (lf 1130494775330652172) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 7674728321559367811092) (lf 3309929) (lf 3309929))) (node (node (lf 846764701413179532) (lf 9150395803058917769260) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12027736550504451858498) (lf 1117024657037197370) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1657386792662138928) (lf 1130514568553513002) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 11543830572) (lf 882793494874718240) (lf 11543830572) (lf 11543830572))) (node (node (lf 11879620745) (lf 8855473077860397006892) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353737) (lf 1035937873914544200) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105595) (lf 6125012661583527231496) (lf 2105595) (lf 2105595)) (node (lf 136354072715384) (lf 999906876395864132) (lf 136354072715384) (lf 136354072715384)))) (node (node (node (lf 17985282052) (lf 126454038577176) (lf 17985282052) (lf 17985282052)) (node (lf 12685058197) (lf 963870381587251254) (lf 12685058197) (lf 12685058197)) (node (lf 1153045214564843680) (lf 9150621013826612281444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 7305658327697637818380) (lf 3350935) (lf 3350935))) (node (node (lf 1252047977019793426) (lf 10470015034) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1581121) (lf 900825483422728250) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 134700107366420) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 6125057705276382412822) (lf 3375481) (lf 3375481))) (node (node (lf 11476967587) (lf 11543199788) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987)) (node (lf 100064618299446) (lf 7305793448880598712356) (lf 100064618299446) (lf 100064618299446))) (node (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 15436824678) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 7305649318299359805448) (lf 17249018081) (lf 17249018081)) (lf 1117024658312331376))))) (node (node (node (node (node (lf 548883) (lf 900805697582202904) (lf 548883) (lf 548883)) (node (lf 130303739125901) (lf 12080070708) (lf 130303739125901) (lf 130303739125901)) (node (lf 565269) (lf 15302656100) (lf 565269) (lf 565269)) (node (lf 1157561459784024256) (lf 7305658325498614562824) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 95118293049477) (lf 981902376712192024) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437260579116744491030) (lf 1053942375476838454) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181459523) (lf 9150666049822886068324) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 7010555458514021908492) (lf 3522881) (lf 3522881))) (node (node (lf 819738705199775878) (lf 1035933477881299008) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441187619047604256) (lf 1026926274868150330) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407546245323) (lf 1103473178237517846) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506553) (lf 7674593214670058078230) (lf 3506553) (lf 3506553))) (node (node (lf 15235080355) (lf 1053936877918699564) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1035947773948379200) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 1130534361105285182) (lf 2007251) (lf 2007251)) (node (lf 123157517230134) (lf 999889284209819684) (lf 123157517230134) (lf 123157517230134)))) (node (node (node (lf 1597603) (lf 8855211858086892765208) (lf 1597603) (lf 1597603)) (node (lf 909355) (lf 9150449850652492824628) (lf 909355) (lf 909355)) (node (lf 15101255881) (lf 136355146301546) (lf 15101255881) (lf 15101255881)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 10805715081) (lf 1080947481909264408) (lf 10805715081) (lf 10805715081)) (node (lf 1499317) (lf 8486403093894271664182) (lf 1499317) (lf 1499317)) (node (lf 13134550210374361710628) (lf 1130485978969063432) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 6125039689778361270292) (lf 3244369) (lf 3244369))) (node (node (lf 10268893321) (lf 16644276344) (lf 10268893321) (lf 10268893321)) (node (lf 13356277955) (lf 15435874362) (lf 13356277955) (lf 13356277955)) (node (lf 1080994218402152620) (lf 1103475378200330276) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 810731504870522904) (lf 8191237156723686408214) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 99517413499043) (lf 900814491930394668) (lf 99517413499043) (lf 99517413499043)) (node (lf 22146539586) (lf 1053947874377547840) (lf 22146539586) (lf 22146539586)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543)) (node (lf 1053947875249963072) (lf 7674737340853250474026) (lf 1053947875249963072) (lf 1053947875249963072)))) (node (node (node (lf 13221568645) (lf 819738703521300504) (lf 13221568645) (lf 13221568645)) (node (lf 16174817457) (lf 131953475846196) (lf 16174817457) (lf 16174817457)) (node (lf 122610245066955) (lf 9150666042126304673878) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 999873891047030792) (lf 3326235) (lf 3326235))) (node (node (lf 14161191059) (lf 1026919681556774964) (lf 14161191059) (lf 14161191059)) (node (lf 1116998272919437464) (lf 8855401025763917086774) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 131407143526599) (lf 1103503963624030216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 7010528441314304147476) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 128653330464874) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571875973) (lf 1035953265466703930) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436268774) (lf 1103492970520854566) (lf 131957436268774) (lf 131957436268774)) (node (lf 10470121530) (lf 7674593220167616217120) (lf 10470121530) (lf 10470121530))) (node (node (lf 12282290339) (lf 1035947772606201900) (lf 12282290339) (lf 12282290339)) (node (lf 14966972615) (lf 119860190232648) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 5903633718300100444168) (lf 16577650871) (lf 16577650871)) (node (lf 1835143) (lf 7674755366246876266558) (lf 1835143) (lf 1835143)))) (node (node (node (lf 145140366901257) (lf 864774699795087384) (lf 145140366901257) (lf 145140366901257)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373646) (lf 125359358984292) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 8781316788803793485836) (lf 3506485) (lf 3506485))) (node (node (lf 6641530511650192507012) (lf 100066028142646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823350956091) (lf 9150611981338590085174) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755017) (lf 1103496267310956556) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 936830093333495828) (lf 3457387) (lf 3457387))) (node (node (lf 123705863938201) (lf 100067101294636) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023060679) (lf 8412616123096857378880) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419117745) (lf 1130507971886301232) (lf 141303419117745) (lf 141303419117745)) (node (lf 1116987274916986924) (lf 999887085186564128) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 58827831877675) (lf 1080958477025542188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322158224) (lf 1080973870188331080) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 6493974564656153624584) (lf 2105533) (lf 2105533)) (node (lf 136354475335800) (lf 8781650087062056714310) (lf 136354475335800) (lf 136354475335800))))) (node (node (node (node (lf 1204357) (lf 1026906487148806168) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1035926877187293236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104422856248672326) (lf 16644833400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 747672311913824264) (lf 3260675) (lf 3260675))) (node (node (lf 774704907479523466) (lf 1080987066072694808) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512784544503480342) (lf 7379562420672666271798) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7674737324360576057356) (lf 3162439) (lf 3162439))) (node (node (lf 963870385950048390) (lf 13423050824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559217) (lf 1116998268757737530) (lf 12953559217) (lf 12953559217)) (node (lf 129207851638955) (lf 1103489670912180246) (lf 129207851638955) (lf 129207851638955)) (node (lf 3416479) (lf 7010528442413815775254) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 1117015865776078912) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2023635) (lf 1103496271203270726) (lf 2023635) (lf 2023635)) (node (lf 100064618856502) (lf 882796793409601574) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 1409359877) (lf 1008905282778464280) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1008916279773954100) (lf 1450033) (lf 1450033)) (node (lf 14430052505) (lf 16644030584) (lf 14430052505) (lf 14430052505)) (node (lf 3326221) (lf 8781505937789120135176) (lf 3326221) (lf 3326221))) (node (node (lf 14027071633) (lf 900814493943660588) (lf 14027071633) (lf 14027071633)) (node (lf 12953510041) (lf 900819989488533558) (lf 12953510041) (lf 12953510041)) (node (lf 1099008066820260036) (lf 1130494775062216712) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 7231844334202947633172) (lf 3473749) (lf 3473749))) (node (node (lf 10268876937) (lf 1080981568782991446) (lf 10268876937) (lf 10268876937)) (node (lf 13624729795) (lf 1032250) (lf 13624729795) (lf 13624729795)) (node (lf 7584211051) (lf 1103490771363348516) (lf 7584211051) (lf 7584211051)) (node (lf 123155503964184) (lf 891795196571336726) (lf 123155503964184) (lf 123155503964184))) (node (node (lf 15369347237) (lf 125355869110316) (lf 15369347237) (lf 15369347237)) (node (lf 129207314800843) (lf 117661166649416) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 7010393326728413020168) (lf 8121147447) (lf 8121147447)) (node (lf 963880280480464968) (lf 855780693203468336) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 11074183301) (lf 123155503333400) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868826) (lf 15034171518) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277089) (lf 5903624713299868942348) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 98966516514868) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1026940574022533174) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143297191) (lf 1103512759717183496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 7674638249566820237332) (lf 3457381) (lf 3457381))) (node (node (lf 103914386186389) (lf 7084360466799689891884) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 125352782102586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407344877774) (lf 1130525563401519142) (lf 131407344877774) (lf 131407344877774)) (node (lf 117658214260822) (lf 7231979448788838760480) (lf 117658214260822) (lf 117658214260822))) (node (node (lf 11879637157) (lf 1026943871886327852) (lf 11879637157) (lf 11879637157)) (node (lf 1712209) (lf 8634103157169387765832) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 7010438362724686807048) (lf 206716307161192) (lf 206716307161192)) (node (lf 16644104312) (lf 1071961172301643838) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 7379382255801213173892) (lf 8486403077401597247512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 169328347856932) (lf 1035926878798266420) (lf 169328347856932) (lf 169328347856932)) (node (lf 17248821471) (lf 126458870612070) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 6493929530858903093260) (lf 3424567) (lf 3424567))) (node (node (lf 810733704834072708) (lf 14631010362) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823216705591) (lf 1035927978309894198) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642313) (lf 1103472078591655956) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457393) (lf 6125039690877872898070) (lf 3457393) (lf 3457393))) (node (node (lf 864779649611399312) (lf 8486322023603420708908) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8486430125394151096454) (lf 117660629778496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445818464107209818288) (lf 1103496269726875696) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 12080734260) (lf 7010555471708161441828) (lf 12080734260) (lf 12080734260))) (node (node (lf 128654404575370) (lf 7379517383576880857140) (lf 128654404575370) (lf 128654404575370)) (node (lf 1080987069898621072) (lf 126458199326806) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153058959936815292) (lf 8191075019440519381000) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1117018061242564708)))) (node (node (node (node (lf 1204359) (lf 1116978479696379928) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 7379562419573154644020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134471) (lf 131956697071716) (lf 14430134471) (lf 14430134471)) (node (lf 3514795) (lf 7453250292487068925960) (lf 3514795) (lf 3514795))) (node (node (lf 1695889) (lf 9150611964845915668504) (lf 1695889) (lf 1695889)) (node (lf 12282290327) (lf 8412580088802280210486) (lf 12282290327) (lf 12282290327)) (node (lf 15504007331) (lf 1117019159881777254) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 6272568606372032331796) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768329) (lf 109961632792648) (lf 18143619768329) (lf 18143619768329)) (node (lf 17248559281) (lf 1035937872303685690) (lf 17248559281) (lf 17248559281)) (node (lf 9224435015574619766954) (lf 1103473178908606496) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441023) (lf 7231979443291280621590) (lf 3441023) (lf 3441023))) (node (node (lf 10773132750418740527108) (lf 8486367059599694495788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399367) (lf 8855464081656258527296) (lf 14027399367) (lf 14027399367)) (node (lf 2056371) (lf 134703731245130) (lf 2056371) (lf 2056371)) (node (lf 117656804573242) (lf 999890383721447462) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 2483134469) (lf 819738698957897752) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 9150485879449511854132) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950489) (lf 8486529212276024311894) (lf 16711950489) (lf 16711950489)) (node (lf 3277079) (lf 882780300735184904) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1116987276057837612) (lf 1543675923) (lf 1543675923)) (node (lf 1581237) (lf 125356540198966) (lf 1581237) (lf 1581237)) (node (lf 1099008066820014244) (lf 1103486371437723656) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408215) (lf 6272631656766815633428) (lf 3408215) (lf 3408215))) (node (node (lf 1319065) (lf 15033663614) (lf 1319065) (lf 1319065)) (node (lf 15235375299) (lf 125358956118074) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 1130496976098770982) (lf 69826438324327) (lf 69826438324327)) (node (lf 1080947482513244184) (lf 7305658335394219212826) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173196812426) (lf 126457259802696) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986798679) (lf 6493920521460625080328) (lf 7986798679) (lf 7986798679)) (node (lf 1035937874518523976) (lf 7674737344151785357360) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 1122439) (lf 1080947480969297944) (lf 1122439) (lf 1122439)) (node (lf 3557187603) (lf 1080983769416859700) (lf 3557187603) (lf 3557187603)) (node (lf 23488880726) (lf 125358956331108) (lf 23488880726) (lf 23488880726)) (node (lf 3326245) (lf 6493920523659648335884) (lf 3326245) (lf 3326245))) (node (node (lf 3556941843) (lf 12215091254) (lf 3556941843) (lf 3556941843)) (node (lf 12953559197) (lf 1026943872557416502) (lf 12953559197) (lf 12953559197)) (node (lf 1108012517094375590) (lf 1103469879031496716) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457383) (lf 7674701299961603538964) (lf 3457383) (lf 3457383))) (node (node (lf 846764701413228692) (lf 981883686356418604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687899719) (lf 126452293746746) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 1103478677137915946) (lf 62129856716849) (lf 62129856716849)) (node (lf 819749699509993516) (lf 7305793446681575456800) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 11879637129) (lf 8855464070661142249516) (lf 11879637129) (lf 11879637129)) (node (lf 123709085573321) (lf 8634112164368642523208) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105593) (lf 8191029983444245594120) (lf 2105593) (lf 2105593)) (node (lf 1035945571099918422) (lf 909834883848290372) (lf 1035945571099918422) (lf 1035945571099918422)))) (node (node (node (lf 1663115) (lf 14630977560) (lf 1663115) (lf 1663115)) (node (lf 12148170917) (lf 864791188308705334) (lf 12148170917) (lf 12148170917)) (node (lf 15101206689) (lf 136354475262072) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 7010501415318493364236) (lf 3440955) (lf 3440955))) (node (node (lf 47830433718291) (lf 128653330300986) (lf 47830433718291) (lf 47830433718291)) (node (lf 1573055) (lf 9150666024534118629430) (lf 1573055) (lf 1573055)) (node (lf 13282196226605860044872) (lf 1103489670777962516) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473779) (lf 7305631311597431685142) (lf 3473779) (lf 3473779))) (node (node (lf 2617548835) (lf 819749698637578284) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 126456722931776) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 1130511271360757822) (lf 974899) (lf 974899)) (node (lf 1116991672695062580) (lf 7674701308757696561188) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 26941055131685) (lf 1008906384169156660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 14362329174) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 6493992579054663139336) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1117019160754192486)))) (node (node (node (node (lf 1335435) (lf 7084324427007554584600) (lf 1335435) (lf 1335435)) (node (lf 516145) (lf 8412580087702768582708) (lf 516145) (lf 516145)) (node (lf 14967038103) (lf 131956831289446) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 7305703361494888349704) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 8855491081263790243864) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 9150449851752004452406) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731139264549) (lf 1117024657439916144) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195211) (lf 7674521155976508391444) (lf 3195211) (lf 3195211))) (node (node (lf 1261025489527668744) (lf 15302099044) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4765294659) (lf 14362001466) (lf 4765294659) (lf 4765294659)) (node (lf 15906726061) (lf 1103489671583268896) (lf 15906726061) (lf 15906726061)) (node (lf 85772108619800) (lf 855766399552307222) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 10773348927599370608644) (lf 864785694911365164) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13490495625) (lf 8855473088855513284672) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 134706147213416) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9329164346) (lf 7231979454286396899370) (lf 9329164346) (lf 9329164346)))) (node (node (node (lf 4630814725) (lf 8412535036313332006936) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 15033860148) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475983000) (lf 9150621006130030886998) (lf 136354475983000) (lf 136354475983000)) (node (lf 3522841) (lf 891787499989942280) (lf 3522841) (lf 3522841))) (node (node (lf 5570256915) (lf 12080873524) (lf 5570256915) (lf 5570256915)) (node (lf 2039989) (lf 136351656640566) (lf 2039989) (lf 2039989)) (node (lf 57731273252903) (lf 1103490769484300296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211615) (lf 7305658332095684329492) (lf 3211615) (lf 3211615))) (node (node (lf 155035032051730) (lf 1117019161895043174) (lf 155035032051730) (lf 155035032051730)) (node (lf 6778593349) (lf 125359358771258) (lf 6778593349) (lf 6778593349)) (node (lf 132507192090855) (lf 1130507971215212582) (lf 132507192090855) (lf 132507192090855)) (node (lf 98966516588596) (lf 738678306798600224) (lf 98966516588596) (lf 98966516588596))) (node (node (lf 8412526040113556504708) (lf 9150548925446248644652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730831) (lf 13422805064) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 7453151213295266594824) (lf 16712130775) (lf 16712130775)) (node (lf 109960223506504) (lf 882809987549134910) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 1122313) (lf 981890282084106264) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 1080987067951743028) (lf 12282405043) (lf 12282405043)) (node (lf 123710025195727) (lf 1117024663613931632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 7453151215494289850380) (lf 3375413) (lf 3375413))) (node (node (lf 99516339626131) (lf 1035927980323160118) (lf 99516339626131) (lf 99516339626131)) (node (lf 864795044384964764) (lf 123157517156406) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66527500755045) (lf 1103475376589717516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 882786897804951572) (lf 3342697) (lf 3342697))) (node (node (lf 1318945) (lf 810742499382820908) (lf 1318945) (lf 1318945)) (node (lf 1468229559387750471) (lf 131949851967546) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1657386792259289136) (lf 1103496269324222506) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 11543863340) (lf 7674737335355692335136) (lf 11543863340) (lf 11543863340))) (node (node (lf 1351817) (lf 9150620983040286703660) (lf 1351817) (lf 1351817)) (node (lf 123709085524113) (lf 8855491107652069310536) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 6272586614173472079880) (lf 2056429) (lf 2056429)) (node (lf 14630838398) (lf 1071964470836527172) (lf 14630838398) (lf 14630838398)))) (node (node (node (lf 147337511018500) (lf 128653061865496) (lf 147337511018500) (lf 147337511018500)) (node (lf 12148056213) (lf 119858981716022) (lf 12148056213) (lf 12148056213)) (node (lf 1859683) (lf 1035953267077333092) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 8191102043237306908684) (lf 3375425) (lf 3375425))) (node (node (lf 1252047979033067543) (lf 900825489059938368) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 35738356162593) (lf 12885426234) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098570) (lf 137998642249748) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 6272631657866327261206) (lf 3408249) (lf 3408249))) (node (node (lf 12013838499) (lf 963864884029112364) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 12885934144) (lf 57729796874311) (lf 57729796874311)) (node (lf 1666396739890462770) (lf 1103496270666399806) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100064886734902) (lf 7674728330355460833316) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 1351106279510458404) (lf 9150404814656219037748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 15705260138) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 738665112659066888) (lf 17249018049) (lf 17249018049)) (lf 136348771008632))))))
set_option maxRecDepth 524288 in
private def p31272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d60f78cb4995f07bc6574ca783de329a65cc1ef1971048e0f78ccc820f01640918106a1bb126401450d78182434602c8106a18f0b5410850c18082027c04550bf88e205c284ac47702e50dd602e8374a083119c23483f708a5402e05783e88d4719f43514d3ba0da32c2320c70b0c8132c66588d3a9a7f07f401b807a9a77402c0ec8d3b1a7d402e0f78cb9043e32d26c2c0b7022603ea6bec02506a1353608180d2996335340f78d7d1a9a42fc0eb81ef044a32c26bec1d7197135ee023900a9a9b35ec6a68d3e9af7353469d4d67878e136a6adc4a118f53566020809f20e5355605883bb013935360f78d4d03c207bc1148cae9a9f234417588e89a9b078465c4d4987ba15ca6a2c06306b234de347861c8d3f190c34841efa0c61a7c0f78d491a891a7e83181ef1a6e42fc34f8d589a9342fc8684d3783de34dc6b34d4583de34dc69fcd3f043a359a69bc1ef1a751a7e86381ef83aa41b40f7869f1b0234dc6aa85d9208134de0f7869f1b020efc6aa469f83de34dc6aa85d90a96158c34f4d379aaa07bc1df869f8452353234cc69104871c3434f41ef83de090c86e8d548c5f01d404e424383de0f2c6aa41ef8c5e1a641218d3f1af601746aa85d90a9607bc1118d5a84871a641218d549a1302b404e4cdd815a3372121c5d9212a152c02e81ef0452089469b41ef8bb201d40f7824301391a6631786991af60f246aa46998c5e1a646aa4cdd862a05ba34cc3c904523512317c3550c5e42546aa462f8c5e34fc6aa83c51afa0c9434c906f097e361234cc6910e1a1a7c1d3462f9aaa026c04c85d921ce18bc20582250452353c69b840d03e634240118125021118be1e280990702176411282291a9234dc19290c103de0d6466e81f50d3218bc86b50e7879e176c2ee847d17f1439614e82faa1c72ca459790e18a6e2c9a84ac5930b16176484a50df870e0f4286ec5930b1617642a784d70bb60f1c20d846aa1b70ef42354d3b843e08a469d50d98836135a6c3d0631b0d435e016807ea0df0c946aec38106b535266ae807520de08a46a450d5822e03f2869c6210d4d4346863821f1ab535566aa822b045a34fa6aacd550452361a867c24706351bd638786f50afd4336193834aa19704c40ab50c980620182863c2250436359a862c2e714fd430e33e8698a18301c42ec820303dd42fe03a906ea17b42bc18450bb80f6018c315c6210c5542e62ec8b0b2142288a85bd05b0186057285ac2e7060142ce38a86758e1e19d2858c6a90c5f19f431750af8e021a0a820c5630a95185e30b86b08e3716a42e74673a08219ca380c7030e011aee35d86c70e351ab638786aca15b044c13850ab84a609c2854c30b05e9411618090450ce5429e26990a589ae0f242a550a3a09a09ba850c25304dd427e3348689213b1c247fa509b84de19a434487090ba1426626f9004a12f096417782ce8113028404447118e261c4482a509589ae153a849c3bf0139424602c8295020d423e099830d014e05ba845c2532115423632686218df61882845c26f20760b3a844c7130ce5421e82685ce8257010c095508584a6413e82785ce8c531c34314408d80e20232841cff90d91419e2bf90670d914206038804b011b0294046507f916623240c98938a0fb0104021815aa0f70a5417d46938df61a4a83cc325081a0d8283bc0af08ee05d283ac07707720272839c071011941c614982fa811301c40a880888c671c2c31946458dd21912837c5d9030607ca834c3910699022e038808a8cb341a432c506d86160bda321c70d0c85085610a821900ea05f40f9468f8e161a3a324c64902c141ae31990698e161872318c70d0c61419e38986f2a0cb01d40f7506385ee0ab417d506182da11f282fc7150dc71c3c37146ef852a0c3417a414580e603240a240898092022230ac6150ddd41767fd85cca0b7176c7ffc073028919c62d48ffe8c331864338503ba07619ca82cc185030e167a30bc6170e0d186e30d8710a0af09242b550558b5217da81ad0350ce5414e12990518ba2413e138904d8dfe198638786608c271c04309904b8d060c0230dc61b0dfa1742824c2db0bdd411e2d485d0a08b186c33f50438b6a17da820c61b0cfe0c0a81fc67f0cd71c4c335503d8e2240ee389865ea0730944138503781f20a2a31ec6170c7940d638986fca067184c337828a8d6b1c4c35a46638e06198a125c24b013940c6004868b0e1618221f7c7110e261baa1f2c3e5012e0fba817c5b505d60a22816c00f004a0d2a102c17d040a07b2808c32f2021409e8139029a0521374815c4e9184140a661584df183d409e60c8c1709c6304a812cb25165a13a4595502385aa17ba095c057014e04ac03750218d2a18de37486368303026404d802882ff05fc0c0859ea03f01741e0836ca03b04dc222501b80ae02bc09a83a100dd40662b4901787960272200c0c7080140560538057026a0e7c03746bd8e161af2239c473077a0fb2809c0ad0499404603b83c1076511ee23d85eea01f16940d984b6a01b0eec02e8391064e0dba805c05701560e74037500985ae17ba803c18303d940162e784a520071bfc365c70f0d9540062678ff087bf031c068815687af0f5c1ef809c9fff173c7fec5f51ff71bf47fcc7130e213fde2d685d09feb16bc2e84ff384b20b8c1664ff1830607327f7c23703fd) (ReplayFast.packedGroup 6 0xfdc22691750849443e2f68159221e055a102c20521ed47d624584aea2df12c4257805322dd1a26241868909fd47ce295848509fd47c61a28347005135f60078d7ca3df0bac1814091809a0242882c07700ea44128f6c22f0ab945b624184a50da745b436951eb80e201d429281b9042d47a60d5820e8d571aac35a8410a3cf01dc0398450a3cb3fe42fa51e38a4217ba8f0c5290be9477e29f856aa3bb1bfc8eac6612155474606c9050a39b12948e5c6cf0cc9427e0d7820e8e8b01c4039815a8e830b0c8e687410e8a1dfa3b5c2d700e201cc8ea4745856e1d1c3b5825100e201cc16b8ff50dfe19848e882708e83472c16082b7058647343a28741239e427c85551db85de19c28ecce8d03f63de2743c1fb03ee3a1a7b7c6ff0cc2428273bce7703f23dba8ebc483094947560b68158a3a7079c28051d181aa056a8e7c72101b21d0281bc5bb206d47363aa91cb85ae01c400e800d00e60b0415b80ed02b5472633486b28cf31b7c33c51c7803a04a486851c58b5e4712819d0330e2d470e8e1828aa38b0a2c2e891c38c321c228e0c07700e646fe1fb8452a093169482451bd80e201cc0b38158a37701c40398158831306240c5859ea373023416e808a8d330c941b083a98d320ea28dbc47108d146d602480a3040641ca8d9c5b10be946c61e48372840308048d7c17d03d90116022806ea35b13b42748bd897a3138c27384df17a146ae38886fca353120c8025003a006173a8d3c483095146963d587cb867e1f2a8d1c55d23431854382514fa29e3fd28cfc3b30a31467605780a11cc10a3e1c0913906bd0a1e1438577051d466e016807ca333013c0765197899e0732315c62b00f54656839852307d5464e0678ffea3230c9c02690730a4a0d428c7c60b0c3d46360298028a317029c09a806ea313025c2a55187883646161e38372a2eb0f048ba42098412028c83951838cc61a0a8c0c1e70a5a3e8a8bfc20d02a20a028bec48109491bce379855ca2f717fc2f740f187ee113a075c0f1001e03aa8bcc52d0be945de28d85eea2eb0cbc1b7468989461a2437251738bf617ba139c2730af612a21a9c5210ae50d261a4801306a545c6026916f86520d2a8b6c66904dd45ae17382d0a2d306e414051678b8e10928b2c603048e15aa8b1c6010bdd458612882eb0515457e2cc84b1095e014c195834aa2bb1154227515b891a14428acc48f095d455e37f85d0a2ab180c2f751538922123c0145151a29a11f28a7d0af060545360b5809ca2971234258514984a60b4a8a3c7010dc9451638085d0a287120c2815141864e0e4c1b6513f814a44f6026808aa2770c941c1835b227334dc0325137881a41e48108100a26b00cc1c48064a267124c288513180660df41ad8d3700c5118e231912f87ee1132896c0c9028544ae249854aa1f701ec87d8160a253033c0a1512787ee117422650f78a3a43da892c04d20e5447e21183970216447c8775123877a11a2890c03100c943d62a690f50a95437624d90dc898f131c265859ea23f0a4414c911d86660cc42cf40098caa002288dc13702e944660268319865a0d2a189c319062617ba88bc3bb06dd44561de83a107d9444e1cb8372a2230f1c1ba510f809241ca187c30f0bdd40fe81f83008c9318cc324510d891a12ba2b3c5670aca17ba885c4810951442616e8523042d441e2a6854b220b124c28b5103863e0d62880c541013943fe060810e8de7185437950fd80b2424a87dc6290c9543e61e5854ca1ef123428b50f58926135a846d08d02c143ce1e3836ca1e3094c16650ef87760db2876c26f0cc21a0418050eb87760f9a105c20d041617ba874c40d0201439e01181bea0d7107c086501f82fe06fa310c62100c935561e4832706dd1c4e2d285a1058d1c3e28f821084270f2404e420f842617b4107470d814241ca385c633203d1c0e31080608df718642bf46f9864e0d3a37bc0a507d11bc63438302865b0cb4195859e8dd30184835901e8dcf19ac32f46cd809e1b32370c0af07cd1b3613f80ec8d8f01746aa46b98e061ae2337c7030cdd18ee381863a8d131c0c366465b8e1e196a306c6fb0c19182638586088d0f1a24343467b8d1219ea334c6890cd118fe344863e8d631b1c358469d8d8e1a7236fc6f10dcd1b5e37886d68d371bc434d46cf8de21b3a308c7130c211b7638986e08dab1c4c36a467d8cfa1b7a354c67d0d511b1636286dc8cab1b1432a46c38dd21b0a327c6e90c9d182e386860a8d1b1c3434646538e1a194a2bfc6f90afd1bce37b857e8c231bcc2bf40098c220022307c60f0011183630680088c17182c00446098c12002280fc0bb01f5081603a820488e702bc23943b380ee0eca048c071012112c62d184b085031694140500180b640021dac07707690ede03b83b68a27176428941cd80b607320f9c07503e507b603a81eca00f01d480341f180ea07c2227c5db089d145e2ec851688a3176c22844538bb6114a226c5db08990dbe02e836e821b0164086410f80b2043a037c05700dd023e038808e82170164085410980b20422257c5a3095d12de2d184b68967168c25944b58b4612d228ac5d90a2914662ec85188a231764288414380e6050a1b8c05d06e10dce02e837286db01741b65015865e407a7f8c0472029333602d8ff0999307bc6644cc183de330265ec1ef1979)) (q (ReplayFast.packedGroup 6 0x1f940f78fd50b2a3b6c2f784750fa6005c098800b01da09fc25a87cb00ae38da3e9c05721da37022cac45500ba016402b85950b16176c6538425081a1f4a7eac057002e002c2d28ca31fa304c40764f2380b2015c6e8837b1bb13b6e76d805706f63c8a76dc0571db63712791cdbb1db704c46f7473183de1f9402e805b00ae381c702837b1c1d07be398803307120e1c0f7837700ba01647978fe30e6e3d8c750c1170e734234030473788ee3a82398c1ef0fca017439887339fa20e2c7ea473186ee3a8402e87e503de3b6c09880591e46005c00584771eae045c7f087311fda1ce2398c4e709de13b439987370e623f9629091f49fc31f940f7805d1fa9159e38285d283df0e0c1c0837d03de1f941bb809b012a016c76f8fdb1b1a3e3c09883e9043a3ed46f78566862f1ab4204430f862e0c3a7ecc1e71fe53f4e02e80590b3216342124f838a620bac8d946b38d6619a413a4f7d813602548ee83e89eb302547ac4f5f812a0ddc7acc09b07d13b8e8d5871a9c7b025400591b9011a38d629185ee9a770bcc7124cb580ae34ec65a4e33a10e40e23f3c01b0016168c1a747d58fce0ddc02e80570036002c3ea8e3308da38f4723837b069638d2719c7d51dc638cc1bb8f5906f2015c91b8e369eb737bc2f74f598faa3b8c7198f2780ae3912719c37700ae0dfc1bd92371c653b8e3ea837700ba015c00d800b1c763b8c1c2834b1c613b8e02b87d500ba38fa3eac7e70faa3b8c1be8389070e0174793846d1fc93c9e02e8059002e002c7f08f2b026211c40768f5f04fe045c7758f809dc71f5409887d50fce3c9c23684711eb23b8c1bb805d002e002c076827f246e3d6c1c08eeb1ef93d6e7758f7e9eb30ddc02e801b00160d2c7ab83811eb13c9e1bb801b00163c9c7c1838106963f6423b8f5a9f07017400d800b06963f4a793cee300ba005c0058f27026203b413f8eeb1f053c9e1bb8383246e3f72775d08d21913b8e1bb801b00160d2c02e80591dc60e047e98f2308e248ba771cee31fb23c9423881171eb13b8e23684771e4e045c7ad47e7a0aa1f523f1c6ff0cc240e23eac7d500ba1f8c77090ed0fcb0ddc91b47e38faa0174771809b1dca11b415587e709ce13b43f287e3243211a23eac377013602543ea838107063b9c775846d07cd48de00d800b06951f5602b8dc300ae48dc02b92310fa948e62e686110df948de23687d58faa37023fac7eb0fe948d61bd8e329c7339241bd8e38a467122c25847eb89ce13b43f5469d8d3a1c1a82ac3770556415226cc66104e9135626c858d09a9446e04a911aa4630ddc750522f822e3d5a916c483245747fc2e952198b864862914c5a90be5486e18682291c49477600d800b0a420d3282ac13108891fb61739054885b026c00d842c8eef0c941d347658eca1ddc0c987eca26319841374ef98902128a6ebd1dd0ba51aae0c984aa885b146c1da42ab85860aac91486ab085a1ecc04a811102ea005c005921b226248740898fed0fab017402b8dc506fe36f2355d22f1bae48b41618095245204440ba82ab079e017402b922b1df21ecc08c83a306761f542dd83f30d56102277cc09b00b211a477c4dd7a45e016402b809b08d2375a917d229245603e43ea522d85860254914811102ea0aac90d87d5243a03e4915c2b50f0d487602e805900ae37641bf8dd2a437017402c838b07023cbc08b8f62a263017402b8df106fe37b2895c521095d1a361a1868d0c3d43b602e90ed07020e1c76d50ed80ba015c6de83791b753d9629285ee9e5b09448764f09863e44c2759c6d322f9390e26b912b09b137be00b800b01d20b6c07642aba4520aac721809b08d210746f78ea100ba016c00d800b06963acc7848f651ebe3d647a3921d097e1edc90c91a49e13017402c811724361eca759c05d00ae391471d8e3306f61eca0b8c17505ae05c2750c09b012a0f9a721c2ab2452015c04d80951bde3a841f38e429d43044400b800b1d663fb47504eb380ba01647998f2d07061eca750c115022e3aca6f7c111012a0aea155d2290222026c04a842d08d20aac6f782bb858605d2155c09b08d2044400b800b1d4203b415d82ab1e113a8602c80571d42375c0898dc29d43016491581191d413c2604d84691e12044402c801700160be43c3922d245604647f68ea0a45b016402b8dd7050a38aa6f7c05900ae37bc77c922b8222025400b800b022a045c16181751d663fb615f80ec9e13044404a805b00b2015c00b800b1c1a3c2408a81171d863d2407682bb02e93f9e7f68fe5097a3f9a7f6c4bf09823fb2914c2c50e5d489e1759043244b0c04911c6870e3948863308270a43f3a7425f8ea29d3f045c08c8e9ea43b3d641c48f64a4373cac1c18f308e3f480438f521980ba016c90bc48b09ad4856311869507020d6400280628a1f143428784d0a427033c06281568c430f4404fc6210d4d0106020809f00dd48461e4836ea41f124c28c520d8a8a124c268520b812e153a904c329076511262248ffea40f02ec080457180a20d422b6c56d0bca15c2902c2dd02b205740618ffea4070f14284833707691b7636e865e918f231c06c880ea403036439f51ff8dfe1b2c25151fd8b561732811c5c70b3d1abe302902284e70cfc13984090af215f425491cb04e109ce35786b30d9e19a413951fb867e47e624184a2a3ef) (ReplayFast.packedGroup 6 0x1742826d04d0ba548e627484ed146948de11e856c97c313a42758be0a46b19dc2d49144a46300643dd522f804a004c076521d82be0c0a90dc5a10bfa17ba90cc3f9005142f685e85d0a40308f410c51ff8b6a0bac2fa51eb839613528eec0af02b146e624285ab247140ee81d90f0a35b0b9c38d903521e11b4635886d0a35742ac826871aa3430cdc19484ae97b716ac5ed91f29ebf138c85d8f5f0e2d465627191fca2ff40f42fa517b8a62138c3385173815e0fb28add0a30ba5447e274855ca2370f142a550ed8dfe174a864c48b21653b6e11c8edaa17716c429885f2a16716f4268508d83be078410c508b8a5a14dc5ec505d8a5a14dc635481981b2206282ac52d0a6e29aa7fdc4d90dfd3f7e1fd859e9fbb0b847714fb98b4245ca7dbc60108f908fe11f82189f5316848bd4fa7867e3efa7c9d1ab0ba13e461ab84c29f1f14b433847e38fc63fd27c0c6df0e3217d27becffb1fe93d7e380871a9eb714c48d94f5989ce318a7abc0190ed93cae0d784b69e4f06bc2584f2385de422a76dc1af04311d2600c87489d67060c0f94e91872e1352747c2c508793a1e17790971cef42cc2fa4e3d89ba3aca71cc129223d07be26f81ee9c6b3a1c73b4e1d85ba45fa3f2c3cf0fc91f4e1c187d29c0b02948ca4dfb89be46b26a4c6011a91376e01690ba806b00d403e4dd589ba45f265ac2eb208532be02b8cb500b608746574dd18a3a456a6e3c2d923d536ee02581be9b4708bc18d4bdba28e17425e8c59b09ad2f36246851d0961157e2af91a10ba51fd6052808e8fd716dc2d685b3192d1f9e27584e509de31f23f2c3810e451f5626e84eb09d22f6a3e5cbd317a22f32224c0d108911f062cf832d0f0f125c01447658b5241742f94739864e43ba1d3c321074d1cde0c181f08e5f0f0c22584668c930324848447585ba180471a430f82f607320f7c5ab090247fc2e7401983de016402b847500320ddc04d8095061e19241f38dd48c9311d490e430f80b20e041c192311e6107be23a801903de1924187838308ee016477d81190e0700bc39c430f8c92016402b8475194e0064652872f08861c0c6d1805900ae11d46538649194a0064397844308ee371c0f78035061e07d416e82d9240243ea187c05708ea016402d8dc9194a329c04a821d1b9a08ac187824d0ac6376a397c3771efa3c8a324c377003211d491b80591ba20df41c08f2488eb006423a837d07020e0c3f28fdb06ee1cdc23a801907060df43f283770136025402d864907da3e3c10e8fb50456158c7ef464983de11d408a801907060df43f2846d0c923d7223ac1ef00321f9423a81130e5d1cc62c3858108491cbe1bb80570e620f3c39b872f06f637aa23ac4750e551cbe02b8e450e6e37c230dc61b0be511d63f284748acb109421d4475803211d42b2805b00ae1cbc1bd80571c420dec02d8057043a383a399c2b305e51cbe702821d1c391c0e04a800b2371159623a80190f82015c7af85631c72016c02e84d50aca0b1402b805b047a076c15e84b70e0608ac707470380ae0dec3f587651bf511d63f2847500320e0c1be81371eb911d623a801907060df40f78377013602541f381110036002c236834b0c9302dc32482091fb911d600c838307020df41bb92371fb50aee2c7859d0545082620680fc80330ddc0f782bb08ea1cdc00c805d00b608247c9821d1f71082602e805b07163e4410e8fb680330824381801884130c541bb805d0e6e0824391c733070e0e247f14209812a006c00591dd049a14941a6401984120c5402e80571982025402c8019026e446c0b7847708f217bc16e81ed03b61cbc1c58f2b1f023a3c3918fa68e5f017402c8f2f1f0a3ea47488723822a07ec391415382a617ba381c37700ba1f9c6c8864d87123622104c377012a0174005808b041241cc16e864d0b461f9c3e58d888c9b0c5402e8057198217bc23c911a88eb0aec23a805d06ee48dc7ab83891ec5192e0178ea088eb0aec0f78119005e11d4381864c88eb0aec0f7811902c1110e23a85ee8577015c02e80591ba607bc15d84431bda02dc089864901f916561118e068887110c88d805700ba016c90d8e06888711dc22142bb8576110e1bb801b00160d2c3e042bb8576015c02e80591ba632fc66081ef06ee006c00584771bda044c23a8f5f069638f47188db1007a0584325862900f90aee0f782bb00b6017402b8e0700b2374c15982c105f21e1c1428e248577102c02b805d00b2374c1bb80950886165415d8dec8b2b044c39741ef86ee026c04a859507ce1f940f787c180ba015c39887c11c611cc63e98e3706f239122cac1ef0fca017402b85950e6238c46f684770f8338ec1c28e3e8e63015c3988deb08ee1f4c71b473180ae0dec39884771be11cc61bd83791e4d165639881ef0fca017402b8fd50b2a38c46de8e3f00ae01741c28e3b08ea04c466083771eb6017402b8f590aca087470f45958faa11540af87e503de16542f2847d00ae1fd43e08dba8feb1cc43f287d508aa0ddc00b800b026203b413f8edb097e0afc2208fd309661fd47f0c05d00b6170c26b4edb8fca07bc02b8e370faa11540af85950bca11f43e0c377013602541f485210f9516563ea85950fca07bc76d8fd500ae17bc23a87d31ba210343e04dd180b2015c6e883791ba91f4e1bf92348f831f5422a87c11fa6))) (q (q (ReplayFast.packedGroup 6 0x408a500c2e314014f3626a936f20294dd60a09374a0470fdc81150b7a16e17ba6e8d16f1ba14f169e2914aa797079c16653c9a742482c2b5407d80a612ba01cc03900f94f1e06490d0a78b1484246916f02f942de85b8158a7870ca4014514b8a42452a9e0c0b701f94efe1208218866b0cd41d953ada75a27a29decb6105c62bea9ddc2e7060505f624685210a2e05f49d453b987623742870c3ff02824934980845294474384511524d889a113c1da81410301288e2e9861b0dfe288c33090a124994e862b993a10ad5470e2d491c3208d4ede018828ea727079c9be5387a70e4e4a9dac2e714f14ece1718b5aa7630c9c9d153af819a167a9d6cc9d03ce2d820bfc415083a05fa9d5c5c71fbd4ea60f68516a74f12c42cd848f09220a049d2c0df00514e8e130826300514e7e132939ea7430efc1f3539f84ce00a29cec3bd07cd4e6e2a7856ca73337642068e3ea72f4e448b14ffd8b523ff29cac46907960ef42b6461b8b52186a9c9cb0f05de2a7a9c8c2f7196143863b28ee305ce43829c7ca9b0a6e2a62926cb0b0a6e2c22511d24d144543868708b2887f7171c1fd82670b3d4e367ff815a94fb0b9c1758a7c951747fc54585f4a7170b9c166485b85c6216a9c4c5c90b3d4e1e1758a8b85ce2a2a9c2c66f0e2d031606280c70b3d2b262d48ac8a707025c0ba5381826e05720b2c16501394dfe7ff8154a6fb4284173903aa6f70bac4f84f27891a147c79353799ede1c6a9bbc2e71eb548168a6809d010a48129bac3ff089d31062d58c40940727b41778a02a53b064c94e53738a5a0bac3385371803a4d529b7c5c309a54db62d485ad18914dae2d485af15f14da626f84e914d54d9e05291248a070e942815365864e0dc29b1ca7109d628da9b0c48309fd4d7e2708c92a6bb4b7c2e64da39f1e4c641708da2a6b70f742b65005832640128adc1930acf456c2bd8566a6b30bac180535785d6184c7fa5355801a03b43a24f918a563e429a9c9e5032629c29a8c5b5269b0bac9a6534f8b661aec2f9534d8a5a08dc95f4ac98b6616d4564534b88aa41829a4d2230be94d1e17586f123fd4d1604b846aa4af115492b5343867e2ef29a0c4ed142d4cfe2e1859f0f0f12543c352fb892e4bea99ec19324dd4cee2d980f9196a1aee35d84108f83170c3e04f938b523e4a2b3c56709491b4e36991a6a673068c0d88028a66f14a426a50b1a1620f422b3c6cf0acd4a262d79288a60f09241f0856ca3cb0cfc5dd46e78dce09c2375d1e50dd549e6175852d24f1489611b9224a0bb41749838c74a66b094406c8270a66704ec0ab50e7809e439a4f9c5b30b6a27ca7c0cf812663120c280532f832645b2342c68506014cb68c18270a65709340f1532980ba084a993d11d06e94c9629385eea647055c0ac9321809203b27fecffd0ba11a1630a8684a63f0334085531d815e05d298dc1b309654c6629692bc837b03940de8280a62f1c3498ac04d02b54c4e22a8424a62347c4257530f8a5a47fa986c1d109ad2f062d88bc0a61708dc2ae5309868e12ca865c13721954c1e2958c6ea60b036413a530381b221e2980c3c307694bfe2d4852d0c354bf624592f6a5db170c97652fb8392135a345c6090d160d0a97cc48b09654bde1b39242a5eb171497652f38a4248ca978c52908aa48a2977c521096d4bb61b384d68e1b055c386815aa5d714b42ad52e98022009c1a552e7808e078a972c1b5096d4b8e0e092e184a216bc144472980321ca296fc5a90b5e16ac57752dd8922069425a47b380321eca96dc3c3258d4b66242852b0a014b5e27784e514d94b562a584d0a5a713bc51952d18a5a1d92967d07302b946ee049817523754b362d785ad15254b2e0ab815b014205d2964c23706014b1e19483b4a5334a641da52c582d20c6a961c5c50396122c26952c18a423ee295fd2250be94af68d1871aa577135c26992b987920db295bd1ff05d6489295ac1f70ab94ace19b84aea00b16a480243b786520eda5e7d2b309d213bc5e752b3990213b45ef5131846e064c796504da09a09d2802c71b200a1bfc2bd9130a563434421252af8a5215aa956c25120a14aae028834ca55312440d284b0a54f16a42d58c22a54b170c2cf52a3a4f6469a950c1c9092e063294fc19313a54a768e68274a5370ee41e2856ca53314848d0505f8a6e497482f91b2a4c7148493152978c26173a94ac529045e15ba949c2eb1e594a4680191f8a51f03647fd528d80a60d3a945c5370b6217ca944c2510dea455a943c5810b0a1342942c6c50d2d1b5636a86fca507064c84cc4810b564262940c2510b72184293fc2490ae549f653384e114d949ee8e58274a4f348948ff5277891649d62e2924e900f036440352738326428e8518ff4a4e3094484d526f8ba21bfc3658661234e101c13a526d84920272926d24d145147ee27691faa4d7091c6a45269845e15b2933c19324cb094413752638bf615a2930d23309aa073c2b6525f832609d292ec4850a6e13fa92dc1d50ad549661ee8568a4af057c7db5255878a0272929c22f0421494626f91fca49f072c26b523f847a48fa926c5371441492e052808aa4930ee41e2856ea48f0ee41da5245847a15ca921c5c309a1490619783c107691bc6378871ca47f06bc108523d8b5216c463e50a384a2428a91dd0ab04e209445414ffb9ff6) (ReplayFast.packedGroup 6 0x185e19d916113521d744a98617104649c621a89ac8c2f0fcc06c84090c2e3fda8b0d42f0eba254c37389b7134213bc4da84ed135e139c4d889b90b523df6979818f1fca49c42b089669357063c851475f80a606fa373c6e7135210a44d646e78eba254c16282b51046259c06c85bb1372094416282c31046264407c86e722c11d763ae82bf136d1d763ae875f1efa26c426f84e709c626bc4d089b5036614845e6900f25520d1c1a291f1135643844584f7d854e50b44d784e909da26d47be89a0a867076c2b6543185d63ff27becf7d056e26427bec9671efa26e41759431196a11544d683dd0c023fd42b6847d0e1208bc0af8687060d50c629491ff137150be21389aca85b0a9c4b385a50eba1d7c0d9848b09664bcc258833b136a177c2f684ef13420d1c1a293a3050203547fa86ff0d5a10241f883f30b3e170c4d4542b892a0da426b43378b32113c229833726011afe22b813d0c861afaa14c53109c6476aa13c1cb284b1714a11c49309a5492692485410a2150861d8844ca107091c30192f30ae615ac25883bf091a153a6eacf5b210637529fcc4830d9e1b7c9fc84a4a83f0b541208603063540ce2da9033208550761928358831741940f6818b0a214e761d080ab08da4e72a0dc50d0a953a6608c81171d3150662468512a817502c34054138b5e504c93854178b5a414a172c2e50601505617093f2a827063c0f15411838613123d1c7a305d61e12a07c50d076950361708f92a81719d4a0354098b9610faa03c253059d50163839194a807026c2838548a8030df47ed4df1822a044c6f853ff84a618428c7d18f00c94ff602e8057081a045c6de53fb84b20b8c14453f9a662063c0f28210a7ef148c30182410ad54fce02e805b00b217149f8859b05454fbe0c481f29db70b5476d53e982264f029ecc51b27b106f616d81bca0c3181483052158a4a3caa0d4c525035143561c3803300c5351608b9215070218dc86a8007000235129f1c53f07694f86021806ea79312bc95491f0a7370b642f7539580a20d2a9c0c0af21254cb699693baa6ff153c2b4423f810a08fa3d9c04d00a205520bec5a30a4205f416d81b309620adc15e85930b36458c0de91bb0f664e9a96ec2e7257d4a66039807708a549362f38572a233074415150b780e601dc82091e682fb14842d1817d05ba06bc11e84b7096208642c9859b0b1a44627e8c48b0b8a072c95d4dcd83ce43c242fc4b70962123c1a545c985ce281220ec119022637320e3c1c7031905f629093c502fa3f942e48fd1278a14840be92e51fca172485b85a3096e12bc2c9885f2792179c20e939b27d542de839808d1f311076290817d1fca17249e2915f25ba4b9425b84af091e0acc0c7841d1fa318042b5857314470f6c2a7485f85ae180c8b193c88b9314840be81db096d10769f78bf921c249349f1818108d105f6816817d00a23f420bec41d02fa1804290857308ee10749e2817d0c0214842b99367205a172241bc4cd0b3d1f0616b816d02b917260aa8fff08da4a6220ed02d106e4f9c0be8247049244943e085e10b9214848af85a303b60754258859b0b1a0c64006800b10be10748a6814b08be113a42fc22f26fe057c17b82a301e6301460190470e0e1c2431e86870612217c50d80d9023520de15985c88f83180429085a3272217ba2e4c1db0b91177617388368b930924892824702fa40b429085a30962164c2cd858d063200340058051058e059c0aa8fff083b02741ed845f1f6d05f681693c50a42168c0be8561083a42dc9e485e70bba025c905856d26ce1b842e4815d02b2063c06a8fff253211546088c0f176616a45118ffb09ce29722eec52102fa158420e93c52792179c2d190b7224a1724159817527d5172629085612792179c2ee85a3216e12c42cd858d063201440ae82b3273510760be856104924f14892841c8ac31484919848b03964fc40da90cc883b076c1248247205a14848af85a30962164c2cd858d063200340058051056610742b0854f24064f8422693e8883b02749f4938327a64fca0bed02d0a42457c2d19381216e0bd49fb818f036a12b40d293ef069645bc134802102fa32c420e87c1272a4a645fc441d8a424e049fb84ad22de05f48af85a3216e0bd4658902d034a09a42cf85c917f2107494c53f78b46148491984b10b26166c2c684910632011c9d0c1cd03c542de16b8603274215cc0b480a5216d4e060ed9380a7eb118c04e5381a78a092489282470a42457c2d192330962164c2cd858d063201449c092030ac24f842268bf8a7030b1c5fc93f30bce4e029f9d3e10ad211341dc83e6a7e3171426b53ef9eae48c400c90a30f014c163309304835312440d484b0a7db14fc0f953eb82ba05640619198a7374e0c370939aa7d34e0c9bf53e780a203b29f2c2671ffd4f8e8e090e100514f869ce85690796153a9ded3bd17594f7e24893c29a9b0fe419c4c4181ba35323f5c7eb18814f5616d815d02b2037c9ea517f85ce45fc850516b83ce45aa9eec45d01e11b7636e8500a7b707dc18053d98a7e144a9ebc1f721e13f7e2e18fdea7ab01cc014514ba00e4f320bec17d22954f4e2f3815ca787148425840e181c201527ccd20b0ad93a0671a8f991d0207f47b4529b80ee4f0a94cc52122be113494d9298a79f176c9e753d185d60b9c4b053cfa73e)) (q (ReplayFast.packedGroup 6 0x17ec290856a88b704fca4080990a9e007c0e6845b1c811de604c854f0fe61fe43c587f10a5a0bac7174761a902026486486910a42152a39dc07500e638543b08de288b712fc22d4691891616f426b81d12465190e3218093003a003415f81390d2201bc7be85ed08661d1448e46c383b2135a348c093001a0b140ef806f073e12da321ce110d221e321b0c07100ea427a09fc13f06c2190c3c681e10d3e1d04348c7a90d8601c403a81df0d211b0e171879a8d3f1d041794691841e3a043b346538b222f42321c093001a04e403784330f910d8615a87ef0c861ff426e87f70b8a072c1b04643827e1fbc03a86430a364f643fb84e10f7a1fa40f08d488c8704fc3ff87fb0c86194c3cd82e7054e1e6c0ef807100ea1a4411e820e8d2301d43b3941903ce3da2329c2fd05ed190e15687a88b2b01d40398e010596377209fc595027e190c15a87f68c87165432184e109ba0ad43de87fd29161fa2321c2b50fdd165609f859508b612fc3fc878b00ea0bec3a087a505d6088c709445b803e073403a80731c02377417d8e030e820b2c3c8877f05d61e7a1b0c0991c8504fe1b0813f05f60ad43ee4361827e01dc03984530b1e166426b81cb05f504fe2ca807506c20ad48e3813f0c86116c1128dca88b70ad48e3813f00ea116c1128e1888b701dc03a845b044a385a22dc4b9044a41e434a86c30c6e103403a80731bbe02ec903869f05de116a09fc4b900ee01d40398e271bc2384c3218dcf027e38aa321c021001a190c219834f08da1f4c3d6464380ee02646588073208104fe05d840d20f21a64348864303d204fa1b0c0750ffe0d843cd81cb1c221ea41738df51c250d863ff84b90b2a1e3403a8e110f520bac70983610ef2194c0c7821b1e59194e1b080751c2601c46fc9419041e1e6c0ea8daa86c301dc713832500ea384c0388daf0f1a09ac15e91c70e76373c07c83610d22194c1118e0303a207546fc8e35006e05e40cb4e11855a1d026d5cdab1beb088c7014dab80e60b2c1148ddc9a774224a03469f80ea01cc6ef8dcb1c3241e434f813e8e4b36ac6fa81fd1c21165669d85950e4a387e94c87dc8ec30b2c71247258b1e166426b907100e6378c03a8e151c4a0b2c3cd459580ea385403882c3058a16540ea81d10ec2387c1078dfd03ee1c922cac0750b2a38523b0c01d056a0b148688dd3057e01d470a809300e207540e88e1f041e37f40fb875701f21d84214948d02ea37b269dc01f0fa20b0c15a81cd1a76381aa46c01d001a044c0768dbc9a7708a469d548b804200341ee83510745390672084bd1c0d5226013802504d14fb60e5823d0a46078c15980410432083c2f385730ad602ac9f6801100dd3ee62918fb8a90f050c229548589da50faa41c5db1671520603a807721ed022e10b80a3011551fe16c81ab04214d261739349277551f62d980f905d60c0435c8682a8f3332ca3c8d98a8af16842d2945714e1518e1c0838728c5493e2c2858106ce493aa3dc5e30bd215caa31d4631b2151e61c08d90a8ef168c2d29369a6d2298c2718a64838b05dc0e250878b5e421c93254758af609baa39c0a507720fa2a38c21d1aa1419e83384a2a8df0d246c6546d86520d42a31cd8d00a6518aa35c22b043a35caa34c3491b11519e2d18348a8cb19d484b46f9808e1be2a31c5a30df151861a48cbaa8bf178c2f483bd2031433e2f585e3219d51762718894a8b70364466545981aa17ac2d28745239d515e06c88a488cb161c04c929908c951562e282a2a8a7094c169c1e705a5514628f944f8926144a929c2e31fe60c040f29252a89b172c222544b835e512629284b0a88f14842b4544583c601b41634f9189ca3e420a9c5a302a6149489254438bda0562a20c5db0bdd1aee2d986bb0bed50fe80191faa87b0bbc12c82cca87714b428054398796152a9ecc49327b150de06180c7089d50d629f9132a85f17ac0ab4b098b864beca15802895332e8c58482ef15311a3601983210d1a0192a16c3bb06e541167f982e320891ae633786b9051615f420951efa44647baa0cc7ef0ece064c3bc462d8caa18b2031c03100c5082e1059366a5b702ec09e52c785ae0562938c18903d93b566dc8ed507063b6239cc0b107d10e461c88738a38b0c941ad516187724b1a74cc3a508990d36007834c9b6f0964167441d9d3210746db434d804a0d32863c027004a09a4196503185ba147c90d40c9819204227bec04301d91d760538174865f0f0419783748dcf0cdc229844f25b612ca30bc51d28310e9e1d39360881f148c86343438182042a184c0d9244103de37389b701ee26d427484e3135e26c424583090966063c1a18967056650b21a1c6e7136e03dc4da84e9135e138c4d88309091612cc0c7875d2146254a184c6e7136e03dc4da84ef0c2e268207bc6e7136e45844d485ad0eba254c07b89a109da139c4d78f7d136103de37389b722c226a42d6875d12a60ddc9388823238a26447fb86ff0dfa1c2435686b50d0e50b44d6860107ba50bc117830902be11f422a83f301b21044207840920a203dc18f803f09420d0c12a9030a85f26b41ee91c50dce26dc4c8856d0a5226e47fe82e712f950b637389b722c226a4411875d12a616b494751c5a4e2208c8e282ad12cd47168b089a901f21d744a982510dce26dc2d68ff7238a1bf433582290519) (q (ReplayFast.packedGroup 6 0x333472e84b906be0e0c732493783a23942467c05701520272464c32d231922ae14b8e4a883f107c064489186fe399242dc0a7233a368442d9120909f213c1ad486f8ab20f5242dc38106f236847f88e5a909f4a14279484ba2c2396a423c129278d20e607185530aaa39843638e56902311c4212480185ba02140ae47f98a4608f4a3f47f795322d5c1718aee8fe72ba45cd82e3169d1fc63f88a9705de2c1a3f8c2eb05ce2a0a3c5ca9905d61e2a210c421082e167a3f7c7ef12c625e4177899e8fdf4f444bb82e313191fa6105885b10cd082e10588468fbb4e1c9de47c99fea2ba23e1c2ef16091ef668281fb19a91eb63d681fb03ee39ba3d6ce6b03f23c021e9c80101b222aa04fc09f07a51eae08b80fe8f5321ec06c8a408f4b367c6c884c11aa11c8e02685dd8b4651b22dfc5bf097a12fc6c945bf9aa612ec6a14467a8f20dfc1c58cbe887b16f420ac53f284509ce40880d91191082e2ee8838829f16842fd85d90a36053c2f7417f870604fa0b8c819119d053e0bf872308da0b1415f814f02e105fe5e681af278905c66338a61179605c449b827305ba4a7a0b8c89101b229820a7c723273a1c8c23683bd0d3e053c0588466829f17ec391846d058a10f420d82bf05860ad420a8171029e115428d85d90b4215ac0f1852905f605fc0c785bf0276082c2fcc2dd1239082e2ec82df02aa082c8868dba8b7f16fc3cf85f90e2a19d43d29097280e27da3d2c84f162a282c06c8ed48f3f0b9c1758a808b7f2a5450e8f231609119e2338751013910562fd85bf0a36496c391846d0bb214fc3cf84151d1d1e7e2d090590a130ad40e6417188da02bc09b8170829f0ad40a743e781564f820a7c51b0bf616fc09885d904fa03ac0a7872308da10f420a83bd0b421424008800f04d20f9c2cf45098a3617ec2df81310bb209f4075814f0e4611b41de85a101da03141f3d0410a12415c1f345bf8e4611b42df478d85d64ed23b7cb3315960b8c5c145bf8b7e448a391c7230a3617ec2b4853f0a521dbc886878d085210dc5df879f175e0ad422a85f30e2a1e94437886d10760fcc24086f504b2212a3d2c45507e64d3c07c8aa28f3f16cc5e0478d8e462eca3c5c2e715091dbe3c6876e8e471a7c28d85fb0e461e3480c85fb0a3649fa391c5fb0a3615a429f91870e461e2c3e9874d1fb60df4722474d87020de471b47238e9a1a7c28d85fb0ad215042b9878b1c7e1c8c936878d801a0084a40834e8f17146c2fd81e10ae51d3628d85fb0ae6078428d85fb0ae61d3471d83851c62076c5e683488edf146c2fd85730d3e092480c4763a2de0d223a6c723069217ec28d857303b62f3234fc0190f55039e97993a081c7039c3b1874d05b6038c3a240e780ee01cc34f80d50f8a46fc3b7878b01cd1a7e3c6869f0f911e3603880730f191e6611b90448ec71d8c00a47959fea40d47f9479183664bca00ac07100e600543c6c1550e991e2e3ca94170f851dfe038807522111d66006801f0eb11d8e3e280930ec601cc03b90bf08a11d8e8f384710ec51de68f78cb48ec70074049817505ae4d541528740802b00540388021003a003400f80e927aa03b23b0c01500e20084006801f27a91d6611e81be81cf1d6407387e88ea3176c04c90b681cf1d443ac80e701261d8400682c3013200841b6843102ea01c40398155003a3fb23b0c75101320084073836d0eb201dc03991bf12651d4616182bf08721d640498071003a0034039817501da05543a8475b83f607e475c475981ce026401087d1085210cc1b64757847a15aa3aac51f2209039e07382bf0fa11d1e03b8075241d1cee038807503561c860ea820e88b716442cd84d0827f00b427c80650cfa189a073c13f01ce1f421b0d0891b990bce883851481cf007415a82c521a2116c1618093001a0bcc39080e702de473c0398361044a3a92390c01d058a01c400680730e41116e1628071003a0034039845b0e431c8407681548e430b0c390472584a64cb2390c09302ea1a7e03b807308e211443e2459587061c8a22dc2c3012605bc8e7800d003a039c1618747003a0ad486882f306c20b2c22d436180ea3aa41b08e9688b73ab474d8361822e1c8209fc45b056a04fc34f83610b2a520404c87fb0fee1d9c392879b03ce153c3cd87a900ea1ffc17b853705ce3e8a392c2ad08b51a7e2ca845b027e520404c80750d3e0ac412382390ff61fdc3cd85490ffa1d9c0f3852b1c363eac0eb84bf1f111a7e39d813f08b60ad42ca869f047a1d9c3fb94810ff601d40e781dd0e4a1d8a39dc13f08b60ad434f85210962166470f472583ce1e6a34fc2b5012601c403a824d0a4a06bc10b82dd0ea9165622d9277027d116e09f859508b61d04245944b012609340ed92f288b7165409f948100e201d400f81cd03c2116c3a0869f03b61d8439287630ef207ec3ab87590e761d6a3bccdfd097e37ca3b1ce15097e38023b0c69f00ea1e643c587a50fe21d8c0f382e31c25116e09f85250b2a0784a4080711db608f4179845b0ef21e92392cdb1097e36a22cac69f0b29190e39286431b4e07dc6d6464383f207ec6fb4595827e520403a87410c8616543c687fb0f521e6c17181e91c251cee39d82e3097e380a2cac13f0c861d0400f877f0ec207343d287910e7612fc2ca8e028eff04fc321948101321d842a7845b0ef2) (ReplayFast.packedGroup 6 0x16ac2d785a90aee169c3ef8c4f18662b5462c87e10fd2296441c853f18ba21249798fe5031e014c0e58209034a50ac4e68029273e041413791190cbe0b841b08b3c909316a452c8c570b5216b4619884909da109c5e348498b5216ac62c85af15aa15dc99789cd047a148c6a4916d031e4fb241cc5a918c21fa452c85ab18b216bc56a8577039620e4159888d0ba60c2437f48398b5216ac62c85ad1866169c27484ef18ae2f1c41bc367242d1fa62d785a9054e2b52342c6850ab91f5606c88ca8f970364461470b80ee016c92a410f821e3a2c73d81f71d090b2e09d82cb08a60e9482f46e985b2098c06f91688d4f16949cd44b58a4a12d2287c5290c2d08b6608822d208e1bf47fc850f208619661778b228a1f11545fc858f089e04ec608822d1646411ca3286fe8a0f0bbc12c80f923850dd684b82ef027645747c9435f83ce50f2150d04705d61c247fe86870a520a7e9348300853b147ca2882110a5247b2116c5c51569089624192888417094418486ff1fed082629281af2465071616b91548307082c3f482eb05de21220b1c2d70635043e0878f9d03f63dca087c1fd03f23db2065c563049902ce0468013248d018e3e58dfb0faa2f92003c5470a9a0f1428b4001996a394c0ea8007050632d472981c51c96058c6d080cb1c9e045c0008e570166088410d82091cce395472e8e65199a043c25c84cd1cbe3c24287884a800f32d472981c51c96058c6d080cb1c9e045c000800700c6395c10d82091caa397473281830706019c112861d0e163932031ccb51ca607147258001045a39540318b32845b32d472981c51c96058c6d080cb1c9e045c0008007030608947268bc10dd108960a1880103d9032e00080ad1cae087c72c821b1caa0884733821d1ca6071472581631b42082472e82250c3a27dc205840d0196398a112c001015a395c1048e5d043a394c42d89368413087c72c821b1caa0884733821d1ca60a4c80041c5838a319c114907b1cb1071672b81c5000e04a414b90d084030c9c1b640ff80660e1c032400181fe00040e2c21d1ca500060008e6100b6399407f80e3013a0efc104400180b603fc11781631b423994071838b013a08041128e5d0442399c11683cb078a07347318e5f050622ac206829d283a000486186270389080673280ff040239742678208840312e40b18da1071603fc1108e67078a397c83786930d4e21ba07fc0ff1cad07161c0806481ff399463380ff01c612f425f8e672652397207fc1631b42080402e8e5d0706016c729829f0506076c72881c5006203fa14fc2012152016c72982291cb1080663382010456399a100c0e302c6368404e83c9078a397472f913b006239440e78e5304460802112c2251cad08b60c1821b1ca908961e482098442399a0e9c48d09690406092810881fb147c10c40cd8162424a065c3cb236d02d61e1844b0765001e0118cd319a235141168e67053e07340038e4b019603342644007803a005c003822d1cce008c6a2829f039a151404e8e650972089472e80b503a604040ec8da1070603f407c811706be393c86181d10c4e216c72840fd841203f4731840b08d211c423681d50165040687480fb0202398c205846908e2196472741d3803a005c003822d1cce008c6a2829f039a151404e8e650972089472e8025001e18e431b90c30c460a841bf835b000a0c9418f80651cbe396c6d0850706a2074c91942a19cc246740558e4f1b42045c1c18066853f35140ea8e57043e2982116c2a11a8908966a2837514c2099c0038d45004a334c668822d044a399c72a84cf0a164eac14f43759a8a007401191971cce39941108e5710721b1c0e781d71cc239446d0838b0062027a003cd45000e399c150c22106e90a761508100800f351405a8023000e0efc1e483cb078a398472e8e631cbe20dc0e6828311220a74725840d21d20a86810941c853b008c6a28837039a334c66880cd05420a7472c93ef17a120de00384b9078a397c1e58e63079239746a280b5004607cc72a82251cb20bec8728283226e392a003cd45002e0074011809d03e6395410d8e57106e001c49b483784921522264c4c9106d35167298cb5843a395c114906d1cb1319e0ea8e5297a3089472a4bc180622cce0e78e509533004c0374a8586f2440a100c2011ca92a06249850d09a529861498e58919f108c2204659822e07646d0437583aa395a14fc3c906e9018e1138e670436395c0038062821f0e0c02d80e3064a0a7c25c8ccd039a0c3c72a80231ca2086c0188e5700ca187434783590816043c725840d00c6405c731429fa27600c449b4187879215220b1c1d91ca6078410e8e56800f025c04980071b42233c0b14007899e397473280310706019430e800702c7086c72b4007815a393c0588e610c661a3c01884b919a633440c38e5d07020a3c6ae80650816001c311864f044a089c72c8e670992133414f8e4b022e03ec14182f905fa058a14fc29d021e0a6e06593ae830f133c1138e6681ff19640324063815236840568e4f0446394c08b8031012e334c66880631cba061c0e6828300c2187411286331cb203fc14d829f08164c9a031c0ad1c9e02a46d08117016239841c08d45081a018c73186270d52089c73390f90aa20f520c3c2231ca606140c38027012e334c668842106e927de34782932002))))) (q (q (q (ReplayFast.packedGroup 6 0x16c02e84d50a521f6c7fe82e127e61e8a39ec0190e7a44a43df473d80b6017426a85290f421cf417093f30ef650c4173877c8ef71e743d0473d80b6017426a85290f423fdc38486870dfa19ac37f86ad0b961a7c7fe873d0ef61e3c07c82871fc70874180477b8d3e1cf402d805d09aa102c04d8057054e17143bd90f51be603641d183f31fc544b60d98bcca253016c02e84d50a5200643d094311ffa50543c0512385c64f6c7f95119a34a07ba886c2dd042144262d5852b1c5d441e2929252a1f30b74292921a8d3f1f1c21a869e8f3b1e3c171879ca1d3180486450e1850a453a155d3130555432629186a68ab714ac2ad50bf890213742514fe3867610227e4c051262939162d685af0f091d363a68e4528023f8a71fcc9d1f9d1f9658984ed16491d363f2874d1c7d13f67e78fc909fa3e820bdc49102f612c285bc20f06c203f47594e1f8bd2178c2b44be19c3e10ea5e7ceb30421111e5ae84eb16350f0e5e78c8317c2326219ac44707860cd2565c5ad159542be2918d48a14b0d8c22d4f159df63c7c17f8f14a13f176c2cf908387fe420a849c1670fbd420e1fe8028a0f716ac2958fe7043638ba838c3e30add391e9cc8e46a0db147c24d81eb0a2541a682e8c70a0bf0f14a0740d387fe034a820c0310c41353e5db833f182520366a7880d11f93f9e8ca914725b13e5e1d79040902b3f9c7cb47d58faa20523adc75b0001416664b8c9f09ba322a82bc9df13ca13744ec504188be11426fdc02f0232018264ecdfb193906ee29281bb035247c2378c6f11eb540f62c8859b09a540c60c790a0838f07ac24d81c6a04707ac0c64fa3847a06bc5e682dd0bce17b40d78f2b06a606a47d1467385c619cc7b650218aee4882800c78d163917e61738f9c86c30d842fc82dd12653fb6a0583029f5706bc11e92ef03522f341a98fa3a27e37d27cec303215e1c6a0ddc1bb095d3dce0f294509ecb47543404b6596ca13b45c241bba2a606ec25b4f0983524c421b0c42b06c1353e4068d4e918706840d68028901b3d9448682ef11a51f2e1bb806486c317e416e82d911860b6421482dd0bf224d440688ef06c21f2c82945f985ba17e4784842b05b2109c9ee912d08ba449c16a83f70bd6178416385c722ce47dc7b9859f092649027c4d45b102d3dce78482dd22524f724f5c2e713d528065008a149e1330447b98f0905aa2dca388c7110cbd3c261fb8f09089e11543f98b229e130b742fc892705ba0b6416a813b182223c45b98f09147d3dce2fc82dd124d3dbe7c682231f413db61718db69ed348e49b14f6585ce0b8c47345f9885217e2791cff923653ad675a8df11df53c362cd826726213c2691a8efe9e03076415147f385ce3e4a0a1c14327b91fc63f887f29dff0b9ca034edb84460b3276ac5910b2e16749f74acb8b5e16a45654eb9959216ec57d4df98b6237e23a6c37f0e993ab616b92c49d5314848414ea58a36492272ec0231cb908fe16b823e9d2f0e2c8904b3d8b0a2cf23f0c5c30fc1032e05880ca9d1f1764818440f8482103a745c02d00c93a162e1942a9cf70f14a0d442d885a500a737c05b0c5d1fae2e587ea9cb3148c72c4e6d874227da735c5d92905399e28e910c9ccb146ca1a458b8bb2162c2c990a50a8d398e16d93a69cc3146c9d44e5f8a864f8a72ec00f21c1396e2ed90228fd716a43f54e5985aa4efa72bc525247d084e10985109cab0f64290854306ca498259ec58d0b36164c59e4e53864e41a2728c2350a661572727c2e31c79393633782889c97168c8f14e4385ba3ee2720c48b2872134271ec259206d38d621b81089c5f468c2e74e2b81aa4cca713d3eb0431387e0b3847c9c37168c7b24e198d6250122b0c5611fc9385e9fd82231fe5380e0d288aa9c03064c71e4dfb9bf6324c29b8c989bf714b42988c8e993b325c64f852b193937e62428537098937de9fa83af0139125e249849703e537d60f9820e9be710fc1ee844099a3153428847ad99a21eb47364de385660a9c0754de1815a05d26efd4892239377607c828c9b9b014481680ec83a714740e94dcb85de262a6ddc2590de926fe30a866492d325a415a89be9b5f064c365866128ea12926d6c47f0aea47842894dab9ede411a281c57b0a0536a6125860302c5369e27584e917d136861e590f91666153a6a2c5fb0ead334e02e93b0869f0144917834e99a301e43d68eff03fa3c3265ad11d06d9319e008802301d1318607280df0f0d0f9e21985bd0bfa0f9c020812b008601bc21480970152076415f80eb245e3df495d836d0186124c26a94430ae6462262ec0a1011d315e2969330989f0b8c1778b6c98670564024815697cb44e4a0e4bd1818e486233cc5010cf20b320dcd153037212d25e0c04924952cf688e8370966718044464ad58b4a4e8c658859e952729f45494a61878a48223f3c51b0a3e0932031c0630fce298427684e718f529863f38c87093a1f9c9af4a5989d219c24fbc12f07cd24de291910e9157454c25948918a4606b4900488d8bb245da42dd3c92552454c8f892e49097499481e91fe9093180c29182410ae520e616c93a305011fa624593088fbf0b740ab436186c216a42d58c590b5e2b542d68c330fbe0d9c8f547df8b521f7c62b8575178e13b419f922a8fc312541b484d08fbf16a42d78ad50b564b0c62c43618b5a) (ReplayFast.packedGroup 6 0x522465a47dba13228ca3ecc2450139023e051808e8017002c84f47d78016420a3e7c00b118506ee00581ba8427002c10947cd80163c223e3c00b1e191efe0058df68f77002c93647b9801622aa3dbc00b107106e600581b88f6b002c5e847b1801645423c3c00b0f0d1ebe005933e8f47002c63047a180162b523cec00b1b511e5e00591008f27002c83a478980162322066c00b01991e1600591528f07002ca2f478180162c223bec00b27011dee005885a82cb002c0b2477580164fd23b9c00b1cc51dc6005929a8edb002c9e7476980164f523a9c00b27451d3e005939e8e97002c902474980164ce23a1c00b23e118be005862e8e7f002c684473d80164532395c00b202d092e005824a8e53002c80c409d801602721ebc00b07ad00a600580288e4f0b04220471f8b4a0b6c44646c1852a043235ec4031b751a962d2825f19691a7e15a89648d270ad453c46138cda40da299c1e50a25143e1299291080e413a22ccaab09d22ab222bc5231a89112e5579273134d0ece9a18bd28537002c841942100510a3600590dc841b079428741098a3e17ba04ac00b1c05017600580e52749015e300925880370304084401985360422005c00b0586006a00bc4851f21002e00d800b0d3e005c00c82b701d9006600d805705ae006411c809500164b3c00d805702da1f1a02bc0570f8e109c3a4405b89d2456a02bc69f0e561d4c00d82ad07661d0c3a7820b0e7d006634f87cf00360ab402b805b03c61f1c00c84271c8a0a3400583b3002e03b40c7801b195e025422582d70f8241cc10684430b020172225c5d10dfe198438f82750e7d017600c84271c8a174437f86cb051a0f7400d83b3031e32bc02e805b05ae110c2c285a309ae1e0c85187730eea51dc8be428d87660a321fac60306a50ece15b801a851b1f3c00c801b051a0ab43b485af0ba21bf435a82c10e4e1f1c00d86050b5e109c3b883f301f21cfc9a58410851b0a3400d82ad00361f1c3a182ab8c0a05b417d8162851b1f3c02d805728250066918801b00320b0415682b70e521e043b685af01b2414c3c9424381b2414a08dc3f31b7502ee08b81131945026e09d8f6c80b314ac985401b80361a7c395401b851a1f1c213873d04861f5c00d82ab01761bfc330809b00b2044c08d82a703861e1208dc11b0ee1090e02c80f904860aac1f9873d051a1f1c21380bb0dfe1ab402c809b0226102419d81170d3e017402b8017001603b49fe8dc308da0e8a121c2a70f05026e3d082ab00361e7439e82ab051a1f1c21380bb0dfe198404d877101b2046e8558796817717447fb85ab0fad026e00d805905561e8415390e10f09006e3e3805905560a3439e869f00ba016c213801b20ee11b41ee809b022e3d0c1fa8f488137017402d80571c0e383c706840d0fae138c3ec401b80b20a3421382ab0e7a006402e805b00ae02ec0af8113022e381c00d8455081a3edc3eb87d91c32046a00dc05700b6016405d81170d3e044c6da8def1c163f540af874b195e026c04a801b1c1a11bc2f782431c120ed41d9851f0896443a121c05b00ba015c703801907a21a941218776885b08d41eac4e3221102ee02c874b05561cf434f80190f4232bc02d801701760fd422b811508b23d1c7538f491a2e37bc366846f0bde3cec01880650c3a189c34786a907aa10b42998f44885b026c04a805b003610b41da8f4b0fce155c7a04533a38a16ac27182350a6638ba22cc05b08e23e5476181511cfe00b4310445780b6015c6f284711c190fd602c828d084e1e84155873d003210343eb85ab0ba21bfc37e86ad0cd6046c06c8771054e1e149fd87968237115c360869322060d641fa84088177017402d80571c0e3d0c08a8ebf028e054479b8e7d01763a2c30e86410279016602d805900ae184c6e4801902361a7c00b828d0f8e046474a86cd1dfa00c403286270d520aac22c86bd1e0e0f542718f0a8d7b016c02c83dd1e16138c3e6411b85561e8422c85ab0ba21c1c31e87050c2a016c02c80570c26372434f80191dde046c83b802f0ef63c1a22cc05b00b2015c3098dc90d3e006422c877d1dde1c1c83b863d1e0e046c017862088b31cf402d805900ae184c6e487a105560a3434f8019002e002c08c87c71d2a109c36680ed0fae3bf41538ff70b5a0fcc01887890dfa019433586b50c3a0a1c20886bd05d611623bec73d05560a3434f809500b2005c0058ff71fea1f5c3c48427054e05d4076877501b23a4a309c77d0c251e762d6821d2179184e3d082ab051a1cf43e38427045208743eb86131fed1df615587a10b561744384868704523f8a3bdc0650c4e1aa41ea84e31ca10aae3bd828d8e92006414682bf0e7a1edc16d82ab00321eec34f8caf088a180472591190f690aae00c873d0f6e0a3415f87bb0f420a9c3c08ff50dfa3fe43dc8f830f7d0a3639e80190f6e0a3434f82c700b2111422085c70f6211748fb428d9eae1a7c394801900ba016400b800b0baa0ad43c080ed04a24cd406c865f0cd61ec414680f90f5e10a41fb82aa851b16e402e8059243e0a3239ec05d00b61cf426a85290efa48c415a82bf1eae00643c087a10d3e1ca43df878f84a216d417591ff0e2a1c5c9a386610cde42b4145477d8e7a1dee3e384330f9d1cf639e801900ba016c26a85290ef63f847e984550c361efc21387c68ef7)) (q (ReplayFast.packedGroup 6 0xa4418c478981e624dc2b086010a422f343c48353144615aa3c4c0f30a4212c449b85cb02fa15845e6915f0c021e24a23937f240639f61e5844d12351e26124893701c61e22703c52107b6457c236916706de40348ac49378b960acc21f80f3126e1484071877b004a24747038e5f9cba2fe2703c5a30bb212341fd4daba27e36aa2a0c541241136ae89e80a31f311c7e30182e106164abc7fe45018a460b749cb42eda08e1c2434386ff0cea0b9c6d593d7216903ce72f80f31cfa381c74984270fd6306c1768e5f086a09b472f82ed0c0203cc756871f208e1bfc3718c13135e305429b84850a02079c5924ead90f629041218b249d27247c703c2a701e639f472f8435084e1fac26f8a4309be381c43e4e7d9cfa3a4c2738bb49d2703cc73e8c1296cf2e4c2738b669cfb13b407984df176d397e60380f31c17137c6044c6189da3d6261ac00f20e52d9622a861a945f139c63f492d986641cc963418b83161452125c6030a52150c7fe824b013a0b84756488f81c60272409c51b0a7e15a2407c5ed24991f961ec83e101391e261ed809c8db701740ae40f3855a1e2415387e5111e1e243f282a7102621cc2d490470dfa3fe40798529101e17d2079c0f305da17140e584151d0a13541b583b5224e1e2415387e50db628b23f2c2ed01e61e240e58e850b8a10543f2892d145e13541b583b5224e2d92517c7e5125a0bb4079878903963a142e2841516ca150c1da91268fcb24b43f28a2f05da03cc2e281cb09aa16a41b58e85082a30d41da91271c0e39f261ac2ed01e60acc2e281cb09aa0dac7428415076a449c43b4a2f85da03cc0e584d506d63a142e28415076a28ba3f2c2ed125a03cc3c481cb1d0a14a461a8ffd05ce1f9261ace5f145f449c602493785665132496c2b30f12513240cc05325cd1e2617680f30b8a072c1b3924f1c1628bc97d86530b260bb4071809d0f7601ac1f081e3074635f43c44813a682287a407c2e7101728142768a0c8db713b452940f381e6182e159849f8b961102079c0f3054e22fc17682ad093e0a9c0798a4b05ee24da079c2ad05ee03ca14fc687053d09b611e90ae81e720642d482ed093e10d449b80f31016381c49640f385da127c21a8819126e0ddc82386fd0d6a1bfc35685a905da17140e58415097215441f9826d1db60c2406c84f3049e095c12a8ffb08121b6ca2a803f0c1603cc18f841284db0fcc82386ff0b52204c4078483062e1bd4136926e926f072c517843507ba180407187b10e7a115430d8529207a015c9839455019224da40cc2ed039628bc24f843501c6206461a893180d6027240cc9310b5a24ec40c8316986b2fdc176849f01c60f740e58a2f0e7a171421a8cb1054e16b47fb86fd0d6a3a4c61a90af1a9251ec0f185ed203e012c9f54c3581c6072c3dd8a2f8a860d9426a488f945e13b452d4873947213b45344871913213b4439449f85665022176c5cb093e0bb4276888f085613a42138c6110e216a42e58e07054e3da2447c2a705da13a452f82b305da13a444785a918e9223e2748e07111d2f0e22f809c893f30d417684e909da127c5e1843509d222241538a4f26da381e06c83178ba23fec82886ff094215f418b449f9c0e127c17682a709d2291a24fc49f05d93b6e1f980d90b5a3fdc37f86ad1db5127e7fb86ff0d5a198437e85ad09d20fcc24f8edb01b2215a76dcedb1ff5381e61a843505da13b4703449fa142127c9ff4edb8942102261ac2b305da13a41538a5f186a2d0444785ad04853b0e21380629d7f16642694e938b8a0fc42cc859d27e20a8c1aa80f3082539fe850918321690bb61768c169cfb090c59b42ed855a2dd460d82ed1c89398e1738e449ca3117c226906107560ebc92340d38282034a722d0470e121a1c7fe8e198aaa0c02707c787001538365ca91791735382e0e592f49c13446c6a64e0789d22eea6fbc7b5254934ee1fc87ae978b20ec5de46e1848e1b842b6486d8a7e459241dc0f1121d20860e0852926dd03c65d98df701e220ec5e28b13058221b415b90470dfe19d417785af1456090c6d5927321e2063c41081e5081d28c61d2912690db0b042d7886d04860adc5184bc5963a0b044398e0704b20adc51c820b01b22f145e3827127ba197c09d8d3a907737dc41d8a789c0f0b84123845890772abc16085a910760adc4f74e03876214426fbcb1315462efc5b18def9fea1bfc38486750d0e50f46d4c21b2169369e29d94309077090c41d4d4583ce3e02684cf7321e12ec60f38c5688b318140b6816281e303c45de42b983ca36b2078cb1301e22efc5da8aa305723da417782590b52174437f86fd0cea19ac76d92e085732efc177871b0dfe1bf433a866b287a28ac11192e081e32ef458980f118c22a9422c40f196262ec46848bbf0e361bf47fc86ff0cea2a8c1779097208604ec22a80f105721102684cb13177e1c6c37f86fd0cea19ac2d48b63154650f411193fa995f51cc0ae4aa58b6a0bbc12c85d10dfe1bf433a866b059a088c144445988b22a92630cbd51b4e2f9a5e9c54501391e363c68bd3151d313e0188ea097a71e346278afc97a3151490683c122651e3680082e30f1a2aba0c4c18903e12c260f3933095ab40fc7274aad84760272464c09702dd230e146851891571124830485b9ffe4b1a054c0a900dd20e69e392ca8fcf) (ReplayFast.packedGroup 6 0x1f4e522895b14220d7c53945958b2a1f4c71883851c752c1e09c82c6932b26545ca835f160d321612385af0ba21bf4335845905c24b840e090a3255a063c06a81e31ab21f02462c5a90be90c5e18b820911892ff67e4931704f20c625f1c87116552f261759359244645e258cc0eb000123164628bc900322c645dc8bbf154614b47fe82ef16252f2646284ef00322c669b585d10dfe2af461689b5184a19d41af8b2a918b0c5c10488c491e7197c335902e918b0c5c3c8831711e618042e5817d25e6063c00c88db21462312479c5cb062e05f447982df00320bd451accb11c9523ce30183171fca172c0be8521048e0d4c8b0902d22be0ee6a43891a862f0c5c00c85cb07722f141e184ed09de322461c8ae511e6369c5cb48f395ca0adc532820b05822252370c2eb1f010ee658c8c1b062e1b8458c83b917fa148c11e8b75286214a42b586010a7631921dcce7d05820adc1dc422587e60892370cb19176a0c5c370849e8e4f2a9447946e1857a0c5c2e5844116321b8400c8727179221ce5cd8c8513b62d3c438c1e70f291c9e51a8ae88dc30c5c2e587268773006461d887310e2082c5744317862e0ee41b086e11d5a06ac58c8bd509de32242918be29d5b00642e58bc5163213bc756801915ca2a945a54ead8dc20c5c1dc83610a4606ac5f1c23d0ff208640208eb303c51b8615e8317862e1b84439887117c600644198ae897c700642768aaf106716bc41946e18b520c5c1dc80190b962c645f18bc509de1b825f1cbe31cfa411c38486871d262dd273ec52301c64fdc424871f0efa507a5f1c0190b5227e441f824315050c5e73e8873183600642768be3155e120c2d78317080a4a2273ecb1917fa411c38486871cfa3a4ea18822126b139f658c82c116e92ff600c8ab6877300641dc8e7d1632276c6428ae9169e079c15b8bfc9cfb0ee458c82b700321fc45718463154a369c5834ae395c614ec7fe4bfd8f2a2e6a231caa51691112e5528b3e87730ee44398c1b003213b422543b997fa0ee417080191632411c37f867508c6411c37e866b1ffa14a437f85c31cfa4b840e084d308fe4a24330840524752ff61dc82c100320bd258cc0190b9613b441d43b98032172c1dc8bc492b30064405c5cb10750ee65fe801909da0ee44058a4513f2369c50f480b803239f482386fd0cd600643f88b191ff90ee600c84ed09de16a41dc86e194ca2b9441988948773006482386ff0cea0ee4231ca4513f225641af880a8773006473e82510c06091c2d480e320a2231c22c8163049615b437083b908c62fe273ed0470dfe198441f8e6381b248ea5fec0190b962f145e4c4ed0032411c37e866b05821fc47fe8a3516322a944054b1984564b8251aca83152e27e4176896c934b1e1c269483384a247423e3c54306d61352352cb5309ce2c622c5c4e709c62692217d3e505450fee16e8e1a8533025c126404f811a510a025c04b009e0572082c48b242e0c9c95d41038526078a079c0f309c64b4a079ca3509ce29aa06ec13b28a500660798105179a06cc06e842f09c6290c08180f3020a2f340d9811101ba0fec52580f3179a06d4733848d0bb2168c07185c503964b0c90b8529064e3ff43a782e100325152082c2a701ba10bc271810514de0ab45108e63141d041621780dd09de03cc0828299145510be153842e8207040c749858a8207040c2c5c0dd0b16138c15982a71065162e0828881055210be06e8105148d040e079810505323ab408280f3258617140e5921707920fec2c586a501ba0acc41a40dd87f603cc06e8103179a063c21787eb251d10be0798e7d0207037421784e307f6040c3f58243164d040e06e811107f6041407985cb0532110206ec42f17923a4c079851d2552138c07181030ef61f1c43e8bfd01ba2482777cffd18092f2621784e31d5a040c5e4843510f92f262178ead1791040e27184ef176d037608180dd01a53ab608280f31d5a0a660e582989d5b13bc15988689d2703cc73ece670a3a0fec2e281cb17a2450490b442f885e0fec082936d126f090c595442f885e24dc73e81051d263a6621a88809d27139c0828bba9cfb041460f4e558c0a4022432c7d7089910be08280f304120acc4538827055a215c176886487f703cc08283fb1caa10bc73e842709de138c5ee8a33054a2da47318b169cfb03cc0828e55085e0fec73e84e7084e0a9c51a4e7d854e29aa217c42f09de138c72a80f3020a0fec2138bb6885f3954079842f020a0fec73e84e7084e2eea73ecc95113603642d4905316a5395608280f307f624dc5e4c4e3181124de0828c0c885f10bc215810501e60fec49b84e309de2f2249bcc6b0b8f139c5dd43fb8b8e168c24581cb2586485c742858b06d60fec49b851d0a95381e0da81a5005124de0719233255206d401447cd88aa3a62305d19927ce12ca14cc48b0b8a485c26983650a95092629287cc80330a6400c410581e6148449b81051a9209241ee805701c61dec3058427086a0ab411787970f131fac012860126fe0f2c3c4847d1cba057c511d0bd16e11e260b7847c8c17092472a809c8ac30b6c8b14313862611f2082c5cb01e605f449b86011f5603cc9e280f30a4224dc3008105288e172c0be856122be153c1e28e7c820b03cc49b85610f1206d430582ad0b46038c2e38e07020a1e1489593910523))) (q (q (ReplayFast.packedGroup 6 0x24dc4fe4ad99066291a56bc89101c6037454181bd03660b6c14080df0f720cec06a8ad7084e037256bc019042a4dac2e886ff0d5a250a541c59b04c2098c3a1931a928710241f98bf292170e6c83048f99872137c61e48b591c6250c45a890b1fb223e2498c3630745237e45f80dd123a006446b84350fc6036440447e9836a1fa2448c215124921ce00c8ae509be2baa424c251151120de44c883f05d621823c0ca73106a293c508850713f9150e49284e9123d092e1df854a842b092c3c088490a86085443982dd0a46006411e81ab11221fe42b6829f03ca14a496f85d10dfe1c2433a86e30d0e20dc56b88df09be4cc464848df969e494c5cd478181ba150c10a824b003208f40d587f9199a0e840f14543849603743c083d90a8648da3c0c24b042a21cc16e852301ba038c11e81ab12621fda1cec3670f010856125887305ba148c06e80190b9608f41ce88df010a08521cec23d0a4608240d78f2b1cae2b646668849073a078a46fc24b10e60374136823d05ba148c00c85cb11be21242b6852916d62b640c78837150629bc26f8a68972f287c26f8a2096d7092c11e88df0ada038c5cb4a838032382c54186690e1217442d785ab15c12a0e850926515052b66a228ccd0421237e06e83d9111d224616e80871121020e0db8083043103ce10480f290e70374125826d123920de56c8ffc8fef2f3c0f1478b8f161fda3c4c4df1241112e2d588de853f038c439424b853e20dc290824b01ba038c22583dd086a180402b8d4926fe482c11783cb084e41843c4877a90e706cc3b9444b853e20dc29080dd01c61dec0128e5e853f092c14f883701ba2dac2258ad70032162c26f89e119222e8c4388b5688970f7416b9061048e51ec6d0856c853f20dc22580dd07ba21cc300824b00322b6414f90471ffa3e4c37f87090a52115433a86870ada11f4117815f060e265426f83f4853f092c00c90471ffa1c24294829f271d21ce830824708aa503422c444b849621cc225824b1c152e7e1d0856c90e700644394b6b8496302426f8c0695b300643f884df0f1520de06e824b123a18041ee883706a6148402b8435241608bc071877b048e109c3c448379252247441b80dd07ba006448082a111ad20de15b883695af006457484df15dd21ce56c84df15ad1e7e7ec8b448b1721cc57441c58a42168c0e2424b81ba00641258435084e2b2c3cf82b70b1617445b4c6fd0cd62b04583886716cf22145fb8e4f165d219e5508b83162238f44334b0795821ec65bf82e3165d162e00c80dd0b16092c3cf82b707ba109c56580e30ba21ec437f87090ada19d4343822f15563e4c180845516e207543ce4aab8fde2aac15082e714f52aae4598a908f3f00642c5824b15561e7a3d8c6010a52150c30d84550f611e7e00c80dd086a2562125c019049603740718c1117f2411c37f86750f3e3ff47c9852908aa1e743f281d50ad91e7e608879f0fdd2b0e1fb9375256125662e582c68497162c06e80e31822092c4ac479d89aa49043ce4aab848e0aaa4eec05d05011e7e3cf88b3152927561b1805c92b3091c07187e50ad91e76226858f1d7d05a604b816905f61e722c5c58b01ba006446b891d07ba2404150892891672bfc1af8b788b170adc41b92f3031e162a41bc01911ae16bc07b891f12464cf445f458b8032235c85188be862f170c41b40dd862e03742c58bb709c62eea2c5c31701ba13bc2738c1e81e314dca1840dd9166162c06e80190b96038c49e80f09167243c2c5c0dd01c6162c459893d8a4206cc3b993c30b3606f248ac2d90a461fe40d5823d199a08640f182bd0081237e2d685af1585162e273831712410fd660e8ab913622ddc4388b2681e7148c11e8fa31e5606bc6d5821881bb0c5c00c85cb01ba0fd42c58bc5155606bc07986a5045e08e446f84e317be2dac5f3908b256d237e18b8aab0b5e2f645eb8b6917922f72352c2dd0a4a1a922c5c3f50b16172c0be89588b170fd406e858b0c023eac4ac458b92220fd606e8317003213b427784e707ea31ec5758c8d0b461494a25859318d624f472a8b9f1b4e32521fac0dd062e172c1fa858b02fa22ce27384ed062e304a2c5c6011f5624e21fac58b07e91a9610c808710bd162e2e5817d062e31821fac0dd0a460c5c00c85cb12723e8c11e8f2b035e395c10c8ccd227e078c1fa8b0681e7244c271891481bb22cc00c85cb10760c5c06e8a4501e628cc4a889ef140a079c24288710a42096450b91650a5219e41778a3881bb22cc46f89dd16ce0c5c55585af0d4a03744ea92ad080a138c944848517bd037618b8aab0b5e05b416b8c7909c6162c06e8bde98f32f5c06e89a296cf277400c85cb116605f441d46a58d4a138c58b4aab80322a9c2718aaa93bb22cc48749d597ae268c58b887116d122ce45984e7062e290a459c4e709de237c18b88b3190216bc4ea86a513ba32344388b9f02da0b5c06e49d59902172c642817d09ce13b418b89d518f22d1c4388b669903139c18b80191571237e5d9831711be318427384ef062e31ac483c5cb02f9237e273831714ba22ce18b84e70032237c64085af2146174437f8709116623d44838e3b8cea1a1c8914c818fc60b04139493989ce13b449c4b978a8602724ebcc8115ca275c5a58871172d037682985d101aa1bfc0ab867501b938c62e890352879) (ReplayFast.packedGroup 6 0xa9c2e592f309164c6c0dc8487088248cc2f685df25e616942e18bfd00e64f1c18b832b064e39042124317a5d240b49ca834b050201342ce938d0db651344089241224d06e603681b325e60a9c06381b91596173c5b48487062e01cc03a807100ee024c3e28451049a115408787ef1dc50c5e245931b068a06cc91985ed15060a0418b805c890f183c49241b983664bcc0dc92fd0132152a231d2990f8901b615382bd056e01b2182cab717da03e443d406d80da121c23185cb1be60a865658601018e173437f87090cea1a1c5b48aab0ce214a41508ee30ada1154117847d02be0c1454842a185421222231c4270b9620ec06383490b162b042d48463287e2aea2c5c2f5018e16bc2e686ff0cea162c373848905d63e9a373caa51649162e17a80c70b162c1c7d3448991662642243c0c70b96121c21f85cb088a031c1b383758b862fe460883f715861b9c22a845b0a521d9200ac09302ea0052036c2bd054e01b41ba82b7018e4dac2e687090d0e275c2448a9d12e62a2457c86c3846242d2244c0c70b9a1bf433584890d862a945ac46c38b9a1c2434386fd0d3609647498b0c8d37120c948849f88061842244c8a7175631247278b5e86eb0adc036936b018e173c37f86750b86172c24f88b513ae12241fb884306ce2f14a1f8af119360dd45ac449fa6d6031c2e786ff0cea27446388adb18ea0d7c5a0448998b62e2c5698b3b10e2272a1c6c427126501b6153806c8237176c8e083f70f5d01b615e811b093e10ac24f85c300da172c5e282b7018e1c9c244871b0dfe1c243658687071a118c8fd8a87126e25c2231c7f115c50e3606384890e361c2434387050d361bfc33a846311b20cfc44893dd108604ec1aa9097071a1b0c5854891954a2ce2231c0c70fe23e3c2314489818e162c2448af5067e48b2244c0c70b5e173437f870911b21a1c4f18489174d1c9e06385d30dfe1b2c44893dd0276227c39388e123f62372393c675212e1c9c47b88d98d9647ea44fc6cb0b1647ec4a3489191b223bc55285af0b1652144a3449f857a127a373c5db05b646ec2d2859f092a1e8c140883901a61d2224fc06d2899046e24f806d854e0adc37382db0b4a031c2e5811b00da048c21a86072649046e063889f023622443f789711f1e25da448c0c715961734384868711222bd454389379536242e11b90b491232b2c2e686ff0dc622445508a7717622a5a448cacb0a5d046e56580c702361fbc2e686fd0cd622447c789bb130e141c4124891933e26344158e4f1381046e56580c702361734384868709122c2c4318b810a0e2e9a244c23706024d649d9411b9596031c2e686ff0dfa3fe4485848911222e0c241811b1621242e063852f8b9a1c1430a852f261523c61738f8e913f1b9c21385c306ce4bec0f882f5018e172c30388f118222b3444f8fa10fe20bac1778891161523c616d85a50bb64c9246fc32b0745227e4e18c4d03ce2cd2448c5af0b9a1bfc371888989064c6410d943a8dcf0adc30746c3a6b2155ca184645818e4a42307c0c711ae248c48093731251182636183a289131fc4706448791b62dcc47884118b5e173c37f86fd0cea19ac70b4317839241940c642d382da1f0406192c6842b2d4c26f8b4a81bb4e148bc40d7a8724ac2063c0dd05a610d400c80dd05a6035c063842713e220f455880d9282e29ea06bc019018e08542718ab901c6006406e80c701ae122c0d98a8303724c6c919833b0bda0a0406a8acb0ba21bfc356840907e62ac2169c019018e2ad206bc019042a13a455b80c785a6031c10a84e9062e16bc52d8c6521461f8c2e8803b080a035c37f92890cea1224243860f0c121914328819b167e04f4a29431781ba10d4169821509d2031c43d8215018e13a44198a4085a7085406384e9182a13a415b8b75183606a62969430818f0b4c06e81a9018e28fc104891d0fd216bc2e887e321461bfc06a818f0cea48cc2f6870d0276302c4d6945316450b4e06e81a90412122c07181b315064c6c91982b70bda0a0406a86e703732a0c0d992330bda0a042ef87e90916168c18b81c91bed06a610a84e31812031e06e84350372037406388df035208242d78215106603dc43f888521461744296818f0dfe50c430d92f90cea22cc22a890a8373037406388df0352109c3f482090b5e038c52285d10dfe1bf433a86b5147a254c4168a3b01f20fcc208845526ea1dec07685ed0e1a281c09d825905a506a606e8435018e08542718a43106621f2063c0c701ba06cc0718a8305b60a0406f81bd0f721d0c19d80d503520adc0dc81c9062e1b9e2d785d10dfe1ab419d85af042a102407b83f316de2fc49a68bf68373085406e84270b5e174437f86ad09c610241f98bee818f038c06e8a8303660af410a84e312421fa491985ed050203a406380c30dce23bc5528928835306a43748743037108565a780dd086a0852112cc8909be325210acb4f044a24dc10a80dd112200642e590271802170c1b3884388ba2b0a112c937042a00645b58ac71086227c44a8889044a20d2563cb6b042a24dc56c801913fa2b9476d8ac695b32dac10a8ad896d7085449b82b717922dac4404bc9842a006455e4b6b842a172c7fa86fd0cd62fcc5bd8e4f204924de10a893718192d3e10a8c0c95af05049ee4937842a2b5c00c936b042a220410a801915b2)) (q (ReplayFast.packedGroup 6 0x24040bcc1790b5e002406381970b9a1bfc38286750dc6185419e895900da0fd421681a90896122489393dd074a04ec8f98f6d16ad12264e6805918b1112e3cf89d2885b05e40cb80c7067a256403683f5085a03c45528b52885b2d7c43889e687eb06cc16d85af0b9a1c2434386ff0cea149492983f503522cba1facda716bd0cf606385af032e173437f867502f2256403683f5085a0cf438286d70b5e2242216c99b17560d7c58643f58366097219ecba30f163e3a0cbc1790a42256400ac1b32786164c2cd8561002a20ea0bcc1790b5e031c4ac806d067a173437f8675032e26545cd433d801205e44ac806d0b5e031c2e686ff0d9647ec4058427018e16bc2e686ff0cea0a841fa80f118210a862448b7e82f325640368179067a065e60d80f1182505e619e8009018e25640368959068216bc94891a9290a120c7fa870506c207d42058179047a148c15093f9177e14dc6a7417982f2308c0d48c1e82f33fd438286150dae16bc0788c2d007e14ac7f3855b098605e40cb8a8486833fd437e85af06810cf619e842d00da2e4c06385af0b9a1bf47fc8b9b0a6e1fc48d9442d818e16bc2e686ff0cc2218499a8a1e867b0cf403685af018e10b4a428b62885b16bc21682a185421732216cb7b20f62dda19ec0c706790d06128869a867b16bc50c885d01b2421457f4317884e2472150c70503560b6411e87f90a464fe46668529173e078a004c2a100122aea150c00917e200244ac806d16f221fc063844b0b9a1bf43358e4f165109766e385250962166c41d425b900e22f2004c5cb0882256412d860f00da002455e842d1571096e004825b156a0f74150425b8b960c5a004c0091232031c3078ff50dfe1c1430a800912b201b412d867506ee097437487c517de01644d4425d84d63fd438286150dae1bfc2d780c717da1b8c8d4848325220d045f98bef00b23f9c29591f302f2130ca0e8197832e195434b425b92b2002448c825b0a4206cc42193c3068e1664231877284b700245f680c70b5e3fd437e8b1f04b21a6a004c60f12b201b43c1881110120fcc7fa86ff0d5a031c00481b304b6093c54191b90e69096e16d83f3050206f406a80df08120cec39687b8801321f41358ff50dfe16bc0638485237236ec12e825b10a23fd438286150b5e031c8d49291067a0d04004885700b22072004c1f50012065a408c8091fea1bfc2d7889f0e6a214c408889290a70fcc2418dbb10a5227e1f985af1fea1bfc2428dbb1099204629081b3150620ea3c1c95900da183c7fa86fd0cd6393c3c1889f11e91e0e307895906ee031c16d889f0f0606cc459824f04ba096c4084783818e183c03688a71fea1bf4335878290230a0406a83f301f23fd4383863d0dfe1ab42d78409023a00cc40848b39fea1bf4174c66b05d1229e1f98ff50dfe16bc241929106821bd4203825d04b6204244fc5af1fea1c1436b8891818e14e2174c2e9206d210e290900e8c1f172c220860f152120ee0de87728c1f183c41d8b77018e41ec5bd483ba812256441d81b30a424f0c2c989010ac316942b0483ba8120f741bb8b6f10ba03e45ba80c7259a4a448d4803f0b9a1c1c31e810d1e621884203811c8dd3371c37481ba8a73121429c941090231734383863d0dfa1ad407c8413023a0c7c8c747c5937a3f645984783912630dc7278b4681070b6404147698c0241c239dc5ad1d711c9e2c48ed48db70ddc36d45b7812e16da373c0251cb91ae62dd86b88db70e2ca3141538142054a2dbc0990f05005e2db80168c1f01b44ac458b948e28644f881a9149501b615e806c86730ce42c784d686eb07240c642179f8a38b41be8fbe837307cc10b411ba24e4904421406d856e06e408d842700da170c1b392fb06ea07cc3fc4375854e031c1ba8486837301b41538acb0372046c0d582d9018e172c21f85cd04da1bfc37e86e31ff2121c2c5828101ca183c039801f004201c403b80990f8a11448db87688c1f01b4153826d090e162c30781ab05b20a0406f80e504121b6c37380290e4e0e641b28aad03c51c9e0f280c725f613542c7852920be50e42268c0516e219c48ff87f126622b42373c02703e51b6e0d582d904da0a9c243858b05021e8c307818d00ba0d8c26b84d50b1e446c19c460f83560b6414081c90e76076402e836307ae0e8a2c5c1ab05b2169413082631daa09e43a2858b0ca60d8c1cc8029010e01522c5c2790b3616740d581d523d2021c3db83630672446c22d43278e7a055a0dcc06d0236172c0dc831784da10fa0dcc06d023608240d582d903720a04028835106520d8c19580d5018e0a9c56585cb0b9e1bfc356833b087e0e6c1cf831709aa078c294822f1c5e250a18bc1ab05b20a041538487018e3acc0ea947f23d2179470e814d08fa114c22a8c0516e23b8c3f9876505d62a242968a8683730a9c24382d90b4a3b5413c874503724624294859b0b22093c2ce80c71596173c37e866b0726194c96a81c10e160f2c2268c0516e219c481790c4823701b410482d903560c5c1a482a70b96169424384410b86162c14080e501be046c3e287a3064e00a40e492fb26de0dac2a5458b83560b642d2859b1daa09e43a283270ea6021c02a81e123d10c9e1b48e090fc10c5e291823d0fee010410c41b98b36164426984d103aa334c04391e880db0af415b806d0366) (q (ReplayFast.packedGroup 6 0x210c3f8833f128d25668ec8fa0928f1e2c3ee87f11df24b7c8014505808e35ec93f806e8937126c28248c38a8e002417a88c28f37002404c879a9287088c7cf493d867e247a46fc8df05de0bac57f48df94f60b9c5484689874a1a22461c7dd11851416146850500ea14523f0c7e11659216642c8c02809f11dc02748598f723bba3e2c2630f8913264508859112e22a46a288288497132412588de926f462412647ff980213a45fd44fd813200242a584fc8c9738b47aa8f1f0c963b623fec00918051e6e2a5879a8f6700841b487b28ff7479460b44fd81c601dc03a82f50ff61f7427e479b80ea0bd43fd87670f361ffc3fe87dd23011f865be8abf136e3f64613419fa0d241743f08c7283333b5c6dc83871da5000e0cc8003033d218e7e084a11ef5214643188511f760e147e148639f8a218c7e547b996e22c841738c048a173b3410d8ec68a0b151c28585050f7124ce6ac813502b9246624c8e608673125419c46999e361a6478c48f791ee3042484c8f7160d23be6088ab50f870bac3e1476f91de1dba483c009181d23de30d87dc91eb16d42fa8e4d0e2d23be54982ef14fa2c02470cbdd17d2137c5ea48dd871e1a742e648d99c5a3f2c1c08fc48117022c10848c380c638fa45ac6070d4d209628d8825116714fc02b48a7969a321c5cc8c8b26ee31f244fc009193a325c5d091ff15d9225619f8c18912311e43534225844a416243ec4dd114921c62ec84990f9a4e22431c3791f7d21461bf837b1f79183e428860e90ab2bdc07c8c4690a70024493485189de13b444a458b83da162a421c78b09c21fc20c5d21122ea062a412d3d90926399429f914a90233d342ac8f52900f322c2968c828fc314c46344225844a138c2748c7e8f9b2f4c26a43c1878214623e2cfff0e191ee624c8515030215323dac1e70a6e19e23d9c7b50b861b5406b87e08f4f32548be8c888f3f4b7c2e847838b86135421283cb21e90b3e1678b5e8ef7004c2cd85910b3a3534212872f0e191dce4ec84eb13c9111e2238b4c8c5b441436a442d9fd210b472444c3a0c6116208dc2810b22046c8c9428f8c861eb431684c3051e04543ad8ec88e9b3ad439ac119022e3a8a32ac6551bb11b562ec84930da91cb62ec85c30926108426b46e58a3615ca36acfdf1a7600a2316c62d022a000476781f91d9518b67388f1103f23c4a0cecf5d1c6e045c7944037806e07f469f862d03391a5e6f88dd88cab3cc41c38f288c1f229427588968b2b405495c8518875b2f4c89983ad0139162e1f483bf0f260264461455b800e144a28ac5130a2a01dc14640e9804a004c074452f8a4e110a261c02f005a0002244c5950e99121e0e892ba885b0e047f544118d8e11f21a0c33f07e6419a028c0512556009407442a18bb6386a078c6d50b9d01b639e8c32802f49743e6928a801300240368aba801303c4004842b00da235c15080f100da002406385cb15222acc373801706822af44b3823726322b0200bcab30bb6168c29282dd08ea46f456585cf0e0a1b5c5588abd0ef60824551801715710a86150806d156d0a8600480f1085603c40368009156216b4a428435154506a60c7856681e32ad4036c06d018e2de42088b2881370bbc7ad406d80120af40d488bf0352121c03680c7210e063c0d4809b25e603c20d4c00901360a840d4858b0b960d0621a817c83530a84004809b00da031c21a8907068210b40d489b90b5e14ba216cbe313690d062d785cf0dfe198481c9087031e094438486870cea149416e9253041210148dc8b26867b3ffc3d942a1854201b460681a918210a8651f809b018e421c0c792f30b5e173c37f866120721bf46048485080a4a0204dc09b117e031c1a0891e8137026c520809b0542002421a85af290a28aa04dc2a10b5e031c2e786ff0cc240e406a8341001216bc03680c70b9e1bfc33a833d2126026c592433d80da2c9443889ae8543301c0638341147d01b64808009057a2dcc00480c70b5e173437f806d067a19d4150433d8cea424c09d8b7f212e2bfa036c5af0b9e035437f86612072286200ac5db21d1002600a8abb002a235c004895900da0054063935d0dfa3fe419e8abd14f62ae49bb8ac0867b2a740bc8aa080130cf400485cb085a109c0be442d802a00244ac833d085a01b406384890dca1c048fe8ab88913259c55b8a7b1566079c5189142885b169423a83f585ea32c21b0c0d91bad0cf600a8ab482f34c6410f8f8e802b00540bc8922802b0d84036833d02f2005406385af0b9a1bf47fc8c25183a3e0c6144361818e16bc0bc85cd0dfe198419e8a452072005400486fd1ff219d49818bff27ba046c09d85c31eda2d6c5ac8f8316a100560bc892307ea0d84290801486c300240bc80c70b5e173437f867506c20fd4036842d098612245a48f6d02764f74629448980da1222261cc650913031c2d785cd0e121a1c37f86750d9626cc60e8b29224645f2216c17912120fd40368179173a1e9c49e80c70b5e173437f86cb172a120477c86bd16150fd61b080c70b5e05e42e687090d0e1bfc33a8661148a094413783f5085a448c225d33510a910b699a882487eb291499a886286c30cf400483610a46031c2d781790b9a1c2434386ff0cea25640d5925316510cf60bc8b78832f28c45ed417992b201b40bc819701e324840788928832f) (ReplayFast.packedGroup 6 0x1a9c237829b006e01741b184d50a8a1d2a010c2bf092600dc15b802100d607641cf83a10732182426a858f0a52216494c87cc8043081c06f80e504fa09e413f85d9006e0af415f82b70b4a00840e4838d0802037c07285d90b4a0e8c0658343087e110c2368477009e01cc14d8c0305ea1ee43ff84208197169436a84272375008615f820701be039413e827904fe176401b82b7057a16940f1872d045e10fc065835106560cb41c98027004221c42d384d502d6028c29481591ffe0a6c22a83690c362c1c19940cb840e0afc15e85a5006e09e4396843f04fe032c0f182b707460d8c168810700ba479c238876085a30d541a182f9045e09f413c827f092606340f291b52026056409d83050a52162c210841717ea2df418086810cfe19d47fc82d116c21cec2fa44179596105a182c4d30b4e162c2108417088e0c142a98c47193e22945d4947d15ed0c1643183051e41111e7bb8e291e3a313c7a944178ba21bfc33a8416884338b47aa8f79189e3c7a20bc2d1204910061a884cd06590e361b191970e8e0172065c2b703c628ec06580b106c61d1c1c6805c87f33f2c2ab8fae840f081c0ec81e104fe0af415f82b7218203f463382f503da20341e1c0511edd0e360e4932a840f0af41c682bf040e0adc13e827f0bb200dc2d28bc1072e10fc221851f147607048038287924e2b2c40685d10dfa19ac17a89291202235c2a18aa51f3a0a1c7168959022e20721c6c2790926176401b85a50b86167c1fb838c86d330bc55f922716f90cce2e886fd0e1219ac3438ffd0602219a103c2bf056e09fc01b837700a20bd44068fcb1ef241047164107892617642009011098e1462028c543124d00de15f82b700a2230c4da836905b60afc0288063057a0adc1358107008207840ef81d9040e2f140ae816b05ea01bc02388431ef23efc7d78f8d1d1a05dc19f8036840f17642d2827901ca037c4fb8bc500de0d24049809705f20a34421885108420dca083c34906d20b6c4da8333056e0afc0288bc50bb2018c15e85a50786147c22182f50912081c22084231122041a1e1c36905b626d419982b7057e01445e28063057a16941e1827707f20bd44218217222e081a1fcc5d90932278c1fc844108ee32bc6a643f989321764210942c87872f1403182f51086085c10383bb0ded0cce15f8bc5069209e415f805100c60af415b85a505ea210c10b8207222e0ccc518436986920afc5e282bf00a20adc17a8063101a24f47df42079c5a3efc1c38fca8313147ca3f411b87761ce2028c9b5057a0afc028804103be076410382db03120da40ae815b050205ac2c8859b00de004c08d92ba86d3010c037809323121e8c9b7844083130b6c020818902ba0a043a2816b17a640f2103c05103be0adc15f82bd03c207644298041040e03f616c80fc840f17642d289d70b3a164432992710df22f1417a880d127a250c7c5418984f2275a083c697030501461a4805105b626d415e82bf056e06240d583c305020bd45e2826306d200243ee8895040e085c2208fbf1da6388c4e6811506d60e2c083900b1e490da616d82810b22165c2d2851f17a20da423d880107d10da616d82810b2e1d14244844111220da40ae80870f6d0f0e0c48051136a0af415f82b70b4a09e407283c300120bd45e284fd0fba32e43d182170882278c1dd8df70392152c9b743c384f20b6c15e82bf0b4a1764249851f178a110c4f1419989260724811418980a20b6c4da82bf056e16941fc80090f421ebc15b83f900120af415f85a505ea2f143ee8851040e11040cc84230b86105c32a83c30312111a3d7c051056e0fe400482bd057e169413c80e501be0bd45e2879b0fba32e410b8441082e1eba3d0c2f50fba32e429743f980a20b6c15e82bf056e16945e283f90e8a0bd43d089bb03a209dc4e849bb85b60a0437b8591077648323d0c4930bb20af415f82b70b4a278c244859d0b22098413b844106d21e8402a808126560dac1b48493200e465c3df919e8def0b6c37b808d2016057237bc6f700a9162e46f8b0687f30afc02882bd1376110406f80e504f209fc24985d9056e16942e1859f07f2296c0e4805d0126162a52dc1e301964dba4ddc279057e2f1424985d9057a16944f147ad97322b9c1758c8a8e9b07240f146438f5a0454321451983da14620c4ccb903121dcc0f3874c80a30afc02889268cab195408a8e2c840f183c4dd8fbe8287045c71140518692014415b82bf178a26d415e85a5101a110452d859d04c2098c13b82b705ea203410b836906d6170c00484930286081c12687551559081e04980a300aa1e820a1c21706d20dac2e182b70012124c0f191970e8e1e8402a8143200e081c0418e6e8287050c8cf4a5b85ea085c00484930bb2108251dca3b03c5133624981c9200e13343b885189477032c26a4051856e20342d282bf057a0adc5e28009092609e40288a318bb2110421082f9042d278e24484210881275e2d289d18e5a11024e6ced31c4604647a74807900e321a42ac8551149270e57980f9188526f645088a50a5a22a24ddc33f112d1d3678781151c251a5e3a686971b891cd671687351ea926d615f82bd088926566f48f531e7a4edc7a84919a36250b42b4421792e2085a0c5d1750316009c48c497192e2388c1c18fba92e30e241bd8e24928f22542738d4e9087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe437f804f1eb6305c24081ef08062cac6dd8abc809f307c2e787090d0e2ddc180823712de2a944c24037857e300a010c2b7057e00840048c2f056e0afc0108037010213f4027800900a216742c8859b04c2098c393805d0ca6116c96a91890e160f2c2268c0280bb0d8c1b28029010e0282028c051057e2b2415b8021010213f402781ab05b2024407e80090fba0a0407480e50f461ff4613808306ea01743eb80db07562ab41078085013903f60048c1881d30adc01b82bf0042020427e804f03560b6414087a306c60d941cc805d039206340f1823b0c5d036e226845308be0534050caad23d1024615f82b70042241a041c1e51d664cdc7c04051809e0b640d58021006e0afc15b85c306ce4bec048828100a213f4041409186ce170c15e80a080a300dc02781ab06ce0af4074805103aa076485b804906a22f041d140518b860af426b859921ae1e0a027c2b70042002401b82bf057a00ec02782f50f361f74065808101b6014415b82bf057a077c5648cb904f6063c00485a5087e14bc04885290bea1c5438b871d0d9619d4337868701be03f41d1833b0952469c2bd8af3206e310a07ec27704f616941b184c70e9248741ef40df80122e9454f899d06be2c3a048c27b03a2076c0ef827f056e002415e82bf09aa0d8c1b28749064e1cf49e381410d2e024462f40db81020adc15f802100121f7402781df05ea32e413d81d1036209fc01b82bd06ce3a1426a9189084e181c0ba835107460efc8248e0502b9035e15b800901a70afc493404f856e0afc010803b001200dc15e82f50f361f74040804f039207540ec80d300a2035c21f82db0502098c085859d1972169429780db08b60e8c8c4870b28721134892938c81b70d941c9873d139a1084250809110aa3c0a06bc0090fba0bd465c82db0f36169413c80e501be1e8c02e8343087e0d8c12584d10b1e14bc1d187710a4e17bc23c846f0842111c2268c5f0ab2154c7d840d385b60af42e1836701060a04050c59d04c6035c22d4083857a169413c80e501be1ecc02e404f856e0afc01080cb01020b6c00487dd0f3600ec01b82bd009e0a0404180d501ca037c3d181e3073a017c1cf839900a22b2426a852920ca17d40c680a100ba0e9419c40cb801227a45b08c9f175a2bec9d6879881431c5438b86e30c764d844e1811c81070b6c14087a320ca24dc0c689d509a901464de805081030adc15f802110a501462648ac91151013e15b903d0ca646241b1824d0ea601a40f1403b8012201c3d68c8713b22b9c6458b99244a47fa010c05100420b6c3a2803b03560a042c8851f17a20afc15e85d9009e10fc44888010139013e01b803b056e147c15f85d9084e22d201dc5a50076068c13b802100a20b6c3a281b10daa07440ed81df0926176401b82b7057e0af421f810d0e1a02042948545009e1cf426b815d0b4e42041d18d7d1ffe0a6c22a890905ea192c04188831856024640880a10331020e2e88ffd0dfa19ac4338b671581020602882db057e0af42d2803b034609dc010874503621b5408681d103b600dc15b84d51d220d8c3a480d30f72300c17a87ff1f9e0fe4600403b80a20b6c0108281006e00ec0ec83990ca500ee010805105b61d14140826304c216441278037092613ec25c8377056e0afc15e826b01021d4c18e8363214a135c906852903aa401c041810b087e0c9c39e87c5027605741d8829b011a115448482f50076111c210873b0122220c61580a19022156420e40919ffa3fdc19986ff0ab219d4167408385b60a043a9831d04c6164427d837704d6102c213808307360ca43e288390f7e2b0c22a80910142032a048c2f511ee00ee4ca86990a16044c05b93e90c6a18e431890c301b60d7401d8f74810743443bd40818042014416d8745050200dc15f82bd01221514040843f0e7a020c0ae408180a20b6c010828104c20afc15e8037012207b42a285290b22124c15b84b908160d9c21384d703aa02041cd804d1072032e06587ef051e060a065cc0f1ffa3042040c055074602041f540918e8a116c1b2839300aa020e040809c80a3014428f81ab00420b6414082630b3a0adc17a85d9057e0af42d280830a52032c21f810b1122110c07e81d503b2062473d9487101a02440838c5f102e1cd4408855903333a7c71441079ffa24a207ec051057e0af406581ab00420b6414080830a5200dc15b86530732078c117880d0123024449340cb862e00da041c0510a3e00dc0d5802105b20a042c88bd104c609843aa849309a642940ea802901060272048cacb0665014615f82b705ea203402881d101f9014615b82bf057a00dc0658317101a01440e081d9200e133c14380910fea0e8a028c2bf006e032c15b82f5092601441cf83a1073218242c783c31cf607b401183b880a30afc15e803700420c5c15b81e32026043402840cb856e0bd415f80cb03a2203407ed1af0785032e01b82bf057a124c97b843f0e8e0adc01080cb0a2617942f6828108b642943a9839307320e5c02a8c5d08fa115440689271f2624a2065c037057e0af424992f7056e008480384d50732078c809810d101a014617a80510c95013e2d28363098e03443a4402184fe09e410380210a3e1d540cc805d009e075407e80850759013e10382bf057a169413c80e504fe00840cc851f0c5a10fc3aa80df0bb2) (ReplayFast.packedGroup 6 0x157c1e78bc320c1081e0d5800902da181416b86ff0cc2041c160844b1b462cba0dec6750fa619d4330903901aa055c09d8b2b212e452464d81e713cd06ce5228da31495022e0d581b305ae022a0d9c5210b46458c2c993c28357022c75481aa8363000c45f41ab924a2f34083892911ae248c1788f8e83470214043804f97a6013a0ccc1290ac906362f7815d02ce181a02cc9b916fe308c02c8c2883132bfc4be90e3261505d63009440827b1814a204107979a031a07ec51b116503d60f6861681d302148ee40e58f0a002a06fc5211a91036e79f8f05022e37fa001c2a70005035e37d8e4e81a714140f140cb8d6e104a049c09300dd02fe44a83b2816700046d281151cd1024620e8eab1bce0454778408b979a0022038c75b1d6d01762e281cb0829013e28a8075051a380c014403b8902131201bc3cb19a1005657284e315c1000e01b80150366000c9e18593179a1e440278914806f0adc15f8003002a06cc5e680090fba4f0c2cd847f0a424aa43c882f503e200dc4a588fb11ca22dc12c89450f6a24fa01bc1b3107606f414f807112b21d9a00ac2b7002a000c01d82bf0fba002428d85d90ac2203200ac03b056e0bd400182bf011600dc2918015019624d201bc08b057e30bc15f808b157e000c15b82f5007602fc15f808b0b4a0b6c048805d057a034c12c80d702be00dc059845508ba40cc07c8bf481672ccc7db83dd08822f141a4912f248202cc10b89f702b9035e12c85b5060619cc3bc86830cde38f414580f50d7d034e04582bf1659032e6588560817f022c0694091811600ec00182bd057e169442285b501220b6c59988a10a761322048c2bd057e205c045c0030076180415b80090bb24324001803b056e002428d85d90ac20174412808b11ce23f449d88b91282494484c86ff1c761c22045c00300760adc004851b0bb2158446b82b7000600ec004851b0bb2158455288ec810708bc957405d856e0afc5be803b00060adc00485d90a361584486800300760adc00485d90a36158446982b7000600ec15e80090bb2146c2b0805d100a48d42838db70276240c9ee890480bb1584474403b856e0afc48382b711de000c01d87f903ca0afc15b805d18ee2d0c56e8b8f0b6a3fcc33b867b0cde1c749fd8081845647fa02ec00300761fe40f282b700ba02045a2879515bd020615b800300761fe40f2805d1ffa411c384868704420c0202ecb91160a2a542d48e3080a3451433b403b856e23bc15f8c0f056e014496f85d10dfe1c2433a868700ba2dcc0408c6f168a274c01d8ade81030adc96f85d116e61c24343830104423ff202ed2df0ba21c243438b8d060208c44e7405180064f647329007045a2a0201dd12321310086905876880070af415f82b7000606cc0108009007632644528ba915ee327c5ae8051193a47fc38a871d0cea1a1c4a4835f05b6441c4f2405196ba2bdc2da848b041227941af86770cf619bc38e8e4f27f62a2c4108c46809f06cc2d282d90a4a1ba490a944b068e16642c693ef011500ee15b82bf0042000c0d9805100760974065403b856e000c0d982bf00420174028825d00121f74027803b1eb61c7434382350601017600182b7057e008400487dd0412032c02789b7046e0c0434086750fc1014601080d6809f00245d28a9f01be14b42da8e7680770024576889f13be0bac9124021a25a000e15b82bf0042013c0048c9d0fba000c64c8c93190e2ea457b8c9f16ba12142d891b31f021c5433a8dbb1eda0fc41658c5e80070adc15f804f00121f7417a8021193a151c00182251f9d000e01082b7009e002415f8c9d05ea1f742a382bd007606ac7bd81f504d601740018051001222745768b55113e1c5438b86750cde31b47b68e4f027630fc9ee8c02800700243ee88a7190631f491e8b4d15ce000c38a84850ca219d46dd8db70c8202fc09e405d857e0adc5d08b9900a313747e7403b80121f7464e803b0196014402e808113be323c0f38aed191e16d4370408196aa262c2988f5b09ba0fbc985405197422e6454f899d161e14c47ad84dd1baa096438a87190cea185495a82cc809f008415b82bf009e06ac0288c21185e1f7428f82d9185616c47ad87150e3a19d43438081165a494c55f40818d962e642408081217d0146027851f05b206ac15f8021056e4b7c02882250b9e1bfc37e87090d9619d4343809101b6020c59792531581020e5cd80830902127c85f40db96be2eac9298af881232e8c5ab925315dd014601092df009e0adc048805109c614c446f867080a30adc010804f25be02443c58051014314d433840918a3e0b640d582b701222dec06d84df0142174206dc0db05ce0bac54440db8a7a19c2050c7090d0e1bfc33a8b4b24a62b92048cb53154a2baa027c2bf00420adc0278c2f0fba3084615805d8b623d6c29887150e321c7430a868700ba13745a689d912162e6202ec6cb0aba017424090bf010208dc4c586bd12e9020654f86bd161d01764ec930b1731013e15f8021056e4b7c02782250b9e1bfc37e87090d9619d4343805d01222c1c04040918f4e279c5af8bab22462be2040c081090207bc201861101060c0411b89771b762632041cb1104b22a82040cb9b2592276a02ecba313c232543c592c8809f237c813804e80a301444398aa5042901462748e451725013e96f85cf0dfa)) (q (ReplayFast.packedGroup 6 0x1274276880b09d20b0411c845905c24dac16b816d084e1e042e886ff0cc219d40d588571512082c598416981e603dc0b680e5018e13b416b85cb093a05a41408b330a3609e438f90ce82d3127407b80e509da05a42748a4709d2090455e4169886a202a07bc0e5018e038c07980f703664fdc0b48796836703942748c0c81ef039406384df09da038c07b8603048e06cc37287e5051d03de07284e914be13a407b927315b50a3e4d18aa724e628ca120c4e924e61f8c06c8826842b030499141aba15638aca0340e581ca30440d580e505821c6c37f8661156a4c0c81c41ab947e039607980e504720aaa0c4c5c3084a166492140e581ca03cc147824081cb03cc2e5829b08aa06241228215089206ac072418981e611647ee818885371dac83082fb08b20b04122844101ca1e4c3ba428f848a039410a876b03560f5c4554241855603ca042c2c10bb2148c120860305ae05b423a85851d4a027411f808527d506260c48a4a851b3f142608f8c84f306cc470426384a61a6a079c49d000603ca12ed17d1e461b22079c0b9031e22fc13188bf0172063c12e84e9051a03cc8518abc81e7137c063827901e6308a146c25d117e02e42a184df018e063c85181b31571098e85188da81e7180413180f31cca14fc24981cf27990a1e12988488503146c935427d835202e212ec0b9031e159c45f419583ca0a0205cc195000624a405c825d003222fc49185a90a1e23b205cc25d003202e445f890122b622c428f89290e361bf47fc85a911da094c8d5827d080a1842140c52928a109f68d682e7057109ee0f2938a84bb247412e80170a86000c05c88d7120222fc2d785cf0dfa1c243358687125209449ac8277843a40ba12ec27704b909e627684df0012146c13c80fd101509e60018b7714862ae45db826d00ae03dc2948193109509de27680b900121e2407e890e84bb097449442638a36477a12ec0b90012146c30088df0ce214a43ab8003117e40144584015803200520d9c51b10d902e605c891c832b005c48f40b9855a06cc00b8543017106464a680f912a902e6160801704c6097448f8003117e159c0c8819511ae248c2d782510906173c71992910dfe1b8c37a80b90646183435083a70a5a24a212ec017123e098c0d8915b0006097446b85af0b9e38cc37f870507a619d430a82d5053a0794476943d1251098e0d9892484bb0b04404800325be173437f8661117e4cd446b41b9848a1d0404e41b38c0a005c12381b3018e146c6a4856b0a7e06e20e9c5cb11c213b451741b98b9624e45e241b3848e06cc2078e5904da0b0402081b927ee078c29f8eb283670b0400180171252247c2d481b303a508b62dc8538803f004400f42258c0a0c4a10bc003288902568f3829a803f007c04a41b98372103c66682471cb243040f141b98582005c48f92df0b9a1bfc00181b9149636bc4dc41b9800606e496f81d387a622b471988be8373000c0d9d005117d06ae3b58e51013906268ad89b88303472c35540f387ba204a072c1b30429005e00b82090117022c00b85c525e6122c0d58bcd01ca4be40e592c309ae46241ca932a81cb2f3404580170b8a4bcc0d581cb25f24b0c0828e8523120d2c126881881c31dc443240178356005c07092ef03a6041c07240e1802e06ac08380e1179a03966068c0b18222dcc4788b2281c3005c070834701e64f0c5e693df0b3616345fc85a30dce1d4407240e18b96005c116844480b3021c0704017802e4854079801705ba14940c08189179a151c001834703724dc4a2481c50f0a1b9c1db839b07260e7c23787f7079a2ab200bc107000606ac5e68181002e1fac0dc85d30e0a185437f86e3042e016412e853122f6087c71741b9886a06262e58189045a11020c4c181179a03cc0d58003020e005c29284b7031240b421593e71ffe1f7c23c939107f5062616e85250dce470489382a1085611e40c484b509221e1404381b8831337348b8815c802f005c6008b71180a2ffc4788b20802f4a9c2e986fd1ff21c1430a86ff0dc60fdc215801716560894523401780b2062412e801726ee2de20c0cbcd01e606ac2e5852102fa4f0c97780df07ba18041a28347092208bc2b4937f079606047db9375084e057c3f58a2284c3045477b425d93622c9c52182ed16ed065e246851d0a2e150430b40f3832e041c0d580f30fd6173c37e8ff9120224a4492892126ee23b20cbc0f3179a065a079c25d179a03ca12ec1ab0006041c5e6822d04ba03ac4808923124a248429583d5046e151c1e98eec832f247449189251242065c48d425d923a14842d180030356246c16f8174849700343dd422d8566022a10bcc2d1656085c112c2431101085e5228a4312b6121482a91d2828b051421741b39ffe30d40d9421582da0b5c49641c58b4612c42c985ee837b04bc49941b382da0b4c42d41ab855a022e0d98ab5036606ac5e6800905ae18140b6808b020e2af45608da3157506ce0de810703662f340d580090bb607142d785cf0dfa3fe42d78c0d1816304432c9178837b2fe40d9c5a3036614940de80090d5e081e8318cb0837b3c9c0d9c1ab179a00240b686050116041c0d98c0105ae30146d18bfe8367041c001808b0b5e17345e681ab00120b5c302816d0dfe06f40d9876b0cea198481c80d50f82055c09d8207280e0b8422c822f0146) (ReplayFast.packedGroup 6 0x40c404541bb800628fc00781f502ca021455a8c07035b26ac04541a18782428a0c2c1e70a5a0b3433c867b0aea1c748bc41658586303a007c00f135a0b0c60782ad010a0612007c00f135a05940cf86ff16e6303c48e82dd1646304417385f902be03dc1ae419f8ba6303a0b2c165181d06161e68c0682cb006455a8b23154a3042007c00f1359016638a815f01ed003e5fc8443181a003c605805918120ad455a8c11123a1b9c3a88165176606ec60384dd030a1b5c11641858b6a1c643e1917882cb0ddc02c800f0a8e067c15a8003123a302c55a8a3f0dce304460483e50b6a094424284e502ca0614603844708aa44bc19f8688830b0ddc0018525242a06bc352885f0862011c9f38de121a21a5c43c4165981213941bb82cf02ca149490a81af10be011c216416589ca301c1a08bea80b316f400780591d66125c8534059801e0ad4001891d00b24dd40b2859d291209a42268185074d059648e82b5001e01649ba87510b7a16840d08165035a383a0b2c91d056a003c02c8751041216f400185db0b42302c6038c0d156a28fc60884830b6a09440b2859f07e21bd438a930f16e505969ba8599092a1e1c22680870e420e9a02cc16500b206860d092a080b31d442de85a100b2125419b814100521f3c043820f155a50e41e381d509a9016616e85db0b3e002c2248087035a3f2483e8c33041e01646f041658ea2000c0b286e704d105962cd85bd002206840c292fb09a60b7c8c48aad08d2078c1b3843100dd003e15a8003123a0b742ed85a10a3e3c9c3a8844b0b7a124c5e8845b08aa003c2898517180e303455a8c110a521cbc19a85b50be6167c38c81650c2a008c0d0829d0e1e13ac39f8bb308724c8a007c51f00060b742ed81eb02ca002c0d6800e82cb09a40679213018a0594965400f85ba003c04382690432167c39f844902b1116e3a8891d08de2ab40b4444b80062474225845b02d211be0d681a101c905a628f82dd04321c3c043816888b71d44001822f08b60fc46038c0d156a28fc6088c090b6a0944298848109ba1bca22dc44d075e2ab2225c455088f301c6068ab5147e304460485b504a2120426e90bb0e2a1b2c37a84031df1110e4d6891d1c86176c5fc442f831e041a212c2372525108609b8172832f065c733441d845e079419442cb8b460b2a1afc5b506bd103e666855a854f0ef404e429f881e0d4a01dc2a7053e00ea207c39b25dd0ca6291910c807700ec0018329146e4b5c93e8a7102fa000c4664329881e0ca4001841709c2290220bc0031455103e0e88003082e4bbc2074417856a4ba40e6440f948628ac2728a46854f00ec20b429f800610cc51f40db853e299a01dc0031496000c2e582a703a200ec0838019058e036c53184ed146610d452e40db8006041c5cb80190382137c4fc85a91fea1bf4335841c807716a400182a703aa07640e881c10b9e1c1436b840f05660a4c14b83291bf229145e680db143e00ec2948531144a146c2b586011439036e00185a90b9e1c1436b8df9148a2f3406d8831007614a429888350a3615ac300882e81b7000c2d485cf0e0a1b5c6fc8a450e121a1c06d93bb084200ec29485311422146c2b58601141510865e68a408653000c52140db82be0ca406d8f15189e38b2207c5a90b9e1bf433581c1081e27ec51093fb141d103e0048bcd0b52173c37e866b0382103c50f89f9083b4fec506440f801207042d485cf0e0a1b5c37e8ff9179a103c28d803b0a5215ac3008a3e881f16a4207803b0a62291a207ca1f13f23e0c53242a783a20ab420e8085002e103a038c643054e01c220ec2c3082f000c524440f8586000c53382ad0803000c0428a4087f7172c00c8085058d0fe68828bd287df03341e5847c87d746bc9e143dfa07642aa1ecc48b0b7a121a1eac3c1210d0f4e0f386dd21550f360d78016878b0b9c26f91ad044e19c21e1c01920090d7e1af82ef1ced0f060c780168513124c7329015216503762da80dd05110ee60639318876b27bc0c989648127003404943b39472428458e43ad8b9e1c6c2d58bdc8757172450b43a7876a0f143ce40b7816e03ea1cecdcb12e90dd61ba80770a4218041a98569072b0f143dd438d834a002a1bac38d0a420dd41cd8e66871b14841ba8e67091a1d8a1bad24722c24aca1b9c3090c250da60ae815901863df21b1c08500110ade1ec82b686bb000c51f427b8af609ec6d64351a35e43da073c52125524bbc02380e68667064c19943478326442a1a2c7e706d90d0e0c982530da50ce6664840d194d0cce00189fe865f0e0c27a432d87160dfc712432b81f23c5a194cf1505fe045c7104323a70645ca18bc37306e2025c54c4313877e1532182c6c709b50b7e1e58d6685b7006433842d9875e113216ac7d502e214c413942d385ba389a168c3bf19a10b3e8c2832f06e20cc422642cb8bb2147472a42bf83f63e6a15ecb3d26ca12ba15cc51f076200dc07242b78a361e5c2b442a780021d6c0fe8ec48543124c5e9809d0782136a0e3c265038d0a7e53884dd14d90a6e375930a851f1ac42044281947e064c4d64279893a353a120c5ed0a25071e0d081c684172f4c26941b3a0aa29120b4c1eb01c904262ec810881ef198433a81aa806f00dc288408580060212072d3750129021607280c701c603cc07b8169010a03cc07b816901ca))) (q (q (ReplayFast.packedGroup 6 0xf3415683a72586005c294818f07660cb49bc87050c2a0dd21d9cb6d134e0ecc4df930a874f006419e8bbb074e0eb21dbc0190ba50e9e37f87050cc218541a9837580322c7457e897b046e4c2c125852925862c5a1a9c3c121410d2e1e09378867b0ad40be802112210ce6083929686670b5c7d4432d80321c6a191ce3d175d0c7633a8d08853716e4298829a863317ec21e851b24b50c3e2de851d17a20b3a178c5bd020a12ca14dc2eb05350b1e2e786ff0e0a196c30a820d9fde0834985429185de0612144c4770645098685f86c91ff20bc47ad424b8a62138c95e4205999605fe6c8837d1b1904fe00c80db027e30820b2c82901b2257209fc0d90359048e359840882173e2407988c681bf000c16340b789c6171a059c33312e90186214800e80af14fc144404d8042003a022c56307c60f740b2806f008a00446fa402180c2037c1ee805725e6122c7f283930042163c0e784d680430084026806107ba037c300847d08be4a643dd4061809a14848af8375089a117c94c86010f7611b41a94057809a008410285210c0211f422f937e809b092c1e5813f0a420f2c02693c30872092c0858061086208141db807d02460d2c18e80b7016610a42e5832d00ae008424e8551000637340bf826109e21b64347884f070636fc6e190791b65098625f8357074e3a9c6da811710d505fe5d783831b6a12fc618410b856a0c3a030c24b079610e40108429205a048c085806101aa178482d81571255048e8168442821702cc19680570672018612583cb08721484026807d00c102de0598521009a01f421c83cb085210c4196824b0042168c091813f016e042c34b817f089621aa085d02d0852042c2e0829082ff1a5c443413f8a420a7a059c5210796092c14f80b2816f10e4218824b00063732059c32d079610a4300852104962464660804d00fa10e4030c5a30696000c15a85d5218d013621c83cb085210c4125902d009a0ad4085404d88720f2c2d185930b36092c2c68319009a123c9ca848b08522cf425684910b9610c419680570042111c0308001016602dc6e18db3081a30c425f85091b6902de24e855102fd02ce6de8eb11d3a313c75d4061840a008402b832d08620f2c2148491091610e4256824b167a163424793950b46164c2cd83190056013422385cb093a018405980b71bda044c6e940b782320982059c49d040a008402b824b065a10c41e585cb085212442458439095a2cf424793950b46164c2cd858d063200ac026844700c2154405b8119070604fc05940b7893a0814010805704960cb421883cb0b9610a4248848b087212b459e848f272a168c2c9859b0b1a0c64015804d088e018405b84bf067a044c2848de4867b14246e440b78496163400184390b46164c2cd8319205a122c2188021067a09ca030c88710d6018405b844b86ae222a05bcdb11bda37f487d81f503f607c470a40618aa21c0c22580b700c205fc77b40b782fe3d82030c40d00c2187431286330d8a02dc2788283038607347a1444b9cea39cc2068e68888f1a5c4438e47088e3d9c7998c4f1f0d111e223840d1ec6313c7c244479df63bac7824443885238d221cc5210c0212dc7f2843903b615ac1ed82050a9d10e602b8601004211f21e5c24b079510c61608437040a0acc3fe43cb82fa246a03ec07d09610cb612585210b46077c25892ef0b26166c2c680470631092e02b860100420f7423e4057840a1484300824b00ae037c1e5854f25e6122c0e792ed065a0264235424b8c0214842368569079615cc0ed824b10bd0cb69a290db0e510086300852108ee15cc0ed8020844b074408240218a42168c3008021278610dc23b84710b2615cc11280ad02de00849e185930c0214849608429086611dc23885730b460894218822f24c614a49778ff125e62cf42cc814b089e0cb455985bb180a09a45b8432d85ea2ebc3b7832c88630ad401041c58b624afa010c02102ce005c49340218a4218040108315038a02b40b7814b27861664238844f0623005c60140218042180418683111469008697980df040a14840be802102dd08163008bcd0b4622341ba820486670ccc573442d892614ca1f8cf8916310e9e75184bf1d290a3640a85f105190da66ac836886cf01041b4432d91b20cb47e183831c510d063228a44866f10cc00742cf891612bc8a0869081e316ac07884c4837f009c00981be81b74da406d429fa3ea48cc348805321990a0617382da84d30bac95f422d88464ae20b2d0c108ea356207aca6101e9048686a90d321bd010e060804302420592097c12f27c106ee12888f3207106b60d6945d112d06b626f887c82cb000c07640e7a16200e2045ccff19fa17ba007c08b156a000c51f800f02ca2dcc0738c0703ea0a0460882312525039e0018a3f01162ad400781f501ce06b460740e7801e05945b9808b156a08b40dd8237181a08bc2fd826927864bbc14f848f01ce0d2a134c00f02ca2dcc0458ab5045a06ec11b8c0d0a4208bc2fd856b0a52000c51f818f10963042116c16516e60b8c59141bb800628fc0b28b7301162ad40078f2d0602063c3408bcd0cea302c7ec8b22833f16e41758531257d022e0458019033d022e0018a3f0116067e15a8c0e8117003c0fa85cb0115059600781f502ca172c0018a3f03760064045c19f1646456c37f8c070cc2) (ReplayFast.packedGroup 6 0x2eec4d081930a362ee49c98b128483065412089a080b30b9c02c93768483064c212805d056a2a8a119c2b500b9065602e82b50bda01742ef8fb91776147c0be8aa3177e2ee45b18483089505f6161805d977a017400180c702fa2ed41b183b70dfe1b2c0ca8a450a0e47e20cacbbd00ba05f45df8bb506c6031c5dc83b70b521bf434d8253162505f65de805d001e05f424e80c707aa0cf20bec0211776000c5228447147101765de817d10160ab45de817d00ba202c1db87090d0e2ed45dd8019000606541198a39142e0eac52c8ee325923e74180852908aa25440af822f20da012c5164233977e2ef40be8bb500ba2eec40583b70dfe016c0ca86750cc200641498233131e09cc8d682810356124c0f2852904810a4e4058b6305ba00641db86ff0cea198458981ab8bf2057c0d54195977a05f402e880b0032000c5dd8bb50526245c45e88ff11d603c48d68281032a244a13ec01904f90a4e5de817d00ba2ed45dd8003115e016c45e427b80824f840ae405d82fa2f1402e890e84e7000c5da8bbd12a2269c4d18233078a263a02ecbbd02fa003c13983b70dfa3fe437f80190006146c5da805d10d2059c4d082dd055e2efc5da8b130cea1984365827b03562d8a13dc507142e0eac13d84a283570b9c0d54273876e1bfc00c8003176a36bc515417d977a1274001829305060b6c1398bbb02fa0cf445e4273876e1c1430a86ff0cb600641398017031e083415d42db85260a0c24e833d177a000c1e6895085770ab450b4293977a000c14986ff0cc22a8c00b818f24ca28aa149cbbd1fea2a8a0dac1b5002d058e0b18e110fb109e624c8a4684ef13fc522425ba4ca428453d419787d6065a12bc3b726b9095617582510d0e186413b8300849716c429884dd09021b5c10e84c481e314c426e848101e20874125410183b20bc2070d12324c901f60e582b30192515201ec07d076e1bfc3308017031e428401e848b0b4617141378b21049e176c2cf83fd1fa100f601e85c51cce072c1c99216807b01f41db86ff0cc2005c0c7826f04aa095c13a8377093a171400c825b0396077c90b8393072e00f42038fd6807b040471b803d01c1040601780e10c423f6a070c3210d1501f6007807d00060b8424585c500320a4c26985290ce2292a03ec0031496082400b848b0b46171451e80e10a3a52041a883b100fa1d3c1c640e1876e008400b8a3d117e291c38286150032291497592d1079e115408086e7091612bc03e81a501c1040637385e508fa096c080844d03a20aea139c1ff002d08ce4bd800316362ed458e83c3140907fe0c782730cba09e40f2823303fd09e600c818f04e61bb430b852904661572139c6630e0209cc137425b8916490493a405d8a16096c300801904f2176402e83ad0dfe198433a8417032602e44d0823d08ea0b743bf83290b0a07947528b132156452406a813b064d09e612d827905b6000c51c832d0dfe1b8c33a8a45055a4fb450b8951145a0ecc50242db84f2142c12d819327da268213cc019075a1bfc38286d717722efc365801923f209e400c85371bf208a416d450b800628ac00c80d92099096e00c8003031e143c12d850b0dfe0eb212dc50f031e0064001825b0a2a0eb437f8517260a254228bd15b0fb514562ec8475047a13666b881d128e1096e28781110006096c0c7801900060eb437f84d91455143e0c7805d0006142c37f83b68a171b2c982845a8a13513c6104507867e28aa282c46d001d140e0c991cd24c90a3e1f9828e89fb00845fd44f194ae272c8ad8c5489bf0ab404244db89d2159a266c0031479132e8a28682899310dc007441988324c7a263c1f903fa3daa0fdc4c703f607f46ab44c79a4e07e469444c18bc617ac18d8712896f4c8c075422d82520e5c211822d004a38e425ac5a1088109fe366827f21cd08b61cb822c806b37ec30f86290069042e7c48019021512ce2be86ba89330a1c24c44b1a22e02ac54c43cb8b6a3a1a02cc05926910ae61e09264809f147c0a083cb004e013c15c404b85ba05a402580e4895b13a423c449f99f633cc2ab8d0085e701d403b809905e5126e82f84d4893309bc5234497884e003a0c0c18124cd12568e58ef8892342ac81c8960891f200c06c88ba890f4f1c86b90d1186a055223dc4dd09c22eea23cc003148d005600a84e908f221ca00ac47b002a03e461b447b89be138c00a847981f223e2237c1ad0006036406d41ad835a226c815889288d73bd46f581151d5d11a62fd85232489117e4b6808512e9116e52280c723ad042616e8108885f0d4400b42738aee00642e740578b5e198c3809265085e173a022c8230a461684022847505ba1274434833f069232f4020908c808b148c2fe826b05860ad411e84570ae610a424e834910d20cfc07585a103060bd47df8ed309c2116c6bb827300ae011222dc3bf197a25c4a1684cb06890bc624582f088974c3c12885b50e2a198437a84052071111e27d80c702f1110e93d8346863314fc18c43b989f60ee221ec267188103a616e80e8887316b4a42401f8046007a0d1c51f034506660cc844488630ddc4a340e1a3ce03821e5c4930935062e28d818a87671fcc17381e722d611549e5813b0a0611421d3c65b0c2e07947f7437585ce09ea19cc5af25260bac0c78338867b2a8c5da82b5177a006419e8bbb04d6)) (q (ReplayFast.packedGroup 6 0x1eec006801d01c651649b880ef011502a601b85850b0217ac2d280a9015a072c159816f26e20274059c36b09ad02a601b81cb249e02cc00785e3015211f2059c0b1016602641f440b38b0a16040668304815300dc0e585850b02436201bc145015202dc01b85a30bd6178c2d085e90b4a0c2c18a8d831a4608e4156819503aa078416080b31aa2332c44182850232344404580c1278e12da0bec5a10a8e32746cf40b7801e05142d185a11d8610ac21381e103aa00dc2d088831996016406f85810b1217ac2f185e905ee0a8c05b808b0232348c211907728f102de2d185a10b4a0d3c05f8d8c806f051401b8c1f016e095c382861502fa07546a8822f0456447a0bec0370b46318c01b85a318fe16a42d28a630856224c1218b46816f0514054c5a30b42125c0314037828a00dc24b80b6806f16140a281af0bd2156c01b81d51aa239ec0be4037828a16142f481af09f6102c01b8cd11b2e144418983c90e62364419283a91b223664a0e8a8506ee51e46c68047024e02a20d7c145018e151c6cf822f035e307461183b9183d06be0d785370a5630b20d7cc250a6230a20a2c1e10289056e2138058828b075404d824702b6051438981af1aa2161c3dd85b70496459c14a82291b0506be0ea85a102b6051461081af044a32b401882410f76092e36383c91c3d09062058d430b7e0e0c5f283951a8d0896123809b0b42056c6108713097e089414a8423045235e211dccbf0792333a112c1d50b121604123809b0e260bdc15141af832a076c69284bf097a34bc69a83c90f7506560ed8d3282b7091c04d81d50e2600646a8815b0ac605f61158d9e82b7387c24b8d9919960164a3c8d55070e36320a7c38b1b15051611e85a30b4216940718759283234ca04dc42b001d017665280bb1951006e11e851f05e60acc02e801b03aa16242c085eb0b4a0a8c06093230476051200dc2f30b4616042c485a10e7a026c0ea82a30036109c0318d830452354202ec2b3047a147c17985850bd601740b5873d0136156c101815b03aa05162c08589054605143df80c8813716045e8405d847a147c17985850b0217ac0ae88010406156c0e582a080b3000c0be805915fa09cc4348a2b01b201640a7805d03161a4a02cc05900ba053c00781af05ce10a45d7843710d20ad404d8bb5044a2eec0a785b31456094c0ca80d907e60c2485583df0cda1c5432f81e5206e45e43088dad15510896007805d086e21a40a78429175e16cc1738a2b0bfa06540418193044a08f44b2823381b2062a112c00f00ba10dc434814f08522ebc2d98a2b04a617f40ca856b0a5217d41848714835f0174007843700ba0ad44348a2b04a61e34547800f00ba10a41b98bae80b301645db418b84a209c43308080829f28ac119805d001e0b0c21482c5175e21a4557933504a2197c3358292813701742de800f08520654919822523e9020e73f808322fd02063368715010240ba02cc05d0586016404d8bc7032a01742ed8bcb24360b7448b409b8466016455789a7179601640018a3916da017404d8bb5009a10dc5dd842910d208dc5d7878d15aa2c7204dc05d24ce197c264866b085221a43c683231639016604d80590006097204dc0590136000c502409b80b2053c0ca818b009a2eec04d87150e3a000c33a868712a209040d7925305ba22f20c5c2ef04b201640a785b100ba2ed4125818b175e000c264895110d2115c07c852905164e148d9424b890216c45dd809b0e2a36ec20182608317018402e405980ba01640c584c910d20aec1778e3d0cda186433a871d21e2089c8d9418b829e268402c88eb03162eec298828309722c5416e819500ba16842fe81092436151c161878d1b0d062e02e85a105862c5428088ea80b30174349814f00b22eec0c5805d0b620ad41618457151e1e3429493492366057c38a88d505ba03da0c5c69f00b901660a7824b12f625940c5898f115e065402e80590665062e0a7824b12f61544173833d08f6062a02cc05d0bc20164158898e849714c42a884b9032a01742d0824b121e0b7408485ef0a8e361c15a805d05861e32125c05d0bfa244402e85ff0bfa179c58a8b6300b314c42d88058831714c48d9868504961c620a7c26f03162eec0a7805d067a38041298692851b08dc96e426f8006053c12ec23313dd062e0a7805d00060ad44f7818b04a629e20c5c05d056a000c0fa804d176a0ed44f784810b62062c137414f829e0abc5da8481000616c402e82c3142e499c128818b8cca197c30886cf08060d1a0a7c2af176a000c02e82eb099221a40a791ff0e2a1c5c330866f24ce003c21483231409053e0a7800300ba0abc5da82db177617ec17585b1032a14a425e856b045e0c0434086830cc219bc93393fb1409053e001805d055e2ed416d8bbb0bf60bf4240828303ea0654281825d0a5214dc2b58a45029e14a425c82f503160754146425d855e2ed4240850300060bac2d891ff257e097438a81f70cea50f450242db89ba0a6a157c5b1009a2eec29882af046e09a2157c04d17760abc30c871d013605f457e42af80ba09040be827310d20abc15dc061175d0abe128828305271e3481b427389920172120c05d00060b0c50b4195882e05f45b18bbf0bda17942ef8195176a386c02e92c1177614745dc89a1046e49e419e4195977e05f45b181950482) (q (ReplayFast.packedGroup 6 0x168423b80af024a111205dc5a108ee4072057c5a1015e11cc23b83ed08760eec39840b38b421114220846d0e6102362d08129119d014e0298d8280eb00340f1403f81ce32ec01f8caa80a7003410f8d70803b16142c085a10bd201d4029801d0bba074426b808d184202a41df8cd100ea07442c0858500a6007426b85a1011a30842a380a98b7e1e92046c07503a216042c28053003a135c2ee800d011a031c2a3946b1aa1023e1bb8348811b16142f482d10a2101d603a85a1011e168c813407580ea0e5c046409d99f212fc678408f80ea0e5c0e885850b02135c6a8822b0626367a046c5850b024c3203ac059019a01d400684d880eb01d41dd80590b060e2404681d1195a08b404782b3058208a417c8cb6811f01642d185a10b4a183c222847700ba1b3413f80eb018603a41f4407580b2168c2c185a1197636340468075045a0b04687860f088a045c23b8d1e811b168c2c285810b42018c0e884d280eb01642d185830b4236340e8822d1a1e01d43078289022e347a03acd41056608a417c8d74803b168c729401b814a0272006c00d0036016400e8075011a023c05483c90402078465d86c7016902a60ea808f011a006c2d185850b02168426b80630ac602cc046801b0b46168404780630ac601d402c837f03c23312047c075015102360f080750b0a17a4046808f0a22332c03a800d0036405465f80590b460d2405d408f80ea031c665408d80ea006c2d185a1069202fc65d40758b46006c1a4808d00be0164047811100ea046c077838b016a362a03ac01b001a023480a85e30bd208f448c8e6500e903be6cc81211b1901d603a801b00b200342d185a1136e26bc4d984391351023600d807b80b2168c03cc34900be03240bf40758036016400685a30b0a16042d281f500ea06fc0ee928d039e4aec1b880cc80eb07d400d800d00ea01e40f0807b21de004c077808d194103be00d800d00f643bc009839100b203bc1c4808d19d103be0468ce281cf00cc0188d2c80f7078400d805900f64d9c066c205019302ec3268cbe81770dec1c18cba80f733a46728383194101e60f080bb00ea01e40fa801b00b201ec6628d8f0706366205dc07500f207d400d80591ab201ec233408f8036003425a407b8146006c00685a120e6023c00990f30882006c00685e30b422f8203cc01b0b46339c03c834919c501e600d8059070a33a203ac1f5003601642d1807900ea01ec1a481e1016a053c65d40b587120e1466240b380b2168c6c7838528d101ee00d80590b4616142c085a1016601ec6c48389197e075c26b843080eb01e403a8d910167007436340758036016400685a30bd616846cc83491b1a0e1c05f8ccb00ea02e203cc01b00b201e41c1837d00f6363203cc079015102c602c85a31b3202b61bc946e80f3006c02c85a306f60dfc03c80978692362a03cc01b00b20dec1aa8079001a168c2c285810bd616842d280b100f632ec69681d7087604bc23b84d71a82057425f907e80f7006ca334075837a110200ec58708c5006e00d807501c607546a882231ac1006e00685a30b42169401b801b03aa0784056809700f603ac0858cf119da328c08b801d0d8208a467a407b806e006c0f080ad012e07541bb800d0b42169403d8ca90166032465280bb0186053421f93e7194202d465d80e7198902ce0f081d500f632b400d8037015a025c00685850b0217ac2f185a10b4a50bc0ac922f0166028c652843f016a11f406682df013903362d185a10b4a444465f84bf18422fbc00c83fb01f22b8205accad0b4616142c085a1072e0f740668cbe80f700dc00d81e1015a025c0ed81d5001a17ac2d280ef1a2a345c0a2807b2646056401180b4819b135c25f8015184102d611180cd1a3101ee00685a1087e1694917803106ee178c061814d27ce335c68f8e8b09421a3430f8d210c5202d4114807b08fa34740fa80b107ba0c2c12641458bd633b40ab81150192340a077c037003602b400685eb022e04640778157019233aa077c037003602b408b81db03aa0ddc00685a50166341401891210c3e18a407780c3029a03b466a801100f607d43de81ed1a1503be68385eb0b4a4c8c0ac80230446342c066c20303d902ce2f585a50192085204bc00d0bd6178c2f485a51a46332c05981191a22022c0648096815b078405681951a463bac66540ad8b42220c0ea85a30b0a16042f48019018e1c4c1238245035a0fe42694097818212da00dc0ad006e178c2d0831501be33746f0801b006e075466e85850b02025c26b83650e79025e2d08097184207540f081db06ee033423b814501de05bc65684bf097a08ec66787bb0a9903be69284bf097a34bc0778d3482df3a5c31386a907a105166a584bf097a363c6cd80ef8792153a066c377032a332c0be80310aa21f9404f8d98812f00dc0ea85a1062a037c0af822f00320edc6a887090d0e08a411583071ffa2dfa00dc73d012e093417b801a816f04446658ddb19d1025e04b82b68137161c16c4037886a003a006c00d016e00dc2c285810846135a006c0b70136003401b85890616515205bc09b039600da059c11701530784665409b83aa00dc2c28581016606e4006405d81360e2402e409b88d632ec08c8cf6801b003404d8712803b168c2d085a51a22042c675400d815200dc2f585e30bd216940e587c70566) (ReplayFast.packedGroup 6 0x34a3d4005800e008c00d8559000a51c200ec21d1aa5006e016801b007200740118005043a352c68b805300ba00bc015813119e10176032861d0c66087c69e87330b421694523871305060a5468381171b0a1eac44180fb0b5a02f482840538582027c015c5a30b4a00ac017803319e235046be80ec805b008c002802d061a087410f8d3c805b003400281e3000a168c0298d51005a07d409b871304fe0064a2b8cf0805b00140298d510072007409b85a50e260064a2b8cf101d6054466d802d0c563a2a029c21d004501260988ca2807f0fec64440398046001410e8cac803b168c1bb801d28c2006c00e8cc5070a332a00ec01b007200746c580b51b3100e636d800500e9008e00d800d1ade32cc011838b1ae1008e00d800d1ade32cc0028d3900b200e401180d50262078c2d088830b4a20b400685a30b0a063c6b881ad00324bb45658ffa8047006c0068d6f196600fc0068ce10046187c314919a807f003400d8d6f1966001469c803f006e016201fc00d19e600e42d185a10b4a014c00680230c46193c30e8641007e343400681611a36052496d8d12807f0124006803f285d00e6011861f0c52003401c8cf30232045468d8d0d007f1bbc01f4053821635c2024c00d0c9200fe1148d648073044400685a30b4a48bc01f8ce1007215c46b4403f82221694075800d264205440608d1b022e3432011c00d0b46169407f8d6900460194033802f022233cc91785708047003407f8d69003b168c0474007800a006c0068d4b043a35ba002c005003600342d185a10b4a001c6b78d9901b6007403c8023032607dc6438d5f046e33341568b988047003400d8005000e36640e88d6f0bd617a402e8211199a040c10f8d7e800f00fc00281d1000e07d480381f50b461684074805300c6008c01b85a30b4216940d6846f19de022402480ed1a2a030408b8d04804700742d285a30b42036c0c98c870ab2008c1598297027e025c0d64023803a16842d185a501b6064c643855900c607340118037001a168c2d085a508de4c846794053801a35c469981f71ac1001e0e8800d000a17ac2f48053055a3334003405383a2003401f80050b4617ac2d085e90b4a01fc666810305660a5c029801d00ba04fc0d68219012e15640468ba919de34ac17f8de302a2345204bc00d19e634346f18151022e346a046ce970c4e1aa41c5886e80ff003400285eb0bd20744003c211000e01762d185a1003a415a003c00d0b0a17a46b88221000e367a01fc1d1000a332c00e85a10b460034659801b198a156464385a50bd617a4655935304223334081821f196d00160028ccb001a006c01f805d000a12e42f585e91b3208846cf84cf1b2251e404681d100fd00fe02e8005007e133c066403f8036025c0e4805d000a12e42d185a51b224a1ca3c808d0ebe34cc01880650c3a1a3c8e28d97007e086c6b04097800a332a046d4790746016203fc2191a661c8c01880651b2e34dc837405d800a00346b8400583a2017400680051966006c6b7838b00b212e46948e970c4a1b14046405d801a0014659801b1ade0e2c02c84b90bd617a42a98d73099e35ac1d181d11a523a5c018861f227618a46b6872319c2086401f80e900fd00fe2868736800b12e400d803f000a15542ac8d9b099e006c6c7838300b20e8c03c8031224244ec30f8d950c521c8c69f8ce6800b00fc25c801b00ba0ddc11081d1011a12e436c867d0d1e189c0329121000a01e469a8d5d099e34ba046c4f709e61694007843507f501e60e88d3080bb168c02c80b50716025a01fc01b0b4600fc02c80b528c100fe0e585a5003633142ac8a47097207042d1803f26d6017457285d10dfa19ac10f92e080bb021400784350e2500fe1bb801b198a156400685a30bd616842f485a509ee321c36c868f03a232ac08d93530726086465f8723238a330a00ec5850bd2006420780c6803700fc00e800d0b4616842d2801b00b2018c05781e30396072403c808d01920eec26780b70c1e1c4c02e80eb07d2168c2c285a10bd2029411f81ed0a2603a40638772816f168c2d08063099e0eec0578059001a16142f585e902620f941f4842b014a405410c815d0a221cdc05c80e90ee502362d1801b069101e602c800d0b46023409480c909820d34848401b807e038c00e800d0bd617a405b83bf00f2006c10c411b9956128465d407980f2401c03c80b706260efc294803f01c6007408d801b01d1046e01f85a302360064090812593b613a44f341218b4616847fe87ef010a117c1778982823716840e085a513d225740e5897504a20e7447a40ef806e037a074c00d03f6338466c81f719bd02de282839700f200fc071801d001a16142c085eb0b4217a42c384d1016e084466682b3052e459c1eb843e816f007401f839700f216042c284d10bd202dc8038512816f00342d185a1018e1cdc82b8c9d1ae634d40fb8d6280f3007403a403f803a01e41bb8397073600fc6c68ccb1b22019430e868f016e102c88140b780f20ddc665801d073600fc0068d711a66019430e868f00a61684074846d087e119415380a5016e07f467440e9872e36441cd8d8d063e0ddc6ce835b06b212e42068d1106264394054407980f2039e0068d71019b08846cf407980a6332c00e800d02060efc02c800d0b46078c03c80c3899e465c013836e815f))))) (q (q (q (ReplayFast.packedGroup 6 0x28f42b38bfa802b300c2d4801909d22b3c52982eb002a4992028cc030092000c0168b8509b6286a024c02d16e23004188818f180601240288c0500a608dc0ff8e7f14fd014e60183cd12d600649bc898080a30f3400189f512ae0edc00c86ff0e0a196c30a83c1041901266028c03000601240d08a5680930bac60185af079a000c024833912ae4b2413480170d0214a40c783a68093300c1e68003046e255c02b80170e2e063c8ff8555210d011e0168a1b21422c0a016c02d008e312c023802d00920ab45674049923605b40168047166e000c5298c03180a16a416b82ef01ee455a015c71b0dfe19d48ed802b2879011e26f8c02805b246c01682cb001d010e4d58106805b011c60180c712360f3424e8003180a0b5c021802102da295c4e58c5b005a1c6c37f8675235638aca294047801e300c0638c051236000c16b860502da368c522834b1671010e60180c7180a005c0c7835d26f22cd201fc017085e399c0d280f4807312340cb40378a5214c42844035867e0162019c7090d0e1bfc33a90b504364e2a017c27d01e500b659d8021166d00ae294842c8047000c534401da6ae0884a18401b8a36352200ac65f0cc23fe43408e190be9003627185a9001a2e4c008822300a243c2008d2e111ea19b4294831c801b003411192e111ea19bc2aa904a801b43c4822867b0aaa1c744624007800e00160e28301097a0012003c22f0436172c878937d0cee063c33792e3042d0016341866f25c10006000800d0bc617a42b58007002200140ef800101ce00040028399250e0e7c1d08127001a168c2d0846f03b2010c054849f19de356c67b4011800e000400285a30bd6178c2d085e90b4a049c020844108464a1c0318d9f1b2202c473680af0116057416a4007800e0004002800d0b46178c2d085e9002215ac943801b004600dc0078427005606b400e802d001a168c2d08d0d1ad6005425d8c20805b088400e402b8002039a00ec001000a00346b981d90039008e0009287001a17a42f1856b0b46168402c80631b3202b46c8401b815611b488a4011800e00142d08399083604e42204007800200142c285a1000e00441d080b3088207649b784b0800f008c00080050b0a1604015801b0e62001c0ec84d2800f001c000800d0bc617a42b785a30b42018c6cf8d711b3236342ab87fa805700040068005073235ac1108d9280470d5439880050b42008c09c843e80470d54398801b0bc611f41aa8001250e1cc400285a103b202a46108bef0fd61744383863d006a34442068d9c803700142f185a1088210ec09a847c80030004002800d0bc617a41d085730036168c2d081390b0a0e7c2c083990c1211bc6b881d928e1006e007801b0022001401185a50b42010c7be802b08e250dc6014023800a0764000801b0b0a16042f585e30b4217a404583a107320e7c304809d1841004609c80048003001409c801100b2006c002800d0b4617ac2f185a10bd216940ef804106ce08647c4802307e233bc67981fd03b2000404580d30ee5004602c801b000a00342d185850bd616842f485a5014e04cc0ef812b00de024c0208011008e0864000816501d207c428682130f2e0fe43be889500c602c46c440018bd200342f582190b46178c2d0808b19de33cc67b8001094207f44ec401b800a00342f585e30bd2169400d815f0266077c0198039005e04ac020821919d235c4699808b03fa00b201cc00500be168c2d2801907f622645348ae901b2047c31f909c805f001400d803300d20764017800d0b0a16042f185e9007215cc1cc84d70a9a151c04d8c048073406c0024035800a3fc4002813302be017c00685a30b0a16042f185a10bd20e841cc85730c1211bc08f81ac806714a47fe800503b2003410f82291a7100be00d8471001d00b641580d912bd006e29485eb0b4a006c22a802d01aa00cc3b2802f02e2055c20f802a805f00dc0174033805e006c00280e300d61caa017c01b08aa14a42d18059005e186c27780c709da074c29f8c88805f00b400d84550a5200143b28139000a17ac2d2836702e100b6002802d027200142f585a503be0d9c05c402d8036115429480050b4a0e8409c861b005a3df4060802a805b00342f185e90ae6168c2f585a519e633ec0458559007d00ae002800d0b0216248318f010981008e00285a5025a03aa00dc00f000a17ac2f1847d01560e8409c81df04f602e2003c0050b461be2002c005003600ac003401b805a008c02c9467003500b603d802380461684003841b08da10ea011c02d0b460d24003802d017601640118005005e0e24691805907120df4019800d0b06178c2f4856b1b2208b47508d10805f02ec68f85810b42161c0178199088a43ac09880a519ee00d4671402f87b60f8c4478d8c805b001c002802b87ba003a011ccc70056329400380050b4200bc6f9811100460ddc1cb839b197e32ec20691030d2a18dc9e080488047168421d8023000a168421d85a3069232ec05f83db00b20f3c1aa9113202a00b47328acb018e2372017c02b000e0f3c002800d0b4616042f185a10bd21cc41aa83bb072e01641a48cbb017e00b42b58ccb018610c420a80c6805b00641db869d071d00ae0068007000a178c2d085e9025237cc2118023088a0f842b58ccb01c643f2011c0050b460f7402c8349003703246654007800a) (ReplayFast.packedGroup 6 0x3c0598019076e1bf405a80af000602c401980a68163267c4bc894f133216a413140af81660064058800f1b5e02ba05ac00f0bb2146c2b080b3076e006405880a71b5e26444be803384a600cc4dc40b3893a172c07780088163127437f83b700120d8c00780fd076e1e7a057c003014f28645038a4b0b52029c28381ef0682209452140a785ce0f740538019154a27c2055c0ab076e1c243438003148e02b64a98a19140e242c52540ab8b96037c24e80a9886a0022017c003005e22fa053cf9d24ae3b8a050c28311be1ec2027c141009e00a204fc2390985027681f903681374aac9f3848d00c9025e1e480888127122402c408f8326110a046c03d17dd00060008dde81170004084408980020d12041c00102e901fe000813c80f700040c640798002510203ac0010a0101be000847480170004005406b800232d2034c0011cb5019e000876c80cb0004062406380021aba02ec0012239014e000859e805b16ec6ee401d81b240847fd40098006172c004804701bd00260048059003a017406a806300a60194016405389da014c0164063803a0164004805d01aa13b403385a90e361bfc37e86610cea19ac03190391c2e281a033c01d00120164031806580b213b42d785cf0dfe198481c8a4a80bb003c079816709da01743ef813b00c616bc2e786ff0e1219d47b68a0704aa2cba031c0f305ba13b42e98ac10dfe27c43308675035629ea02ec05d005b13b401690ec80bb13b42d785cf0e121a1c37f86750d960cfc255805d12a6448c503405d9b5e09544dc405385d616bc2e787090d0e09540298952805b27c46d789668013016400e8047067e00b407984ed0012172c2e686ff15222dfc365867501be3be45bb8aff212e00ac09d85ed219500b62d485af15410076023800316ea00b44fc801d14d100b60168709156e095460d40498006290201cc049007200b438486870dfa19ac41f883710c24b8410e935880a708c4180404788020b04023404995d220cc44c4047810a21ec0428039805a1bfc3308e62805b411c3e440078a3a05ec0e64005800a001c5b840058586001200ac2590521001e0018007147900462968a44800f001c2648004801b139402c4007800e2acc43b80d903163012003c2b5000b3014006802d180601240048053000e07d401c8b85159e0bac02e871b0022314427380590006294c0028c4b045e006a008cc0300a600b40248009000e07d40068039159e2cdc12c8b8505d64f640f292350599001e0298007166e005400840078022014c0318007002a011a031c053180600b41e68b848023014c601802d0092002400680391389001e1738c030b52003448d800726f246b494b818f0839001e02480531806001c1e68ace800f00b4024801100c6300c273805905ce001a031c0531806271c1e68c5080230b9c1298053180600b40248009001a4f640f2938b235a4df433a818f0d02041c85a89c5159e0874008405380020034601802d0092002428d85d91236003c23a856100a6264c4c08957078a20944e340538002014c48d800d180600b402480090bb2146c007856100c627d412c8a1b08ea209452a803324a1018e0298049180600b4004800d001e180428d85a922b6064c94184ed0106016407e8b8680a7300c01680490012003448d800f0bb2146c2b08a7f24e62822024cc030092014c1e184cc80a70034026804900a6018c0f38c03003200b45c28003235a294a031c00d09fa2cd2024c0031236018c16e8b21147a300c1db86ff003219d433080491235018e4c0802d1326300c02fc3b70e121a1c031405398060edc3848687005a014c02f89931302018e85a82210501017e60183b700a6246c006805f0072017428d85d9001e0f0c2b08a3c80bf014c60183b70e121a1c0168b8916721b0c4e4405d805a2e140018b3714a6094c01940538002246c00680531cd611d40074053899a246c16e8c03076e1bfc33a86610032012601681ab16e100561e68c02801b300c00a83cd0019011e0018a52801b30040068bff17f6300c00680c7180a4c640168009076e1bfc371821b18ad0056601802d001a002400a8053008e01244c989c9180a14b414089808093300c016805b170a0124629404780ba30140068015180600b400483b70dfe198402990a11672031c98c8c03005a003400483b70dfe198402990a104d600544c08237008d01761e08c0280a70054601802d001a000c50d8a4512ae012611b83b91809005600a800314ad0056601800d018e09ac27883c1005a300c0068009076e1bfc33090a116750036001800d14ae00b45c58c03002a0edc59d82530066301200ac00d15a6300c6028aa5167500360168b7118060124006801522b6301438d870904aa014c4b58981235a089c14040539806301400680150e361bfc33a866112360b740d58b20802b00346018c050e361c2434386ff0cea0054001802d1236286c02982dd0a3e01744fa9253141101760248c05000600b450d8c0301e2282452a828100af072c294942480a700b40018a1b18061c6c384868712ae08dc85a8a0880933014024802d170a00346018b3700a30b9c050400d98060124016801909d22e145678c050b5e0bac00689c509964b22006cc03003201242748acf0006294c0168b85180a0bac128800d166d00560c780490006300c6028051002a)) (q (ReplayFast.packedGroup 6 0x245fa40678012249a031c00912d1017e0048c9c80b700243ee405780121f42028c00909e9013e00484f88097002455f4049801226da023c0091491010e0048c26807f00245be403d801230aa01cc009144d00be0048a12805700244ff4027801230ba012c009165900760048a748033138402c4011801229d40088a46802f113c002400ba6ea0012004c009079a003c004803900160ab416588d70012005c0c790a30091002e02380090092006438d86ff0cc20ae4002800b008e006438d86ff0cc2002401c81b50092007422a805b004a00ac00b818f005d00960138025012900ae01c80090042011c00c848d036a5204024806716de005c5f981ff00a225fa00ec00b008e006438d86ff0cc2002401c848d036a520401080491dc61d9429493b9002e381c0c7937904ea036400e802b11c6019c497402b8eca14a400b818f277216a47af802b115a0b1c469402b891a06d4a408067011900761ff8ad702821dbc21e884c8017011c00c800900720124205801d001600ac01e800500b611547af801703fe265c02889848057007402380190e361bfc33080390b5200240248017031e00ac00b818f058e2a42005c01d008e006401c85a9001200fc00b88ad0016234a01fc049001200e400b81ff116100760238019001200fc00483c10012011c00c871b0dfe00840249379003a0acc42b403f8e361bfc33080210006005c0c7827880330024023802100920064083818f007e012c0218a9d05da2a22025c99b12e6212c1108338807f00fc0048047009222c4083818f0032235c2128900807f002401c8107031e00640238049007e016c22a825b11be1c4201cc047018e00240108039165205e45954039808e031c38d86ff0cc200e40044047801201240238017031e012c8518a8c8097012c0048047002e063c02490a10cd21c242e885d3159613bc0ad404b8012011c00b818f009200848518af8808f2cbc00483b70dfe198401cc3530091002602580490012011c01c800f009602a2023c04700970ab4027804b00122c92025c04900960edc38486870032029a027c00916e901260d8800314960124002403f879a00fa024c00f009e000c0248a4700ae115497f8a4500be14a402780170c2e0f348d7405f809e003c0248b6500af000c523805b00ae291202dc1b501ca069400b4057a08e1c2434386fd1ff216a41e68003077245e411782e108b202b2027c00300122902024c009001e0084024404b8012306a017d26521422342015d26521422582005c18f058d0026017849d001600241b1800f01e61764037802b09d212b455e88331d3100ae00580f3005e0d8c00785d900de0214015936b157a2dec2e786ff0dfa19d43358e17165500ae005808500962a445bf802f06c6147c57f942900562dda025c00b00962b042d785cf0dfe1bf433a866b1c2e2cba025c71b0e121a1c37e866b1ff21bfc33a800b01e600bc1b1808511be2314771852908aa41b40278a7b277642d40af822f00962aca027c5a904aa385c027400b80ae016c017851f05e617642e584df00160edc37f866100be2cac0788b2711da0b74031824f04be09941338a0704e2036400280d5109a068c03d406391da00142ec8b2b01e22c9c24985c500a600bc16e851f05e60edc37e8ff90032172c1ff807907fa181c0318f9700d20cd403e852920da01b43eb407d805e4af411787cf02d101a689992f108a1018e249806905ee01f202fc00b165d015e1db86ff00b6006400586e3165e2ca44448b2a809f000c503400b805e017c2ec851f0016018c007400b80be016c1db86ff0cc20064017800b12523014007804f110a0d84057404f85ba022c28f82f30552059c52590ab01aa20040ab93d3038e021c027400b80b6017c017851f05e60edc37e8ff90e0a185437f86750cc200640078005010624045bd82dd01e22ddc2e2849300160a7402b81e503d648a4294913307620ebc39e80ab143242ac71591488157097c4ee400b831e428450c825f034e06dc005405788aa00bc02b8168810700bc28f83b70e121a1c37e8ff90dfe19d436580190fda4eec85a828106ea11540af822f0a521294836818f009602e202fc05b005e020c05980ab00320edc37f85a90dfa3fe4371869b00be2dec8bc82c918ad02ae49182dd000602aa059cc2900320edc37f86cb0cc247e420390ab015f000c5254083876e1bfc33086cb005e020c0c790a1054a116a041c0830171015e1db87050c2a08bc02b911e8107027c007405b8006020c02d80b31495016e1db86ff055a020c0c780190d96475c00780af0c0200bc29186fd1ff219d40598a45140e0dd402d84a707ba141a059c019035102be330802f217201bc4804083800a00bc05c82dd0a46020c00740ab876e1bfc33a866100322ca45228b79035630a202dc3b70e121a1c85a9295050100ce2268004805f137c019800f005e016c00c915b0155016e019802f015e016c9b58193050e426a057c02f0156003a019c991005e003c055802f00660edc3848687015e26344f380b1846a0b92057c02f006600641db87090d0e1bfc37180a7131203c44c28889130e02bc02b92bc815f00bc0198019076e1c2434380a7046a2622053cda9235900ce017849d006613a409289891bde25ca019c0330fde4a5c4dc82210ce100ce2d485af12ed00be01780af12fa) (ReplayFast.packedGroup 6 0x22056c437001102ae2fe800881531754004409f8b7a002204cc5fb0011023e0088b7e810f0044548408580222dba041c011143101fe0088b7480fb00440b9407b8022217203cc01110c101d60088a2480df004450f406d802228a2035c01112c5018600889ec80bb00444a740518022267a027c011103d00c6008899a805f00444cc40158bae0022003c00900c2003c00381d91d82005410e8ece800f00246e08ee7000e10cc05a83491db90056004801103aa3b041148ed7056a0bd2003c009009a0054767849d056a3b9c6e0804f1dc2023c0188051005e12e425d8ec11dd2001c2a340318cfa189c3e58031043a3af40e88ec0809f00246e0804d002a3b3c77385d5009e02d476e9365020a0824187873704363b2a027c04d002a3b3c24e8ee71b820e4c7338edd226a18943628051009e12e42aa805c80cf0cdc00440159dce005403381d51d8207846e080b51dba076c1048bcd25d207c41118eca80cf005402dc0090b7a07540ed921707264be200ac49d1dce016c0f08dc103aa076c7608ebd179a00c403380690a923ba425e801500a101a6008829880cf075476081db1d7a05dc01881f50336195c33e8051005e12f4770805d830e3ba202dc1e100123b9c6e0808f016a3b74030936480af00240ef8100808f00240ea81db05e1005e0018017001d010e008937b1405005e008800900860ad400b89eb13d9010e0048011002e0bac15a8a02802f00242148009058a20b415a8037008e01240258f1d002e020c021803f08e23d4c08b81131c523df476b403f801217f423e8033007e40547e14043801217f42ce84490085005e00482c5056a20b401b804900963c742fe8f3925b6191c35180170b3a015c021c04308f9015e04c833521e63f1c3bb8fc2802f002416282b5008e20b401b804900963c747e582070baa27cc00b80ad08aa11c41d290150bee3d4c7e18715022e044c05b86ad0dc638a476b8fbd081207841b383e7245e026c2bc880f036609da025c009056a0b14423906b00d9012600882f4808f002400882b505f2002416280eb105a0ad476b848f118203e40868f1c8087002401f8fc31f9636042ea806b00ba0f247e680431c52045405a8ed7272a3ef2021c1e104423eb201fcfcb016e02ec7de8ff11c5100f62648008806f10cc004402ba02a0db41988032804f10a40044025856a0022010c25304a22a3200fd2e9003d006e2838a40802b19f431387ca802300440074009801e004403380270006002402185d9007e00dc00d8021002a011c012805700920b9c16e851f0116181c015815f01ee1a0438a90b526ee08bc03c85c5092600f421580a900ea0b4c0198053010e02ac3a7403d80d2509c2d991e080570b9c01e4009807e0084296802b0012120c023802504a60b9c0f48678807b3fb4392813b01aa0364849807a8057008427d803f006e011c0128057009200ac77f813b0a4a01f404f91a1015900de01f8021046e033401282e704a639fc0c2818f0326010c5e680088043006c01e4015803600f400d80cd004a0084025803f04d6009c2da804900fe00543cc828d0012010c0f2851d006d008601f805b00360094066803d00960b7400780270042036403d816701ee1a0405840218b6a42ac32f866b2112385a00dc00f0006011c01f801b010a199432f86cf1ff2422401280210012019c103806f004e01240c983430952010c28d8374810b00940338021001242840c9820700de012200dc03f019a019c00d805f8072003a00dc085009201340048027001e00d402f807b01b2497c33286df003608bc73f80248037006c9ad80430a522c2401240858676063c97780850011017e010843500bd00ae01f867b0e3a00aa052d31725f101f6292859900fa09248af409f815a4c0400b408f9b823b9c05d8ee0811b0364047407f807a00fc023808d084a012a036c419002d00461618011055a0aac03340118022075418a8e110c0a1f6403684d5078e104202fc0350011004600882c300fd00461618003014a01e411c8247013e1474021805f090a012400883d3004903360018046814b0b0c11c82470006002403c9029013e011c004804909024a7204fc2c3013e019a051c4b32065027e06a87c1013e18140b680a308fa029406680d3084e10a42158d5907d200f403d83bb077e0ab4243818900f2003434b40d381460b04302816d08fa1dac16183d70881028e06a816d05ae027c3e0860505820ab417d831b02c60b0c0f080a3077a0f1c2308441224a0e8a066c247098503260d2874c818f1ae438b401d80062882008c011003901461bb8050809f0ddc027405986f20162062c37f00b1030e1be805881830e0402c40bf870e016205ec38b00b102ee1c1805881730e1402c40b786f6016205ac38900b102ce1ab8058815f13ac02c400588a20012056c453000902ae1d8800481531174002409987fa001203ec3ff000901d61fb800480db02641f74039813e01d2017c4bf00d900ae9bb807c803b010c523802f003a0d7c01c802a80ff019c00782d700fd00e605482ad007102a614682e70aee061203fc07f0009029e05380a91d0607dc74440a9898e0afa053cf6b1cf207e47b840958b76035a046c047010b064c02440838282001203ec20900f100260048c18806f002401b407b8012220a03cc009184101b6004832e80d3))) (q (q (ReplayFast.packedGroup 6 0x39c4044011800e01ea005c00d0016001c001882d004a01ec0078027110a21ec41e887504a20bac2da83f3010244c437a88230906036c43f400d800e2202005c809000f000c00580d9000d002e0068011004a002c0304011801a0a0c021400d801e00dc0088283000e003c05580270026003407c801d14e6005c051809f08aa008a00ec00d001e009c0098011000e00bc025806d01f20a0c1038a150092096478f809d0152156400e8f1c805f004400680f9001e009c00980ab0506001c05184550152008e103804b08fa0076088804900563bcc78f8f19023202dc6e78d7b1e2d0036007802700260044141800701aa294452788c1001a012c5f78085003a02bc52680570412011c048823712a9007634b81e103b20124017400d810a0a0c088800d0536255416e8367021a1a5a009c111001e009c0088283021a000400b801314de294400680f905f63c7a009c011001e009c00080170222001c01182d50a7a06cc00e80db0025008e000815f00464d1c00e402382220a0c086815f00461bc4042402381f2013a00bca7314d6293c29e80b301f2031c8d94011804a27c2003c033004a000c4f880030066001c5228a4b0006291c041823524f1002e9bd8a4a800f003c0018033000e036c45f4007806611e4033800f004a005c854806903c208bc001800b00660444013810d000e008c03789f9149a0bac07c947d1e3e02ec6e74007804e00d405780111dbe1a5c8a08477000d0046088922f069e0db40ce900b0021005e0058003006629040198003004a002c08880af00a20d3c768800f0096009c00b8ea280a302bc01a80331dbe3ed40678003004a43fc7948017802e08dc0c840178006009403080f90109002e00180670015004e009823712a5004e0cf8a42801700cc525803300160094028800f004e044400b80550bb2399c28e8bcd01ea077c15e8013015248bc04d40178066002c0128051002e014c02aca4513e24d444a940538a3a123407a83131ba101460198082809f12e429e800d01663cd48d88f2e8017003c01380330222000c5398a4f00ea28441f982e7004a27f402480f92676096404a804b08aa232c23f8e9b0016182a019c025009e00cc043404f801e009402a8053009e00cc53d805112cd015602a80db00a600cc02c83f3040e039c0128abb156e00dc01a80af08121b448fc4059819e00cc0128ab080ab00cc01288d680a700cc0128abc80a33d94485404f80660094560403384a200cc0678085005b0c243369037045200b201fd03904a20ba432f4033a072199c358800f004e00cc20483f303162fda019c00f004e40e432f8ff90cd2094420180a9006e00cc01f81bb0b6a47fc0e0857f0a5214f423f84d317dd00fe007802717ed00ce333863d0cbe1ad407c85bb0826030c08e402b80060eec0444029880a100c24a8270803f033c04240158cda19bc33086750d060382008c3a30125000600f8137000201f401b83490021001e00380138026031405e8dbc802737140608ee4802304dc000807d006e040c075802708e200ac012809303b207848478011007d000609b8015013e003c01b802708ee000404580fd005201040ec81e103be462c1078013214e16640199015093500ce2388032807f00bc018c031017202dc7e140319f7a03147dd402f9f1a08747d74029801e00dc23b8029004a01240508005809e001405c80bf1c59001671480b51f95000604f800f006e11c423b8029005e00940138003003e00040188101007e024c04483c9000a051c0a580b10292149c2b6943303aa015400589a4809f3ef471180bd1f7d00fe018800f004e11c404f803703b2462c00992bb0b3200ca018c00f004a0124000802908ee11c4013809f006e007c09b9015020e024c0f9804103b207840ef84d70b3200c4072803f00b202e47e240318092009c018804f018a00fc7d28f7f1f6607dc06f404f8092043c06f8fbe8063012405380df1f750006007803708e200bc0b58027000100be03980770009000624985d9004a000c04f8bd30226134480380010b2900a600780370692007e09b809f0916082400f8037092e1fa408280d301ee03cc2ef85ed019a00bc06b87e900b603243a18931005100be03280530e19007e02681370916027c007802708e203fc00f80eb00564b5200fc0f5004a003c01380ff003e08240f8800302d6015c0238137009a03ec086801502be177c2f680310212024c0e081d11b9a054c0179316806317b42ef801f041207c40018057008e0094245804d013e025c00084d301e2070497c9395014a4644017c13b009e01c406f802f06061a04330895301b21242017c06b00a200c402e802f04a20372027c049105a038c4268e811fda013a089c09f0926082a085c1c3044223d2068c84b04424a4a067c027001d014e06880cf00a5042604f92168087010c500806c814302840768ac0820f027c97d40e5806a0392008c01110190076008801c81430044050410580221082004c3190011040e0089094820300441fa40ff861e002207ec469001103ee0088288808b011400440f7859e002207ac29f001103ce008931c81e30f6400440ef802220da076c01111bd03ae00888c881d3390c00440e7a1f20022072c0110fe1038e008818281bf00443f740db9d1e002206bc0110eb9034e0089382819b00448dd40b1a436) (ReplayFast.packedGroup 4 0x1c01e8045001d003606c801904a20032002c0110016009401e80010026125c00b801b18760014042401b84a200b200bc251113201e4077853d02164ada009c01300020044128800b004a00f444c807901de14f442592b723fe23d40c7822f0e2a1c740e086610d0e078c81c830300820354463815f02aa04ec1e5884c80270004008800b0026005c0678c3a802f00040088013000a007a009c5b904a20fcc07c80b30612032a008c02500162adc01280010022064c56080870b6214f48bf8a7a8023001c0088025001e09b44b34011800e009401e8001006a004446b805f12cd0046046883c801b4cd48e4803500521022002c53d0f1d000600788bf000e0134033801b069200f40138025008601247df8d770152000401d8f8b000a00ac7dd84bf1485001600283170061000600380250092010c026806700360d240068027007a20b40008f4f002217b4086836902863c5a008c007009a019c00d802500920d240218009004e02a46bb8fbf001a02648328f9f002215a404b8030802302a46bb802500563eec05d8e23044607647c5400d800e00e445f400b809a001e01e8007110a00340088007000620b400980250016063c068881b046e39fc426400b804a001c0058011001a004c5e6887f10464d4441e40138016003c003944b0b26)) (q (ReplayFast.packedGroup 3 0x3441a18840802f062c09192a307e62b12008c025007a00d402280d90022062c333828f00c500560028007001200d4000800d001e02b40138025002a20ac4bb89c101b200fa00ac02103261b4c5ad88a315ea31141718015206d0016012803d0002003400280170032224c1198ae08033001455c8017000200340688001000a064c4d88349001a005c1758035002601246bb80e9000d005e0028c22802700f400680251012000406c88d7031624a2006c067001e01fc1a48035004e0032008d25f092100360428025009200f4025808f00f6021c076832a800b001403380110002003400280670032000400880350302) (q (ReplayFast.packedGroup 1 0x3c00280ad004e003400087a910f62fb401f8025156d0016003801300be003400a8005000e0024000800f004a00f401a80270022064c00b80d9109a) (ReplayFast.packedGroup 0 0x3380030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31272 : (runProg 6 (evenMask 217) (s31272,get4 s31272 0) p31272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h42 h46 h64 h79 h84 h92 h93 h102 h106 h108 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s31272 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4734 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5326 u127 127),Z1103,Z1103⟩,⟨(R Z2131 u106 106),(R (R (R Z5729 u38 38) u45 45) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3304 126),Z6806,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z284,(R (R Z4856 u38 38) u102 102),Z284,Z284⟩,⟨Z1339,(R (R Z5424 u48 48) u93 93),Z1339,Z1339⟩,⟨(R u57 Z2509 57),Z5857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z6973,Z3615,Z3615⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z4980 u14 14) u38 38) u102 102),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5512 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6166,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,Z7204,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5227 u45 45) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z5621,Z1825,Z1825⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4322,Z7547,Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4772,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5347,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 Z2223 108),(R (R Z5745 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3353,(R Z6837 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),Z4899,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5442 u127 127),Z1387,Z1387⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3665,Z7050,Z3665,Z3665⟩⟩,⟨⟨Z574,(R (R (R Z5007 u14 14) u38 38) u102 102),Z574,Z574⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),Z6326,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3976 u14 14),Z7264,(R Z3976 u14 14),(R Z3976 u14 14)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5247 u38 38) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1862 108),Z5645,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4426 u38 38) u102 102),(R Z7658 u116 116),(R (R Z4426 u38 38) u102 102),(R (R Z4426 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4809,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1223,(R (R Z5367 u38 38) u102 102),Z1223,Z1223⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5810 u127 127),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3441,Z6868,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),(R Z4943 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2632,Z6004,Z2632,Z2632⟩,⟨Z3753,Z7102,Z3753,Z3753⟩⟩,⟨⟨Z632,(R (R Z5050 u14 14) u127 127),Z632,Z632⟩,⟨(R u42 Z1732 42),(R (R Z5569 u48 48) u93 93),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2854,Z6418,Z2854,Z2854⟩,⟨(R Z4060 u14 14),Z7412,(R Z4060 u14 14),(R Z4060 u14 14)⟩⟩,⟨⟨Z917,(R Z5284 u127 127),Z917,Z917⟩,⟨(R u71 Z2016 71),Z5675,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6743,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4518 u38 38) u102 102),Z7775,(R (R Z4518 u38 38) u102 102),(R (R Z4518 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4832,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1270 121),(R (R Z5402 u48 48) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2432,(R (R Z5836 u45 45) u127 127),Z2432,Z2432⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨Z477,(R Z4962 u14 14),Z477,Z477⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨Z2669,Z6058,Z2669,Z2669⟩,⟨Z3801,Z7153,Z3801,Z3801⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R Z5208 u93 93),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5586 u93 93) u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2913,(R Z6486 u116 116),Z2913,Z2913⟩,⟨Z4220,Z7471,Z4220,Z4220⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5306 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2075,Z5703,Z2075,Z2075⟩,⟨(R u126 Z3199 126),Z6770,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R Z4648 u45 45) u127 127),Z7824,(R (R Z4648 u45 45) u127 127),(R (R Z4648 u45 45) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4740 u14 14) u38 38) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1118,(R (R Z5332 u45 45) u93 93),Z1118,Z1118⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R Z5733 u38 38) u48 48) u102 102),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨Z294,Z4873,Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5428 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2525 57),(R Z5861 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,Z6985,Z3620,Z3620⟩⟩,⟨⟨(R Z541 u79 79),(R Z4987 u14 14),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2757,Z6184,Z2757,Z2757⟩,⟨Z3864,Z7224,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z854 65),(R Z5232 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5628 u45 45),Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6602,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4350,Z7577,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5351 u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 Z2274 108),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3373,Z6851,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R Z4903 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1423 92),Z5450,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5970,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z7070,Z3696,Z3696⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u65 Z1692 65),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z6358,Z2825,Z2825⟩,⟨Z4002,(R Z7270 u116 116),Z4002,Z4002⟩⟩,⟨⟨Z897,(R (R Z5259 u38 38) u102 102),Z897,Z897⟩,⟨(R (R (R Z1897 u5 5) u39 39) u45 45),Z5650,(R (R (R Z1897 u5 5) u39 39) u45 45),(R (R (R Z1897 u5 5) u39 39) u45 45)⟩,⟨(R u57 Z3019 57),Z6718,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4464,(R Z7671 u116 116),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4813 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1227 84),(R (R Z5371 u38 38) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2334,(R Z5815 u127 127),Z2334,Z2334⟩,⟨Z3469,(R Z6883 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z4947 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,Z5479,Z1458,Z1458⟩,⟨Z2652,Z6020,Z2652,Z2652⟩,⟨Z3775,Z7111,Z3775,Z3775⟩⟩,⟨⟨Z680,(R Z5054 u14 14),Z680,Z680⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5573 u93 93),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2874 u87 87),Z6428,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨(R Z4074 u14 14),Z7420,(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5288 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2022 71),(R Z5688 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u127 127),Z6751,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R (R Z4528 u38 38) u48 48) u102 102),(R Z7785 u116 116),(R (R (R Z4528 u38 38) u48 48) u102 102),(R (R (R Z4528 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4838 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1282 u93 93),(R Z5407 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5843 u48 48),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3570,Z6902,Z3570,Z3570⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4966 u14 14) u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u23 Z1558 23),(R Z5498 u127 127),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2677,(R Z6094 u116 116),Z2677,Z2677⟩,⟨Z3823,Z7166,Z3823,Z3823⟩⟩,⟨⟨Z798,Z5213,Z798,Z798⟩,⟨Z1805,Z5593,Z1805,Z1805⟩,⟨(R Z2925 u116 116),Z6502,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z4254,Z7503,Z4254,Z4254⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5312 u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z2079 u102 102),(R Z5707 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3204 126),Z6784,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4668 u48 48),(R Z7832 u116 116),(R Z4668 u48 48),(R Z4668 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4746 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z5337 u93 93),Z1124,Z1124⟩,⟨(R Z2212 u44 44),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z6818,Z3325,Z3325⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4888 u48 48) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u92 Z1370 92),(R (R Z5432 u38 38) u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2542 121),(R Z5865 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7020 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z546,(R (R Z4995 u14 14) u48 48),Z546,Z546⟩,⟨(R u92 Z1644 92),(R (R Z5520 u93 93) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2766,(R Z6226 u116 116),Z2766,Z2766⟩,⟨Z3880,Z7233,Z3880,Z3880⟩⟩,⟨⟨Z873,(R (R Z5236 u38 38) u102 102),Z873,Z873⟩,⟨Z1845,(R (R Z5637 u48 48) u127 127),Z1845,Z1845⟩,⟨(R u121 Z2957 121),(R Z6646 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4372 u93 93),Z7613,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1184 23),Z5357,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 Z2278 108),(R Z5791 u45 45),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1427 92),(R (R Z5455 u38 38) u102 102),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2608 u116 116),Z5984,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z7075,Z3713,Z3713⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R (R Z5028 u14 14) u127 127),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u65 Z1700 65),(R Z5556 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,Z6382,Z2830,Z2830⟩,⟨Z4026,(R Z7285 u116 116),Z4026,Z4026⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5263 u38 38) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1914,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1914,Z1914⟩,⟨(R u57 Z3029 57),Z6724,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4482 u45 45),Z7704,(R Z4482 u45 45),(R Z4482 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4820 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R Z5389 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u110 110),(R Z5823 u45 45),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3488,Z6887,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4952 u14 14) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5484 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2660 u116 116),Z6030,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,(R Z7126 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z689,Z5196,Z689,Z689⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5577 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2878,(R Z6442 u116 116),Z2878,Z2878⟩,⟨(R (R Z4096 u14 14) u48 48),Z7454,(R (R Z4096 u14 14) u48 48),(R (R Z4096 u14 14) u48 48)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5295 u48 48),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),Z5695,(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6756,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R (R Z4548 u38 38) u102 102),Z7798,(R (R Z4548 u38 38) u102 102),(R (R Z4548 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4846,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5415,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2487 108),(R Z5847 u48 48),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z6912,Z3579,Z3579⟩⟩,⟨⟨(R Z492 u106 106),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u23 Z1571 23),Z5503,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2688 u20 20),Z6118,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3830,Z7191,Z3830,Z3830⟩⟩,⟨⟨(R Z806 u79 79),Z5218,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1815,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1815,Z1815⟩,⟨(R Z2929 u116 116),(R Z6526 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4278,Z7515,Z4278,Z4278⟩⟩,⟨⟨(R Z1074 u93 93),(R (R Z5316 u38 38) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R (R Z5721 u38 38) u102 102),Z2083,Z2083⟩,⟨Z3231,(R Z6791 u116 116),Z3231,Z3231⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4750 u14 14) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R (R Z5341 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u108 Z2219 108),(R (R Z5741 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3339,Z6826,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z326 71),(R Z4893 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1377 92),Z5438,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u121 Z2550 121),Z5869,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7042,Z3651,Z3651⟩⟩,⟨⟨Z557,(R (R (R Z5003 u14 14) u38 38) u102 102),Z557,Z557⟩,⟨Z1652,(R Z5529 u93 93),Z1652,Z1652⟩,⟨Z2771,Z6302,Z2771,Z2771⟩,⟨Z3884,Z7258,Z3884,Z3884⟩⟩,⟨⟨(R Z886 u20 20),Z5243,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u108 Z1853 108),Z5641,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2961 121),(R Z6682 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4404 u93 93),Z7634,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1219 84),(R Z5362 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2288 108),Z5804,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3430,Z6862,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4936 u14 14) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u92 Z1432 92),(R (R Z5459 u38 38) u102 102),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2613,Z5996,Z2613,Z2613⟩,⟨Z3719,Z7084,Z3719,Z3719⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z5042 u14 14),(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨Z1706,(R (R Z5562 u45 45) u93 93),Z1706,Z1706⟩,⟨(R u23 Z2838 23),Z6406,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z4042,Z7365,Z4042,Z4042⟩⟩,⟨⟨Z908,(R (R (R Z5267 u38 38) u102 102) u127 127),Z908,Z908⟩,⟨(R u71 Z2007 71),(R (R Z5659 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z6739,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4502,(R Z7716 u116 116),Z4502,Z4502⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4824 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5396 u45 45) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48),(R (R Z5831 u45 45) u127 127),(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48)⟩,⟨Z3498,Z6892,Z3498,Z3498⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4958 u14 14) u45 45),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u126 Z1544 126),(R Z5489 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2664 u116 116),Z6046,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3793,(R Z7143 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R Z702 u110 110),Z5202,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5581 u93 93),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2897,Z6452,Z2897,Z2897⟩,⟨(R Z4200 u93 93),Z7463,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5301,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2062,Z5699,Z2062,Z2062⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4610,Z7809,Z4610,Z4610⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4852 u38 38) u48 48) u102 102),Z247,Z247⟩,⟨(R u92 Z1317 92),(R Z5419 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2499 108),Z5853,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,Z6952,Z3594,Z3594⟩⟩,⟨⟨Z503,(R (R Z4976 u14 14) u93 93),Z503,Z503⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5507 u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R Z2692 u20 20),Z6142,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3841,Z7199,Z3841,Z3841⟩⟩,⟨⟨(R u1 Z817 1),(R Z5222 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z5604 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u57 Z2945 57),Z6574,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4308,(R Z7537 u116 116),Z4308,Z4308⟩⟩,⟨⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6797,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4708 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4736 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z5327 u93 93),Z1105,Z1105⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3305 126),Z6809,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z285,(R (R Z4857 u38 38) u102 102),Z285,Z285⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z5858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z6975,Z3616,Z3616⟩⟩,⟨⟨Z522,(R Z4982 u14 14),Z522,Z522⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5513 u45 45) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6174,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3861,Z7206,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z849 65),(R Z5229 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5624 u127 127),Z1828,Z1828⟩,⟨(R u121 Z2950 121),(R Z6594 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4326 u38 38) u102 102),Z7549,(R (R Z4326 u38 38) u102 102),(R (R Z4326 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4773 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5348,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 Z2224 108),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3355,Z6848,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4900 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5443 u38 38) u102 102),Z1393,Z1393⟩,⟨(R (R Z2581 u54 54) u58 58),Z5958,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3670,(R Z7051 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z5008 u14 14) u38 38) u102 102),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2813 126),(R Z6342 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3982,Z7265,Z3982,Z3982⟩⟩,⟨⟨(R u84 Z892 84),Z5253,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1867 u116 116),(R Z5646 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6714,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4434,Z7659,Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1224,(R (R Z5368 u38 38) u102 102),Z1224,Z1224⟩,⟨(R u108 Z2293 108),Z5812,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3443,Z6875,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4944 u14 14) u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5476,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2634,Z6006,Z2634,Z2634⟩,⟨Z3754,Z7104,Z3754,Z3754⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5051 u14 14),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1735 u38 38),(R (R Z5570 u48 48) u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2857,Z6422,Z2857,Z2857⟩,⟨(R Z4062 u14 14),Z7416,(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5285 u45 45) u48 48),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u71 Z2018 71),Z5677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z6745,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4520 u38 38) u102 102),Z7777,(R (R Z4520 u38 38) u102 102),(R (R Z4520 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4834,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2438,(R Z5838 u48 48),Z2438,Z2438⟩,⟨Z3566,Z6898,Z3566,Z3566⟩⟩,⟨⟨Z478,(R Z4963 u14 14),Z478,Z478⟩,⟨Z1554,Z5495,Z1554,Z1554⟩,⟨Z2671,Z6070,Z2671,Z2671⟩,⟨Z3803,Z7155,Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u48 48),Z5209,(R (R (R Z783 u8 8) u15 15) u48 48),(R (R (R Z783 u8 8) u15 15) u48 48)⟩,⟨Z1794,(R (R Z5587 u38 38) u102 102),Z1794,Z1794⟩,⟨Z2914,Z6490,Z2914,Z2914⟩,⟨Z4236,(R Z7472 u116 116),Z4236,Z4236⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5309 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2076,(R Z5704 u127 127),Z2076,Z2076⟩,⟨(R u126 Z3200 126),Z6772,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4650 u48 48),(R Z7825 u116 116),(R Z4650 u48 48),(R Z4650 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4742 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R (R Z5333 u48 48) u93 93),Z1119,Z1119⟩,⟨Z2189,(R (R (R Z5734 u38 38) u48 48) u102 102),Z2189,Z2189⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨(R Z295 u102 102),(R Z4878 u45 45),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1364 u28 28),(R Z5429 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z5862 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z6990 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z543,(R Z4988 u14 14),Z543,Z543⟩,⟨(R u92 Z1637 92),(R Z5517 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2758,Z6186,Z2758,Z2758⟩,⟨Z3866,(R Z7225 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z856 65),(R Z5233 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R Z5629 u45 45),Z1837,Z1837⟩,⟨(R u121 Z2954 121),Z6610,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4352,Z7597,Z4352,Z4352⟩⟩⟩,⟨⟨⟨Z35,(R Z4783 u127 127),Z35,Z35⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5352 u38 38) u102 102),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 Z2275 108),(R (R Z5750 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4921 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1424 92),Z5451,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5974,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3707,Z7071,Z3707,Z3707⟩⟩,⟨⟨Z583,(R (R Z5021 u14 14) u45 45),Z583,Z583⟩,⟨(R u65 Z1694 65),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,Z6366,Z2826,Z2826⟩,⟨(R (R Z4006 u38 38) u102 102),Z7273,(R (R Z4006 u38 38) u102 102),(R (R Z4006 u38 38) u102 102)⟩⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1908,(R Z5651 u127 127),Z1908,Z1908⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4470 u38 38) u102 102),Z7672,(R (R Z4470 u38 38) u102 102),(R (R Z4470 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4814 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1228,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1228,Z1228⟩,⟨Z2336,(R (R Z5817 u45 45) u48 48),Z2336,Z2336⟩,⟨Z3470,Z6884,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),(R Z4949 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5480 u127 127),Z1461,Z1461⟩,⟨Z2656,(R Z6022 u116 116),Z2656,Z2656⟩,⟨Z3776,Z7113,Z3776,Z3776⟩⟩,⟨⟨Z681,(R (R Z5056 u14 14) u127 127),Z681,Z681⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5574 u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6430,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨(R (R (R Z4078 u14 14) u38 38) u102 102),Z7422,(R (R (R Z4078 u14 14) u38 38) u102 102),(R (R (R Z4078 u14 14) u38 38) u102 102)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5289 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2023 71),(R (R Z5692 u48 48) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6752,Z3071,Z3071⟩,⟨(R (R Z4530 u38 38) u102 102),(R Z7789 u116 116),(R (R Z4530 u38 38) u102 102),(R (R Z4530 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4841 u45 45),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5844 u48 48),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3572,Z6903,Z3572,Z3572⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4967 u14 14) u93 93),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1560,Z5500,Z1560,Z1560⟩,⟨Z2678,Z6102,Z2678,Z2678⟩,⟨Z3826,(R Z7170 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z799,(R Z5214 u45 45),Z799,Z799⟩,⟨Z1808,Z5595,Z1808,Z1808⟩,⟨(R Z2926 u116 116),Z6506,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4260 u93 93),Z7505,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩,⟨⟨Z1056,(R Z5313 u93 93),Z1056,Z1056⟩,⟨(R Z2080 u102 102),(R (R (R Z5718 u38 38) u48 48) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3206 126),Z6785,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4674,(R Z7848 u116 116),Z4674,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4747 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z5338 u93 93),Z1125,Z1125⟩,⟨(R Z2213 u44 44),(R (R Z5738 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,Z6820,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z318 71),Z4889,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1372 92),Z5434,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2544 121),Z5866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7038,Z3645,Z3645⟩⟩,⟨⟨Z547,(R Z4997 u14 14),Z547,Z547⟩,⟨Z1646,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1646,Z1646⟩,⟨Z2767,Z6250,Z2767,Z2767⟩,⟨Z3881,Z7243,Z3881,Z3881⟩⟩,⟨⟨Z882,(R Z5239 u45 45),Z882,Z882⟩,⟨(R u108 Z1846 108),Z5638,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2958 121),Z6650,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4374 u93 93),(R Z7616 u116 116),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1186 23),Z5358,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u108 Z2285 108),(R (R Z5795 u45 45) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3422,Z6858,Z3422,Z3422⟩⟩,⟨⟨Z386,(R Z4932 u14 14),Z386,Z386⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2610 u116 116),Z5986,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,Z7079,Z3715,Z3715⟩⟩,⟨⟨(R u92 Z589 92),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u65 Z1701 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u23 Z2832 23),(R Z6394 u116 116),(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z4030,(R Z7290 u116 116),Z4030,Z4030⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5264 u38 38) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u102 102),(R (R (R Z5656 u38 38) u48 48) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3030 57),Z6731,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4486 u48 48),Z7707,(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4821 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z5391 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),(R Z5824 u45 45),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3489,Z6888,Z3489,Z3489⟩⟩,⟨⟨Z436,(R Z4953 u14 14),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5485 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),Z6032,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,Z7137,Z3783,Z3783⟩⟩,⟨⟨Z692,(R (R Z5197 u38 38) u102 102),Z692,Z692⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5578 u93 93),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2884,Z6446,Z2884,Z2884⟩,⟨(R Z4114 u14 14),Z7456,(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5297 u48 48) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z5696,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6757,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4590 u45 45),Z7800,(R Z4590 u45 45),(R Z4590 u45 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5416 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2489,(R (R Z5849 u48 48) u127 127),Z2489,Z2489⟩,⟨Z3589,Z6939,Z3589,Z3589⟩⟩,⟨⟨Z493,(R (R Z4973 u14 14) u93 93),Z493,Z493⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5504,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R Z2689 u20 20),Z6126,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3833,Z7193,Z3833,Z3833⟩⟩,⟨⟨(R Z807 u79 79),Z5219,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1816,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1816,Z1816⟩,⟨(R Z2930 u116 116),Z6530,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z4290,(R Z7520 u116 116),Z4290,Z4290⟩⟩,⟨⟨(R (R Z1075 u87 87) u93 93),Z5318,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5722 u38 38) u102 102),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6793,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5344 u45 45),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 Z2220 108),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3341,Z6828,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z329 71),Z4895,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,Z5439,Z1378,Z1378⟩,⟨(R u121 Z2551 121),(R Z5870 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z7044,Z3656,Z3656⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1656,(R Z5530 u93 93),Z1656,Z1656⟩,⟨(R u126 Z2800 126),Z6306,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3885,Z7259,Z3885,Z3885⟩⟩,⟨⟨(R Z887 u20 20),Z5244,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1855 108),(R Z5642 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2962 121),Z6686,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4416 u93 93),Z7636,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1220 84),(R (R Z5364 u38 38) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5806 u127 127),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3434,Z6864,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z398 1),(R Z4937 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1433 92),(R (R Z5460 u38 38) u102 102),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2619,Z5998,Z2619,Z2619⟩,⟨Z3722,Z7088,Z3722,Z3722⟩⟩,⟨⟨Z599,(R (R Z5046 u14 14) u127 127),Z599,Z599⟩,⟨Z1712,(R (R Z5563 u45 45) u93 93),Z1712,Z1712⟩,⟨(R u23 Z2840 23),Z6408,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z4044,Z7398,Z4044,Z4044⟩⟩,⟨⟨Z909,Z5281,Z909,Z909⟩,⟨(R u71 Z2010 71),(R (R Z5660 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z6740,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4506,Z7769,Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4825 u93 93) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1250 57),(R Z5397 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u45 45),(R Z5832 u45 45),(R (R (R Z2427 u15 15) u39 39) u45 45),(R (R (R Z2427 u15 15) u39 39) u45 45)⟩,⟨Z3528,Z6893,Z3528,Z3528⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4959 u14 14) u48 48),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 Z1545 126),(R Z5491 u48 48),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2665,Z6050,Z2665,Z2665⟩,⟨Z3794,Z7145,Z3794,Z3794⟩⟩,⟨⟨(R Z703 u110 110),Z5205,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5583 u93 93) u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6460,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4204,Z7465,Z4204,Z4204⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5302 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2064,Z5700,Z2064,Z2064⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6763,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4618 u127 127),(R Z7810 u116 116),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R (R Z4853 u38 38) u102 102),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R u92 Z1325 92),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2500,Z5854,Z2500,Z2500⟩,⟨Z3596,(R Z6957 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4977 u14 14) u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5508 u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2719,Z6150,Z2719,Z2719⟩,⟨Z3854,(R Z7200 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),(R Z5223 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R (R Z5605 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u57 Z2946 57),Z6576,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4310 u127 127),Z7538,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨Z1082,Z5322,Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3301 126),Z6798,(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4738 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,(R Z5328 u93 93),Z1107,Z1107⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3306 126),Z6810,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z287,(R (R (R Z4858 u38 38) u102 102) u127 127),Z287,Z287⟩,⟨Z1358,(R Z5426 u93 93),Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z5859 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z6980 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z535,(R (R Z4983 u14 14) u45 45),Z535,Z535⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5514 u48 48) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2746,Z6178,Z2746,Z2746⟩,⟨Z3862,(R Z7213 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z851 65),(R Z5230 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5626 u45 45),Z1830,Z1830⟩,⟨(R u121 Z2951 121),(R Z6596 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4334,(R Z7550 u116 116),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5349,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2241,(R (R Z5747 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),Z4901,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1421 92),Z5448,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5962,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,Z7059,Z3690,Z3690⟩⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5009 u14 14) u38 38) u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u1 Z1672 1),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z6350,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3984,Z7267,Z3984,Z3984⟩⟩,⟨⟨(R u84 Z894 84),Z5255,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6716,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4452,Z7662,Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1225 84),(R (R Z5369 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5813 u127 127),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3446,(R Z6876 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4945 u14 14) u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5477,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2635,Z6010,Z2635,Z2635⟩,⟨Z3756,Z7107,Z3756,Z3756⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5052 u14 14),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1741,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1741,Z1741⟩,⟨Z2863,Z6424,Z2863,Z2863⟩,⟨(R Z4064 u14 14),Z7417,(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5286 u45 45),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2019 71),(R Z5679 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6746 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4524 u38 38) u45 45) u102 102),(R Z7780 u116 116),(R (R (R Z4524 u38 38) u45 45) u102 102),(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4835,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1276 121),Z5405,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2449 u79 79),(R Z5839 u48 48),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3568,(R Z6899 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z483,(R Z4964 u14 14),Z483,Z483⟩,⟨(R u23 Z1555 23),Z5496,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2672,Z6074,Z2672,Z2672⟩,⟨Z3805,(R Z7156 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z795,Z5210,Z795,Z795⟩,⟨Z1797,(R Z5590 u45 45),Z1797,Z1797⟩,⟨Z2920,Z6498,Z2920,Z2920⟩,⟨Z4246,(R Z7481 u116 116),Z4246,Z4246⟩⟩,⟨⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R Z2077 u102 102),Z5705,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3201 126),Z6780,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4654 u48 48),(R Z7830 u116 116),(R Z4654 u48 48),(R Z4654 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4743 u14 14) u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5334 u93 93),Z1121,Z1121⟩,⟨Z2207,(R (R (R Z5735 u38 38) u48 48) u102 102),Z2207,Z2207⟩,⟨Z3321,Z6815,Z3321,Z3321⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4882 u45 45) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1365 u28 28),(R (R Z5430 u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2538 121),Z5863,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,(R Z7007 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4990 u14 14) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u92 Z1638 92),(R Z5518 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2761,Z6190,Z2761,Z2761⟩,⟨Z3868,Z7227,Z3868,Z3868⟩⟩,⟨⟨Z859,(R (R Z5234 u93 93) u127 127),Z859,Z859⟩,⟨(R Z1839 u44 44),(R Z5632 u48 48),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2955 121),(R Z6622 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4364,(R Z7603 u116 116),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4788 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5355 u45 45),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2276 108),(R (R (R Z5751 u38 38) u102 102) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3378,(R Z6854 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R Z4922 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5452,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2596,Z5978,Z2596,Z2596⟩,⟨Z3708,Z7073,Z3708,Z3708⟩⟩,⟨⟨(R u92 Z586 92),(R Z5023 u14 14),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u65 Z1695 65),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,Z6370,Z2827,Z2827⟩,⟨(R (R Z4008 u38 38) u102 102),Z7275,(R (R Z4008 u38 38) u102 102),(R (R Z4008 u38 38) u102 102)⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1909,(R Z5652 u127 127),Z1909,Z1909⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4472 u38 38) u102 102),Z7700,(R (R Z4472 u38 38) u102 102),(R (R Z4472 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4815 u38 38) u93 93) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1232 u87 87),Z5384,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2342 u110 110),(R (R Z5819 u45 45) u48 48),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3471,Z6885,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5481 u45 45) u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2657,(R Z6024 u116 116),Z2657,Z2657⟩,⟨Z3778,Z7119,Z3778,Z3778⟩⟩,⟨⟨Z683,Z5193,Z683,Z683⟩,⟨(R Z1761 u102 102),(R Z5575 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6432,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R (R Z4080 u14 14) u38 38) u102 102),Z7435,(R (R (R Z4080 u14 14) u38 38) u102 102),(R (R (R Z4080 u14 14) u38 38) u102 102)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5291 u45 45) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2024,Z5693,Z2024,Z2024⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6753,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨(R (R Z4542 u38 38) u102 102),Z7790,(R (R Z4542 u38 38) u102 102),(R (R Z4542 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4843,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1296,Z5410,Z1296,Z1296⟩,⟨(R u108 Z2485 108),(R Z5845 u48 48),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,Z6905,Z3574,Z3574⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u23 Z1562 23),Z5501,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2680,Z6110,Z2680,Z2680⟩,⟨Z3828,(R Z7172 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z800,Z5216,Z800,Z800⟩,⟨Z1813,(R Z5597 u127 127),Z1813,Z1813⟩,⟨(R Z2927 u116 116),Z6510,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z4266,(R Z7510 u116 116),Z4266,Z4266⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z5314,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2081,(R (R Z5719 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u126 Z3208 126),Z6786,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4686,(R Z7852 u116 116),Z4686,Z4686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4748 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R (R Z5339 u93 93) u127 127),Z1126,Z1126⟩,⟨(R u108 Z2216 108),(R (R Z5739 u38 38) u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z319 71),Z4891,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1373 92),(R Z5436 u48 48),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2547 121),(R Z5867 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7040,Z3647,Z3647⟩⟩,⟨⟨Z548,(R Z4999 u14 14),Z548,Z548⟩,⟨(R u92 Z1649 92),(R (R Z5525 u48 48) u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2769,Z6294,Z2769,Z2769⟩,⟨Z3882,(R Z7246 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z884,Z5241,Z884,Z884⟩,⟨Z1848,Z5639,Z1848,Z1848⟩,⟨(R u121 Z2959 121),Z6654,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4380 u38 38) u93 93) u102 102),Z7624,(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4796,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1191 23),Z5360,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 Z2286 108),(R Z5799 u48 48),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z387,(R Z4934 u14 14),Z387,Z387⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z5457 u38 38) u48 48) u102 102),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2611,Z5988,Z2611,Z2611⟩,⟨Z3716,(R Z7080 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z5034 u14 14) u45 45),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1703 65),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u23 Z2834 23),Z6398,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨Z4032,(R Z7292 u116 116),Z4032,Z4032⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5265 u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1920 u102 102),(R (R Z5657 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4490,(R Z7710 u116 116),Z4490,Z4490⟩⟩⟩,⟨⟨⟨Z87,(R Z4822 u93 93),Z87,Z87⟩,⟨(R u57 Z1244 57),(R Z5392 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,(R Z5825 u45 45),Z2401,Z2401⟩,⟨Z3495,Z6889,Z3495,Z3495⟩⟩,⟨⟨Z440,(R Z4954 u14 14),Z440,Z440⟩,⟨(R u126 Z1541 126),(R (R Z5487 u45 45) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u116 116),Z6034,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,Z7138,Z3784,Z3784⟩⟩,⟨⟨(R Z700 u110 110),Z5199,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1765,(R Z5579 u93 93),Z1765,Z1765⟩,⟨Z2885,Z6448,Z2885,Z2885⟩,⟨(R Z4116 u14 14),(R Z7459 u116 116),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z5298,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),(R Z5697 u127 127),(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6759,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,⟨(R Z4594 u48 48),(R Z7801 u116 116),(R Z4594 u48 48),(R Z4594 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4850 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5417 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2497 108),(R (R Z5851 u48 48) u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3591,Z6943,Z3591,Z3591⟩⟩,⟨⟨Z496,(R (R Z4974 u14 14) u93 93),Z496,Z496⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5505 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2690 u20 20),Z6134,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3835,Z7194,Z3835,Z3835⟩⟩,⟨⟨(R Z809 u79 79),Z5220,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1817,(R (R Z5602 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u57 Z2939 57),Z6570,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4294,Z7532,Z4294,Z4294⟩⟩,⟨⟨Z1076,(R Z5319 u45 45),Z1076,Z1076⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5723 u38 38) u102 102),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6794,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4770 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5345 u48 48),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 Z2221 108),(R (R Z5743 u38 38) u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4896,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1384,Z5440,Z1384,Z1384⟩,⟨Z2560,(R Z5871 u127 127),Z2560,Z2560⟩,⟨Z3658,Z7046,Z3658,Z3658⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1659,(R (R Z5531 u93 93) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2803 126),Z6314,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3886,Z7260,Z3886,Z3886⟩⟩,⟨⟨Z889,Z5245,Z889,Z889⟩,⟨Z1857,Z5643,Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R Z6702 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4418 u93 93) u127 127),(R Z7641 u116 116),(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4802 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z5808,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3437,Z6866,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z401 1),(R Z4940 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5461 u38 38) u102 102),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3750,Z7090,Z3750,Z3750⟩⟩,⟨⟨(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R Z5048 u14 14),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45)⟩,⟨(R u42 Z1720 42),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u23 Z2843 23),Z6414,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨(R Z4046 u127 127),Z7402,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z910,Z5282,Z910,Z910⟩,⟨(R u71 Z2012 71),(R (R Z5661 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z6741,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4508,Z7771,Z4508,Z4508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4827 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1251 57),(R Z5398 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2428,(R (R Z5834 u45 45) u127 127),Z2428,Z2428⟩,⟨Z3530,Z6894,Z3530,Z3530⟩⟩,⟨⟨Z467,(R Z4960 u14 14),Z467,Z467⟩,⟨(R u126 Z1546 126),(R Z5492 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2667,Z6052,Z2667,Z2667⟩,⟨Z3799,Z7147,Z3799,Z3799⟩⟩,⟨⟨(R Z704 u110 110),Z5206,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1789 u3 3),(R Z5584 u93 93),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6472,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4210 u38 38) u102 102),(R Z7466 u116 116),(R (R Z4210 u38 38) u102 102),(R (R Z4210 u38 38) u102 102)⟩⟩,⟨⟨(R u84 Z1008 84),Z5304,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2073,(R Z5701 u127 127),Z2073,Z2073⟩,⟨(R u126 Z3195 126),Z6766,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4644 u45 45),(R Z7815 u116 116),(R Z4644 u45 45),(R Z4644 u45 45)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z4854 u38 38) u102 102),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u92 Z1326 92),(R Z5422 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2504 u110 110),Z5855,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,Z6964,Z3613,Z3613⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R (R Z4978 u14 14) u93 93) u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1606,(R Z5509 u93 93),Z1606,Z1606⟩,⟨Z2735,(R Z6162 u116 116),Z2735,Z2735⟩,⟨Z3858,Z7202,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5606 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4314 u93 93),Z7539,(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩,⟨⟨Z1088,Z5324,Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z6799,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4739 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R (R (R Z5329 u38 38) u93 93) u102 102),Z1112,Z1112⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R Z3315 u127 127),Z6811,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z290,(R Z4868 u45 45),Z290,Z290⟩,⟨(R Z1362 u28 28),(R Z5427 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2524 57),Z5860,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,Z6983,Z3619,Z3619⟩⟩,⟨⟨(R Z540 u79 79),(R Z4986 u14 14),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5515 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2748,Z6182,Z2748,Z2748⟩,⟨Z3863,Z7222,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z853 65),(R Z5231 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5627 u45 45),Z1831,Z1831⟩,⟨(R u121 Z2952 121),Z6600,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4342 u48 48),(R Z7564 u116 116),(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5350,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 Z2273 108),(R (R Z5748 u38 38) u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z365 71),(R Z4902 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5449,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2584 u58 58),Z5964,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,Z7069,Z3691,Z3691⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1689 65),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2821 u102 102),Z6354,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3986,Z7269,Z3986,Z3986⟩⟩,⟨⟨Z895,(R Z5257 u127 127),Z895,Z895⟩,⟨(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R Z5649 u127 127),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45)⟩,⟨Z3018,Z6717,Z3018,Z3018⟩,⟨Z4456,Z7668,Z4456,Z4456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4812 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1226 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2332,Z5814,Z2332,Z2332⟩,⟨Z3449,(R Z6881 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z422 65),(R Z4946 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1443 92),Z5478,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2651,Z6018,Z2651,Z2651⟩,⟨Z3763,Z7109,Z3763,Z3763⟩⟩,⟨⟨Z679,(R (R Z5053 u14 14) u127 127),Z679,Z679⟩,⟨Z1754,(R Z5572 u93 93),Z1754,Z1754⟩,⟨(R (R Z2873 u87 87) u127 127),Z6426,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R (R Z4068 u14 14) u93 93),Z7418,(R (R Z4068 u14 14) u93 93),(R (R Z4068 u14 14) u93 93)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5287 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2021 71),(R (R Z5686 u45 45) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),Z6749,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R (R Z4526 u38 38) u48 48) u102 102),Z7782,(R (R (R Z4526 u38 38) u48 48) u102 102),(R (R (R Z4526 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4837 u127 127),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5842 u48 48) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3569,Z6900,Z3569,Z3569⟩⟩,⟨⟨Z487,(R (R Z4965 u14 14) u127 127),Z487,Z487⟩,⟨Z1557,Z5497,Z1557,Z1557⟩,⟨Z2674,Z6082,Z2674,Z2674⟩,⟨Z3806,(R Z7165 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z797,(R (R Z5211 u38 38) u102 102),Z797,Z797⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨Z2924,Z6500,Z2924,Z2924⟩,⟨Z4248,(R Z7486 u116 116),Z4248,Z4248⟩⟩,⟨⟨Z1032,(R Z5311 u127 127),Z1032,Z1032⟩,⟨(R Z2078 u102 102),(R Z5706 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3203 126),Z6782,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4666 u48 48),Z7831,(R Z4666 u48 48),(R Z4666 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4745 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R Z5335 u93 93),Z1123,Z1123⟩,⟨(R Z2210 u44 44),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,(R Z6816 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z297 u102 102),(R Z4886 u48 48),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1366 u28 28),Z5431,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7017,Z3642,Z3642⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4991 u14 14) u38 38) u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1643 92),(R Z5519 u93 93),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2764,Z6202,Z2764,Z2764⟩,⟨Z3875,Z7229,Z3875,Z3875⟩⟩,⟨⟨Z864,Z5235,Z864,Z864⟩,⟨(R Z1843 u44 44),(R Z5636 u48 48),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2956 121),Z6634,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4366 u127 127),(R Z7610 u116 116),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4792 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R Z5356 u48 48),Z1182,Z1182⟩,⟨(R u108 Z2277 108),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3380,Z6855,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z369 71),(R Z4925 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1426 92),(R Z5453 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2607 u116 116),Z5980,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,Z7074,Z3712,Z3712⟩⟩,⟨⟨(R u108 Z587 108),(R Z5026 u14 14),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u23 Z2829 23),Z6374,(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨(R Z4022 u48 48),(R Z7276 u116 116),(R Z4022 u48 48),(R Z4022 u48 48)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5262 u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1911,(R (R Z5654 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z6722,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4478,(R Z7703 u116 116),Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4819 u48 48) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z5387,Z1235,Z1235⟩,⟨(R Z2344 u110 110),(R (R (R Z5822 u45 45) u48 48) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3472,Z6886,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4951 u14 14) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5482 u45 45),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2658,Z6026,Z2658,Z2658⟩,⟨Z3780,Z7123,Z3780,Z3780⟩⟩,⟨⟨Z684,Z5195,Z684,Z684⟩,⟨(R Z1762 u106 106),(R (R Z5576 u93 93) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6440,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨(R Z4086 u14 14),Z7453,(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5292 u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2030,Z5694,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6755,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4546 u38 38) u102 102),(R Z7796 u116 116),(R (R Z4546 u38 38) u102 102),(R (R Z4546 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z189,Z4844,Z189,Z189⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5411 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),(R (R Z5846 u48 48) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3575,Z6906,Z3575,Z3575⟩⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4971 u14 14) u45 45) u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1566,(R Z5502 u127 127),Z1566,Z1566⟩,⟨Z2683,Z6114,Z2683,Z2683⟩,⟨Z3829,Z7189,Z3829,Z3829⟩⟩,⟨⟨(R Z805 u79 79),Z5217,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1814,(R (R Z5599 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2928,Z6514,Z2928,Z2928⟩,⟨(R (R Z4272 u38 38) u102 102),Z7513,(R (R Z4272 u38 38) u102 102),(R (R Z4272 u38 38) u102 102)⟩⟩,⟨⟨(R (R Z1073 u87 87) u93 93),Z5315,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z2082 u102 102),(R (R Z5720 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6790,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4749 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5340,Z1127,Z1127⟩,⟨(R u108 Z2217 108),(R (R Z5740 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z322 71),Z4892,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1375 92),Z5437,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u121 Z2548 121),(R Z5868 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7041,Z3649,Z3649⟩⟩,⟨⟨Z551,(R (R Z5001 u14 14) u127 127),Z551,Z551⟩,⟨(R u92 Z1650 92),(R Z5527 u93 93),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2770,Z6298,Z2770,Z2770⟩,⟨Z3883,Z7257,Z3883,Z3883⟩⟩,⟨⟨(R Z885 u20 20),Z5242,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1849 108),Z5640,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2960 121),(R Z6666 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4386 u93 93),(R Z7630 u116 116),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4799 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5361,Z1197,Z1197⟩,⟨(R u108 Z2287 108),Z5802,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3427,(R Z6861 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z4935 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5458 u38 38) u102 102),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2612 u116 116),Z5994,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3718,Z7083,Z3718,Z3718⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R (R (R Z5041 u14 14) u48 48) u127 127),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u65 Z1704 65),(R (R Z5560 u45 45) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z6404,Z2836,Z2836⟩,⟨Z4038,Z7325,Z4038,Z4038⟩⟩,⟨⟨Z907,(R (R Z5266 u38 38) u102 102),Z907,Z907⟩,⟨(R Z1922 u102 102),(R (R Z5658 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3032 57),Z6737,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4494,Z7713,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4823 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5394 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R Z5827 u45 45) u127 127),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48)⟩,⟨Z3496,Z6890,Z3496,Z3496⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u126 Z1542 126),(R Z5488 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u116 116),Z6042,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3789,Z7140,Z3789,Z3789⟩⟩,⟨⟨(R Z701 u110 110),(R Z5200 u45 45),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1773,(R (R Z5580 u93 93) u127 127),Z1773,Z1773⟩,⟨Z2888,Z6450,Z2888,Z2888⟩,⟨Z4196,Z7461,Z4196,Z4196⟩⟩,⟨⟨(R u84 Z1002 84),Z5300,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2061,Z5698,Z2061,Z2061⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6761,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩,⟨Z4602,(R Z7806 u116 116),Z4602,Z4602⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1316 92),(R Z5418 u93 93),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 Z2498 108),(R (R Z5852 u48 48) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3593,Z6950,Z3593,Z3593⟩⟩,⟨⟨Z497,(R (R Z4975 u14 14) u93 93),Z497,Z497⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5506,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2691 u20 20),Z6138,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3839,Z7195,Z3839,Z3839⟩⟩,⟨⟨(R u1 Z814 1),(R Z5221 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5603 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u57 Z2941 57),Z6572,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4306,Z7534,Z4306,Z4306⟩⟩,⟨⟨Z1077,(R Z5320 u48 48),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6795,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4771,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5346,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 Z2222 108),(R (R Z5744 u38 38) u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,Z6832,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),Z4898,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,Z5441,Z1385,Z1385⟩,⟨Z2564,(R Z5872 u127 127),Z2564,Z2564⟩,⟨Z3663,Z7048,Z3663,Z3663⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5006 u14 14) u38 38) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2807 126),Z6318,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z3974 u14 14),(R Z7263 u116 116),(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨(R Z890 u20 20),(R Z5246 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u108 Z1859 108),Z5644,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2964 121),(R Z6710 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4420 u93 93) u127 127),Z7652,(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4807,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1222,(R (R (R Z5366 u38 38) u48 48) u102 102),Z1222,Z1222⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5809,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3439,(R Z6867 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5462 u38 38) u102 102),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2623,Z6002,Z2623,Z2623⟩,⟨Z3752,Z7100,Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u45 45),(R Z5049 u14 14),(R (R (R Z625 u5 5) u15 15) u45 45),(R (R (R Z625 u5 5) u15 15) u45 45)⟩,⟨(R u42 Z1726 42),(R (R Z5566 u48 48) u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2852,Z6416,Z2852,Z2852⟩,⟨(R Z4058 u14 14),(R Z7409 u116 116),(R Z4058 u14 14),(R Z4058 u14 14)⟩⟩,⟨⟨Z915,Z5283,Z915,Z915⟩,⟨(R u71 Z2013 71),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z6742,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4510 u127 127),(R Z7774 u116 116),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4830 u45 45),Z141,Z141⟩,⟨(R u121 Z1265 121),(R Z5400 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2429,(R Z5835 u45 45),Z2429,Z2429⟩,⟨Z3563,Z6895,Z3563,Z3563⟩⟩,⟨⟨Z472,(R Z4961 u14 14),Z472,Z472⟩,⟨(R Z1547 u93 93),(R (R Z5493 u48 48) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2668,Z6054,Z2668,Z2668⟩,⟨Z3800,(R Z7150 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z758,(R Z5207 u127 127),Z758,Z758⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5585 u93 93) u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6474,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R Z4212 u38 38) u102 102),Z7469,(R (R Z4212 u38 38) u102 102),(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5305,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2074,Z5702,Z2074,Z2074⟩,⟨(R u126 Z3197 126),Z6767,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4646 u45 45) u127 127),(R Z7817 u116 116),(R (R Z4646 u45 45) u127 127),(R (R Z4646 u45 45) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4855 u38 38) u102 102),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u92 Z1328 92),(R (R Z5423 u45 45) u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2507,(R Z5856 u127 127),Z2507,Z2507⟩,⟨Z3614,Z6968,Z3614,Z3614⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4979 u14 14),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1614,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6164 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7203,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z845 65),(R Z5226 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1824,Z1824⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6582,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4316 u93 93),Z7541,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5325,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R (R (R Z5728 u38 38) u45 45) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z6804 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4732 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31272 ok31272)
