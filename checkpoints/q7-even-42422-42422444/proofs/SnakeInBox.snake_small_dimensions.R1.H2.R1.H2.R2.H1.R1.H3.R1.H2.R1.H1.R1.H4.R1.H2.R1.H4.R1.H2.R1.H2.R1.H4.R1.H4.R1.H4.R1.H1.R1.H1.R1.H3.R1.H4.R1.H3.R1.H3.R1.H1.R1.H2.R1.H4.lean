import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351439925272) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 126451354222650) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728659) (lf 82473304375316) (lf 1728659) (lf 1728659)) (lf 3522881)) (node (node (lf 352267) (lf 981870487788011548) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1035947769116541018) (lf 1433647) (lf 1433647)) (node (lf 128108608643239) (lf 13556596768) (lf 128108608643239) (lf 128108608643239)) (lf 9060286475)) (node (node (lf 47830433718291) (lf 1035922479409578028) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307581975) (lf 137999044313114) (lf 34638307581975) (lf 34638307581975)) (lf 2056371) (lf 100060390408199)) (node (node (lf 6375612447) (lf 100062672142390) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 138001460740158) (lf 15235342531) (lf 15235342531)) (lf 3195157) (lf 126450951569419))) (node (node (node (lf 1204363) (lf 774704905868115996) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 8486484164185122619456) (lf 15637733513) (lf 15637733513)) (node (lf 6107586635) (lf 1044943975133790228) (lf 6107586635) (lf 6107586635)) (lf 3391835)) (node (node (lf 385035) (lf 810742495758942252) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 137997836353544) (lf 12819226795) (lf 12819226795)) (node (lf 61030076604459) (lf 96768163708966) (lf 61030076604459) (lf 61030076604459)) (lf 9329115160)) (node (node (lf 18143619751945) (lf 864790088797077556) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814563866) (lf 2056224) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16577781943) (lf 5771837447)) (node (node (lf 10625473221738958618640) (lf 100063074910262) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 47833655337027) (lf 6493884492663606050824) (lf 47833655337027) (lf 47833655337027)) (lf 3211553) (lf 819749693805658136))) (node (node (node (lf 4630683653) (lf 8043600157037493141532) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 7516897352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1859683) (lf 130851950936086) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 1543675923) (lf 94562832302124) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1130500272888872972) (lf 12953460911) (lf 12953460911)) (node (lf 62129856897071) (lf 107763951239216) (lf 62129856897071) (lf 62129856897071)) (lf 85769960259591)) (node (node (lf 120407194837147) (lf 864790092555223092) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 1130496976098770982) (lf 4362592303) (lf 4362592303)) (lf 3187075) (lf 1026926277485690944)) (node (node (lf 8338730055520019054755) (lf 1035927977370370102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 180324806475784) (lf 104462731952136) (lf 180324806475784) (lf 180324806475784)) (lf 3260715) (lf 98964099989528))) (node (node (node (lf 581639) (lf 8412580074508629049372) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 119854284357718) (lf 97318390292645) (lf 97318390292645)) (node (lf 1603336999258325028) (lf 108861986488346) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633)) (node (node (lf 29138736029715) (lf 94565114118188) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 137998642167828) (lf 12282388627) (lf 12282388627)) (node (lf 24696987758) (lf 111063962566726) (lf 24696987758) (lf 24696987758)) (lf 98961818288135)) (node (node (lf 2214830101) (lf 981883682867068980) (lf 2214830101) (lf 2214830101)) (node (lf 106115624304816) (lf 138004279935018) (lf 106115624304816) (lf 106115624304816)) (lf 3227913) (lf 126450683002891)) (node (node (lf 12148121765) (lf 7516782650) (lf 12148121765) (lf 12148121765)) (node (lf 1613965) (lf 738667307118886924) (lf 1613965) (lf 1613965)) (lf 3359031) (lf 1035933474257109016)))) (node (node (node (node (lf 286739) (lf 126451354222616) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8053981242) (lf 15503515811) (lf 15503515811)) (node (lf 1728661) (lf 738671705165398036) (lf 1728661) (lf 1728661)) (lf 3162439)) (node (node (lf 1400971) (lf 1026906484061798428) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1035953265735155812) (lf 7449485359) (lf 7449485359)) (node (lf 135805324288167) (lf 909831583300042784) (lf 135805324288167) (lf 135805324288167)) (lf 98959536357387)) (node (node (lf 84023517438318590189256710) (lf 94566053920812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 1130500273828397082) (lf 105015642841239) (lf 105015642841239)) (lf 1126035161941164210) (lf 981884783653765174)) (node (node (lf 4228112407) (lf 864791189785149494) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (lf 3227927) (lf 8053932043))) (node (node (node (lf 1597587) (lf 810733699665920028) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 8486529200181396406336) (lf 15637815433) (lf 15637815433)) (node (lf 12765570287405265141786) (lf 10066591766) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3514795)) (node (node (lf 1433739) (lf 8486313016404165951532) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 16845438984) (lf 16040583343) (lf 16040583343)) (node (lf 1630361895557480490) (lf 108862791794726) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85765799510023)) (node (node (lf 1261025489527668744) (lf 1026919677798334516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953559213) (lf 138002265882656) (lf 12953559213) (lf 12953559213)) (lf 25233924214) (lf 125353654517818)) (node (node (lf 2617548835) (lf 100062672371766) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 82472499068936) (lf 56630687899719) (lf 56630687899719)) (lf 3195173) (lf 94565113888792))) (node (node (node (lf 11074084997) (lf 819740901605031964) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 119854284357704) (lf 95669055742090) (lf 95669055742090)) (node (lf 7181492323) (lf 909809594409762838) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 3422740499) (lf 94565114003500) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 1130514566540247052) (lf 3691421747) (lf 3691421747)) (node (lf 61030076833871) (lf 130853695766576) (lf 61030076833871) (lf 61030076833871)) (lf 819749693805658119)) (node (node (lf 8043492070650799079562) (lf 98963563282484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 1130511269750145062) (lf 106115691372719) (lf 106115691372719)) (lf 3252619) (lf 105560632983563)) (node (node (lf 55528894275619) (lf 100063612108854) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 9127575560) (lf 58829979607107) (lf 58829979607107)) (lf 3440941) (lf 1026920777309929496))) (node (node (node (lf 1630343) (lf 864776898415689756) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 125352379449430) (lf 103915460059277) (lf 103915460059277)) (node (lf 130307766132901) (lf 130852219371546) (lf 130307766132901) (lf 130307766132901)) (lf 3539321)) (node (node (lf 83417800140907063963435012) (lf 1035922479141011500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 1130493676490096662) (lf 169328347856932) (lf 169328347856932)) (node (lf 974947) (lf 15570911306) (lf 974947) (lf 974947)) (lf 1035926877187244043)) (node (node (lf 103914386186389) (lf 1035926877456089140) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953551024) (lf 1130512369932877872) (lf 12953551024) (lf 12953551024)) (lf 3195149) (lf 1035947770391609434)) (node (node (lf 15369412773) (lf 7114244154) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 7453232280287582666764) (lf 5302214727) (lf 5302214727)) (lf 3359035) (lf 126450682888216)))) (node (node (node (node (lf 1106053) (lf 8053981208) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 105560633049152) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 127553281196052) (lf 52232641372183) (lf 52232641372183)) (lf 3457353)) (node (node (lf 9887580933094851559428) (lf 1035913683719208988) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 125352379498596) (lf 4228243495) (lf 4228243495)) (node (lf 9076870068535266394278) (lf 111056983244832) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 125353386082328)) (node (node (lf 819742003734659206) (lf 819754093060210740) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107989974220161190) (lf 1130512368456482842) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8121147479) (lf 100062672109579)) (node (node (lf 12819095707) (lf 864791191127326774) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 1130534361642156102) (lf 1614019) (lf 1614019)) (lf 3490073) (lf 774704900767711256))) (node (node (node (lf 872488965) (lf 8486313007608072929308) (lf 872488965) (lf 872488965)) (node (lf 127555161342088) (lf 1035933474525855808) (lf 127555161342088) (lf 127555161342088)) (node (lf 1126020317460381850) (lf 93468555034646) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457381)) (node (node (lf 95668115947654) (lf 7084369473998944649260) (lf 95668115947654) (lf 95668115947654)) (node (lf 62126769446957) (lf 137997836861448) (lf 62126769446957) (lf 62126769446957)) (node (lf 1941677) (lf 130853024677926) (lf 1941677) (lf 1941677)) (lf 981870490002604060)) (node (node (lf 50031738724379) (lf 98964100038708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1130496975964553252) (lf 12684992669) (lf 12684992669)) (lf 2056381) (lf 7516667915)) (node (node (lf 3422871587) (lf 981884781439172662) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 9127067656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3162407) (lf 98959939239960))) (node (node (node (lf 11074183301) (lf 85767678803996) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 125352379449416) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369789603) (lf 127553683849242) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 14161191059) (lf 864785692227010604) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1130488178797658132) (lf 3959873587) (lf 3959873587)) (node (lf 7449927759) (lf 12751454270) (lf 7449927759) (lf 7449927759)) (lf 1035922479140667403)) (node (node (lf 1286173) (lf 1035926877187522612) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 1130534359494672422) (lf 105565935485086) (lf 105565935485086)) (lf 3350935) (lf 9060401224)) (node (node (lf 10773132750418740527108) (lf 1026926274868150330) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3211569) (lf 4832313368))) (node (node (node (lf 9739988966106397196292) (lf 85769960620060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 7517061206) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044961022799544484) (lf 909818389160312864) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359103)) (node (node (lf 10537312403) (lf 8486484153190006341676) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 16845553686) (lf 99517816152213) (lf 99517816152213)) (node (lf 679987) (lf 1044946177378304068) (lf 679987) (lf 679987)) (lf 98965375500340)) (node (node (lf 103364630364308) (lf 98964100431924) (lf 103364630364308) (lf 103364630364308)) (node (lf 5570601027) (lf 16845946950) (lf 5570601027) (lf 5570601027)) (lf 3326221) (lf 119856096542810)) (node (node (lf 125905692565637) (lf 119853881704506) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 111060070252556) (lf 7449731143) (lf 7449731143)) (lf 3522875) (lf 125351037157400)))) (node (node (node (node (lf 1597573) (lf 774704902646890524) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 105560230510656) (lf 11208532105) (lf 11208532105)) (node (lf 12618104422856248573974) (lf 108861583835156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244363)) (node (node (lf 11610988677) (lf 85769960947740) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 126451891175526) (lf 11879702695) (lf 11879702695)) (node (lf 9076870067985174806694) (lf 7453367401470543560740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 7516389387)) (node (node (lf 819742003734659206) (lf 8486322028001467220020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1130534358689366042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 974903) (lf 100063611633675)) (node (node (lf 18143888220177) (lf 981884780365283382) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613957) (lf 138004682096734) (lf 1613957) (lf 1613957)) (lf 3277083) (lf 1035913683047514136))) (node (node (node (lf 1409392645) (lf 819740897981153308) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 105561170198592) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376087631) (lf 108861718052886) (lf 6376087631) (lf 6376087631)) (lf 3424615)) (node (node (lf 2214731785) (lf 8486322023603420708908) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 1130488178260787212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62129856929871) (lf 15570649130) (lf 62129856929871) (lf 62129856929871)) (lf 85769020735495)) (node (node (lf 85232590831888008332066826) (lf 8412580087702768582708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 1130511269615927332) (lf 4362592315) (lf 4362592315)) (lf 210014640652382) (lf 105562176553024)) (node (node (lf 15235063971) (lf 1026920777712959542) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 91268592222216) (lf 126457193447558) (lf 126457193447558)) (lf 3309863) (lf 1026919677798285336))) (node (node (node (lf 1105927) (lf 85769020981276) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 7517061192) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1876069) (lf 7453250302382673575962) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 12013756563) (lf 864785693971841068) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1130500273425743892) (lf 12282405043) (lf 12282405043)) (node (lf 16040902830) (lf 111063828348996) (lf 16040902830) (lf 16040902830)) (lf 819754091852234759)) (node (node (lf 15944730714125) (lf 8412697181293080428596) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1130511270018580522) (lf 175926223028272) (lf 175926223028272)) (lf 3547567) (lf 9060679752)) (node (node (lf 15369281699) (lf 119852807815226) (lf 15369281699) (lf 15369281699)) (node (lf 1941707) (lf 7453160222693544607756) (lf 1941707) (lf 1941707)) (lf 3391797) (lf 8053538840))) (node (node (node (lf 9195012228) (lf 85769021210652) (lf 9195012228) (lf 9195012228)) (node (lf 8707655931444491223180) (lf 1026940569324912730) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61029808136231) (lf 1071953475719790624) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 12147990677) (lf 8486529189186280128556) (lf 12147990677) (lf 12147990677)) (node (lf 99517749035156) (lf 1130514567211335702) (lf 99517749035156) (lf 99517749035156)) (lf 2023635) (lf 98964099989515)) (node (node (lf 1302559) (lf 100061329965110) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 16846274670) (lf 14161584323) (lf 14161584323)) (lf 3260687) (lf 125351842578443)) (node (node (lf 30239724199971) (lf 125351439925306) (lf 30239724199971) (lf 30239724199971)) (node (lf 5839151171) (lf 7453367388276404027404) (lf 5839151171) (lf 5839151171)) (lf 3350935) (lf 119853881704472))))) (node (node (node (node (node (lf 286725) (lf 125351842578456) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 126451891093562) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569923) (lf 675621314274443284) (lf 14698569923) (lf 14698569923)) (lf 3547567)) (node (node (lf 614411) (lf 981870488190664732) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 119854284488794) (lf 3288719403) (lf 3288719403)) (node (lf 131407277777095) (lf 770080) (lf 131407277777095) (lf 131407277777095)) (lf 85770966892568)) (node (node (lf 47830836387863) (lf 1035922479812231212) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 1130493676758532122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1859795) (lf 100064618414134)) (node (node (lf 2080595991) (lf 100063074795574) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 138004280098878) (lf 14161633475) (lf 14161633475)) (lf 3227925) (lf 126451891093515))) (node (node (node (lf 1335435) (lf 6715425576528734748700) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 981890278997311552) (lf 11879620745) (lf 11879620745)) (node (lf 6107521051) (lf 1044946174157078548) (lf 6107521051) (lf 6107521051)) (lf 3178845)) (node (node (lf 385031) (lf 810742496698466348) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 1130493675550572552) (lf 16040452267) (lf 16040452267)) (node (lf 1630363545429098570) (lf 7453277330577507614758) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 774704900767711243)) (node (node (lf 1261025489527685140) (lf 98960878813236) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414162721943142426) (lf 138001460477984) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16577773750) (lf 119855827861562)) (node (node (lf 10625612834976808796176) (lf 100063611781174) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 76974940848136) (lf 56629748359235) (lf 56629748359235)) (lf 3244321) (lf 94562832187416))) (node (node (node (lf 4630814725) (lf 8412535038512355262492) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8053768264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6913040483) (lf 7453340372176197894166) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 1812111379) (lf 94563771826220) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 16845471756) (lf 12953460909) (lf 12953460909)) (node (lf 7584211023) (lf 108863462883376) (lf 7584211023) (lf 7584211023)) (lf 85769960259595)) (node (node (lf 120407060603027) (lf 981883680853655604) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592287) (lf 1130500274633703462) (lf 4362592287) (lf 4362592287)) (lf 3195139) (lf 1035933474257109003)) (node (node (lf 1351717) (lf 1035927977907241014) (lf 1351717) (lf 1351717)) (node (lf 180324806459400) (lf 107761266884616) (lf 180324806459400) (lf 180324806459400)) (lf 3309867) (lf 100059450884120))) (node (node (node (lf 1122439) (lf 8486367050803601473564) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 1035953265466703958) (lf 97318390292621) (lf 97318390292621)) (node (lf 195719848296484) (lf 111061009776666) (lf 195719848296484) (lf 195719848296484)) (lf 3449251)) (node (node (lf 29139004465171) (lf 94565516771372) (lf 29139004465171) (lf 29139004465171)) (node (lf 819754100241744018) (lf 1130534358286712852) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 202317723713584) (lf 13288325190) (lf 202317723713584) (lf 202317723713584)) (lf 981883684142137396)) (node (node (lf 2214830093) (lf 8486529193584326639668) (lf 2214830093) (lf 2214830093)) (node (lf 12953567420) (lf 1130534359763107882) (lf 12953567420) (lf 12953567420)) (lf 3260681) (lf 8053768203)) (node (node (lf 11611185285) (lf 8053653562) (lf 11611185285) (lf 11611185285)) (node (lf 1941645) (lf 9395503116) (lf 1941645) (lf 1941645)) (lf 3408183) (lf 105560230330392)))) (node (node (node (node (lf 548883) (lf 126451891093528) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 1026926274868215872) (lf 12282355879) (lf 12282355879)) (node (lf 1613973) (lf 9932374036) (lf 1613973) (lf 1613973)) (lf 3227975)) (node (node (lf 1663115) (lf 1026906484464451612) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1035953266137808996) (lf 3154468903) (lf 3154468903)) (node (lf 128108608413863) (lf 909835981346619424) (lf 128108608413863) (lf 128108608413863)) (lf 9060286488)) (node (node (lf 84023517546408279848181766) (lf 94566053969964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 16845586458) (lf 105015642742935) (lf 105015642742935)) (lf 2023543) (lf 1026920777309929479)) (node (node (lf 6375596055) (lf 8043645207327418089526) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 1130514570432561222) (lf 55530236715075) (lf 55530236715075)) (lf 3277079) (lf 9329115242))) (node (node (node (lf 1597603) (lf 810733700605444124) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 1026926275271098432) (lf 96768164659336) (lf 96768164659336)) (node (lf 137453652033738) (lf 909809593067241494) (lf 137453652033738) (lf 137453652033738)) (lf 3375461)) (node (node (lf 1302663) (lf 810742498443296812) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1130507969201946632) (lf 1450033) (lf 1450033)) (node (lf 13355938164155175485482) (lf 111061815083046) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85771235573788)) (node (node (lf 1269787) (lf 1035926877187293236) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 16845094944) (lf 12953559197) (lf 12953559197)) (lf 3080313) (lf 126452897726522)) (node (node (lf 2885984291) (lf 100063075024950) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (lf 3227941) (lf 94565516541976))) (node (node (node (lf 13221568645) (lf 819740902141902876) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 119854821228616) (lf 94569476931722) (lf 94569476931722)) (node (lf 7181459523) (lf 8781559988681230073878) (lf 7181459523) (lf 7181459523)) (lf 3375473)) (node (node (lf 10134659219) (lf 94565516656684) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 137998105296908) (lf 3959857203) (lf 3959857203)) (node (lf 61030076833839) (lf 7453340386469849055280) (lf 61030076833839) (lf 61030076833839)) (lf 94561892663307)) (node (node (lf 981871590655615114) (lf 98964100153396) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 1130512369261789222) (lf 106115691372703) (lf 106115691372703)) (lf 3260675) (lf 105562445316160)) (node (node (lf 55528894341157) (lf 105557948629050) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 15570370568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3457325) (lf 1035927976698888216))) (node (node (node (lf 1122313) (lf 1026906483658915868) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 126450951569494) (lf 103915728511141) (lf 103915728511141)) (node (lf 128108474179749) (lf 1044943975536443418) (lf 128108474179749) (lf 128108474179749)) (lf 3187075)) (node (node (lf 10182728842672787832836) (lf 94565114232876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347856916) (lf 1130494776001740822) (lf 169328347856916) (lf 169328347856916)) (node (lf 974899) (lf 1900638) (lf 974899) (lf 974899)) (lf 98963160465415)) (node (node (lf 103914386186381) (lf 1035926877858742324) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 1130514568956166192) (lf 1597507) (lf 1597507)) (lf 3244301) (lf 119853881704455)) (node (node (lf 15369281669) (lf 8053768250) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 93467883945996) (lf 6375989323) (lf 6375989323)) (lf 3391803) (lf 7114129432)))) (node (node (node (node (lf 1138821) (lf 6715389547731715719196) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 105561169920064) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248672326) (lf 91269397528596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490121)) (node (node (lf 9887652990688889487364) (lf 1035913684256079900) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 125352379547748) (lf 7449468967) (lf 7449468967)) (node (lf 8781695141208057757862) (lf 91270471270436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 125353654517784)) (node (node (lf 86871553228934) (lf 819754093999734836) (lf 86871553228934) (lf 86871553228934)) (node (lf 1107989974220161174) (lf 1130514567479771162) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8121147447) (lf 100064887128118)) (node (node (lf 12819095703) (lf 864791191529979958) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 138002266046538) (lf 15369543875) (lf 15369543875)) (lf 3162395) (lf 810733698323546136))) (node (node (node (lf 1409359877) (lf 810733701947621404) (lf 1409359877) (lf 1409359877)) (node (lf 127555161325704) (lf 1035933474928508992) (lf 127555161325704) (lf 127555161325704)) (node (lf 745501) (lf 7453277321781414592534) (lf 745501) (lf 745501)) (lf 3539301)) (node (node (lf 1140957193) (lf 819749695013699628) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 138004279656456) (lf 62125695672337) (lf 62125695672337)) (node (lf 1957999) (lf 7453277332776530870314) (lf 1957999) (lf 1957999)) (lf 1026906483658555403)) (node (node (lf 50031738740763) (lf 864790089333997620) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044384964764) (lf 1130500274499485732) (lf 864795044384964764) (lf 864795044384964764)) (lf 1941693) (lf 9329049658)) (node (node (lf 11208532131) (lf 981884781841825846) (lf 11208532131) (lf 11208532131)) (node (lf 13356253318) (lf 909801896485847048) (lf 13356253318) (lf 13356253318)) (lf 3211559) (lf 864790088797028376))) (node (node (node (lf 13221666949) (lf 981870486714007580) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 126450951569480) (lf 26941055131661) (lf 26941055131661)) (node (lf 15504007363) (lf 91269800181786) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 10403111059) (lf 8412580083304722071596) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 137998641659924) (lf 3691405347) (lf 3691405347)) (node (lf 110620845065368920025317422) (lf 15570812990) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94565113888779)) (node (node (lf 18143888236565) (lf 98963160743988) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 1130500274902138922) (lf 105015575691422) (lf 105015575691422)) (lf 3449251) (lf 125353654517832)) (node (node (lf 10773348923200854310916) (lf 105560230330426) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 7453151215494289850380) (lf 14698504387) (lf 14698504387)) (lf 3260721) (lf 126450682773528))) (node (node (node (lf 79791760533807327459983364) (lf 981870486714236956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 8053932118) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062975421309026468) (lf 792726996127137824) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3383707)) (node (node (lf 12147925139) (lf 981879283881033772) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 1130507970141470742) (lf 103915996881045) (lf 103915996881045)) (node (lf 1666396739890462770) (lf 1071984267817238596) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98963563118599)) (node (node (lf 103364630364300) (lf 98964100481076) (lf 103364630364300) (lf 103364630364300)) (node (lf 5033746499) (lf 16845979722) (lf 5033746499) (lf 5033746499)) (lf 3162383) (lf 1035953265466703883)) (node (node (lf 125906229436549) (lf 119854284357690) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 15570403340) (lf 7449862223) (lf 7449862223)) (lf 3211583) (lf 7114244120)))) (node (node (node (node (lf 1204359) (lf 774704903586414620) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 105560633163840) (lf 15637733541) (lf 15637733541)) (node (lf 1794139) (lf 111060607123476) (lf 1794139) (lf 1794139)) (lf 3359063)) (node (node (lf 11611119757) (lf 6715425585324827770924) (lf 11611119757) (lf 11611119757)) (node (lf 12819243183) (lf 8053981290) (lf 12819243183) (lf 12819243183)) (node (lf 15638257893) (lf 7453376408669798318116) (lf 15638257893) (lf 15638257893)) (lf 9329049624)) (node (node (lf 18143619768341) (lf 819754095341912116) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 137999849668640) (lf 34638576050203) (lf 34638576050203)) (lf 7986798679) (lf 105557411708939)) (node (node (lf 35736342732825) (lf 1026920777310076982) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 630578716770140168) (lf 15369543813) (lf 15369543813)) (lf 3293467) (lf 85769020735512))) (node (node (node (lf 2483134469) (lf 7084369465202851627036) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 105561170247744) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376087583) (lf 111060741341206) (lf 6376087583) (lf 6376087583)) (lf 3457383)) (node (node (lf 3288473609) (lf 819749697295401004) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 137998104789004) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62129856929839) (lf 130853293113386) (lf 62129856929839) (lf 62129856929839)) (lf 85769020735499)) (node (node (lf 85232590957989897477251082) (lf 8486367063997741006900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 1130512369127571492) (lf 35738356211759) (lf 35738356211759)) (lf 210014640652350) (lf 105558888153099)) (node (node (lf 11476983971) (lf 1026920778115612726) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7453232278088559411208) (lf 40136939708425) (lf 40136939708425)) (lf 3162411) (lf 1035926877187244056))) (node (node (node (lf 73735) (lf 85769423634460) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 8053932104) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 55531981545509) (lf 7453277323980437848090) (lf 55531981545509) (lf 55531981545509)) (lf 3252619)) (node (node (lf 14161240211) (lf 864785694508711980) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1130507970007253012) (lf 12148170915) (lf 12148170915)) (node (lf 1958062) (lf 13154107460) (lf 1958062) (lf 1958062)) (lf 819754091852234763)) (node (node (lf 1946378261) (lf 8486484157588052852788) (lf 1946378261) (lf 1946378261)) (node (lf 175926223028256) (lf 1130512369530224682) (lf 175926223028256) (lf 175926223028256)) (lf 3383707) (lf 9329115208)) (node (node (lf 99517413499043) (lf 125351037042746) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663117) (lf 6051225687487578062860) (lf 1663117) (lf 1663117)) (lf 3424565) (lf 105558888153112))) (node (node (node (lf 1138699) (lf 85769960734748) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1026940569861783642) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13208400242012121219142) (lf 12751192096) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506559)) (node (node (lf 12147925125) (lf 1026915280154820652) (lf 12147925125) (lf 12147925125)) (node (lf 846776247694688404) (lf 137998776385558) (lf 846776247694688404) (lf 846776247694688404)) (lf 2023603) (lf 98965375615028)) (node (node (lf 2214846491) (lf 981884780365168694) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (lf 3293455) (lf 125353654616164)) (node (node (lf 56628540137507) (lf 125351842578490) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839151123) (lf 7453376395475658784780) (lf 5839151123) (lf 5839151123)) (lf 3375425) (lf 119854284357656))))) (node (node (node (node (node (lf 548869) (lf 125352379449368) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 7517061178) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 6051225691885624573972) (lf 14698569875) (lf 14698569875)) (lf 3178821)) (node (node (lf 1155211) (lf 981870488727535644) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 119854821359706) (lf 3288719399) (lf 3288719399)) (node (lf 131407277777063) (lf 1900576) (lf 131407277777063) (lf 131407277777063)) (lf 94567060045848)) (node (node (lf 47832447000599) (lf 1035922480349102124) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 1130494776270176282) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1859763) (lf 100060390408203)) (node (node (lf 4228112411) (lf 100063611666486) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1130534361105285182) (lf 15235375299) (lf 15235375299)) (lf 3162391) (lf 126453166309478))) (node (node (node (lf 1597579) (lf 810733698726395932) (lf 1597579) (lf 1597579)) (node (lf 15637815461) (lf 981890279399964736) (lf 15637815461) (lf 15637815461)) (node (lf 52232909905947) (lf 8781559987581718446100) (lf 52232909905947) (lf 52232909905947)) (lf 3277149)) (node (node (lf 81605370723245044590002182) (lf 8043591158634331406380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1130496974085505032) (lf 12819226791) (lf 12819226791)) (node (lf 1630363545429098538) (lf 104464745218086) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774704907143184412)) (node (node (lf 1261021641035644936) (lf 98961818337332) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11584834533905444192282) (lf 138001863180320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 25233924214) (lf 119856096297018)) (node (node (lf 10625612834976808763408) (lf 1026920777310191670) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 47834058006599) (lf 81372987424776) (lf 47834058006599) (lf 47834058006599)) (lf 3277089) (lf 1026915279751708696))) (node (node (node (lf 9463472261) (lf 8486322014807327686684) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 1026940568519524424) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7181475939) (lf 7453376400973216923670) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 3422724115) (lf 981879282807029804) (lf 3422724115) (lf 3422724115)) (node (lf 105564995961004) (lf 1130507969470382092) (lf 105564995961004) (lf 105564995961004)) (node (lf 7584210991) (lf 111062486171696) (lf 7584210991) (lf 7584210991)) (lf 85771236081692)) (node (node (lf 120407194820755) (lf 1026919677798449204) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341815) (lf 16845684774) (lf 4228341815) (lf 4228341815)) (lf 3219847) (lf 105560230330375)) (node (node (lf 29140078338083) (lf 100063075188790) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (lf 3375405) (lf 100060390408216))) (node (node (node (lf 1237127) (lf 864776897476165660) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 125351439925334) (lf 103915460059301) (lf 103915460059301)) (node (lf 128108474425541) (lf 10335535130) (lf 128108474425541) (lf 128108474425541)) (lf 3473785)) (node (node (lf 29139004497941) (lf 94566053642284) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1130488178931875862) (lf 1482805) (lf 1482805)) (node (lf 202317723713584) (lf 15570878534) (lf 202317723713584) (lf 202317723713584)) (lf 1026919677798285323)) (node (node (lf 10477894764999764770828) (lf 1026919678603984948) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624304816) (lf 16845766704) (lf 106115624304816) (lf 106115624304816)) (lf 3293449) (lf 1026940571136852058)) (node (node (lf 15369347237) (lf 119852807929914) (lf 15369347237) (lf 15369347237)) (node (lf 15906414733) (lf 909804095509102604) (lf 15906414733) (lf 15906414733)) (lf 3506487) (lf 105560632983576)))) (node (node (node (node (lf 548899) (lf 7517061144) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1035933474257174592) (lf 15503581351) (lf 15503581351)) (node (lf 14094467220) (lf 909808493555613716) (lf 14094467220) (lf 14094467220)) (lf 3293511)) (node (node (lf 1155085) (lf 1026906485001322524) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1035953266674679908) (lf 4228243499) (lf 4228243499)) (node (lf 131407143297191) (lf 127556636950560) (lf 131407143297191) (lf 131407143297191)) (lf 4832034827)) (node (node (lf 84023517546408279781031942) (lf 819754092120686644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1130507970409906202) (lf 135802505322647) (lf 135802505322647)) (lf 991351) (lf 1026920777309929483)) (node (node (lf 6375858207) (lf 8412580088802280210486) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715013) (lf 138001997611078) (lf 55530236715013) (lf 55530236715013)) (lf 3293463) (lf 8053981195))) (node (node (node (lf 7158066364012550996100) (lf 8043591149838238384156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555161342116) (lf 1026926275673751616) (lf 127555161342116) (lf 127555161342116)) (node (lf 137453652033690) (lf 90170020102166) (lf 137453652033690) (lf 137453652033690)) (lf 3391845)) (node (node (lf 1433735) (lf 810742498980167724) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 1130512367248523272) (lf 62126769446959) (lf 62126769446959)) (node (lf 1941733) (lf 11140841510) (lf 1941733) (lf 1941733)) (lf 85770967253020)) (node (node (lf 32437673631771) (lf 98963160514612) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 138004682096672) (lf 12685058221) (lf 12685058221)) (lf 2056411) (lf 126450682773515)) (node (node (lf 3422855203) (lf 100063611895862) (lf 3422855203) (lf 3422855203)) (node (lf 98530627489893313900199942) (lf 6125012661583527231496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260709) (lf 94566053412888))) (node (node (node (lf 10000375941) (lf 864776894657544220) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 125351439925320) (lf 95668988559498) (lf 95668988559498)) (node (lf 15504023779) (lf 738675003700281370) (lf 15504023779) (lf 15504023779)) (lf 3408241)) (node (node (lf 10403094675) (lf 94566053527596) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 1130534357749841932) (lf 3557187619) (lf 3557187619)) (node (lf 7449960527) (lf 108864402407486) (lf 7449960527) (lf 7449960527)) (lf 981879286095626284)) (node (node (lf 981870491076804746) (lf 981883680853770292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550638) (lf 1130514568285077542) (lf 105565935550638) (lf 105565935550638)) (lf 3293443) (lf 105561169854475)) (node (node (lf 55528357404677) (lf 105558888153146) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175328513094792527882) (lf 130851011411976) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3522861) (lf 100062672109592))) (node (node (node (lf 40133852209157) (lf 85769021095964) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 126451354222678) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062977070778040516) (lf 8781541976481743814682) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 94566053756972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 1130496975025029142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 811091) (lf 15973810286) (lf 811091) (lf 811091)) (lf 98965107064884)) (node (node (lf 103914386137229) (lf 1035926878395613236) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 138000521216048) (lf 4765294659) (lf 4765294659)) (lf 3260685) (lf 119856096428122)) (node (node (lf 99517413499013) (lf 1026940568519524410) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 107761535320076) (lf 7449731147) (lf 7449731147)) (lf 3440955) (lf 7516782616)))) (node (node (node (node (lf 1204357) (lf 774704901707366428) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1026926274868330560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 7453232284685629177876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162443)) (node (node (lf 9887652997286160605194) (lf 85769424027676) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449600047) (lf 126451354255462) (lf 7449600047) (lf 7449600047)) (node (lf 9076843046387410583718) (lf 111061680865316) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 126452897726488)) (node (node (lf 100065692762246) (lf 8043600170231632674868) (lf 100065692762246) (lf 100065692762246)) (node (lf 1107986125593821334) (lf 137999044821018) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 974951) (lf 100063074762763)) (node (node (lf 104464276209814) (lf 864791192066850870) (lf 104464276209814) (lf 104464276209814)) (node (lf 15369543875) (lf 1130534361910591562) (lf 15369543875) (lf 15369543875)) (lf 3195163) (lf 981870486713761816))) (node (node (node (lf 2483101701) (lf 810733702350274588) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1035933475465379904) (lf 1400875) (lf 1400875)) (node (lf 23354621980) (lf 104463671476246) (lf 23354621980) (lf 23354621980)) (lf 3359079)) (node (node (lf 2214731789) (lf 819749695953223724) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446929) (lf 1130534357481406472) (lf 62126769446929) (lf 62126769446929)) (node (lf 62129856929895) (lf 108863060230186) (lf 62129856929895) (lf 62129856929895)) (lf 1026906486276390940)) (node (node (lf 50031738707987) (lf 864790090273521716) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 16845668388) (lf 1564735) (lf 1564735)) (lf 16779149500) (lf 8053538827)) (node (node (lf 11476967587) (lf 981884782378696758) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 6272631650169745866760) (lf 126457193447558) (lf 126457193447558)) (lf 3227943) (lf 98961818288152))) (node (node (node (lf 13221798021) (lf 1026906483658801180) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 126451354222664) (lf 24741897609229) (lf 24741897609229)) (node (lf 15504007331) (lf 7453232287984164061210) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 12013723795) (lf 8486367059599694495788) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 1130494775867523092) (lf 3691405331) (lf 3691405331)) (node (lf 1958118) (lf 130854635290686) (lf 1958118) (lf 1958118)) (lf 94566053412875)) (node (node (lf 18143888236557) (lf 98963563397172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 16845717546) (lf 1581121) (lf 1581121)) (lf 3482023) (lf 9329000520)) (node (node (lf 11611185315) (lf 105560632983610) (lf 11611185315) (lf 11611185315)) (node (lf 119860392116362) (lf 666609716973174796) (lf 119860392116362) (lf 119860392116362)) (lf 3309873) (lf 7114014744))) (node (node (node (lf 9740205138888510980100) (lf 1026906483659030556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 8053981270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062977070777794724) (lf 1071950177184858144) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408255)) (node (node (lf 99516339626117) (lf 981879284283686956) (lf 99516339626117) (lf 99516339626117)) (node (lf 103366241173668) (lf 1130511268676403222) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056439) (lf 1071984267951456326) (lf 2056439) (lf 2056439)) (lf 98963563118603)) (node (node (lf 846763051944411276) (lf 864791188308705334) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 2056286) (lf 13356277955) (lf 13356277955)) (lf 3211535) (lf 125351439925259)) (node (node (lf 8412526040113556504708) (lf 119854821228602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728595) (lf 130851279847436) (lf 1728595) (lf 1728595)) (lf 3244351) (lf 8053768216)))) (node (node (node (node (lf 1335431) (lf 774704904928591900) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 105561170034752) (lf 11879637129) (lf 11879637129)) (node (lf 6376087627) (lf 15570468884) (lf 6376087627) (lf 6376087627)) (lf 3408215)) (node (node (lf 774704907278172292) (lf 810742494819418156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 1130485978969063432) (lf 16040468655) (lf 16040468655)) (node (lf 15638249700) (lf 93469628776486) (lf 15638249700) (lf 15638249700)) (lf 8053260295)) (node (node (lf 13745439023113) (lf 819754095744565300) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 138000118136864) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7986798647) (lf 9060286522)) (node (node (lf 35736342700049) (lf 1035927976699035702) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 6051162634893771505672) (lf 15369543813) (lf 15369543813)) (lf 3391773) (lf 85769960259608))) (node (node (node (lf 4630618117) (lf 819740898920677404) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 126450683002952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376054863) (lf 10067099670) (lf 6376054863) (lf 6376054863)) (lf 3359083)) (node (node (lf 3288604689) (lf 819749697698054188) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 1130494775330652172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7584211047) (lf 8781505956480817807402) (lf 7584211047) (lf 7584211047)) (lf 85771235967004)) (node (node (lf 85232590957989897410068490) (lf 864790091615698996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 1130514568150859812) (lf 35738356211743) (lf 35738356211743)) (lf 210014640521278) (lf 105562445103168)) (node (node (lf 12013887651) (lf 1026920778652483638) (lf 12013887651) (lf 12013887651)) (node (lf 180324806475844) (lf 6494019600652427411464) (lf 180324806475844) (lf 180324806475844)) (lf 3195179) (lf 98963160465432))) (node (node (node (lf 188423) (lf 85769960505372) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 8053981256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 195719848542276) (lf 104463939911706) (lf 195719848542276) (lf 195719848542276)) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 94563771940908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1130512368053829652) (lf 12148170899) (lf 12148170899)) (node (lf 16040902830) (lf 15570862148) (lf 16040902830) (lf 16040902830)) (lf 864790088797028363)) (node (node (lf 1946378253) (lf 981883681927544884) (lf 1946378253) (lf 1946378253)) (node (lf 175926222913568) (lf 1130514568553513002) (lf 175926222913568) (lf 175926222913568)) (lf 3178761) (lf 119855827861590)) (node (node (lf 125905692565667) (lf 126450682888250) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 6272586616372495335436) (lf 13624713357) (lf 13624713357)) (lf 3473717) (lf 981890277923356696))) (node (node (node (lf 106507) (lf 8412697168098940895260) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1035947768177016922) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13208400242012121219110) (lf 13153894432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539327)) (node (node (lf 810733704834072708) (lf 1026915280557473836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103366241058964) (lf 138004279771158) (lf 103366241058964) (lf 103366241058964)) (lf 2056419) (lf 100059450884103)) (node (node (lf 2214846487) (lf 1026920777309962294) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1130512370872401982) (lf 13624729795) (lf 13624729795)) (lf 3326223) (lf 125352379449355)) (node (node (lf 10846928735012479320070) (lf 125352379449402) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1794259) (lf 1044943974596919308) (lf 1794259) (lf 1794259)) (lf 3408193) (lf 119854821228568))))) (node (node (node (node (node (lf 286731) (lf 126450951569432) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 8053932090) (lf 12282290339) (lf 12282290339)) (node (lf 1728709) (lf 693635712783958036) (lf 1728709) (lf 1728709)) (lf 3195205)) (node (node (lf 1269899) (lf 8486529180390187106332) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 119854821408858) (lf 4228259887) (lf 4228259887)) (node (lf 135805324288199) (lf 15972810784) (lf 135805324288199) (lf 135805324288199)) (lf 98959536357383)) (node (node (lf 84022336846697872777953286) (lf 94565517049900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 1130496975293464602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1728691) (lf 100064618528822)) (node (node (lf 6375596059) (lf 864791188845625398) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 138001863393348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3211543) (lf 7517061127))) (node (node (node (lf 1335443) (lf 7084360458003596869660) (lf 1335443) (lf 1335443)) (node (lf 15637717129) (lf 981890279936835648) (lf 15637717129) (lf 15637717129)) (node (lf 52232909840411) (lf 84672461881366) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 1302667) (lf 8412526040109193527340) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1130500272620437512) (lf 16040452263) (lf 16040452263)) (node (lf 1630363545428901930) (lf 107763280150566) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819740903416971292)) (node (node (lf 1261025489527685128) (lf 981883680853540916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559221) (lf 138001997414432) (lf 12953559221) (lf 12953559221)) (lf 25233924214) (lf 125351036928011)) (node (node (lf 1335331) (lf 1035927976699150390) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 7453151213295266594824) (lf 56630151028807) (lf 56630151028807)) (lf 3178789) (lf 1035922479140667416))) (node (node (node (lf 10000343173) (lf 819740901202378780) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 119853881704520) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6778806339) (lf 1044943975268007958) (lf 6778806339) (lf 6778806339)) (lf 3244399)) (node (node (lf 1812127763) (lf 1026915279751823404) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1130512367516958732) (lf 1466419) (lf 1466419)) (node (lf 7449960551) (lf 15570698288) (lf 7449960551) (lf 7449960551)) (lf 810742494416699403)) (node (node (lf 711654513434574986) (lf 1035926877187407924) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 1130507971215212582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 3227907) (lf 105560230330379)) (node (node (lf 55528357404707) (lf 100063612059702) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979639883) (lf 111059801817096) (lf 58829979639883) (lf 58829979639883)) (lf 3391789) (lf 981884780365135896))) (node (node (node (lf 1368199) (lf 864776897878818844) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 125351842578518) (lf 95119232770189) (lf 95119232770189)) (node (lf 128108474425509) (lf 15570518042) (lf 128108474425509) (lf 128108474425509)) (lf 3506553)) (node (node (lf 29138736029701) (lf 1026915279752052780) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 137998775877654) (lf 29140480991253) (lf 29140480991253)) (node (lf 24696987696) (lf 130855172161606) (lf 24696987696) (lf 24696987696)) (lf 1026919680415924276)) (node (node (lf 86322065875085) (lf 1026919679140855860) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1130507971886301232) (lf 12953567408) (lf 12953567408)) (lf 3178765) (lf 1035947767908483083)) (node (node (lf 12148056197) (lf 125351037157434) (lf 12148056197) (lf 12148056197)) (node (lf 129755929673868) (lf 91268860657676) (lf 129755929673868) (lf 129755929673868)) (lf 3522871) (lf 105561169854488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053932056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 105560230395968) (lf 15503646887) (lf 15503646887)) (node (lf 52232641470535) (lf 81370168950804) (lf 52232641470535) (lf 52232641470535)) (lf 3342663)) (node (node (lf 80999653353768227677749252) (lf 1035913683316555804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 125351842627684) (lf 7449468971) (lf 7449468971)) (node (lf 9076870068535266394310) (lf 1071965570347876384) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060401176)) (node (node (lf 100615985488019) (lf 7084369478396991160372) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 1130511268944838682) (lf 855784546461073558) (lf 855784546461073558)) (lf 8121147495) (lf 1035927979182309430)) (node (node (lf 10671579287) (lf 8486367065097252634678) (lf 10671579287) (lf 10671579287)) (node (lf 1459205866317692932) (lf 138004280164422) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3408153) (lf 9329115248))) (node (node (node (lf 1089541) (lf 8412526031313100505116) (lf 1089541) (lf 1089541)) (node (lf 127554490237064) (lf 1026926276210622528) (lf 127554490237064) (lf 127554490237064)) (node (lf 137453651968154) (lf 91269531746326) (lf 137453651968154) (lf 137453651968154)) (lf 3424613)) (node (node (lf 1433759) (lf 819749694074175532) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 1130514566271811592) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906676909) (lf 15570616358) (lf 15906676909) (lf 15906676909)) (lf 981870486713761799)) (node (node (lf 32437539397651) (lf 98963563167796) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058205) (lf 1130494776941264932) (lf 12685058205) (lf 12685058205)) (lf 2056429) (lf 7114014731)) (node (node (lf 2886000675) (lf 8412697182392592056374) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 84671522357256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3309861) (lf 819754091852234776))) (node (node (node (lf 11074117765) (lf 85766739279900) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 125351842578504) (lf 1417261) (lf 1417261)) (node (lf 15369789635) (lf 909811792090497050) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 12013707411) (lf 864785691287486508) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 1130485979774369812) (lf 3557187603) (lf 3557187603)) (node (lf 7449960495) (lf 111063425695806) (lf 7449960495) (lf 7449960495)) (lf 1026915282369413164)) (node (node (lf 981871590588432522) (lf 1026919677798563892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 137999850127398) (lf 105565935550622) (lf 105565935550622)) (lf 3318163) (lf 105562445381696)) (node (node (lf 55528894275589) (lf 981890277923356730) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328519692063694858) (lf 1071984263790706696) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 3178801) (lf 100063074762776))) (node (node (node (lf 40133852274697) (lf 85769423749148) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511117) (lf 126451891093590) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062977070778040484) (lf 11140382752) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3416479)) (node (node (lf 99516339626131) (lf 8412697176895033917484) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 1130500273559961622) (lf 169328347742228) (lf 169328347742228)) (node (lf 811059) (lf 7453376426261984362564) (lf 811059) (lf 811059)) (lf 98963160465419)) (node (node (lf 86321998758028) (lf 98963563561012) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 16845881406) (lf 5033730115) (lf 5033730115)) (lf 3293453) (lf 119854821228555)) (node (node (lf 125906229502117) (lf 1035947767908483130) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 108861046964236) (lf 6375989319) (lf 6375989319)) (lf 3473723) (lf 8053653528)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 1035933474257289280) (lf 11879637157) (lf 11879637157)) (node (lf 12618104419007622332438) (lf 104463537258516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195211)) (node (node (lf 10537246853) (lf 85769960898588) (lf 10537246853) (lf 10537246853)) (node (lf 11879702699) (lf 126451891126374) (lf 11879702699) (lf 11879702699)) (node (lf 9076870068535266164902) (lf 15570599972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9060614168)) (node (node (lf 100066162565254) (lf 8412535051706494795828) (lf 100066162565254) (lf 100066162565254)) (node (lf 1107989974220062870) (lf 138004279803930) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 974935) (lf 100064887177270)) (node (node (lf 35736342749209) (lf 100061330079798) (lf 35736342749209) (lf 35736342749209)) (node (lf 1876165) (lf 16846225502) (lf 1876165) (lf 1876165)) (lf 3244315) (lf 1026906483658555416))) (node (node (node (lf 4630585349) (lf 810733702887145500) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 105560633327680) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376087639) (lf 107762206408726) (lf 6376087639) (lf 6376087639)) (lf 3408231)) (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1130485979237498892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7584211051) (lf 111062083518506) (lf 7584211051) (lf 7584211051)) (lf 1035913683047514123)) (node (node (lf 85231410240267290920763402) (lf 8043645206227906461748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1130507971080994852) (lf 35738356244535) (lf 35738356244535)) (lf 7449862207) (lf 9329115194)) (node (node (lf 12013838499) (lf 8486529194683838267446) (lf 12013838499) (lf 12013838499)) (node (lf 15436669062) (lf 6493992579054663139336) (lf 15436669062) (lf 15436669062)) (lf 3260711) (lf 981883680853491736))) (node (node (node (lf 7231862348606289805445) (lf 1035913683047759900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 126451891093576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035953273856082082) (lf 93468823470106) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391859)) (node (node (lf 14161207443) (lf 864785693569187884) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 1130496974890811412) (lf 3959840787) (lf 3959840787)) (node (lf 16040902830) (lf 108864805060676) (lf 16040902830) (lf 16040902830)) (lf 94567329103916)) (node (node (lf 2214830107) (lf 98964100268084) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 1130507971483648042) (lf 35738356162593) (lf 35738356162593)) (lf 3514795) (lf 9329049672)) (node (node (lf 12148056227) (lf 105561169854522) (lf 12148056227) (lf 12148056227)) (node (lf 1663173) (lf 82472767504396) (lf 1663173) (lf 1663173)) (lf 3375413) (lf 7516667928))) (node (node (node (lf 9740205143287027277830) (lf 1035913683047989276) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486564) (lf 1026940568922259546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1892455) (lf 909823886718533664) (lf 1892455) (lf 1892455)) (lf 3441023)) (node (node (lf 10537312389) (lf 981879284820557868) (lf 10537312389) (lf 10537312389)) (node (lf 103366241173652) (lf 1130512368188047382) (lf 103366241173652) (lf 103366241173652)) (node (lf 2023651) (lf 1071967769371328586) (lf 2023651) (lf 2023651)) (lf 98965375549492)) (node (node (lf 103364630315148) (lf 100060390441014) (lf 103364630315148) (lf 103364630315148)) (node (lf 13624713411) (lf 2056424) (lf 13624713411) (lf 13624713411)) (lf 3244303) (lf 125351842578439)) (node (node (lf 1368103) (lf 1035953265466703930) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 7453340366678639755276) (lf 6107619411) (lf 6107619411)) (lf 3277119) (lf 1026940568519524376)))) (node (node (node (node (lf 1597575) (lf 774704905331245084) (lf 1597575) (lf 1597575)) (node (lf 15637815463) (lf 8412697187890150195264) (lf 15637815463) (lf 15637815463)) (node (lf 6376087579) (lf 882786897133862932) (lf 6376087579) (lf 6376087579)) (lf 3490135)) (node (node (lf 385041) (lf 7084360466799689891884) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1130488177992351752) (lf 11745452199) (lf 11745452199)) (node (lf 61030076801067) (lf 7453250308979743342630) (lf 61030076801067) (lf 61030076801067)) (lf 9060679704)) (node (node (lf 18143619768329) (lf 819754096281436212) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629402) (lf 138000520839200) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7986667575) (lf 4832313355)) (node (node (lf 87045020344130017658339344) (lf 100062672257078) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (lf 3178785) (lf 810742494416699416))) (node (node (node (lf 2483200005) (lf 819740899860201500) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7114244168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376054815) (lf 15570485270) (lf 6376054815) (lf 6376054815)) (lf 3391851)) (node (node (lf 1204243) (lf 864785690750566444) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1130496974353940492) (lf 11879702701) (lf 11879702701)) (node (lf 62129856897103) (lf 8781541985277836836906) (lf 62129856897103) (lf 62129856897103)) (lf 85771236016156)) (node (node (lf 87421711769747) (lf 864790092018352180) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 1130534359360454692) (lf 4362592311) (lf 4362592311)) (lf 3162371) (lf 1026926274868150283)) (node (node (lf 15235113123) (lf 1035927976967716918) (lf 15235113123) (lf 15235113123)) (node (lf 1477220814650114056) (lf 96766150443016) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3244331) (lf 98963563118616))) (node (node (node (lf 319495) (lf 864776896133988380) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 119853881704534) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 195719848542244) (lf 107762474844186) (lf 195719848542244) (lf 195719848542244)) (lf 3408249)) (node (node (lf 1220629) (lf 1026915279751938092) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1130514567077117972) (lf 12282388643) (lf 12282388643)) (node (lf 16040902830) (lf 130855037943876) (lf 16040902830) (lf 16040902830)) (lf 98965106786356)) (node (node (lf 18143888187405) (lf 981883682330198068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 138000118562858) (lf 106115691421873) (lf 106115691421873)) (lf 3211529) (lf 125351037157387)) (node (node (lf 125906229436579) (lf 7114129466) (lf 125906229436579) (lf 125906229436579)) (node (lf 1941701) (lf 7453178237092054122508) (lf 1941701) (lf 1941701)) (lf 3522869) (lf 1026926274868150296))) (node (node (node (lf 221195) (lf 8486484144393913319452) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1035947768579670106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13208400238163494748198) (lf 13288128544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9059893259)) (node (node (lf 1237015) (lf 1026915281094344748) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1130534358420930582) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 100059450884107)) (node (node (lf 4228128799) (lf 1035927976698921014) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (lf 3178773) (lf 125353654681700)) (node (node (lf 10847144907794593103878) (lf 126450951569466) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 8781541968785162420236) (lf 1728707) (lf 1728707)) (lf 3440961) (lf 1035953265466703896))))))
set_option maxRecDepth 524288 in
private def p24576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb4250843b010214c429684d30a9216d46e48b05084e0da451144d38aee02940c38181160110ee0408acb169e017c6e483e10b662e1c2a2836f1b5104ce6b7828902660fb425084d30c8e15242da843b169e183602f8dc8887714b43c38a831b920f362138b04826702042968d2505122d3402f8dc90b6a15242bb852d1a4a35bc589828917260fcc0c380a5017a2ca2096c1931ade2de45b28d7509fa13d424c812d0c1a34846e380811b9a0a242968dd7056608ec53e84c307b60f34052813308762c521e6c0811b9a15d42bb85450a92185c2da8dc916960f345a64dc79b8e2a52690c60d025a02046ba8dcd032635bc5bc8b650512348458281af1b9216cc2a285bd047e12841ed8b129a4304b430680811aea373427a84fd0932064c6b78b7916ca0a241ed8dcf169a06bc6e485b30a8a16f411f84b71baa240c6904dcf8a5a12842118a7c9a432d345578dc901763482306c12d1aea373427a84fd0932064c6b78b7916ca0a246c88dcf0c1a020455e8ab91576372405e817b1aed373e1f88ac70c1b094c306412d9aea37340c98d6f16f22d94144812d16622d6c55283f10176373c55f8031157e2c1c6d68b1d02f605546ecc0a50122374e2b9866b0acd373e0968d7516622a945ad8dd307760f845ac4b3181120a841248dcf1b2104b6032812d01120a84126801700f104b66ba8dcd09ea13f424c81931ade2de45b28dad16822c1c5ad83f1120604b46ea48f1810a011404e412d851214c4297852d16c2089c13b8b31035207fc2da85490aee375c09684b7111d04b60968131014a0acc4784dd7896e27fa6eac52d14fe280409888909207019403c8531008a011c0ba460d920212dc481455187da0fc45c5454f8c1e02942a8857c800b16c42dc85410a9e157430680049ba735d46e78dcd16f22d941448b4116b62a941f880bb07b62d741b983af0c1218342a0854f0aba16e403a800303fd37462bb80a49b9f0214150824904ce08aa002c00500e9373602f80611695372e0d3824c9b9306bc0ff4dc78476280259cc5310a0213d418a8b389b8b0dcc20883b09b43009c1264b6996d634945b44d6f810e35ba1e6c373079935d61528d7502f20d4429883689aeb2de46ba82a50a620da41a6835105fe0c2c0c88b6501022bc46d0822116ed366e6928b8c9aeb366c6c88d7516a9370e2c481069b832c446928b129b63031c6d84dbf80e2000408342bb857602926ddc08f056e15a46d7c66d0ba1367604580b09b37367415280851b362de42988daf02f2064c0c88369069a0bfc10c8af11b762d926decdb5014936ee6d68da09b6336c40524db98cb616226dbca37098e28ca6dac5891b67196c2bb4da19552017414480bb16422c2c6d0811f018e36c62bc8d1d020d36be152808500ce02c215dc57b057617562a785d4800b00141d74dad80fe02045834d9d854a14c46ce8dab86d20d426d4c6170799369e33585849b3b2cd46ce8b649b4b01746c24da380ba00d405c811f1ad301c40528d690ab936765bc82a5010a366c5aa81ab0322064c0bc85310a5e09dc1288d9c9b432bc45ba805d07e602926cecaf100ba36741ed8b729b3f19242cc4d9d851e020429683ed094223cc11f85bd0a8a15d405280bd1602109c5954b3986d20d32551cb3915460eec59d4d9b837609326ccc4770761365e142805f014a35b42bb83550a920d342da82ff03f9365633585b09b2719b42ca4d918a6214bc13d827f01120a846c7c1b50499363633586089b1719b42ba414b810e052a6b2cd6502aa02145664d8986a60a6c1b446518a0213d40328067062a19426c3c5410aba01c26c2c0a50b3f15cc2a0859f0341360e0c88d5a9b03162c32485b69aff041c03885850cd615726bac0891ae935f62c681af03fa35ee2a785b89af319d431fc66f0c7d35de2dc80a50a9e15ea6b7c52d1add35d615082489ae7021c6b74d71835e07f26b7c0d3029d35b615b8d6b814a173c6b4c66b0ae5359e11283689acb05440a9815515c62b346b1c04d0139358629683ef07d6357e5c88d251729194605580ad06a515562aa86509abb0e5c2364d5b8a5a341e043814e869f1434683434d869e02bc1a645e78552137a2acc5590bcd34ee69d85e89ab319c46a04d578a1a354c338c55b0ce1355628785249aa7143429e4d379a6e17a26a8c2cb1a9f14a41758d4d8cbe176633785d88aa719842a985ff06b1156e2ad865d0a51352e28d83a90825352616c82f69a8f037c1754d458a1a14a26a1c55b0bf5350628c853c9a7f17ec2f0c6730bc1176e2ed835b0aa617fa69ec6711a7719cc2eb4d3985920baa32cc1050609164632c84f28aaf155c2c84d378ce6197230dc6730c3534d633185da9a67041420a4d31856a06741ae4d2f853e091a696c53909c219c4339864a9a5702240da8d298542091a122c1b504ca0912693c2f1019e03f2692c08b06fa0f52691c32705e9348615c85b10cd6173a68fc3290a693476324858a836f06dc0dc8508876701a41d94d1b853a137268ccaaf084e2ac268bc06906ea0ed268ac06300f1344e19585349a23149c22f8d0f8cbe18b6337862c9a1b13fc685c4b10a69342628384f9031e06441894d078a4e14ec32e8d058ce619c2681c5110a513406289852899ff0ffc200802c99fb0ac42734cfb85a20cdc18e4cf9856209621dec3a90779) (q (ReplayFast.packedGroup 6 0x363e31385c296672ccc5a980891b1d183e3078b189c6706d4719460f86362d8a2fcc5f90c1d38fe04282630491374e6e980a49c7b15d40524e3b81722c6a71cc0c301822c146b78aea9c6f022414f4e359c2a0d72561c15102aa09b45614e33811209841254e1b823a386a6edcddb033d38c66ea856a9c5f031c0834e2d863608f2715c29b06a138a6040823c9c4f064418c4e25819a05da711c33906b115ee2bd856f014a0fac1f78de11651388633a85eb8cde17aa70fc05b017205f40cf81071b72168a70ec6490b81386e0908ae69c33023c70bc5c30c4e15ba136c08504da04ca70ac6610bfd0a7e0dd829f0499384e313854c9c2335bc26d8afb0a6e2bfa707c015008a05dc0a646218cde1882330c6630cc138362bd80a49c172c346b78af29beb35bc585467b8c3e18a433d4d4382360baa11bc2cb05d503a607482371616350c5b74deb849a2d5a6a1cd6f0a62350c6f5850109ea0c4a6a1c50109ea0c4c1aa8d431c1937ae1b084d79a86274a11bc23701d303a428084f51bd637dc5858d6f1c0206441a883150586083c48384d71bea24026f5cdeb0a0213d47058b0d1c220b0c7078d429c23382c5868deb0a0213d41a288bb1c1f0c4410f8b169a870d1419c89908bd3350c2f44e0b9ade37ac28084f50626382c1618e0f1175382e28084f5062637ac70589911c1f0d145b74e0b9bd60ce45b74deb8a0213d446482c3057e274c6f58b0b1ade0c4c7054deb86a2064458540e98a0213d40748deb1bee2c2c6b78e01062a083c50289ff09ae37d26f5c0e91bd62c2a706c33f130137ae28084f51ade0c4c4c08e0d1bd6274a706c53106c535366a682e89c1726046f5c33f16dd08de11b8b0a9b57064c18a42379b562d92074c50109ea03a42f486730bae08dc5858d6f1c0236ac18a8b651c02083c6fb84fd0a5e085c10f846f09ae2de46f58e0703962a24704c4bd151d08de11b8b6e9c0f0b2c1744e059ad62dfa701cb7f07da2e126ffc0871bfd38066fb819106a537fe1258249004e02bc6ad40e981d208de5858345066a0ce411b4df98a1a2ce211bcd6f0a62140427a831306c62642074c31f06420b5c16882cb046e37fc6fc824f161a2aac6b78af31c022b146fd8adb1646046c6b78af3164605f46fd8adb00ba041c2c2858b0cd619242bf85b701d235c401f8b4704322cda700c25504a62cdc1118b669bff37e45868b231ade2bcc05c811f1bfd35be0c78d6e9bff37f402d824f00e215742af866b0cda16c42c08d71168e03a4562825504a62cdc10b8b6681d3021c2968dfb15b603a40a8814d002a02726fdc0870a5a37ea6fec0870a5a00c40198ac515b637ee0668167029937e65858deb9bee06446d58deb06a137de154829b025937ae0c88d6f1bd614c428084f516ca0b041a982f7062a083c4b784d712d237d625e8b789b57064429882ab025a0aa46d54df385a20d1418f4df18552136a2adc2cb063e156c2f44def960e12845894d199a322a7a6f6c283050a2d026e6c3ef07d637326f5c0cd1b05358e0538d629b670b2c6d945498a922b940bd8ae69bd308fc6f3c0a51b1616f22ddc66b0b75379608f80709bc714b45ae8d2516b537866b580310121377e32d85b49bbb04740834ddb8b46375632d856089a7017c2694dcf89422d326e6cb4d1a4a2d2a6e3c05d014a36d40864db788222d3a6d9c2e91a760c7a6d4c6730bd1365e03e82570125364623c841114d535ae2968d251b212e2e51884bd1b6d2ce66a685268a9305f40c18b00825b35d40968b3889a700cc038412d9aea134c09643cd969a11e45c5412d825a0f322a2c66d0ad115066b582b8879b35d45a2412d832635bc0968549079a36b429685411a4a2dca2a0cb7908f206bc02f8b6505122e2c6cb8da9047e16ec2de85410a8a173c2d98d7105fe0d341aa82b7016e36426d4c4c716f1365e5bc847916ca094c6c8c3db158d2cc62968b05162611e46928b108a93064c6b7812d08ee35d45bc8549160a11e45888065076d15265bc83cd094204b4211852d0a91240e682862a8a9312f454143cd832635bc6d6812d16f22d941448d750a5a2d04583805f08f22d6c69283cd16ba2d7c1f68187084e02942b985750aee15042a285490b9e185c2da890303fa0bfc1a68355097a0af2481c52d08f22d6c6928b5d07da1daa099c04f013904b60c98d6f16f22d941448d750a5a04b4692813309a62d045af8b0716ba0fcc04183cd00be2d7c0c38903014a35b42bb83550a920d342da82ff04050f3603280bb016e2a941e68abe9207064c5af8427030e020c02f8d6f049e2cc405280bb016e2a9455f890311e12cc6041805f0aea15dc2a285490c2e16d40ff876b801a0f2a269c089054209245988d9100ca0f32099c193025a35bc5bc8b65051235d409984d309423484582876b169d3486040805f035e372411f8aaf8b661e1e33685bc8ed72de46ba8b65025a064c09984d309420fb411a8081051214c4297852d09fa13d40c384270ed629f4479849104ee089c32380a50aee15245a285b51b91191e05d8aa889a702040c9852d1a4a35bc0328b13169a2e4c0c381af07e6365c05d80b7155e2b241e6c04500f104ce040852d1a4a35bc144825302660ac415983cd16262d345c9818700be37241f98d76887736cc2da43cd8a5a0fb4250843b09a6017c1e6876a89a7) (ReplayFast.packedGroup 6 0x8e417f834d0a620da408f80b902f22dd42cf8b350b6e158432d85a30349167e0508b0b00fe047c05c817900b638cc5618b55033e167c14585a5014a19241f583ef0ada37845b945b780b616da085c31b068d00be1aa810b005d161605780a7034e06bc6f5457b81fe02840ca410b81420bfc1a680ff032901de02d8076805f047c05c80a102f2016c0858239160a01fc71785850b1619ac324855d0af215ec052802f165e16de01a8070805f02e4053805b00e200bc0188abd04da02745a182671bd916360188b328af72b4c5a74239823e02e405081790b6e08e4584858d160638cc2bd8b068b1b047c05c80a102f202bc02d81a91b0215941498627163216e45ad423982f216dc11c811f0172016c71785850cd615742c68ac1006201c22dbc11f01720a146c0458d80b6047c0bc8e2f0b1619242db85850cd6157405c80af0b1a36040388293000600d45518b5b840211dc26f4b3382aa023a551cb631c662cfa2c6c11f02f202e42bdc28b1b01042e0858531014205cc11cc05b023e05e411c8e2f0b0a19ac2ae858b0c9216dc08f80b902f202bc02d8d8100e20a141458293000600d459982011c7e11dc26f8b628473047c05c80a102f202bc6c0828505162c2471f8b06821714c4050817302a2047c0bc805b160a01fc0638e2f0b12196c2cb813902160f6c5a6410b884e2d3a050c179015e029c296819101421634551810b1c762d1c5a78b1b16762d6c5a08dff049a093c013802b029a0f540a88b4d010608e41ab8b431c8e38fc3248abd0ada023a11cc11f167638ec0cf8e1f0b4a38e43248ad50ada37ec0478abc821702bc71b8b75047215ec0854239810201f40418abf07b62d72085ce37154616340c8817900b6042c5ab8b1d0172047c6bf80a50aee08e432d80011b8535fe71b80af052a136c5b142398b1a38dc58e811f01721232085c58d0216047c590410b84722a8c2c6819102f2016c08580011bfa041c1468dbc821708e4551858d02f2029c02d852d0216053405f8d7e847302cc11c4b3780b635a22b4c28d05062d9a085c19102f202bc02d810b04721234052828d051e136c5c2448d80b6361a11cc12b01d202bc05c8abb07b62cdc594410b82a204ac074817900b602cc08582391ad1042e0598b75154616340c881790156016c047856b0ad2196c33685890aea042c0528411051a0a3c5be8b85091a0eda551caa316e9358624684de971f12845c94aa38b1a02840c88179015e029c02d852d154638ec5a38b1b023e2b4c59d8b5b168237fc126824f004e00ac0a683d502a22d340418b8f0cda15a40478abd1c7e2d0c1ab82871ad92e3e2ba85a1014a0cec0cf4b5b81422cec569858d1636047c0c88b471c7605e402d8081051a35a259dc03100662af46fd8ad495a714b46e64aa3815e2a8c2bdc3f307de358426f848d0af62e3a551c58d0322016c55186090cd61574569803516762d6c5914b3b95a600d455186090cd6157471b858d00b62cec58e8b5b8172379259ec29516c52cee551860b0cb615dc0bc808116752cde2508e4c95a72a8c305865b0aee38dc0c8817916aa2b4c0408b3b166d2b4e71b8b5505fe04ac07480af015606cc10a821b15a62dcc25084db16f12cee02d828d164202e40524af386ae0af2569c0af0a5a13f427a8d2509b6123a551c58d15a62bcc551821b16ed2a8e053805b00d614b459e8d2507aa2cec1b5837708222a8c1d64af38b1a016c0c882ff15a62d6c71b8af316a92d6e05780ab014e14b45bf8d2507aa2df4015836b0822366410a4af3810216340bc828d1b462c82569ce37025603a45698af189422d52569c2ff0b1a016c5698af108ee37145bc848d16e12bc605780ab042a137c0d98b3e95a7020c71b858d032205e40578af109be020c71b805b08ee37142468b7d164e2b4c5ad4af1970a2cb45b18ad3851a368a323c3bb075d16366b78af08af702bc24284de81432bcc035858d014202e43238b1e814302846b78179014e016c2968e110522360470d811f15a62cac6fd80cd1576053403e81511b7e16e4313857a9b7f02bc0538d7103fa372c58e4d8180b6159431385b903fa00240018d7e8b1b02840bc80af014e016c70882911b02393c595811f0aca189c2dc8d7103fa372c5af456580b615942c68dbe9b03384414880a102f202bc02d80b901662aec6fd8e3f15a62c7408e80c11ae236040834e4f9c220a440508179015e016c72786490af216dc0fe8203000e11dc05284df1ca30fcc6b04e4f9c2202847238e4e887710ec1014e4f815e14dc726c4db16593846050819102f2029c02d852d1bfa2c8c05c811f00e215742b0866b0cb616142d18e109c9714b419c897a9c932ca46928b269c8f16942c58179014e016c296811f1c23041c05f814d02a206822fbc6490bed02860508af39ade064457980af1c21361e6c385729c8b38fc55b4e438a5a0fac1f78af91a4a2bda050c191015e029c02d852d060237f459180b9023e01c42ae855f0cd619b42b985850ad2390c050828505162d9c5ab8dff1c7e09341278ac5004e023c0a8814c9c870644591811f01722e040bc805b0a5a390c56d80c1021210445be8d2516fe020c1f580a49c87064459180b9170205e4053805b0a5a37ec0668ac5029a01f40a880a507d60fbc6f08b7e9c832d9c1808aee9b17003c0528d8b0a85))) (q (ReplayFast.packedGroup 6 0x2d5a6f6cb4f0a6e2d426f5cb8d0a6e2e426f2c66d0c2e0f2a6f0c50109ea0c4408b4dcd830a2b2c03f800b06e604f418d8b8e9b6b02946da81089b970a0426d4549825605ec2a48b231b8b0c2c1a94dc38a5a370604583d49b7f36fc25e8a049b7f375c5004d61854e35826bbc05b1aed2b1e1e68ac695470a7426d429f8aee196c2da8b6301120a7c5a883350b1a00bc02d8aa3052e06a412681fd003a009c17f830102222bfa5b0c4df090a2d825cbc28705222d0a5c7cd6516b92b2e20f8b748e572b2c03f818506361caa565c0b3171d1cae5cc828f0a5a34945c683f100b602942b9866b0ace1cac5b683db1b0e2b2a395c52d1a4a2e645c683f1051e016c05285770cb616d4395821f172d1cae5cc828f171a00bc02d84fd09ea2d3c24c81af08f2081439582ff0602045c57d4dbd852e38fa6d1c243001204da6c3c2531b352e26045852d1b0e0f521e3c05b17220f1c5c44d9b8062024a6ccc24d003a02240584d87803e02c26bfc08905460934015852d07a935de23b8ae69acb0a8c26d4d5f9732104457f4b3396662d7a5c7c3db15952e2e5ca8537172500be0178b2181722c825c2caff170a031c18d813c96ab38dc5aa4b879a4a2dfc1e7c4a1079d2d6e29b8b8e967b2cb45c28d650636093c09e8009047915f62be80a4964f0f245934b358a5a357a593cb57051e2e12561c0a50ae619ac2ae807493ab047408440a180b6047c084402f805e0284307c21f16ed18160748def16310f4625083d087930a3459e43c7806e0eec03a42bb851a0c6c005800d027a0f2412140a196ca02bc26d82bb005e35d459183c7005e38dc6ba8b25057602846d6817900b614c45bc8ac3014a15dc5808b1d06ca196c18d89d30c16128430243c785762cb402d80a1005e0aec6ba8e37164a2c8c6d68179078e2c742508ac3014a15dc32d860b0c0b2b0c29b84c7014e016c2968b931a4a0f545c6836b06ee18121e3cdad01d22c740bc831b078e16f433685751586029226bcd2517250f1e12082b114090aee01780af09b635d459a802f015e136c6ba853106ca0aec26b8e37164a02846d6817900b614b42978b5b13aa2c645b1860f164e273c4e9827b1ada0f1c1ed8b9493ab02840178e371b5a05e402d89d496b702840178e371b5a05e402d8b8513ab130c6b644d796de0ac405784db005e38dc05089d513a6135c307820f1715275605784db096e2de215dc531005e02bc26d8d7506ca38dc15d8b3513aa28dc11d8b4996c62d5c29b8b5e966b0d5c5b742bb805e38dc05784db1aea2c942988365014205e402d852f05760d5c59a8b0d011a05540b9827b103d0aee6d682bb13aa28dc266860f17092cd61ab8b85166a0fb41f88e04966b02840178e371b5a05e402d85408aa315445c883e917292cae2b980a4964f0d5c18d88be964b15a41438b56805f02bc26d802e958f06bc5734abb8a5a0fac1f78dc08c8f14b41f583ef16fe16166928b7c805f00bc0c985850b1b16341498295168d16365a88291170916165bc8abb005e064c050852d0b0a2d3c5c08b150b1a2d7c18d864707da0fc432bcd9b1725191e2c68b5f035e028458a807f02f2029c02d852d014a15d42bb866d0cb616f4305824309422e4c69283d5171a0dac1bb84790c0b191c5c3458d81422c5403f8179015e02ac053805b0a5a093401581a707aa2e4c1f68ae708ee11e41da8b8c8b0b2aec01781930b1a181432b8ac7164a064c29b8584964b0fcc0bc805b00fe02942b9866b0b9e064c5738537015e029c5ab8b670492093c25e82b88caf00bc0c980a10a6e2c32302c531005e064c2c6836507e602840bc80810c0a2c145868b01161206bc1ab86568b1b0fcc55d80a102f2029c02d852d0b1a03a45828b251b5a2c1c6f780a5094234941ea857716622c441b583770cb62c3c3058646964b02840bc80af0156029c02d824d1c7e00ac0d38ab900fa2b9c23b8479076a2c422c6c02f0326163429b8b228b1b0fcc55d817900b601fc05286050ae619ac2b3802f032614dc03f80af014e2d5c1248e3f049e16345624ac78a6e2d1a304c53716ad18161f98abb02f2016c03f80a50aee196c2da860b0aea19b430b85950ae619ac2b3802f0326029c29686051a4a0f541b5837707b618245938b25158e05546f04b2780fe2d2455e803702aa0242592c05b163711e46e4460980b62c6c5938b2508f2191a302c07f07e605e4302853716fe109c25086088c0b14b43028b2295eb12844f84abb805e064c05080af0a5a02e405d80b316022c8c5958b2d163e2aec71f83db163a1816594831b0942109c4f8402f805e02840bc80af014e016c5728aeb15f601fc59a8e430c0a2bb4126802b15822bfc1498af515ce02ec0598e4515dd2bd6055847708f20ed457b4ae79aee07fa302c02f015e181426d8afe8c0b00bc575828b15f6390c0508ae500fe05e402d860515f2109c2508ae7017202942ba866d0b2a185c304c3d10016055c09c4605814e016c2968d2507aa2bdc1b5837708f22bd401b83bb075e18243358605071d2cd605780a7034e06bc1268aec966714dc5b14ac38a5a0fb41f88e48958302bc26d498b89422d5a32bc29300b602ec05285730aee19ac32d85cf0b6a0af40ff84b508ee2e2a017c02f1641167e337865709e515ee19f8e4a847314b44c58345139d00be017857b168a) (q (ReplayFast.packedGroup 6 0x39445c043c7878e0f4615384da878f04cc1e3864717010f1e565829f061714c4185850109ea0c42185c361047315ec11c423d826608f47288b9907e20fb415ec52d0cad08f60998d65047a378c1f58b5e847b0fbc5af4133853e04cc0968df102672ca414f8acb00fe016c296843b026638dc59280a50aea19b42ca85bd0c2e0af418583d10ca22c9421d807f0a5a0c6c392813d027600240618151047a093c129825113160f1a1e8c30b057a10ec03f805b16520a7c0998e37164a02942ba866d0c2e15cc335856715960f445bc876916fe0f6c6c38ac487a30c2c15e843b00fe016c594829f026638dc59280a50aea19b430b85bd0b2a2b2c296831b0e4a04f409d80090186054411e824f04a609441e385370e550f1e5718acd167e014404e430b96aa04ca15ec133054e0af418584df090a2e0a185c2a700ce2b2c0178b34857b0a9c71b8b60826710ec5948acb00fe016c29681330b1a02942b985750aee19ac336865b0b9e16542de86170b6a0c2c1e382bd16fa2d1c5bc8d2516fe37241e8847706de345c5bd42bd9596163421d807f0a5a0c6c4f8813d001208f41298d6b057a373c5a842bd887601fc565831b027a02fc2968723005e016c6b88dc905fe0af40888b84878f0c2c21d807f00b604cc2c680a50aea19b430b8acb0a5a0f1c5be8b471a4a2dfc3b58d1716f60dbc1e5476b814a15d4336861708ee1dac57343c7826637b4185843b00fe016c099858d014a15cc33585cf16522b2c53e83c70eda02b423b8af1057b14b426384bd057a27c2578c3b7172129f618581331596262c5b1476d811202942b9866b0b9e0f3c57382ff034e15ec1258609849e0ada1e3c0890c122ca2185c43b00fe016c099858d014a15dc32d85b50aea19b42de85950ae619ac2ae8b29073e0c2c1e3831b168e2c6c5bc43c789ea13f424c8acb00fe14b44f88725027a04ec4f7800901860544263823d15c60f1c127825300a60274566430b89ea04cc27e839f0932163421d8b29159601fc02d852d06162d1c5ab8b79011211e453e8ae7034e12dc2c2c24b049e1502185c1331bda04cc21d858d09ea13f41cf8499159614b42c284790eda0c2a2c2cacb073e01fc02d80a50aea19b430b85730cd615741e383d70b0a2e52304c24d15e20922099c43b053e01fc304856902662d1c0d78abc826701fc02d80a50aea19b42de859516522b2c296831b0e4a04f409d800902a208f4127825304a204cc55ecd7709a918263048d6516ad182621d860916520a1c6b28de3168201fc02d80a50aea19b430b8acb09aa1dac6bb46098c120a7c2b48b29159601fc02d852d014a15d433685950b7a2d645a3831b0e4a04f409d800902a208f4127825304a204ce55e8133165d2d662bb865b0b6a016c59ec5491b911826565807f00b635946e58b57030a02943048575077619b45ac85950c2e0f5c6e683cb171d2bc60d3824f15e12ca614f8b64964f14b45b442bd86720af2578c07f00b602942bb865b0b6a2b2c6b681fd05fe15ea53fc47b0b3e18da3b6c4b714f9182603f8b411bf6152623b84d489af2db42088aee861714b454184c714fd0a7e565802f0a5a0a7c03382990616136c5bc80b1099a1db2185c29f053200bc18581850a910c2e14f82991c6e019c565812b005e14c429684d706a20d4c1aa82ff0616136c5bc8609171202c4042876d02e612843588b2902aa2b22304c02f163a2bb408f80c70162387c0428155157d135e593829f053238dc0338acb005e136c26b8af1166a182226bcb791712135c0584b358a5a2dc2304c60916c5262e29b898a964f0a7c14c8acb005e2c9c1a982ff15462de459e8b3516e92cf6593829f005e0a641a9830b1c6e2b2c03f805b15da2e241478af9014a1da47088574966b01fc29680c70822297c2678dc6964f0a7c14c8e37159601fc017805b09b62c9c05285750cda185c59e807f00b60a7c71b829909b62c9c0528067159600bc2968b3516e30c6c39280b0967b2d5c5bc8b890ed22dfa59ac5750cda185c14f82991c6e2b2c03f802f171216145ae4af5814a37942ba44d789ae2dfa578ce371596262e2968b8d16be2e64692831b15ea2e4a395cacb00fe2e645af872b17261da61b983d08ca32df45c38b788b0b0dcc1e5443b830a061c5c0429f853e0a6c0178651159614b421d8b89154602c45a68b7901121db42508b4088770a7c5658aa316f20a6c01786510a5a10ec5b88d2516e602c40448af10ed910ee14f829b005e1944565852d09fa13d41cf8aa316f2126423c876901610f3e21d80a485770a2c6b8429f959614b414f83cf1546380c15d8584879f0a7c5c0829f159601fc017805b0a5a061c551858d16f202942ba866d0c2e0aec5be80691a4a2dfc26b80b1052e0f3a26bc52d0112262c3b642bb96f22d1c29684fd09ea0e7c23c84991c350a7e14f852d154639445cc83f107da135c6f5429f954637b40c2807f00b62a8c2c680a5159614b459e839f1a4a0a7c15d831b16b627c215dc069005e14dc7028b5e853f061403f805b014a15d433686170b7a1654565829f05762cd259ec58d159614b427e84f5093237ac59e84791c3729f425b8a7e967b15d433685bd0b2a0614565807f053e0c6c59e813a85770aec1e54e118cda185a702c089052e02c26fdc05b014a15cc335855d00ea000c57343cf879e) (ReplayFast.packedGroup 6 0x80c5868087029e00a432b81330406382c586852d010e00bc0a780cd15b6047414f84df1bfa03a4041823d168e38dc5ab856909422de415e82a7166d0af61f48d6116f908f609982031c1608f4153c17d164508f614f820316ce04cc7058b0d0a5a021c017814f019a2b6c08e84df09a615743358573050a020c02d80a507d62e02101c29f0266080c15380671c6e15a41e8823d0a5a34940458133005e1c8c296808b005e0f2415e813300b62c245728dad163202ec1f880a50aee196c3058dc306d60ddc58783bb075a104458a43c9805e370c0148112854f04cc11e829f172e14b41018d2501160f14099802f054e2c9c5888b4b017635bc0a780cd159d0a9e14f82030a5a022c01782a7057b053c01483d4854f2e5c15383c50266016c58c8b09160a2cc41f880bb1b860ddc58783bb1bf6001400381fe854f14b46928133005e016c6bf8dc300520ddc6ad8b0f16122c445828b07006e0eec05d80750aba19ac2d88b3c840704cc07482a7040638dc53e8d6f0ed60a9c1018e3714fa14b4043802f029e033414f84df1ade0f2402d82bd15f22b7c5ae8033023a020424680a51ca22e4a15ec2a7040638dc53e852d010e00bc0a780cd053e137c6b783c900b6020c15e843b01490af609980e91c6e135c02d85730cd6157415e84a10c2e2b5a15ec5730cd6157402d861715c5080e099823d053e0a9c15e858d079a14b4043802f029e033426f8d6f162e0a9c2c6829f057a0f342a4820308770fac1f68b98840737fc041852d010e00bc0a780cd017e137c6b7805b014a15cc2bb866b0cb615742c4876d0aa2080c59d8aeb08762b52101c08300b602942bb865b0b6a15cc33585cf0ace093c09980e9057212d45738203000606a4180809315d2099c55b455180b62bbc56c872b168515262968087005e053c06680bf1ade162c56643cd82662c6453e8b0916262c44582808307da08f405d8089026603a402d80a50ae615dc335865b0aba16d41e68ae506020f3c0fe84b5034e16121e6c0bb02660f340658ad109a6048458043cd805e01a408942bd854e0a7c09980e9057a38dc53e8d6f09be1dac1e48a7d0a5a021c017814f019a02fc6b7839f0aa204cc074805b079a020c05285770cb6162426b85490942357c4ea8ae28a93016c56b865116bd135e3b48afe879b016c5ae8af915be2e4c040811d082236d215ec98b054e163414f8485010e35bc26f852d005e053c05f80cd073e154402d83cd014a15dc32d85890a920a9c14f858d090a35bc1e6852d010e00bc0a780bf09be0e7c2a882bd09ae37fc1278564879b13d41cf84fd0932020c5ca8af917260f3420887608acb0e7c27a84fd0932016c5658d6d0a8211e46eb8337079d135e5b58e4115de135c0418dc6857b121426f839f0aa2016c15e8b33158a0204563448582662c2a153c133005e12142b28067054e35845888087016115964c5829f1576021c6b7802f09be14b40a780cd09b60a8c5cb805b0aca2d0459d8aeb15aa2d3c040811d15a635a22b2c29f090a2aec0438d6f005e137c296814f0036033426d82a300522e5c55e8acf076a2bc40d7808100b611dc6bb8dc907d616e457d8ae10c4e0c0408e8564959f2bdc5678adc957b2b5c5678aec95772e5c0998b13160a04cc6b28b07035e020c58480bb047a2c5455d8abc890b00bc2968485010e053c00d8b1b054e02c258dc4851ade262c14f84df0a5a021c017814f019a2e5c26d82a3057a2c5e5a68af195f22b7c567c301023a36024c5c1330479137e05c80bb163d0af61b983e901062e5c2968087005e053c06680bf1ade016c05285730aea15dc335866d0cb615742a185890b6a0af426f854995d62b546db89d489bf14b4043802f029e033405f8d6f00b606bc0078033159e0c046b842bd8a5a021c017814f019a35bc56b8aed057a2d02242c1331626152415384df090a2c5a2a4c29f02662c240998b0509b60a8c58381af07d2020c14380bb00b608f42a48ae68ad315a45928b52857b0474269429f826603a4017852d15460af45868b79010e053c014829f0942195e1ea8b7e853f0af414f829716ad0af6551802f057a38dc14c864713150af6099802f0a5a195c15e808b1a4a1c8e1ea8b110052053a15ec657154616340178723057a191a566c05b15fe2d8c5a88189060235f43b642bd852e04cc11e8ac50b1614dc15e458b8a5a021c017814f019a02fc6b7813301d2016c04183ed09422d0456b8aed023a0c04083858b0c9215e405280b916392b16099823d0a5a021c017814f019a02fc6b7805b16c62e643b680811ca2162c3248579158a0292391c133005e2c4453e80691c09195e5518133005e14b4391808b07aa00a46ad86568e472a8c1cf858d026603a401785510e46191c14b8b3301022d6c565c52d010e00bc0a780bf1ade04cc11e8aff1abe2d441808dc7158b02e459646478a5a191a53ec1330c09262e09980e9005e2c645c48dee8edb016c57f8ae30e562d423b5c18915fe2be43b4c4a115d91cae1808ddc8e4704cc32bcb190a6e2c52328c41113a9191e043814f003602c230bc0330877047403843c79b1a157214fc133005e14b45868b57010e36840a7423d8312063457d8d6f162904ce590829f026604b46f8813382662b2c296823d078e394421d831b13e213345cc457b86ae273a21dc133078e)))) (q (q (ReplayFast.packedGroup 6 0x16fc3c384771baa38f40388077006e0e9c1f083b719dd184601b80708c1714d41f28cf08c1306841bd85a2833f067c1aa834c86e301c40188bf0836f06dc0fa427986e21172022c0451a2909d613c853304e9181e6ea807087ab047c1ea460587a201c21bdc58301d50de61bd83790a1118062f085d68ad316ac2df43cd816e00ec12b8600862f157c2a28090814b32ac05282ff079a332c62d8cb3051a0c6c0d782430b7e377c0fe430f861e13ec18b43cd996e32ac14280a505fe06bc15d85b30f0e090c2b48cce831b06341e64603830e3692300c07d1b75080e03e82028beb017c57343cf80be0f3a2adc5130ab50016030800486ef0a341bb45f3810238b2083c17d020d17c603480b0814305f405045df80fa366a2e8c28b1a41173e0178d1880eb016c03a407180b601c2039c05b00e504de03f813683fb017c0fe423f810208fa09cc07f027104f603f813c875f01841d7408f80fa023a1d6c06107590ec603083b0827701fc09d420180be0802102c05f0409043602e810c8213017408443cb81060f2a048c07d0121025603e80948487020412145918cc616422e6c6630c71172e331862e8b8f19bc2e3459d8cde16722a3c65b0a8d16ae32d85aa8b07196c2c145c38cd62caa29fc66b0a7d16f633586148b73180c30045b58c0617c22d8c6030bbd16be30185cc8b5318a430f45a58c52184a2ccc6530c851656329863a8b27194c308458d8ca618c2279c67309e5162e339863c8b1319cc31a45858c4e16ba2a6c6490a99160632485a48a8719b42a1457b8cda181a2bcc66d0b5113ce32a84f2886b188c21a454d8c4a10d2007c54d001d152e2a5800e8a8f151c00745438a86003a29fc53f001d121605c805b09090d1e18d8185051a0d1a15dc05f057515de0448d2e8aeb0224694457380a2349a122c089048908560338214849b022412642478112091a125c089049510b6296842c885f14b421744318a5a10c2215c52d0855045e03281168233019408c409d810a027208ac0650229044e03281128293021c0a44147810e051a0a6c08702990ede03483b68acb0df41d94561805e2ac22a8c02f155915260178aa489af00bc54e44d3805e2a7a1dac3e30a690e8e15480b0814b02946674241817a030c090815300660e8a085c4ad0a69029608584d7014a3314143824118aa2f7c62c8c4f00fa094c0d78550848309041da8cb6890b376c03843b5850e01940d785490229090603f8287193e2eec6388be9063602ec0aa803104a60902052ccc5014a32da1d1c4d30abe19b42c080ea8223194c2e540a589ae042c2428c6300ca04442b980a482230a1c04081af0636090c2df865b0b6a15842a3805f01860ddc0a98bb3017600cc6e4800f00ea11dc1b583a3076a322a052c287010206bc18d82430b7a19b42e885750b7e196c2da818500be01945d38c0d01760d5c0528dc915e611dc25f8c2509ba02bc2b28110890b0a1c0328bbb18aa31c405d818506360d5c2428c150ae7032c08a44858242054c242819e8ad30c6c6314565817e005418d8081050e021412183770b7a0544336809d0ba2182226bccc51956135c65b44df865a12c413b44d7850e02040d784d709be2f7c62782530aa308fc2de866d0ba2123226fc1af050e2fc464080b704a6055426f4549817e032c1bb854902aa054c5e9454997ca056460644df81020c6c12185c30c4e15bc1bb8001011d1236143848c89af318c0d78081050e061418d82430b7a19b42d084d7190202f41ab81a289af0544478824f0b7a19b42e882871902123605e8357056d0dde040818506360ddc09b4485810216942d086490cda17042ca8da2887736bc2de42419c32090214bc3291a15042e667829718b6328c6598c3300fe061418d80c7052206bc18082430b7e16f42e1865b0cda189c2c485f30b3610ec0858137033631da14bccab196e318c0d78081050e0c6c12185bf0cb616d402f8287052e35c221dc18500be0c0471743d5830602ec1e8c5610cb6168c0d043c980fe0f221e6c4370872371a1dcc06907710f2609e837784860c2e70e8598857b0a4402f8185021635c42da865b0be90a5e6558301187501e633585928097012c03c80928267003c70985b8820f030408d8106812700bc55440799a2a011c04385310a5a383a025cb0b16de14c4049829706ca04cc025806700f1012e297804500960f9a099ce3702650a7e0178ab2852f024c0178297043a2aaa14bc0931546087414f42499bce090a049c093161508e60258d1481272dbc0498b728407095c05b8d6c8127024c211830a83ff017c0ff414f8af20292099c02f0a5a2a945538aa11a320c6c2bd40938406029c057817902662c345898b050106017c1488aa30c0a2c647198dbd04920fb45818ab9049e00ec04980b5160104ce099802f029d04ce0998aa3171504ce27a85310a020c441b181330471080e1018089052e366214fc02f156a14dc55840939ba6024a101c02f04062a8c302829f029e2e2c18d850109ea0c6429682bd084627c426b84a106022d4215ec31b0a5a25ec4c0842709422e62153c839067e213214fcaa3169108f616080b0840701946f0414f955608a45c14133884e2dd2017c133090a00bc0a782a50c8d04ce099814f025a37c40a74133829e04cc017850109ea0a6c1a98df50629053e099802f0a5a) (q (ReplayFast.packedGroup 6 0x190a56cc58b0bad2b5e32f862d08b92b56222845c95a7179c5bc4ab385ba03cc17d4a7d896a11242514725866212c404d827a8e130d8415584e28dc7337c5e683bb19cd1af65dc8ca7077632a2358c44508be134626886328d4f1a9c05346ab810a022425781ef04f91a9e04280890586078413a46a583c20bf2053c0a7157a1aac2198ab10e49196665c8bf304a6331a053c0a715662af421986c4848305ec12040a78d4a2af405386a715621c240988089010e315c11d8712814f19643528abd0a261ac405384330a6a0c9c55886e3011602141f38389072e29f43b240a78a6602a4053835306c51ac655886b10116022404386bd0476315c2118cb694fb072c53e4acf9a0a14ea366c1e908dd1a9655886cd08662af43524acd8cbe176411b4acb8b1a1772563c2c901ca0baa562c085010e05d255ec32b010a021c0b94abb981205545e84ab9868a0d3a55bc65f0bb2381a55ac44508bd196605480a701160d4c025451f8a3e1962559c7711563022c043842e8cdb0cb43364aad84760c8c2528aab8b3217ba336c1e104f9156628983050a521564334454f865219b20dfc54f075906f60de81bf0a112aa604082831c192a9e05b80bd17352a960c881469547145429d4aa18092345254fc4bd14b92a762228d1094fb118c4eacd0f0a4d262e22284608f0f138c3c1c5550cc91e063068d008ee7109c1e5476d84a6023c70b8e288ed712b4236476981120a8405847678a86157a3b0c05d1b6910ee22985210a110ade14182b7087638a23a1c2830356094411f4119831e034c08c472d85b20cbc17b472b89d214e2391cd350bfd1ba611d84b719791b461a28d588d6f026c0bb467385360d4a337c44308bd19b616183688cb7078417a4635896e14ea214c4290f0518861be83b889a316c417444298852197c6a244298c4217ac31686350ee6134403f8081085210341c4872d064613bc22e442980fe020c1fa83fd08521d9a31ac4d11a8a197c2f586350d6e10cc32d466b87fa103231ac6350e59198e19c83208bef01f404085f68cb71d9c32bc3fd0cab0e5c2064653864e07a417e465185920cfc1824649864e14d231ec2d905f115be19382f689a31434294863d0ece14b4041807d0102197c2e385eb0c7e134429a856f0da209740e18781090a12a43b984410c8f0e5c2394643819a051a31ec0df00fe020c21986b701f21ba46a2865f0bb2188417584f1085310a421b87608c7717b469a82368c7312dc253463580fe0204191832105960cd419c86e90e860cbc1b1463185420d42313c62705d518be07b840c8c531144227802c8c4f13ac294462587fa10aa2b7c07f01020cb42b7461f81060204253460d9c2a0d6a2fbc2b104b517c612d81110bdd17062d7825c8adf1cb4374856985960c8a268c4ad0f021dcc242c08301020dc221cc6610c810ebe161836086e31114254432585a20d14192434786ea0eca124c3af078e01d2102c03900ba02d410281071b4e159a102c15f011d067e01b83bb075e0f1c0394195831e034c0a340db89620f9a06cc0d9028d02560a3814b01b610aa03bccb706e2318c2b4807709a202543098626831b064c0894095812a01dc6558569199e13440c681950196081430f819e8487026c0b94205851606bc644831b048616fc6ef8624831b18440c6419f851606bc18d82430b7e17046ef85f7040a0d1c23b819b1a3610e20c6c485051606bc02f860d063609241218d8f0ade063408f8c4907e60fbc6258c45053a17c4042819f17b1063618d828b035e0204615818d1921189e640811f1875189615d861f85fe0452306cc89023e310a268cc1b0242320221cc28b035e017c18d81850492090c2df85c11bbe367c102813b0872134467b43c984de14d20c6c0c7060206341e4438187020dfc28443a7865e0bd2124c081051a0c6c124407780ee0dc62b480b9190101de03b8cb680f30b6417a4077995602542b4807718c601e40c3817b192101e603c83710abe15145f88c81033f00c41d34079851601e42ae81af0b7608fc12785630b02365415d82ff1902067c30f8c1a833f013404e8151033d182e0328193016101e62db8071006e00cc64a826d044a308c0b6802f0c1501de6318485195615a414581af00f201dc121831b17ee00c4038855f0a8a32241d3c155012101de145808100be16fc3c38dd51bbe38f403880770c1a00dc01883a708ee2fe468b8bfa80f30254655856900f2333a311cd3f06b1187e01981530c0901e614581af0102017c18d8079048605442df878704da37546ef8e3d0b6e01c403b860d006e0e9c23b8c991a2e326a2b4c095178e08a46744485830a05ec644431780620c5a1bbc0b3006201c203cc0790aba01c4000800306ed01e618d828d00f216ec24280090485121618d8185026d0f560d5823f0ad2074a04ac09519890e8e0c9806507450c360d080910a8a168204ac095196d090601881550909029618683090a1102566318cab035e0a140528253047e363c2b780b71902055404a40a598c62fc46408cab014a01145e382410242047c30f8c1a848309041ea861f9876184e0c986118196044a1eac241009a05ec05e8613049e02740a883e107aa184466c42418482306a18bc31700e1185e165831c8a97042468e854a84e709cc30ac2710a69184e05e81af00be0a0c040823f0ba2) (ReplayFast.packedGroup 6 0x344228ec2c90a3a13ca5c9c449098e2cf25c8cacb05dd2e3e31f8b84971b148418a4b7b96f634025c5c1cb17130b241744adf87062b7a5c3c1cb05dd2e1622484c709452e0e107849897030aac13b4b7f898e24ea22bc38508ad2df60f2827696f70b246a64b75846e0bac164897c96730ca459c4b738a56197c2ec823705d60b244c0486b826221aa59fcb3f0a512dc65a0834e96df066c5b4462f873218ba5b6c0cd01f92dae19b87808eb300743ac4739803a1ce25b4c33f0f01099e133826304552d9e049853496cb00a46e04b53815e2d4a5b1c12b0ad12aa61558aa896c3083c1884b5f9c6a14a25aec519067e14ea5adc0df025605d25acc4490a1e2c6a5abcd3b0c2d12ae224851509552d5619c8d451a6e185a5a9c24d005637025a8cd3d0a752d3e25e834e81a7063c0698148969b070c2394b4b8c7e2d2632684e0968f145425e8538968734d41774a55896e131c52a4b41896e2c4259fc4970cbd16462b48d3b1c0d12ae2c884aa967b0ea423d44ab8892131c2554577896e15da59dc33913f92ce6161827e8d1f1a3c52c4b35893611ba599c4b7069d2cc631c84b70cf3166433c853a8b2316443204b2f897a2a8a593c3391b651b7e00e86de964300743564b19887218e2589ce210a752c46263896a960f12f455c4001850e0002368c5190da10ec605a83b0960b14545904aa78076365a2bec05f0af915c601c8570826f064c09b476d81a61db2359c0bb154d177e19f8d408ac302cc2ef455180fe14b40418b131a4a2c440408b071c6e2c146bf8b1909fa13d4593414b8a5a0534014814b1b820644025401f80c601a42a8801f0ac11aae19686aa8d4701f404086bb0d4617043594b2d809e07d2595cb290e4d000e23c8002965301fc0408568964f11e424c8428964b0aac1b24b1d839609722e0c485039617043224af3896e138256bc5170a712b3628284949553139c3c1852a800b141c18a400380060012552cce919da128465c475d8a420ee2347c4bd096e294a33fc1a9052207f2338c3fd08590de628483790b47115401645778a1a168a0ddc1bb0aed181e2bc85b28c0b143c2218ad70a4d16ae2b585ab03a5170e2168dc08b4719c429c43b180720ec20fcc5b303fd051e6bd81fe814338a46c78aa8803b007406f8af700c601940508ba9028e1a3c2088bc88143028405c80b3028e0eec5f183e118f9028600e803300e218141ef85630b02018c049801d00ca14d40508c29187a06040d0815f02a62f5c2d18c268143007433f855d1b4e051c06080a11906041e0c584110211028600e80c10aba369c2af8033028e019c02c80a1020e05f41d08411074a150c65681f90b8518162ae8da7028e0eec00e8065186e030466d8c7d082202822fcc41f0271101e158835c828f01a463f8147080e02e400e803300d201942fc8c38828f006c0a880ab003a051c0a9806918c117e60be86048b4702ac00d816b028d160e30385a28ae3057c2b8457d810206bc2a14571816a024226bc5830b2d0ec60af830c862f0e5c236802f8a06103200ec02f003a2bca017c02f003a2c7418b806900c606040498ba5178a2f0c1f7836d0762135c5d183b5159a05b41968b2c89af15c40318059003601f405a803d0afa0a445e0809102a205545528bae8763018c0348bc500ca2ea420883ef015a17e41d8847708f213745e6401f81560194031801f003614b426b8dc31ab610442e7875c96071e0c270402f960600760348067164a32a45938037164a00bc18b80ab00d2019400e8b290172060460c8c390a6a2cac596832d15b62b343028c6102aa2fba596c01b002203f2595c06500d230e405c81510c092ca60348c7e8c0b047c302401d964e00dc5928317015a01a40328059003a30e41ec818b19c22b9c63f84b101060fac05c8247196a0a2c6b44b27964a2c740348cd6964b2c7403283bb162e0eec18b8b1d164a10443474b2580ca30da591c23b19f52c8625e847a963f12f419f8aa2963b0c5c0348065081630646008411181601946008063174a047c3474b0f835e17d2576cacb08c52b360088b0e8b6f144c59c8d38862f018c5e48317077601a46714317862e102c66d43d187a216da203c06900c62f1218bc31700d2306218bcb1d077601946018c1f181e2bb41eb8317180e2b34203842a862f02e41f08bd502aa0c5a58ec06317492c6e29284f30cb916962d28666892f17641774493892e13dc2494b17986e047c63e4b1587763392587c16d01392c3665a825319852c2627884eb08252b8e0d48ae29607019c0318bb896030ce46a94aff86e60f2a566c0ab0036341a2edc5d905d10926566852a801b176c11b4003801a000c1244af780ca018c57b419f86da067a18cc33506312bee28a84bd1a592bde5788af7174a01940318af982362ea257bc06515e22bce0318bb095e32bc408f812118012bc6605811d18512bbe08f8c8295db047408f8c0e95d70d64574c5b90cf91ade19886b68bcb176417545a98b521792573c06900ca018c61c8bc5023e31fa572c06700ca0b6418a4ae3850a17d2002c00503fd1db60c781128be706a414981fe826f0a946e240098a8e16fc11f40018636094c2f98137000200243b645f38b36367c6c7856d0be6000c047476d85061db2570c05d0316383256fc3850a112b760b386428c1b18342954adb82d2))) (q (ReplayFast.packedGroup 6 0xb8e015802905c538661938ab2805f0e5c01786469c2f100c21541dd88a207743234e1383ca191a071c2cf01c60baa6dbcdb71a7d384671885609c1f07dc11541b1835206c41744e0d89de0ba21b9c3c706e5382e2a285709c0b1f040e588049c070b2c11d83228b1316242eb4b81866e33ec1ac8235170109de15582768c6708ec3194dff93aa0e246d64dfd86220c540c98d33022537ee24d844d1abb12b46ae446f83ca12bc2374bab80b62eaa6fcc2cd05d52eae02e806117550f361ab8287079937d62968534989f145c627853c8c1303040be86089bdf0d14168831c9bdb12dc2524deb895a11d2068c0cd01a210b267bc4f919ed000e1f8800298a302cc03a42a385460932116c20f04592a9e27884168ba7057c0ac8c508b571dfc36b81cb0df500ee01d82570b562a9a0d1c1a30b02174a6f3c0cf01f9379619581729bc711ac6e545838b0606926f0c14b09a5377e1e2842a9bbb0b4418f4ddb858e0c7a6c9c8ab046e232a341caf70d0516866c985a0856f06ac12882b683f30a2c0fc4dd784da098c0e04b35889a2cd22bec05d00be0c1a0fcc57d03f1373e022822a9b9b032c08a4dcb80aa07d2592c1e9089a0bd4299846e8e5b03e43964787869e2c943c34709897a19bc481862d066a19343844dc9887a053a6e3c34b06cd3716193807892072cbc481866e84ef11142c6859904ee117a6e1cb4b0945180628c86009b8311e46724ac380b62b0a1b9c3e906e60eb26dec0c302f604e26dbcdb70bf936ee2888d509793037c3354aef987a2bbc5e44db78bd636d6165831e9b6304ac6f9478389c61e0c2934daf859613ca6d6c5d905962f942794da5977211e45e24da3806e1d9e3b380749b430b4419b830284ef312c0e1823504ed2b962908ae49b3712bc01784728cff06f41264133835204cc33f4d998236366206dc09b01b5191e2568646954f02dc553460380fe180a1e8c0b907a136660be81089b2f011c68a465b865a196a6cac32d1a15361e1658d8381ca353a622cc451a7d1b3622686cc95d70ce45754d81810a022c1f34bf78a42083c5fb4001816e00026bfcd930abd145628685149afb0cac0bb4d798a42125268cc39d1a31341e1fe84011a0d35de318819102e510ee16c843a9ae30ce45a88e0684b308ec12c4af9992e2fcc12a8cb895e32bc45d88af917492b6656c84a49adf0e541ff840c9adb094430b4d6b867e0ce44574d6986720c7a6b0c565092533660a18cd89abf08ec18e4d59836a092a6a9c1911a0d042606081089a5334a44564d4d8056009c6c18dc3009506ce20684f90a0e100467f81b31a8f0c540c68310884b17ac2cf8425063d145628b8514827f04fc0b846518a32194269fc33906b518065c486010ca105060a0842c9a7b08ec5ab4d118a4234842844ce999d2344269ac33912ed34ce18a8d2f81ae1422694c931047625c2077c0ef0059349e16d82dd0059346619783951a31348616f82e10059346607c8d0e9a23275c1a289949a1f2acc17d82db00592dfe5bf893c99f30fdc21b8d4a99ef141c1884cf186720cfc4bc4cef86720c72674c33f06722612067c0cf01a214224d6c50d13593386170831096af381c19c8b5699bf2adc6a24cdb86722cba66cc4050859335e19f834e95db2bb41744ccb93221f8c0828a18998b083c07f4cb7846a32da28ac51514dd32de1e284a8996b24140e5896c996711142514ca384622a8411640ff8a2e03fa64ac4371929327e5998c43164b0cd45924c9b98e20bd264cc33f06b132561fb8d32992315340a74b3d896a2cf2645c90b039625ca5a4c62d169116be2d7825e935b145c28c89ac8b47114c2d14c8987fe320218ccbbb005903fe30d8d0507ee10dc20a853d01fe0c62627c67b0829262e206838909a313444c545cb8b9634d417782e901be13bc627840c990733fc640c391081931c60eb81e7005918ce3198cf88acf16f42b34c6198c214aa050c28301412c6e2898b1a98c3343c55a4c5b86b638546814c59878a0dc2567cacf0c95025e04b817698ab04ac0b8472b8e561292627c38908c1177e2ef8d3d171119e633c8c4b888a12922e4c1cb0b920972319cab50b5f16bc3194c4983961ac2622c72305d5163e2ec858e988712dc3c34b5d896e2d7261dc2b109c530de25e84e295c706045714c3397f21e0c6aa45bf8356151c2df8e2888e311342384c2b8a3214ea1cdc4ad0032025c1cd8c0a984b112426384a498470b2428983028d1700743454c1f88a207642394c1b81e2103260ac449096a1292607c5130a22244a606c5130a222622605cdc107cd301e158835898070e1c0164bfb80ba36c2248c521041e113424d849097cb0fd42788be496c314845b04aeb95d614ea56bc43715ad1e1e3c38d4497f312f42704bf7876612525f4cb031a892f966a3840c8bb7176c33a45c9968617225f1c3a916092f7e0e58bd58a1a2f525eccdf905dd2f566a28d110cbe13bc2ed4bd391762b1c3d44bd193722b1c4004bc7936a0cfc5134bbb8a4211542844bb3809a02725d4cd350b960bb45d48460975f0e242064b919722262a5d4c38901be1032571c0bd15c52e9e1fe8ba380aa2e6e028840c9547131c5c28d791545154e2a9852693ab275456a4b99970a35e429cc4c70a2a14e258dc2c916352e5e11a837088f70ea429486650b2a11ea5cac4430a1e) (q (ReplayFast.packedGroup 6 0x141c2064e4b83c20e9a684c50f096a1e0a62dc2c90a26353c614c0df005d2c8615587398662026c258827e86031ce4033806500c600743ac8d090712389470e8b210d16066c1528c2918b61c0c18087809c4b1b7c3ac8bdb01be00743a88dbb0e39387607c832f1bd3103428382f698b70194033830f066a007462d87509a132f6c345840b178701940318bc297b701940318af10d151c1e28885130e0d19fe150867e961b06745af80bb02510c5e2568316897312e42704abb95762c340af815317b500060aa8000989f2fcc0af8c8497f701fc5fd4149810e342462781489aff221421b887a9aab33fc2064c4f8a5a1424202c405080600b21c1c38308753056293865f0c7e1e0c12884a4960712d45818d5491bb23745084ab7902238745048a3b1c4a25ca46eca5d12922d544f0423f835e0a2c11f46c1992235fc019411d823a2f02352c32d0d49163e1f281768b13064406c40038166000a21ccab70a4904e66aa8439182901c646e87a3116622842c78818806700cc05c812100e104d628383ff080231c41d340098662162444686c10d8621741948869065a20dc43d824f113239840e481cf0a2e0ce46f48237189e0e2472586750cfa18b42f585b91c9e11746a086171c4604e4223813505060022725c5170c6a225a6f4c3390bae17646828da90bfa14ec29e86350c2e34fc71184c5098606046f44c4f8672145c11b8be501be10341fe879d110a10dc29e8c4f0cfa046c7254e6186620ca4434832d106e217443d8e070bae341428b8339164e14f4095841f0ce222122c4c33110ba0cb441b887b189a07944498647005e21c444c851b0882037c44b82370b122cf272fc43312bd17961ae8b5f0bfa13ac2f24de9817a37a23e8c84f01ca1f4272ec08504e9396e01080fc907727d4219885c8c4f21a42198a26854f189c153466183aa078c016462786720d1441d45ff86b617f42ff85d90cc2189a72cc0e51c49387670e88109caf0cdc6ee4139867204e2712c19b1739385e10f8e3704e937fe148828d193936f60e18b26827335047118d3f02f604e26a9c1531a7d350619c8db48cff13ec28085070cfd34ce1a28d409a4b11146ff4c9587ee10dc209497182f625c2602c3d31c2d2c962878c0495ff126c59245f9830e17e2000c18500010fa61f48afe9923054c6de449589ea13f426a84950a5a34946f8804a98ab0b846994bef8a2211ea5ddc51719292e7e16f8bba95d30dd45f74971816a2e7a3b4c1910ed10d7e1af8534800b13e4002496f81ee03c42d142ad855a13042714969896612424aec2ab09cd254e19b8832927b0414716492d9c4a354a48dc1b505450b1e163859e90670b4428f47bd8a2e0ce47118ae90a791bc606f8c548dd7113432342b592de25c46a286650aaa139c15582b5127a1bac377c32b06d11bae15a893d12de25c46a2865f0bd630cc4b4883308662574338812b0eda1bac376891b1be624b2376c20f061d1bae09586ed0de2064449680b11be60d2448d42b58f7a25bc4b8850d0a5219942aa84e709c20ab415a84c30a1a14a433485b90dd61bbc4a9892d0672385469f8d57032e10dc6484103820604046c5460d8672183270ac19b1a06385469f4e5587fe387c6404b7d895e0ca41618b7c9597143c30283891aaa197c6d6865c85db117c56582ec9ca7394c54c84c71535394e25b84bd152d2e865d08bc09883321c620811f1799394622a824c969312dc5a48ad4959f2b3c2704de9810237a2727c389072e2b54446458f820a163a176c2cb05d90a966378c2f023e2ee210ac2a5042907e60d781f89c9b041461a413985ce35a406186171ad204e43a14e0d839618b42ec8e0d08bd049e02e805b024d392e2dc8d3e9c930f143124c0381ee102c6014aed85962bb2723c42b029939161c083b29c8712dc625477387d61dca720c051009e05d271fc23b18292aae2528aab06390c6616c843b063107be31481ef19f5343e19681ef1a1d052606681488b1f0394091858f1a7138ee015824a8b5f16bc22f4e39866e066c3c04e3587321032719c3271b8a01446a44e3183361832717c33102e138b629581230aae199a710c32d03c201e270fc029003203f270ec89901ca25ca70dc53306c137de19583629ae7063c6b9448d851612326b5c3fd0a1a10341c489d49a6f0b246c14d35896a1382697cdf706a133ee25784728a8302f42a0430b9bde37cc11f8139861604e263cc389078a036a63bc34505a204142ac4c73847637ba250c19b056231dc63c84a118e5320e641802c98a3141427b8310989b12bc0f28b3486cb0cac1b24b0f864e352215cc28305710a7614e80b08c77035469742b984a20ae2246c081161d0d5e31d8db4834712341ab817f03452cee59d8a2e988b31144c6834513a1311619f833912f930266b588b1068a22fa602c44308fd2f0e58b8bc297df0dfc20640dd83220372005c00b07592f8619f8d34977b083c11846cd895a1b32562c4ad15892ede6808d3719f519b604280890cd92b161cb8d808ecb0cbc07c8ac48d6b1d9421986b4878f00c41e38c50976b13ec282848e974331ec08f8c34823b047460b4b9d8596311255dcabb18092c365f08c4d02b2302212bcb0d17dd094e12b8253173a09445d0425384a609545db4acd89f62b325cfc15503410ebe19483ae84af2e7c5da82571779) (ReplayFast.packedGroup 6 0x1de4127876a95ef16dc6c982b5127e29144974ae7951e26ec47e89fb148a28b2571c2b5115631cc4974acd825602346f2476b867e335c3b58d56948b08ec5db476b899e340433485b919ae0fcc5b48c99030215021c9c44f07261daa4bbc2c30ddd25be2578d1e8ecf07ac0ec802c89e3377c5c24451889e114436842138426136a209cd450cd216e432f85eb0672337c6b68e228757066c5af435b8336340c33485b906b60d0c1a086670aae197430d865f0bb2143c0728d8301c604a45868b3f1bf213c401a876715860eac21e8412928b21ac18a49438a5a0ff428448df808e1032150c2a11ca121ae16c811301960bda368c0fb0da11e06066814c8e4710dc580471f88661fea368c0f3005919864308433143d182621987f68c07381c3918e228b5303c4016455b81e2000a273c339069d138e28686ef05561494332855509cd130e155833506c90c2e08d8608818f070c59040ab8eca04d2032c0651346278c05588710866292c3f78a43015b0b441a2830b0a3d01562b7840d05fa0b7416d805509c502ae0328a511346031c056894b13c602ac52583050bae381c0e180710cc10c161a28da906090c2e2f185eb060b06bc6ee40ab8156278a056c0651346278c0568a4b07fa0d341a287ef0282045c7268a42815b019405689e2818f019407c832f018e0ff4206817707ba18920d7c12b0ce1031e4f18a4b015b268c055c7ef14860d145dd85a91065019603286d1015602b40d783451a8a197c2f58ddd025619c44b783451a8a197c2f58ddd025619c42ec82d1018e10cc0ad82eb128506be0558911107a092407287c4815b266c4a283450ab604ac338886a815725dc491851305921f446a7406582a21b44055832b0986180c0568345018e25242ad824917be04ac06f806511c5031e1a282d10a26351455c8d570cbe197426285eb1a0a17846f78df3060a0c0c0958187018e06bc338830a815b24445ef8bd5015a22ca301c32b133625141a2855b0de20922261c9db12462f7c5ea80ad118102ae0a886d111be02ac6a2865f0cba17642f58d050bc2130c38f851305a2377418e8305060604ac1458183018e06bc55c8d5707e619c4185894914221e042a98d43017a180a185cd571bba144c31a841f12862f7c185471f9a8a197c2f5891117be09246da88b301be04ac71744c39a8a19742f08d0511be278438f89771246272c1a7851317aa308c6ab8b2f0f02154c2618ae28da32b34368496f90de04c452446d1948a25bc4cd86d113421d446a2852d0cbe192431f84b11166267c572c23b1c851b4646f86d0948b2914566c96f159a1fb463b8a40959b144c292865f0bd60d146ab8b331be6107c0958671148d29164b789a1148a2b2c368c6d11341291646f8d450cd216e432f85eb130e03e41978e23056205c4459812b1bb6392a4b7c96f12ee144c4ed89e11a8a1c1c32f852d0c7e365446089df153a310c1288e4292df2784522896f15970cd46fb4a4591be25ba4ecc2c31b9e2ce24ccc15b04911b46599899e891b0d14168850d19ae34045b5865f0cba19a436881810bd617842dc83f31bde0c0c71180bd0919019e25b806692df2ccc4ef486b90d6291246fcbe1130e2f841a289ca837b06f412548cf88862b2a427cc590c49206611d8c4a8f47041461f47698336101a20ac3f7083e10523acc23b06e11d4641e843313311c1e427843313b107b6196840d05f610041ff81ed03b600b212acbd7185a0954618470385963122356cd390d3f037c35b469787121a565f28b1a8d23072c576468b98c20ad2330c661129501a619880688157276c5288a4f1416266c05589448d0b1274341cd15045d1a0611c822e8cc3072c4724653832205c2001c0031aa905260018148880b000c2024135800604d2326c0030cc118ee001896e8c53000c3b445d38006300a2d7c0031a1d07be00181ee8b47000c2d1431980060c622c7c0031b390a76001829c89c7000c641442f800634421c7c0030c5108f6001823c8367000c0d943798006349a180c0031a310b560018d2085a7000c638427780060de2058c003016100b6001802c8333000c67f400d833603940064095812a10ba077c35901b308d41558724815b070c03840ab866e144c1658d4f0ab6154c06f812b056238bc46f407185861ce2034c4b1013609f2033c55504ee138a032c09b02e9018e3268c3a80b3233c3d180710336206200fc0031935007600180f501dd006e31d81128023112459e40038602000c195801f0a6a389407c858f1c39000e008801b000603f45ed40038d3e0c04193800305fa089403380690ade2b3405580d90386194c34f830105860aac57b86830d0a1a4434a84430b5e174c0b18c1080070c0434f80ad00b23714572822509ba33b402c830100ce0194187869f1b8a089419a8ae500221a7c18082c3013a1a5c0318199003a2b9c5f9800317950666033806500c60a92001c2930005016602c8758824b0db41c740598e0e0074294865d0cce17842ab87030d16007418083270d5a0c0400e80df00b22b9c1b1840b066a1a043a88bc30a3e04141b682d505a6048c09281991b451a7e5a7869f0eb12d3e180832706d11c7625686488dbf0014206469f80ce018c00e86df04561c740e18cde8d2f1a7c34b8b4f0d290bee72782fa9cc303e47304e63896a30ea730c3a71c9f))))) (q (q (q (ReplayFast.packedGroup 6 0x23ac4a988c8801f14ac32e85e1181a332c3f189910e8e1d142ac830701c2003c1488146856f0e2c223845c84132aa439c40559bf6082402a8065003e11dc29586690b720adc240831f137622dc3e4898d0ed2210a18fc52b0cd216e433285550cbe18fc3168bdf156a2b5424281c9117a22c43d088130d9222d40e7838b097234c4718819b01ca0c7a240c52b0cd216e432f85d90cba144c2db8b8908c61204072816110061f7c20387a4890300fc2f082c90afa1e5c43a86a30895118e295865f0bb218b4222869715a90ade29586690b720adc20ac90f123a226c3d7876910450ade15b841516ba24fa20acb6f17821efa15bc827178220d20e8c52b0cbe17640e84209803e0ad402a852b0cbe17646fd81d183a22f7c5e8888883a32f4c40e405583a2313424082b7189a14341048c4516660152104c52b0cbe18b410442b7803e11dc34d82b7082a26e215bc52b0cba186c328866b07121434295865d0bc2197c316846305ce15bc3ea82b70f99120600f8c4d0a56197c31682b5181e082449489170f7220bc71c8938841312c454e8ad503860e24206866b1b02140c28383ff1816026402280030412375c11541d1803e037c34d8c4d00ca14ac32f86650cd218b42ec85550b7207445ec85b704922dd46fc883912f2260c4ba87c30dfa1bfc0e78ad5097234c40cd8e3107160c7e2f28e2d050e040a0e8c01f01be1a6c6268c0f0a56197c3168dcd1c3e102c032824f09162a7456a81c300860e2c25886bf0a62365c0e88c0b013209bc07e82330456120424480ce83a318fc24284450bd6106c31283c50aca32cc1b88bab03560a3c0e885a70b5a16ec29f854d1c5204bc16b831f0b3e0fec67889348d7f12c400f8e1f08161afc605804516cd1afe2588df48d372dcc15a45858f920394421448b922e25945e0893881933074295865f0c7e18b432e8477088a2b54242838900860e2c20683f5080213cc08a81ad18020174064800f0b0a35ec0e885b70402304c245822118320eec5d2420d9a2a0832328c69b01ca10cc3fc456f8a1a360c43c88470ca22192240c233090208aa1d5c2b50b6e26443e683ab108d11c66e6811505ba15ba09ac6a501f60b0c09a4301893611c215fc7650601083610682bf0455014e00c809900a6302a34dc79b108e21e45dd88808cb733cc67a83bb179d170e02680471c2e08aa126c27f049a09f226fc0690e72093615f824c826b078426f8e37026911563e689a9108e260470a8990862b10cc42c413583c2345411540779a8a019c332401f803e008619684b10cb6140429a401f803e126c366401f803e008416c8521041e0c4418a81930b85008600f82d90a42083c188831503260cd403b8d2f10d6044c6fe832f0042035c28685250cbe18b422a8055945a200c718888a803f04d43538791064e01dc28685250cbe19742f5805501e603e434d84330d7e1c5c00f89b28e2f1c7c2198a608d7f27cc00fcc0517c2007a02ac791064e015234dc85b112a2124639881e85670fec6c541c1901a1fec3d58a9d19320944427413580ee1434293865f0c5a11dc57381c10eca03e409a840d07122b5435f89c483831434293865f0bd618b423b8b4f056610cc34d83fd08aa1d2c38b8c05153a2f840e181c08e97264c3e789830e670ce471841c18a1a149c32f85eb169e10cc34d82b30c7e11dc602871713aa0e2433586d10c4a08241e28b9703811c5e28686bf856e281234dca83144a26cc4f98a4511e90ace34d874b0d7e1c5c71c873280ef0acc16c8521041e0c4418a819300ee170e193886a80ef0b64290820f06220c540c983351a5e006c3b681130a06110422980cb037a18f40e18d451666355c32f862d085a170c22f8077083a29da159c4770565138e19f8cfd103a38c43d4448d9b160fec20b42b38a1a149432f85eb0cba0acc19386a70f22138c64f8bc3091a211c2198a5f13612f0e3c8832710b210cc4f88a5f980a2f842b780f3003d12361a28df3060a355c20f87f918ee297a20aca6513f231dc40042b38a1a149433485b905662f6c28685250cd216e415b89d31786232215bc5250cba186c32f85eb091a37cc1828a191996105451142b39a8a197c31f850d166612dc6218c451812312c1598a9d056208ec15b4bdb93022f6c45d4baf8562310a22ac44108a6115422e86d1175d306e2838c8117c100763b2801d0722387260bc843086626ba608c81508662312601c6d105a60bf25f0c2db0da238d41bc4bdb93222f5e1588e2297870ac464c4b6b86722cca5aec5130a4a19942aa8af290670d144194aa7820a2a9c28f4791864e141c20083ff003d0cde5228e57066e2dac0ab881b10661e42225c0e103510fe64008b5d0fbd06a62f081050a3e0c1c0d4829103fe16cc2a1844b07f213ca5e0c4b719ad07ce15a8b5d1275077e07c8e61081a07cc0ef4bb7951e2a2c2638cd696232c4415a4651820a19425b4c4331365298663b830514c11c7e182871e969f212444a881f10ce2c8c42d4b3d8592260a58dcc5d199e2f046688c7b182e1b0621386c09187279c4618b8b12f1162615a8935124a228c59189128a1f143c58d43a78a06306c1c740f58b12064432182f6803b03d40f381d7003903d619783a705fa03d41bc401d865e00741bc82f696430e5c6f54b1b8a22144c4d341df83be06623bbc9bb0eee) (q (ReplayFast.packedGroup 6 0x1f2c3b489c08383212441f8011108906b60818007038206b2159c4c717dd070628780650566070415f84490a4a19942aa8d3514360bee263847a857f2d7451941c18a1e149432e85e10cca155432f85eb08660cdc15f82fb03821e9473188028383149433485b90cca155432f863f1a6a070217dc50f0a4a197c21980650cd216e433385570cca155431f862d033638c41ae8127067a0cec17d8bb70cd216e433285950022101c47342fb956a121415b8d3511960abc128837118960fb457a42bf8a1e149432e85e10cbe17ac19b84330cd216e433285550c5a1f4c0cd82bf11f2101c54542bf95aa0e2415f80df0cd627ba15fc93d11d233f453642b38566218c58188668567143c292866505660afc173c5550b2a12d40088c3b10350afe292865f0bd62d3a159cbc111210ab620b80df07ea10320d6c103000e143c29286690b7219942aa8065035a0ab41598e39033623242038a048567138c40642ad8cca165450c8a3114560b9c51b41ad8a4a19a42dc865d0c3619942aa865f0c5a219444a879b0d721aec44788791112207420382ad1a62110c5ca83a9020a2fbc15b81c7039a065c20b84bf0565051e0a384630f2e21d4430895310a9051e41588270f26254c4124103828e040c0f280070a1e149432e861b0cca16540d682bf05f6112410489a11326247442489ab0f9e0ea423d8e311b0614dc58442fb92321f2c4228d8712fd0afe292865f0bb20afc17d82c906862d641cb8be4868720240d4889085f7093c37a893f0de61daa15fc1e50a4a197468286650b2a082462d81f28413112409c84b51a1208d423e82ab04ea07dc6e741ad8a1e14943328595056a316c4cf8847137e27143e689a90752360c2778b04828f040c0f28147072a0e7420581ac828f0cb4559814701f60bea081c0070a1e149433285950cbe17640328209020612041a1888910022b1c15a4103800e127410480650a1e149433285950cbe18fc2ec862d057e112c15b8ab515aa12141c681031326247442489ab13821f3c07183a91c6204cc59241038a1e149432f862d15aa0e3431f8485156a0adc33485b90cce155c3328555097234d448c87cb108a263c4d381c9033634c471880e506ba048c1438102857f149433285950cbe176431682bf156a2b540e184890916116c1d48b2519ca07dc1dc80190d05116e22d89548917116c4b544898a4a197468286650aaa34d423181f2857f0ad42db82bf08b6337468b848907523392244c88f01ca201a22dcb7b0712116c34a42bf90f203943f9420980ca001c28785250cca165410482bf090326ec4db89b90022269215fc065093a143c29286650b2a197c31682bf089726fc4e289a905cf110c5f1420980ca001c104850f0a4a19942ca82e706870d0c1fcca29145a004450a434397821dda173c889100228ac71c89f884130784003849d0a1e149432f862d04120afe56a838903c20cb417d80fb0962345414f853484130cb4559811500ca12742878525041228645188ccb07520edc6234209865a082454a880d112a29c4302819b071224f406f82fa841319746828209163e201a104c209020a2bf46ca42098cba341458f8a6a83df141c5f041df8a2e32520e9c2bf0eca077a081c05d0205071620485d28267017c09941ad8d5616ba0d4c5131a6d068e05e81a2828f1aac0f740118a36004206dc62d17be111456a88b5115e0e242888dac819314ac32e85e117be051c46b40c58f3e2c8c3d840a195aa015655a800f8712070c06440079bf6003c29586650aaa015406280a101be036c00389bb131a1adc0d6400780aa003c06280a101b614ac32e84770a262dec34f80070e7e1f7c0ff8a14800f11dc00381c5059219a42dc865d0bc2341433285550cbe171c0d481d303fe0fe440141ff807e1784164857d0895074e2fb877883531fc43af8a67097234c461d84070976065c08d85f5060d001e3d288e7007e19742f082c90afa197c31f80e1020a06a418380070c3e17cc30381d281b7037c295865f0bb218b432e844515aa2ad45ef846307120b9c5f284f30a221adc45a40a1818a003c29586670aae19942aa865f0bb201542db82491bf20bac27784eb01b626ec4c687c909722c3405081ad916e03b625b8c3a81431c2c4c6852b0cbe18fc1278b33188637b41a180a081b714ac32f85d905d613bc5ec81c3049216dc31f862d15aa2f7c1c488af019301a465b80da818b007c00780650a56015460780c90916010e06f865d0c36197c31f862d02a2111456a8ab5090a0adc1c48043081a0fd427981ad018a03b42bf853f00ba018420b86e08193007c00780c9127e2d7448740c980ca003c295865f0c5a07fc0648ab483ff007c24540c9801e007c29586650aaa197c2f580c90b1207fc48e8cfd113507fe295865f0bb22bdc0ff87b1148a1e7a0ffc65d0bc219942aa895319fa2272064c01f001e070c6078055049e03240ff8209123907fe6e6801f181e14ac32e85e100aa07fc1988739096208a45b341ff81ee1a0c61f81f71b42249408287b0801f37ec00f82b50a5619742f086650aaa197c2ec84770d36003c5158a6513722004547851105922dec08280e70a3e0c1c19d81b103fe16cc2bc8cfd03a5003e00f805500ca1a6c06f82b50a5619742f0865f0c5a11dc5ef8bd5039e072417382b7001e1adc0a3c7a91176) (ReplayFast.packedGroup 6 0x70402f8ab5088a003a055c059000e143c29286650b2a197c31680ab01f2074c2068389018a2b5424040c58cca165422589b880bf26dc56a89be80870164021805f018a24cc5078b7b0b6e118c0e180df005e282a062c00700b20364021805f0a1e149406280c900ca1124332855508aa228473189488193143c292865f0bb2238415a8bdf16f634e41738a4c818b07b4529405f83a60192021c0d900b2001c28785250cba010c156805f0206031406484490a4a19942ca8455028d032615684490a1e11ec1d48b7f0892143c292865d0a3a0fdc1fa846308a21f7c50f8d17020a30e40a08116818b112432f85eb126a06b422883971429017e292865f0c5a02ac07c81d3081a0e2456a8a29142a112417d404380860584064810108920364003850f0a4a017c5f784550cca16540088b1080bf112428785250cca11542aa859512aa398c22d404382c20324080844901b201640a880070a1e149433485b90cba178433285950b26197c2ec81e107522fbc23f84c90996017c0fb81fb008603145c48d3908a2070c1c483bf00d608ac155835906ba0cf409083d0818b1ee44a989288087149432e861b0cbe18fc2f5862d15aa121415b8463008603141c6893d020a065c0ce848c83c3197c2f585d9035a239c4a78b23118506b6231858882c3032408080d900b2001c28785250cbe18b433280ab01f2074c206838915aa15542ca816100222eda0b0c8e71cc6299a080c0c901b20164003850f0a4a04040b085250cbe17640d68b8905ce34e20d6c65d1a0a07ca0b0c5250cba178432f85eb02c206b423180c512a624aa0d6c4290ffe0e544b141018cba178432f862d015603e40e9840d07122b540d640c981b20164003850f0a4a19a42dc865d0bc219942c98101056a2dec2db80c90386037c0f082c9005e19742f086650aaa200453288fb093a2a3c0828c3b057e0c1a0f0c02f1511040605580f9081a0e2468b810103c2074e0f481d283c31274302880114ca2a3c47d83a9080e0efc0908c2081b3001c28785250cca165406c81e1141e28340328a1103ca08220f0c0d900b2001c28785250cba078419886690b7219942ca865f0bd6143c03281e5095e074c5c081ed041227820f6c429128e1fa40ff8a3c83c3178451f87eb12a6277a081c42903da24ea06cc0070a1e149402c8103055a07843328595028e0b2418f8b5907ea036400883a907ee1f9451281050856050466c8565022630e206cc0d914350c7e003850f0a4a19942ca805902060ab40f081470cba10a40f6c7e1072a285a0f0c6650b2a197c316876501f207840f681d307122b541fc42ad8a1e149432e861b0bc21f8c6658a1914620ea45538417083213b429b847a82c325442318a628207001c28785250cbe19942ca865d0bc201640b08103049e1764156831f073a0b245c4857d0386082434c876a863f0ab4003805902c2040c224850f0a4a19942ca80d9063e0ea45f7810508fe0afc24e835b83ca077426f431f889225542318451072e299a06cc13901b2342215fcc3f1b82373457483b8855b001c28785250cbe016408185d9055a1ab43dd42ad855a001c214850f0a4a197402c8161020634140ff81f383e625aa0ffc65f0bb219745c481ff1a710ab6003850f0a4a197c02c81030bb21ab44a841ad8ffe298c4a989f682c30164003850f0a4a197c2ec81030d5a0ad209fc115027e045a081c0f90d490406535880712a627fa02cc0070a1e14943328595020201640b081ad0206261c4c781d1931200444c94103800e040402c850f0a4a19942ca8161020624444cb87c50e0a2674380835a838322e45ef89b68207001c28785250cca1654081810100b2058432f81ad0cd216e42ec865d082a0afc22481c1072e2f946d7850f0a4a19942aa898319fa22ba0e0c50f0a4a19942ca831f090106b628785250cce155c33285950cbe176415a89bf0f9a26444d4899f01ca360c0cd83a905de0eac09484ef08fe070c155806b1c1d058642381c1107901660818101000e143c29286650b2a07440d68059066e24cc0a3c9351276004449f4059800e143c29281030202051c0e8816100b219942aa82ad0fd2398c3f642ad8cd216e432f85d9158e066c203894882c306b40a381030202001c28781d10a4a19a42dc86650b2a0ab40b0844908aa0e763df80110f6905863dd88090f4e16dc0b08406855b149433485b90cba186c33285950cbe1764563819b072e0e7422d840712aa0ea408282ad1279116e451801111550e764b584071151074615a81d1066f2dec2db82e7838630a20a3c1010206001c28785250cba0cdc0a38827102e2dec2db82c91892070c06f802f10c1051e0a380070a1e149432e8101066e0e7422482e7105211561cb845085cf051c003850f0a4a1974080833702060e74224866505ce0e5c41a84518cbe176432e8be50a390e76214883110ee1e641cacb7b03fe16da0a3c0070a1e149432e8101066e17840a34337866e21b2080c101068707a419dc647158a114401743378c361784432879b111e21e41d4833f154d04060818007035a115428785250cca15542ca849d00ca12040e08101131e34d44c941018a1e149433285950aaa197c3168ad5071a0e2415b863f090a2ad433485b908660afc69a89ab0f9e26cc1d48e310cd62c941db8dcd0266040462342bf9172))) (q (ReplayFast.packedGroup 6 0x10340e1838907ae38ac1a882a91076189c07c81cd03ae1184319862b14ea03fc54341d7911a2a4c47f84a1100907461a1801f1ca613540e840dd821e0374189405f99ca017c66e41bd8242101a010c1ed1521007e010801e81f72ecc605401f8686007c04580fb003a075c0e1872d0a1a14940de86650cba19842aa8d0503cd075e07d81d70386022c396801d05b207cc28585250cbe199432e863f0aaa34140de81f103cf07ec0f389fb11161ccc40141fb910e27dc3ff8e1514c503ee045863d01f6007424e86850416365c162823283e70ff44a18457085507c651689d111a628a471f8a2a83df27dc5b58a8a83cf336c25e8c3b118d06f62928a9d0cbe19a431685b90cde2a544ff890117ae28c208ccb69109103e6410843311ed03b643a83a9110d022e0768aa1003a022c19681bd01da0bcc0eb81e703de001c674834d01f22e8408c8b1a83df0f5c00141bd800e02a40de40ed803a07bc11c800719d20d3420582f905ba045407686a1183507be00e81f101f634540f741f19c9e0be20f7c00719d20d346e68ba101f303e440741ed93fa08ec47f41e99562101421641e1976207bc63e41bd89b602241a6878b0dae1cdc3c78ce90dd1027628381e08117022c04e8e1d011503ce3d387ab12061e92045c1bd01e6022c258866c811703cc00e80a90116022416280070f16136c350874f0dae1b14250878e83bb001c67440f381e607a46f440f39b9a03cc00e81ed05a6301400381dc83db03ec17a8379180a00740038dcd03bb07340f681ff000e07720f7c3bb18fd07761538433178d062e0c58c64838f37dc3778d130ce6064409ac3e302e50476112836681f307fc40840f59796321408f8c3e81db047461a40a78482310204ec76501f203b200ec01d064e06f4193813501ea371469182fd014e0b6c07d81dd0722071c07a8d230a0219241178507026a37140f78565076e10ac00f830100ca02740e6c1cd112d071e07a8d230a02192409a82db04963714053832706aa0da41b18299042a087c058801f15820f640e341ed902207cc57740f581ea04d40f640f581ea11c41568327026a0da41b182171a5607c41db8d1b053e19241ec8291195d07c6193836906c60a6c1aa801f09b635840e3caa5038d03d615683271bd20a4c079835506d20d8c155829b069603d4089821703e20edc05881fb0eae1d6c6218754855b0c9c6b3429384da0da2120ca550d1d07761bc81dc83f707ec5e58b15162d07ee5e581fb07763234635824117f90a465528ce5187e33b46c88cea8517330c66083bb177d09561458293052232f20f8c32705b21484188834b05b214844a241a58172069204ec327026a02740de80930c920f7c0f88565076600ac1b48363058237c41238aa4841329a421b8a7a83e729d421b8a8683e30c9c1b482c109b61b8c7298bb50926085c17a41bd9542345407d82fc813b0c9c04e822906d1027609a8327012607c41db83b3068e121c1ff843b15d20e0404e81bd08e20bc41b1833503e607fe4d681fd896e2b3a0fdcbed162e31f41208c5e83e7204453a890b1392041412a41f1812619240f7c32703da0da41128e191a4601e4283850505b61a9c60183d9070d02760428791081a03ec04e41ed864e102c6a480a703d3102c076c39101d906f6044879103790786282838683bb1b4417b41d38a2e2e4a0e8c49d19d9071e51c81c715361e2c19381d115222ddc0e98dc5161e38cc0e1840901e60c643848a9683a729cc40789c708e21e8a0e8cb770e39071e3c581c71b8a2c3c7198227081203cc04983190c9211a424e41c7938e225c4078a73038e07362198a84838f02b450341c1958a0e5c1d3404f805e2b141cb84ad1ade302c027800303ba02720d8c50d096e30520d6cab10d69067621a85bd0795065e6a08d53046d05862208b4c828f2f245ec4141868a2cba08bc02f072e07740f8800280ab111402a89d4820712146598371051e16fa080ce5f106903b60f782f681b700bc32380c981ee03c41c740c5805e191c07b80f1158a0e3a055c95d0e710286114809280bf365c02cc3bb1795003e222800e80870c544f84007800e143c29286650aaa16540218059130e26744cf806500be22cc73189a080bf079410489a080b3010c003850f0a4a19942ca805f018a0744021805f018a1124003850f0a4a19942ca855500b202ac05080c901da0ea423f8bef0996036c32f85d9036207f46bd84c9002222f438a8397020103b645a8e631355036e489801112390326224850f03ca082415989aa8143143c29280a10192036c4588bdf1319036e224850f0a4a19942ca80ed075211fc2c9865f0bb219745f784c9099606c40fe8d7b01b61c3445b810107120ef2080cbef0752149432e861b0cbe17645f28d4b082e2b8429b82af0aa503b64d28bdf1169032622486650b2a197c31689130db61b6448b889b07522fbc55a82b7038e073423f84cb121a07f42d9854307f60b5c2cf40a18892143c29286650b2a197c31f862d01421202007c00f15a9031602f804300b2001c28785250cca15544c880c5019222ec4e280d9897a30ea064c7130191031628780c50a49017e02180ab00b2001c28785250cbe18fc31689bf1232263c02f80d91172270429286650aaa03b206cc70f01930e5c25781e519f6366c60f844f01ee16a202fc9bf136e) (q (ReplayFast.packedGroup 6 0x34d415a41bb83fe21bc52e8203142200740dd8203142200744a48a5d1a8a197c2ec82170386081210bc203142200744a48a5d13c2082e6148248840729746a2865f0bb2007c4a48203040b381c4f0420386aa29746a286690b7207fc43781c313c22374711823504a201a447141ff83fe080c527839714ba10cc524866b01be09244f0420394ba351432f865d0a1a296422289d5071236b44f041ff803e25220ddca4f12922f7c47181bb0386337c4f041bb813612c40348235167223720daca9f14ad065e11d8ad9046d018e706806282ff31cc1a28b1282fb290c51f8d450cca15545798a4082af16e42d885b5032d04de509833913c5047e5ea868a823b18ec2064107836a007c0fa40f983960b2c222812b1a0e380c5d485ec81eb1eb411d87d88017369c6c6841107de002c08340f380b601845e240bb87e60fc467140b1962e047c1dd8c38808f001402380f31542011c058800503ae03cc07a8231095a02ec6ae40f3805e365c07940f58a1a070c0f5846b0366037c08e8525066a197c2ec82ef16e20ad2079c22b095a191c05dc35f18a102c6002830703ae055c07c4047800a011c11082191641011e00280470656042a023c005041e0c1c0dd8047041602c45908217051a2f2c65c82ff1b8e331c308864301760a0c61f8c6701ea07fa058c20b043e371c0584047800a00bc10d8316802f143425e8782802b38143d64005808e05fc00b820f069600540028326802b044c00a8d14808f05fc00b834b047a153c29082ad041e2ef411581f51bc6005402881130dbd005e0bf834b05fe153c09b804501e6088c1148d15190a2fcc00b8015008e15d40898c1d15f2081461f40f381e61274651413781e60d2c11e849d046103ce2a7834906aa04dc0dd80f3008a0874110821917e6321465c828d198e30fc64b828300ba05f410140f3826e03cc1aa821f042e32145e58c3f01ea325c05c803502fa160a079c54f037604dc1038335093a08cc07a81c3165a1964079417f875e37dc178817e845f32a41f78cac82ff0d9c1608363075e1274642828d02fe2a8410e8cf7056505fe66982c106aa0bfc0bf830f045e32bc3b6824518ce0af465c428d876e137467283f119d905fe0dd8cb9051a02045e58217192e00d405c817f15862cdc1db812105523072193cd150472237a13dc6311c5609ea13ac64d04e90c4e2908b82842b0c44189821f0196085407e4307895e07945be8e3713b1092e31083b906fe10aa0b1c67b168d055e195833d1bed03e60eb84ad072e395460f83b9009e394c26a824b081203e443888971126217443d8307104103e626a8e5301f2255c4768a7314de27ac11d844905962ab40ab8c7481f310cc72984d51caa0ee419680f91bea10ac1e28163064e24145018a9704762d2c2534327864e0ea44a589e314b60b2c11d8b99081e12aa0b1cc8f02c6055c5ff8c6d1ac62b6a193c32712122e3c31b40f9950a03e45408a4b060e27d219ece5315a6042a196ca5d121629d454c8a0915360c1e1d48306864f23b447289050022242218fc5250cca155469a4319893611341c98bf683af12440eb82c109b5075e107844d0a42126c248849518aa35e40eb876706ea11b46f88e1a860f08ec65f42fd88ca032217dc1f51b962e6a169c52105a50be65a48c791b850bde70f8ae885eb02140098023010e16ac0fa8aba84bf17742eb81111b52097c5668db485e3083c29086ed19ee3144670811315820d8c24c853305ae0d1c5d9840c85c70cac1a5836285bb110c6ef8dc285b717343278d3485af15941a383e685a72e340658d46857f107c58042bb96820ad2159c681045e237c34142118422351a157c0891cb90ab601382df040e351a150c5d90bd60a82154c40b00bd0a9e205817683a307540f1855b0c99071e04b800683172f2c0e88bf281ef36241b1409782320cac04b80f71a26345404940f7823214bc0e3409781ee025a0c3c1870316309a0c3c183030e30f214ecac105390a8611b86f11b690a7e1fb8a7e8233001c00f850d054227541c4829f0652351433284b100ce0ca42588d0d081a37d406f81190b6e0402150c01f056a0a8414f83290962351432f85d908660a9c69c815b01d2342a153cdf513610a8614f824f1a8a19742f0865f0bd6211c44a82b50592143442c83451bde2c1c2e88302853f007c14f8d450cba341432f85eb0bb2143421982a1054e11144ea838905520ab41a28df30c6a056c6c942ad9b5a226a154cd450cca155457988ca854f2324479830511750a866a2865f0bd618b45ef82b5088a2ad40d88ae312390a7e00f8d450cba3414286829f05420d14153881d0c6a207a153cd450cbe17ac5ef82b518e6208a150c81517be209214fc81317be208a14dc2cb16790a6632f86690bb217ac2dc8196852704c46f04291897a2fba11fcd150472011c335422d869a083c2f3860f1ae905262838148842b01442e141c581e207120dbc01f036d07fe0c18bfa83f7086c70b41f385c62b7a0f8c32b1be907b62778d8283cf0fdc6d740c98a06032420641d7893608b20e3c32b038d04b6161812c83a338441bb4195832a389c32141cd85762abc11f408b81be013e32b804e803f022c16c81d1041e2e3439681950ce2007c045872d003a074429082d9041e0c445c681931a5e2bfc7108dfd0c22140c22082a10c7a) (ReplayFast.packedGroup 6 0xc401a8ca90766006468a4035995a002c01a841100e900e60358033168a00e435e8caf076e120c2438cb11c8a0a541478ca50cfe327201cc0330016329c6568039195232241d940398036027c140803d19560fac0cf847709b232c426081ba8063027c0058c130066329c020803d1956006c0188c2f00722ee40268ca90d7a0242026c28107660edc012860b195e32942418295196100e60188c2f015e0a1c1418289194a32746588089074500c60518281007a32ac0198ca706de002c6098041195a0604041801b018236642a580391772023c5f3804d00623282026c1a70446324c0d580fd193900c601e8cab050e0a0c6528031193900e668e8563009900ce01c82390166314c019841b1ae500ce1a38ca904722ee40058c13007a32ac019855d0b7a0fa2059cbb90016304c01e8cab0d8232b201cc3e100722f9a01ec03d18dd01d603a8c2e815f32841148cae81230dcc03940398016304c0af8039003630bc060837b0016304c2b58570811f002c6098d991c16161a01ec3db007a2f9c2b5856d0a8a01f405a8db90b0202446298565011d024600d8970811f32a4030800b1826006c656822f030200d471e8109050230bc0c7858e809b002c0198c12807b002c60983db0ae22f9a01ac411048500c6656800b1826006c6378629017a06046298153084e06842d08c90801709fc6cb8bb9006a2f9c01880b3003631bc656800b19560fac1b7804d18a600f40478618807b0334655803d0796106c0a6408f9baa0dda026c1550121002e2b2800a806f0dfc7234035807a365c5dc801b168a2ecc2588037192600d41ed853518de32b4655826f04d202e40c083eb0106328464e8283166d00de01e8bb309622d1430a400b84fe31bc65681811b2e2ee405c822f1952018400d83bb006e01cc2ae85631baa002c2c08c2f034a184c3468ca50682374201ec03d17ce05b45a283b4807b09fc01e80b518dd00f601e8151003632b463781810619006e637801b185e046c0268c1280371db400d8bb9009a01d603a80d70472103203acc1318a6054c550804519262f9c657822919420f340c68ca4809b006c6cb8bb8803701ac09082a51826032c00d804d022a0b4c1db404d8242304c035840b194e1af46548037017201342af8074809b15ec092401b80d632b40908c13054a02e45a284fb0a0a01345f3803102260c2416f82d90816329c0c981bf195208bc00d8245195a060405c8155011d006e057801a811f32940188cad00b603540478c9d1bfe04ea047c07d048e0a8c1278cb1011e0a546e941bf8eda314c0aa80910aca32aa0c9c40b194e00c403586bd0aca0ecc3b68cab1c3e314c0a88090822701ac0908c131b9a0a9206ac27f06da0f1c1d6404d80d6048460982a50172016c06a804d1b9903f61318246809b063c629807f03263294057804d010a32b40c080cb05be0b6416a80fd06d605440f4840b022632746ff831b027627942138cab06fa32a411786bd037d04ee21b831b00fe04ec6cf8dc88227099c12340d5854a0354089427f8816329a122c76d18a5090e3b68c2e846b111417c422d847612dc18e8aab0b6a13a433e863482eb05d411a8b62843b08dc2eb8da905960cc40348235064604ac1214215888a19e42758aaa825b0a7439c891b0e49028619c80ee80970f74218400983ca2c8402584af1a3e007c62680a1011a012c0858009025a08541d48a131296278c72c87ee842b02847098c4d089e0ee410a8e5319cd0856709846503ca0862096c9eb12ae287472c87f48143384c27b850503ca0d6c626804b095e00bc68f801f0a561974682800701be1434050801f0a760cd410a40a18142131c25b82bb04922802050c2b5049236fa025c4af09fe13d427e85010a6231340f2846f09aa0874096804b07ba028413f412d8a0213d40968d2f069a08b46d5423196a6356a046c08d140503be35b80df046e175c2ec8da90bfa03bc30b40c7846e0b9c703408d851a023451a82e5048a0aac0638b57046a08c4392890504762a5a063c245011a28d415680c7120a0ac454c40c7818e0912156c2e504610916172808d146a0ce41ac86030bfa17642f582370c2e037c11a81c3046201a465a802f151908c60468a35067225b4449800d101505fe19c809b02fe17f42ec85eb046e2d6c6da417f9c460aac1218739025636f2046ca0302fe0234257832904620acc449423182fe02342578e5309aa2de4689408d951a2a5c222808d13860b447298519068a14ec33a85eb0c7e167c65983f5078a10845408db1086105fe00f896d02fe224c482808d13862a5c501880b158e175c6d48c7282ff0a34482817f0bae36a44828a970462280a0bfc245151a02345c589c281f314640bf408d855a1cb44b6808d152e03e42a7890481f30ab450182371a7608c2046c0df055a0cac0b8812b1afa2c3c4b68a0301360234482834b152e091407c8a8c855b007c15642b3886637d454042ad92da224c172878508662a042968046851b007c4b64245848a00744b6424586562a5c501823b095a37d454082310bde16d42cc867d1532394c31c841d0e5508c6165823b15960c72046c96d06ca0aac19581770d6e02344828a97140608ec2f88e02844302e46c2421d88e614bc28442198602135210bc01f056902461b787730ace0242102c49d1839080e1ed85ce83ff)))) (q (q (ReplayFast.packedGroup 6 0xb40058e3b09aa020417f80290c2202940bc82550002090405d808305161acc1e7400197ea332465d8cd5190e00046344083848211e414581e104ae068c666402980f2002c0798187014e0a2c0f086e30d660a1405d83cf1b0a02c401440819b2e12b41cb83e700ee148c0f9407f801201a42338dfb00a22b146f38523008e0cca03bc4ad06760bcc5b34069872e12b423a8069072601dc07d407d8a660f94153407b81be033203cc07900f601fc040807d1a8a197c2f586630e5d01f60b6807900f60d546a2865f0bd6058203dc07b0a5601e203dc07b0e62007c32f85eb1652032a03dc16300f6197c03c80970bd601f4386872700fe0204192407d80fa034c4b7407d8cbe18fc04180810c7201e404b865f0bb2171c03e80810e221dd4369801f056a34e4173825c80f701e432f863f0272121403d8bdf042d01ee0b1865f0bd604e4083865f027218b403d863f090a17ac0c282b480f7034c03d807f010601f471982d91b8a2c3c0ed81c30cde117c21484410a4214240678c6317e2059c0a440d381a60552067c521019e0e0c016410788b201fc03e80810d962ca43638e331b8a2c3c0838beb18ae2b740b38d628273007c32f818102720ad432f85eb030b2ca439741398c7e01e404081390c3e25a421441818bd6007c59586e482db01e40418081163235120b1c16300f2149c288873a82c7197c2f5801f02c505ae2f48e2282c71b74594871a82c301fc04087310cc61d2203cc079010602043a6878d0ec6145c3c48b3106721cd2069c08300fa0204296855101362afc5648b6501a505560a5855080f3058c36a878900f21df40c0807f010601f4040801d0df21cd470185ef022216640aa825d02c212a20b1c18102da1b0c1948df508661dba03cc1810f12121432285b502c61b5403c873482c705ac0b141818f1214bc299801f0df2342c08586d502d61df203cc32902da01fc03e808116520c8419186f9066a0b4438c8df500f22c3c3c0836104da09845ee416d8f12007c37c816d0efa121432285b516521cd20b6c35b0daa1e2403e808102da171412d817585561bba0b6c78d010602042c5863882d701f404085c082c7007c37c415580fa020458e83970ef9054e00f89348027004c72d414d802e252a053c4d5014e03aa0a3caa1012504fe161822a82770ba40654125886621d208dc2f70765045e00f805a822b007c06541139caa03ea025c3fd009619aa084cab505690416138816d1765040655a801f039600da07ec0fd0cca15543eb8af30fa903f66a287d881d71fac3f780dd809a06ea06bc3451855035611b803681a714b411840cd958a045a065c05b12e5030655b889881730b8406e407380e630d200bc065017203046a286650aaa197c2ec80170376032c375824109c1032e0e18cdf0fa20bba00bc1bb06b6032c06686eb0386351466f86650aaa005a066c1bb1a8a19942aa8017037609042738bf91419032e0dd832b157a075c1208786802f272c46082b11876005c259849113b903063ad89e3018221c42568069072e37ec17e8473036a14540e182251ae21bbc50940c183761d6c17280c1046e175c6828433149637ec296808d008e336c50940c181ca1fba05cc1bb00ca03044d18069095a02e461981c3166a2672060c49b0376268c619899c81730e5c0a3875080cb01944cd80b9141600743a9800480cb0bfc03240b993b629340dd84b709ce294205bc34503f902d657282b48083072c22282cb0476381c2c884d10bba175c02081110b3236a458e8259094a12a430b80b702b20a541f681851bb102ce4a5817d046e145c5a840af867228ea051c9eb0fb204144c2409f92c2221456389b480ef0ff4216866b174e2db201bc7c10f7e00dc04f87b8807b058c67c4037806e1efc01e879f06520ad42588076807b093c01e4037806e1f0201ec7c10f3e351432f862d007a0ad204fc52b0cca15546fd81ff0f75024600f894a811f233419c88da80eb12dc11a40739b9a04fa034cd5d072e2b14064405b80d2351432f81010c7e0ff40398965056a13c402d40738f7e255441a86f708b204644978e15000a24fa034cd450cbe18fc316850d056a05440348965038e2b542228055115624bc11d881906e22d04266836f0a42083c32e865f0a1a06744aa83f7058e03fa034cd450cca165428682b5129225545c9805b9bf625aa026c4b717d100e611d8214806f0ad401c879f1a8a197c31687b3000e18fc32e8d05006e1ee401ecab5088a06c43df4037807a1eec24884b3006d00f615a8539170a0f1420e86250f6d00e61278d450cd216e432e8d050a1a0ad43d986890d0e1ec419c860d09ce2c047118635030213342678540806f139c3d84035886e287a019c331013605d40344031805600640fa40299b4a2f3200dc1311be5002e637800b182600cc6538041195a00f4655801b0052314c0618153084e00d40754029995a06040058c1300362d141d88be7005202e405e8bb919420f8c29a826f007100a600d800b182632b40c083b117ce00a461780450062002c6098033194e010401e8cab195a0fac0c0808300362ee402d82211ba205446ea80d300e610ac35e8403076500a6018800b182600cc6538041007a32ac65683eb0302020c00d80c106161d840a8841119520ecc0148036807305ac478403589ae3242018c0391772) (q (ReplayFast.packedGroup 6 0x70c236801f00ce0094195803b14f6089c2a4810a80cf258451382b10c0500ee012803b13ea23dc00f89610596052201dc075150900de34f821c804b00ec00a852b0cd2009401d80370fba1e540ab80fc806f007c01b803b802e019c012803b144e066c03880e5173a27d201dc06700e20394286809f01d2066c59f85ff16be14a40d48d871b060a1c32f865d0cce0b34167859d0c36155c0938129024600ec036806f0312059409e85971b3e36e405280a7021a0e8421e8b0881d314340128a1f144a2cfc0e186eb14420c7c511409f8a1a019c03880e5004a14ac6a8865f0cce18b42ce85d91c1a125c2ab80e31bf2073c03d819b139d01ee0938129024601ec15b80a480f715ac2cb856102ca060c09e4071803e249c00f8067004a24dc399896080cf01c4442850d003e14a432f862d0d5e20b4033831910fa2f5415b81c9039e214c6a8843501c202c2038c873110a21fc28685290cca165444180111101019e00f882d029e0462012c025013e01340334025804a03a4038802501d201ec033409f813e00940748070813f0094074806711e62f7c53b4025803e0ad400f8927013e019c07488a50476016c295865f0c7e30944ad8e43004a2562074c13b01d204bc18380f500cd04ee074812f00ce1434295865d0cbe27cc6928a82825f045c03340f593da21f407a824881d3019c29586650aaa007c2588af31a3e0ad444089f1133203a2038c0670a1a007c03881c30201019e54389f5025e0ca4442801f12c2005407282370bba12c41838a7b00ce2a12097ca8711ee1dc400f8961013e2a1425b812f03ae27d43818a7a825f13545bc8046813f005c09d814d028229ec00f812f06522a1425880670bba027c00a412f827605340a08a7b11ee007c4b081cb136a1464164888513ea0d144818e0d15da36cc2f1838d071605740ad812f060607e42e441418276053400f89b5002a027c2eb8d051bf602340a089f4829b046400f814d105a053e19b8840829b143400f814d122a25ec6c387c6829b046400f8337129a249c63b80368233046400f814d12b104ee09d8a87023229e20a6c9af10fa16dc07287f682933124542413b950e04e419b89b28273007c4af40eb8a1a0d3c1248cdf0aa6131401f825107a9037620989fa819f14ac2d283c08123282425b8a068107131c704406585622baa00bc091003e005c06e82b4802f024400b80650a5619942aa8bd50386020c06780ab0375033e048801700ca14345ef852b0cbe18b432e88e115aa11141c48dad019d020e286852b0cbe18b432e8083027203ac436413981061434295865f0c5a19742198a4701d72b5422283891b5a1c1a041cbdf02fa03ac06f80831b762302075c3fd0a1a14ac32f862d1ad61034436838901d607b422e4083896214b468f8082802f024409c8459066e005a09cc1bb026f007c06940b380ee08da048c0910166278a099c647072e07ac0ec855b0ecd02ce165813310e202cc50981bb067203bc472822d14b504ce4f180b3142604dc00680148167278c00e813310e210cc525817d0166116407580ad029902ce09988710866292c1fe801d1296278c0dd80b311ca01940e585cb0c8204e2059c9e30376296c00e894b026621c425b83af066a03ac07280b282732b9452d4133803a252c4f18a5b0266153c4724133859606ec089cacb0459044672081f4820f231c4fd82b113a1041605e80cc820312b40178397022503ee195892d1bc903d6072860881e725f45638854805300a402d40d593f627dc53e89f881a7013415a4025889a075c24d802517ed033e460801f13c601945ef892280f301e409940cd80f2362a05dc0790a8502c603c853e814f01e40a740a580f2151a045caf10029020e0dd8d450cca19a42aa8af313be21b40ab8a0e810314846bc8213091d016666e805919c901fe4af807b91ea2f7c53c40718a4e197c2ec808b05dd014e1cd81c10c8d01461be838509310106219889680530a6c09d401580f2014401487e7101e007c01b869d008201c43d68053100a01ec00a405380521f9c02880410656042c27e8646802b007c01b80290fce014402080710f5a203c00a82ef01fa03d42ee85d7059604446d4825909860c72020c0fd0f3a0144407801f006e014c3d680f5008217742eb81110b3236a46128e03011a05743758b1d10090106020801f01a9014e25880290fce0ca4020879d1a1637d40a587fd02622b4426980531a2901063ce80290fce203c00f80370d3a037c027880501fa01043d68329096234346858df51c6a1ff468a829280a303f400f8037059600a43f3807f0652343404080df101e014440281c31315020607e880f00a2201422281c3003e0bb401b407f80a2201440781c3003e00dc3d6807f05de17742c6810080ff007c02887ad100a203c01b869d01fa010603c804080f7010407e40518386014403f85dd0bae04446d480fd00f6007c01b82cb101e00a43f387ad01ea09647018d5f04ba0aac19a815906ca1e7203fc1c3003e01fc01b40518386007c01b8b4300521f9c18380fd0f5a190440788111c7e014203fce0701f901de06f803280d339246594029805203f2028cdfb011900a619c88110fea145c0fe880e8003365c04980791b2e01dc0048069044a086c2338dfb076e12b41cb8c1f00a210245628535020a01fc0a880f102d2) (ReplayFast.packedGroup 6 0x83c5d64043805214ac32f800b0cca15540558042814f002c295865f0cca155401480ab001e18b405380291912002c0e3852b0cbe19942aa80ab0cba12c42068d81181613e42838401013200b4007843310a2081c07f40ab8662026c0bb809b066218b425880df092e070c126802b18160e2456a804c80fb365c03e40a787122b5418a4097808a302a03ec06b00fa0e2400b852b0cca164c1e1407d808a002c2588c89181501c66c08002809b070c0558a048053007c29582b50cca1554579805a801701f4295865f0c5a197400f800b01961434014844515aa0e246d688ca805301f4483800b80fa0134464813700e2025c295865f0bb2381c0e7807d046e17ac316865d05fe143405380c3001600a2061c50d0a56197c31f865d088a12dc2bb8daf196610741fa83c500f310ac007400b841e002c0e685690c2e030c03c407d8a56197c706807d01a6007c01240d38a56197c706811680fb14ac32f8e0d17d20452038c01f00fa01c45ef805b0562310c15a40b59a822c04095841f016719c4007407d80fa14ac32f863f00e2007c02d80b5124101f65ef807180e2007c44f88bf0a561974059800f009e01f422288d6816701c400f889f117e071c295865f0bb208dc06f862d11b230cc46a852100ed01c600f852b0cba3414038889d00b60ce428686350569029e22382791b5d01c65ea852b0cd216e432e8d050cca155432f85eb00e202944658af3119102960a883390c1a09245aa8db51602388c05e80c30bf2166c6c785d50e862dac15c407d8a22079a03bc3fd156219ac6448e3507120b5403b845c80e314ac32f865d1a0a01f403881cb013e029405388cb009a2322053c65f0bb208dc06f82991ad6235a052c817102a20745b5881e813f17ac0078c1108660b2c40b82bf1ad101f600f852b0cba341432f863f056a027c052800f086601f2052c0cb0c4a0f1425b8cb2813f18fc4908827113e1d6421983c50c4a003a03ec8250e4620aa038c01f023d0156297824d1a9a05ca01dcdf7032204d401d4021804201f402a82e513fa223400a80e5046e175c0108a2f0efe10cc0078305000a26f2010c05500e2003c1aa89fd16760b2c53482090a2e14f433a85eb004233ba03fc6230a3d01c61aa8b3b13fa01c44468055001a2012038c9fd00fe28bc19c801f12ce06bc1ab80df0cd619c431283dd00e101fe1aa807d945e25dc5178a93003e23fc4b38a9113fa0b2c08940778882250a010c021145e0ce4219888d01de0152038c9fd025635f40bb8a2f065e0cc44b388ff15260ac4036c16b1a81012e025816e80ab007c4b3403d938e0d145034035801e00d401e404f943a1f6c02780551429013e295865f0bb2013c39e801f126a036c0e182ef072e037c0648d6f026501560a98a1d009e2f7c29588d10cbe14344e68439003e24d40e185eb0bb202ca027c85f003e24d40728249139900a64808c33120d006e00b811b00b1001e0038055003e006c02780df03861434292865f0bb200a417780d2800f006c2568055000e051c68940558036031400d801f00aa032c10583371305015603684b700a901b628685250cbe18fc3238441000e0c1c0808625078a128c02ac2b504160cdc4c0403b9a260cac6fb81f101f603dc700800f0ca6365c101401d974606da00dc007003a006c01d80971a8a015432e861b001e10cc036887517761e5a036c01d003600ec04b8d450cbe01542db80df001e197430d85eb065605c40958df313ce2eec07e4055812e22dc60b832b137201b44be403b812e00746a2865f0bb22dd406f8097003a351432f85d90a5a19ac038803b00aa0d142c240558a5a19ac0388d450cbe025c00e81af00a901c603e8d1280ab17642f58db5007703cc07e401b92ee0ca400e803b096237d400780551a8a16dc32f80e50bd6006c07e4055803a00ec19484b11bea003c68f814b012e25f40988b0a8077025c42188890592351432f865d1a0a17ac2868329096237d442a800f157234cc1a28def093e109200ec01d012e259401d832b193e0ad201dc01d012e245c28985250cba20bc219800f060a24a2019c14503d1009625b82b4801f0094019835b00aa00cc01d852b0cbe18fc3168025003e0ad403f800f12b101560128033007614ac32f863f0c5a14340388a8300aa29e2038c03b004a00cc29586650aaa01c453b8bd5038602aa038c04d0075019e2f585d900a7381c11b81c300ed00ce038809f00a600cc479803b0a56197c31688ef15aa0e2422285d90cba2f94462850d1b5d00ce01d803317be287c5d78a7680a7019c038803b0a56197c2ec809f1c0e27c4621803b0a56197c2ec809f1c0e0b9403888c50562014a033c0670049027e038803b0066007c49b82b5175e229203fc10912b101c609c803b05ca01fc012806700e200ea037c33901d62d52029c033126e381c4e74033803e014c037895913da027c01d80251a8a092466f865f01be070c2f58032813f014c03788ef004a014c03789ed003e256401d832b00da29da037c03b004a025c03786ef05c608f2037cabd004901b66a2865f0bd609243788e0280a701bc01d802500da014c0e1807199be27ca037c13900db00ec012801f0656327c15a89f119be019e0e1805280772a1c01d8a7b072e009401d8a7b0ee203244fa8025007629ec1ad88f7150a08ec25684731ab2))) (q (ReplayFast.packedGroup 6 0x6c0078305000a271a00dc00700822b2c003801f056a242400c80210396281c703817504bd00660038a07003e0ad400c8a9b0036271c01e851906560b2c15085e30c3a19d41818b2f01ae07dc04684b30936124c6b0839f07660dfc53981df00f1006e0038a9b00320cac503801f056a1e2c00e8335054219d4597801a803b37dc00c401b83ae023200cc007112e281c00f82b505961e2c00a80e505d6175c219800f0a5a0c1402389c6801700940654007803a01f4003801f0666002c00c852d02150066007800b1bf6005c295865d0c36341432f85d9003a007c2198053003220c467c882a8033003c21985d9000e007403e80c7013e01dc426400b80fa002c29586690b72001c00f801b003224e44538bd700b5006e03e800b000e27444fd8107188601ba00cc50d0cba341432f85eb003a01f400580b50fbe361c4304007803a001c00c81e503c612c4127801f00462ddc29a8273190a3454135801b03162f2c5de840b02420812011c01903aa078c258801d000e07940118071044e024c112801f1caa0f8429a849d04ca00cc13a82d50061008e10d8007003a15cc169849c8033002400e80170962002c00c8023073202641f383c5008601ac11f80cf001e10cc07640438732015c06f80aa80470064004849d0d0600641db801700860aa4011404380121272011c007040e12c403883890032002429586650b26007400b800b004601ac02283bf190a2fcc60e815f01d9008e11984b1003a00641db8009002e002c68a821f0126339402c83c901da102c627820480330024003801d003e00cc01180191caa0b5200cc00700460b8428285070a560024019820f0a4219942aa84b10032026471a82d701be126406184b31aca13941558274804712c4021809907320064003820f0a4200740118c0b00ae0ff40ca842c8067002c00e81ac8063009c00e8007041e1484018800f0066034404a83d700e1010e003820f0a4201f46a38b8d0622043c106835080630074026852b01fe1972011cd97191219ac04b401d80460cc4258809b003a035413e401d80460cc404d8031003a0e441cc800700fa022416a8e371aee0c42011c04b01a601f4005802311f6234c5b588fc8047034c05280230096034c295865f0c7e01f400f800b00aa24e45158e3f008628a202ac52b0cd216e45eb4023809600741cc80d30a5619a42dc865f0bb201f400f800b0046022404280a90e821b9c3678dcb058a345411b86930ef606f4129404b81a6002c39480d30016231c069800b003e24a44fc852b0cca165400b804313ee074c4f3404381a600741cc8031000e0e4416a8043001e083c295865d00fa03fc02e40438a5a0ff44a182770c76050c025403599b2003a018c0070a421354069849d001633b404180ba803b007401883310962026c02a85348063034c0058031006a034c005807d11a6007c02188a6806b034c00b800b000e14ac32e807d003e017c49c804f13a2092406f866b081a003c01a84f90a0e3314514405f8a5619a42dc8c07067214ac33285551876034c00584b713f101261fe800e8087010c463403191fa034c052401d81a6007c05385330962007404380230221007600f80d3014e12c4018801d000e005c024822703660ecc02f401d803e034c05384b1006214bc0e180070a56197c2ec801701b20bec206801d173e037c3ae849d09aa0bbc15d865a81b314cc1f1840902ed029e0e180a709f2141c1fe800f01a6005c00580070a56197430d865f0bb2036470389e701fe33e410789f681b3034c295865d1a0a01f400f800b1272253c3918928814f007c06980d90062005c0058d810386001c29586650b2a197c2ec862f05f6103416a81b901be029c1778521129e258c0e982b481b30cc406ac1470a69034e25680c503d607641cb800100e101be00f800b056a01bc4fc40c38016007c4fd824900b502ee03e800b151207bc51440ab801614ac32f863f003e0354124805b056a29f44b140a7828e1422052c07d003e002c02d80dd145901f6003801f00fa011c55e801f000e01f4023800b158a06b203ec4ff064e024a03dc2c3003e0abc00240779a8a19942aa80d90562310c44740438a56197c2ec86690b72197468285eb008501760058a150826279a029c05b018e216a026c00b0249010e0528e0680530474284400b802e00a4295865d0c36197c31f85d90c5a002c1278043056e2f540e7804d15aa0e24029866b0c4a2f9406f83c505d613ac167810300ba018420b872080a70134295865f005218b456a8389008617645e48236809b071c295865f0bb200a4026823701be002c31685eb008614b432e8d05119e01dc29080b5052e28c2026c0430016071c295865f0c5a17642f586650aaa00a45ea804d0392073c29680170cce155c2ce824f10b2038c4f4829713a6014c4ff844305222812029c41b0a4201dc06f80fd033601ea026c0530099010e01481c70a56197c2ec80431c0e070c2f5800b00a601f4053852b0cbe18b422e8389005219742868dac814f003c219852b0cba341432f85eb00161114221888f041e04fc05a8864808701f400780170052071c295865d0c3619942aa865f0c7e176431682ff0016093c05580a701be1e0424b81cf0392010c56a82b7071210cc1758be50d52214416781030176107421185b31a962c2410088570776) (q (ReplayFast.packedGroup 6 0x240014001803e000c00780070132013c03c8397010e00040648089059600146fd808d0266146c00d84b508920a7c0054007800e000c1cb8ac500020324099800b80062b141cb80c90092195401580191bf60edc0e24007801e000c0008007004a013404780230a2e10dc062853d0596070c2ed4007800e025421b804b012a145c0488d2c800f000400180070072070c0624007812610dc3de82b10195000e0008003000e00ba001c007003e000a003c011001a002c19c8007004a145c00281fd00b1001e00381cb00710046006804d0016001c025809100c50036006803d000d003600382cb006e070c010400b800e003c00580310025002e00780890596013c04c800d000e015c0e5801505d217742eb858d0bc236a430d883303be016c00880490c5e005c1c4840d01e200745cf802d000a00640058e02803b00cc0034017801e02243488056801b00d40148001002e0cc4006800f00ce12c405085e30cea005404c804f1066145c00d805b0a7a023419a801d09fe14d200ec001073e005c04d801d0a4218bc01d802d0b46009c0fd808080770b845b040358052005c0078001001a0e7c00a803f00ce028431785e30132013c41984370036016c01a808d0b4600ea01fc00f009210dc050804e805300fc01480950036023201fc001001e005c19881dd069a028c039403d809600c603a8004805314840008041001e005c198839f0962026c00e824d041e078c01381d103320b54016840b017209ec5b0402787fe0e442298387025a014200ec521004e0b7c1084017801a0e7c003801d0062025400d808d002e140c02480291c1a19d200bc00100620034003801d039600f404a801b011a01041cf862f0b96005c33b8029007500f600780890086028c300403b8022148421785090722006404e4029801e022404a81cb086e2b5c2ef84b30626010a00bc0070002007400681cb0b9619dc018862f012a005400d808d002e01040a8806109fa141427b85a30052001405f838909a22e4416680e7016210d40488ad6807334f400240338cde0232018c01d001a001c0e582cb00410076007800d000e023c02b804d004a005401c851700c2007400b80330a7a14ec21b843f051202cc0958b271b6e0d5c0e481cf017a00c201cc7bd00da10dc09580b2806719d433e85d90bd616e470382370c2e36d469f81c9007e0384141817b02090036019801f001a008a019c01f049e000a018c0e1019900be00f800c80431ac40024013809602bc00f808701de032a007c00f0dde0002007c001001e0cac171803a801f003c55e823c801f00841608353001e0b0c00f8319047a027c00980b4804337dc00040038006008a007c00f09aa029c2568b791a260002007c08d0556007c0038443001e032c01080930c9e173400d8b04801f0b0c155801f001e00bc2ee8b87046e0132017c58d0aaa19bc61b80aa804330dc065400f81be00046be832b008a05c43b6808a801704ac00740038016000a00bc3a1002d00761d2801680370ea400b400f8862003a00cc3d3001d0046296800e801b032c0028009000e01d40004003800a02ec03b80cb01f201c4001808d184a19042e680170022024a001c077000a032c052800300f2075c003803915960002001c065067213ac1164001800602140008007000600c400d8005003e007416586b11892070c0418517004207f400c833900f600ca000c0010007000c0178433001e2ac42968015001a012c04b80ad007a007c02380a8801b001425b8433001e00343258af280030004042402f9bf6001a006c58b00d1000e046802f0006003c219800c800700bc0468003000e0ff400280a705b900be0018017011a021404b84330752003c12580a709aa00ba001c003011a00041cb805900960214219800f0cd6029c00280df0892007c0cb80ca8007000c0078433010a003c219808d001b030457d4003802e02340018095001a012a017c49d19e9000e00284b10a5a347c00b808d0c4a0f145c28aa30c820ce42e681d3009d00061cb8dfb011a0edc000802f000a12d400b8d9704321b8a000c397095a307c56281eb0002000a010c519016d003600282db00210016010800d06620014037801f056a05fc029400d800a01bc03e80530672007c15a800d0029008610b8055000a01bc03582b1002a0174010805f067e0b2403f402180aa00140378053067201ac002806f05620d642fd8d05165e023400f82b50c06072c18c8007800e0082048c0070121022e003808a802b001c00a40af800e02ba051c0070145023e003808e8183001c6bf408d800e023205dc0071a5102d600382f48157001c64540a9800e0302053c0071ca5029600386fa813f001c3624099800e1d3a04bc00714e9025600389ea8127001c4ab4089800e275a043c0071475021600388988107001c410407d800e225a03cc007128101de003893080e3001c48f406f800e28e2035c0071535017e00389c680bb001c539405b800e265202cc0071215015e00388da80ab001c4844053800e281a026c0071199012e0038a088087001c4c24041800e1cda01ec007139100ce00388688063001c42e4025800e23b2011c0071159007600388368037001c43d4019800e212a002c0070032003c020897700090066002852d052d0016003878b1212281c00f82b5003200840e58e070bae) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24576 : (runProg 6 (evenMask 217) (s24576,get4 s24576 0) p24576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h108 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u108 (R u104 Z2485 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s24576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4890 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R (R Z5578 u93 93) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7043 u28 28) u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3619⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5830 u124 124),Z1129,Z1129⟩,⟨Z2643,(R (R (R Z7447 u28 28) u80 80) u92 92),Z2643,Z2643⟩,(R Z3927 u100 100)⟩,⟨⟨Z497,(R Z5303 u117 117),Z497,Z497⟩,⟨Z1358,(R Z6236 u80 80),Z1358,Z1358⟩,(R u121 Z2960 121),(R Z4321 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z5427 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z6592 u111 111),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3413,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4935 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),Z5627,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u46 Z2300 46),(R Z7156 u52 52),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3735⟩,⟨⟨(R u7 Z309 7),(R Z5196 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5972 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2735,(R (R Z7578 u28 28) u92 92),Z2735,Z2735⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z557,(R Z5327 u93 93),Z557,Z557⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z6312 u28 28) u80 80) u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z3059 121),(R (R Z4385 u93 93) u107 107)⟩,⟨⟨(R Z780 u48 48),(R (R Z5451 u100 100) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1767,Z6720,Z1767,Z1767⟩,Z3470,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4958,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1047,Z1047⟩,⟨Z2507,(R (R Z7256 u28 28) u92 92),Z2507,Z2507⟩,Z3805⟩,⟨⟨(R u1 Z389 1),(R (R Z5223 u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z6060,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2832,(R (R Z7689 u28 28) u92 92),Z2832,Z2832⟩,(R Z4113 u124 124)⟩,⟨⟨Z629,(R Z5350 u124 124),Z629,Z629⟩,⟨(R u63 Z1562 63),Z6404,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z3318,Z4448⟩,⟨⟨Z859,(R Z5500 u120 120),Z859,Z859⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z6839 u28 28) u92 92),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,Z3522,(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5793 u107 107) u120 120),Z1103,Z1103⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7355 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z443,(R (R Z5254 u100 100) u117 117),Z443,Z443⟩,⟨(R u121 Z1277 121),(R Z6160 u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7748 u28 28) u92 92),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4277 u107 107)⟩,⟨⟨(R u46 Z665 46),(R Z5395 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6488 u52 52),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z3353,(R Z4603 u107 107)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6932 u80 80),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3572,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4895 u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7068 u80 80),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5853 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2648,(R Z7455 u80 80),Z2648,Z2648⟩,(R Z3987 u76 76)⟩,⟨⟨Z515,(R (R Z5308 u117 117) u124 124),Z515,Z515⟩,⟨Z1379,Z6252,Z1379,Z1379⟩,(R (R u121 Z2964 121) u122 122),Z4340⟩,⟨⟨(R u7 Z722 7),(R Z5434 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,Z3425,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4940 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),Z5638,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2321 u61 61),(R (R (R Z7192 u28 28) u80 80) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3763⟩,⟨⟨(R u71 Z325 71),Z5203,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5992 u28 28) u92 92),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7590 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4065 u93 93)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5334 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z6328 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4400 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5477 u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z6754 u28 28) u92 92),Z1773,Z1773⟩,Z3489,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4963 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5684 u100 100) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2518 57),(R Z7280 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R u1 Z401 1),(R (R Z5231 u93 93) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),Z6080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2837,(R (R Z7696 u28 28) u92 92),Z2837,Z2837⟩,Z4193⟩,⟨⟨Z647,(R (R Z5360 u100 100) u120 120),Z647,Z647⟩,⟨Z1584,Z6420,Z1584,Z1584⟩,Z3322,(R Z4459 u120 120)⟩,⟨⟨Z873,(R (R Z5506 u120 120) u124 124),Z873,Z873⟩,⟨Z1888,(R (R (R Z6845 u28 28) u92 92) u111 111),Z1888,Z1888⟩,Z3530,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z5805 u107 107) u124 124),Z1110,Z1110⟩,⟨Z2599,(R (R Z7361 u28 28) u92 92),Z2599,Z2599⟩,Z3864⟩,⟨⟨Z461,(R Z5280 u107 107),Z461,Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6180,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2939 57),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4295⟩,⟨⟨Z684,(R Z5408 u117 117),Z684,Z684⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z6508,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z3373,Z4632⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),Z6965,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3589,(R (R Z4844 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z5595 u100 100) u120 120),Z958,Z958⟩,⟨Z2207,(R (R Z7080 u52 52) u80 80),Z2207,Z2207⟩,Z3656⟩,⟨⟨(R Z269 u38 38),(R Z5048 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5858 u117 117) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2661,(R (R Z7476 u80 80) u111 111),Z2661,Z2661⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z540 u76 76),(R Z5315 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1389 u92 92),Z6268,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u57 Z3021 57),(R Z4355 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5439 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6652,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z3437,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4947,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5643 u117 117),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2346 u110 110),(R (R Z7228 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3780⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z5209,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1197,(R Z6020 u111 111),Z1197,Z1197⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7596 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4092⟩,⟨⟨Z609,(R (R Z5338 u93 93) u124 124),Z609,Z609⟩,⟨(R u126 Z1546 126),Z6356,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z3199 126),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z5484 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R (R (R Z6783 u28 28) u80 80) u92 92),Z1791,Z1791⟩,Z3498,(R (R Z4785 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4970 u93 93) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5696 u100 100) u124 124),Z1077,Z1077⟩,⟨(R u121 Z2542 121),(R (R Z7305 u52 52) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨(R u65 Z422 65),(R Z5238 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z6108,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2842 63),(R (R (R Z7738 u28 28) u92 92) u111 111),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4235⟩,⟨⟨Z652,(R Z5385 u107 107),Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),Z6448,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z3328,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5515 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z6887,Z1897,Z1897⟩,Z3546,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5000 u100 100) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1119,(R (R (R Z5811 u107 107) u117 117) u120 120),Z1119,Z1119⟩,⟨(R Z2610 u122 122),(R Z7417 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3880⟩,⟨⟨(R u106 Z473 106),Z5287,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1322,(R (R Z6196 u28 28) u92 92),Z1322,Z1322⟩,⟨(R u57 Z2947 57),(R Z7806 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4300 u117 117)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5413 u117 117) u124 124),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1668 1),(R (R Z6544 u28 28) u92 92),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z3380,(R Z4644 u124 124)⟩,⟨⟨Z909,(R (R Z5562 u93 93) u117 117),Z909,Z909⟩,⟨(R u7 Z1996 7),(R (R Z6995 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3596,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4925 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5621 u107 107) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2214 u44 44),(R (R Z7130 u28 28) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3665⟩,⟨⟨(R u102 Z292 102),(R (R Z5054 u120 120) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1161 71),(R (R Z5866 u120 120) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2665,Z7540,Z2665,Z2665⟩,(R (R Z4039 u76 76) u120 120)⟩,⟨⟨(R Z545 u107 107),Z5322,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,Z6292,Z1393,Z1393⟩,(R u63 (R u57 Z3031 57) 63),(R Z4363 u124 124)⟩,⟨⟨Z769,(R Z5446 u100 100),Z769,Z769⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6708 u111 111),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z3446,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4952 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R (R Z5648 u117 117) u124 124),Z1027,Z1027⟩,⟨(R u63 Z2415 63),(R (R Z7250 u28 28) u92 92),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3787⟩,⟨⟨(R u7 Z339 7),Z5217,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),Z6040,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2828,(R (R (R Z7650 u28 28) u52 52) u92 92),Z2828,Z2828⟩,(R Z4105 u117 117)⟩,⟨⟨Z621,Z5346,Z621,Z621⟩,⟨(R u63 Z1557 63),Z6372,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4422 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z5495 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6808 u28 28) u92 92),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3505,(R Z4793 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4975 u93 93) u117 117),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5702 u100 100) u117 117) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2560,Z7337,Z2560,Z2560⟩,Z3837⟩,⟨⟨(R u65 Z430 65),(R Z5244 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z6128,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R Z7742 u28 28) u92 92),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,Z4253⟩,⟨⟨Z657,Z5391,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6464,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3339,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u84 Z894 84),(R (R Z5524 u93 93) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6911,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3564,(R (R (R Z4824 u76 76) u93 93) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5025 u107 107) u117 117),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1125,(R Z5825 u120 120),Z1125,Z1125⟩,⟨Z2632,(R Z7443 u80 80),Z2632,Z2632⟩,Z3884⟩,⟨⟨(R u106 Z485 106),Z5298,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6212,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u121 Z2956 121),(R Z4307 u124 124)⟩,⟨⟨Z705,(R (R Z5422 u93 93) u107 107),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z6568 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3386,(R Z4683 u120 120)⟩,⟨⟨Z928,(R (R Z5573 u93 93) u117 117),Z928,Z928⟩,⟨(R u57 Z2097 57),Z7010,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3613,(R (R Z4879 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4891 u76 76) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5579 u93 93) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2126 121),(R Z7050 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3620⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5033 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5832 u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2645,(R (R (R (R Z7450 u28 28) u80 80) u92 92) u111 111),Z2645,Z2645⟩,(R Z3974 u76 76)⟩,⟨⟨Z500,(R Z5304 u120 120),Z500,Z500⟩,⟨(R Z1363 u28 28),Z6240,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2961 121),(R Z4322 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5428 u93 93) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6596 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3415,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4937,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R Z5628 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2304 46),(R Z7161 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3742⟩,⟨⟨(R u7 Z312 7),(R Z5199 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),Z5976,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7582,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4055⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5328 u93 93) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6316 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4390 u93 93)⟩,⟨⟨(R Z782 u48 48),(R (R Z5452 u100 100) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1768,(R (R Z6721 u28 28) u92 92),Z1768,Z1768⟩,Z3471,(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4960,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1049,Z1049⟩,⟨(R u57 Z2509 57),Z7259,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨(R u1 Z392 1),(R (R Z5226 u93 93) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z6064 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u63 Z2833 63),(R (R Z7690 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4115 u124 124)⟩,⟨⟨Z632,(R Z5355 u100 100),Z632,Z632⟩,⟨(R u63 Z1563 63),Z6408,(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z3319,Z4451⟩,⟨⟨Z864,(R Z5501 u124 124),Z864,Z864⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z6840 u28 28) u92 92),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,Z3524,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5802 u107 107),Z1105,Z1105⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7356 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z446,(R (R Z5255 u100 100) u120 120),Z446,Z446⟩,⟨(R Z1282 u93 93),Z6168,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7751 u28 28) u92 92) u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4284⟩,⟨⟨(R u46 Z667 46),Z5403,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z6492,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z3355,(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3574,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4896 u76 76) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),(R Z5592 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z7072 u28 28) u80 80) u92 92),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3645⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5044 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5854 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2649,(R Z7468 u80 80),Z2649,Z2649⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z518,(R (R Z5310 u120 120) u124 124),Z518,Z518⟩,⟨Z1384,(R (R Z6256 u28 28) u92 92),Z1384,Z1384⟩,Z3018,Z4345⟩,⟨⟨(R u7 Z723 7),Z5435,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,Z6632,Z1715,Z1715⟩,Z3427,(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4943 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5639 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7196 u80 80),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3775⟩,⟨⟨(R u71 Z327 71),(R Z5205 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5996,Z1182,Z1182⟩,⟨(R Z2745 u61 61),(R (R Z7591 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4068 u93 93)⟩,⟨⟨Z599,(R Z5335 u93 93),Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z6340 u80 80) u111 111),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4402 u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5478 u107 107) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,Z3491,(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4964 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5685 u100 100) u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2524 57),Z7282,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3826⟩,⟨⟨(R u65 Z415 65),(R (R Z5232 u93 93) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z6092 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2838,Z7699,Z2838,Z2838⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z649 u93 93),(R (R Z5361 u100 100) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,Z6424,Z1585,Z1585⟩,Z3323,(R Z4460 u120 120)⟩,⟨⟨Z882,(R (R Z5509 u93 93) u100 100),Z882,Z882⟩,⟨(R Z1893 u38 38),(R (R (R Z6846 u28 28) u52 52) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3531,(R Z4808 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4996 u100 100),Z141,Z141⟩,⟨Z1113,(R (R Z5807 u107 107) u117 117),Z1113,Z1113⟩,⟨Z2602,(R Z7381 u52 52),Z2602,Z2602⟩,Z3866⟩,⟨⟨(R Z462 u42 42),(R (R Z5281 u107 107) u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6184,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2941 57),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4297 u117 117)⟩,⟨⟨Z686,(R Z5409 u120 120),Z686,Z686⟩,⟨Z1659,Z6512,Z1659,Z1659⟩,Z3375,(R Z4633 u117 117)⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5557 u93 93) u107 107) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),(R (R Z6972 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3591,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4922,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R Z5596 u100 100) u124 124),Z961,Z961⟩,⟨(R Z2210 u44 44),(R (R Z7097 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3658⟩,⟨⟨(R Z270 u38 38),(R Z5049 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z5860 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2662,(R (R Z7491 u28 28) u92 92),Z2662,Z2662⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5318 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1390 u92 92),Z6272,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z3022 57),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5440 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),(R Z6664 u111 111),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3441,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4948 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5644 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7242,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3783⟩,⟨⟨(R u7 Z335 7),(R Z5210 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z6024 u52 52),Z1198,Z1198⟩,⟨Z2825,Z7637,Z2825,Z2825⟩,Z4099⟩,⟨⟨Z615,(R Z5340 u100 100),Z615,Z615⟩,⟨(R Z1547 u93 93),Z6360,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u126 Z3208 126),(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z5485 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6787 u80 80),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3500,(R Z4786 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4971 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5698 u100 100) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2547 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨(R u65 Z424 65),Z5241,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z6112 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2848,(R (R (R Z7739 u28 28) u52 52) u92 92),Z2848,Z2848⟩,(R Z4239 u117 117)⟩,⟨⟨Z653,(R (R Z5386 u107 107) u117 117),Z653,Z653⟩,⟨(R (R Z1605 u93 93) u127 127),Z6452,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z3333,(R Z4492 u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R Z5517 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1902 102),Z6895,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3548,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R Z5021 u107 107),Z163,Z163⟩,⟨Z1121,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1121,Z1121⟩,⟨(R Z2611 u122 122),(R Z7423 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3881⟩,⟨⟨(R u106 Z476 106),(R Z5288 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,Z6200,Z1331,Z1331⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7817 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4301 u120 120)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5415 u120 120) u124 124),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z6548 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3382,Z4675⟩,⟨⟨Z910,(R (R Z5563 u93 93) u120 120),Z910,Z910⟩,⟨(R u7 Z1997 7),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3608,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4928 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),(R (R Z5622 u107 107) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2295,(R (R Z7131 u28 28) u92 92),Z2295,Z2295⟩,Z3716⟩,⟨⟨(R u102 Z293 102),Z5193,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1163 71),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u84 Z2696 84),Z7546,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R Z4040 u76 76) u120 120)⟩,⟨⟨Z547,(R Z5323 u117 117),Z547,Z547⟩,⟨Z1461,(R Z6300 u80 80),Z1461,Z1461⟩,(R u57 Z3032 57),(R Z4371 u93 93)⟩,⟨⟨Z770,(R Z5448 u100 100),Z770,Z770⟩,⟨(R u102 Z1757 102),(R Z6716 u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3447,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4953,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5650 u120 120) u124 124),Z1032,Z1032⟩,⟨(R u63 Z2417 63),(R (R Z7251 u28 28) u92 92),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3789⟩,⟨⟨(R u7 Z340 7),(R Z5218 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R Z6044 u80 80),Z1206,Z1206⟩,⟨Z2829,(R (R Z7651 u28 28) u92 92),Z2829,Z2829⟩,(R Z4107 u117 117)⟩,⟨⟨Z623,Z5347,Z623,Z623⟩,⟨Z1558,Z6376,Z1558,Z1558⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4435 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5496 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6812,Z1822,Z1822⟩,Z3517,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4976 u93 93) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5703 u100 100) u117 117) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2570,Z7347,Z2570,Z2570⟩,Z3854⟩,⟨⟨(R u65 Z431 65),(R Z5245 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z6136,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R Z7745 u28 28) u92 92) u111 111),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,Z4255⟩,⟨⟨(R u46 Z659 46),Z5392,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6468,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3341,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z895,(R (R Z5526 u93 93) u100 100),Z895,Z895⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6918,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3566,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5027 u107 107) u124 124),Z194,Z194⟩,⟨Z1126,(R Z5826 u124 124),Z1126,Z1126⟩,⟨(R Z2634 u52 52),(R (R (R Z7444 u28 28) u80 80) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3885⟩,⟨⟨(R u106 Z486 106),(R Z5299 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1339 u122 122),(R Z6224 u111 111),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u121 Z2957 121),(R Z4308 u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5423 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3388,(R Z4684 u120 120)⟩,⟨⟨Z932,(R (R Z5574 u93 93) u120 120),Z932,Z932⟩,⟨(R u57 Z2099 57),Z7016,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3614,(R (R Z4880 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4892 u76 76) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R (R Z5581 u93 93) u117 117) u120 120),Z943,Z943⟩,⟨(R u121 Z2128 121),Z7054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3632⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5034 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5833 u117 117) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2646,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z2646,Z2646⟩,(R Z3982 u76 76)⟩,⟨⟨Z503,(R Z5305 u124 124),Z503,Z503⟩,⟨(R Z1364 u28 28),Z6244,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2962 121),(R Z4323 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R Z5429 u93 93) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3422,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4938 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),(R Z5629 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2308,Z7162,Z2308,Z2308⟩,Z3746⟩,⟨⟨(R u7 Z317 7),Z5200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5984,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7588 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4056⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5331 u93 93) u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1473 u61 61),(R Z6320 u80 80),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4392 u93 93)⟩,⟨⟨(R Z783 u48 48),(R Z5475 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1770,(R (R Z6738 u28 28) u92 92),Z1770,Z1770⟩,Z3472,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4961,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R Z5681 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2512 57),Z7272,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨(R u1 Z395 1),(R Z5227 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1232 u72 72) u120 120),Z6068,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u63 Z2834 63),(R (R Z7691 u28 28) u92 92),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4116 u124 124)⟩,⟨⟨Z638,(R Z5357 u100 100),Z638,Z638⟩,⟨(R u63 Z1566 63),(R (R Z6412 u28 28) u92 92),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z3320,(R Z4453 u117 117)⟩,⟨⟨Z869,(R (R Z5503 u117 117) u120 120),Z869,Z869⟩,⟨Z1871,(R (R Z6841 u28 28) u92 92),Z1871,Z1871⟩,Z3527,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R Z5803 u107 107) u117 117),Z1107,Z1107⟩,⟨Z2589,(R (R (R Z7359 u28 28) u92 92) u111 111),Z2589,Z2589⟩,Z3862⟩,⟨⟨Z452,(R (R Z5256 u100 100) u124 124),Z452,Z452⟩,⟨Z1288,Z6172,Z1288,Z1288⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z7752 u28 28) u52 52) u92 92),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,Z4291⟩,⟨⟨(R Z673 u30 30),(R Z5405 u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6496 u28 28) u92 92),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z3357,Z4628⟩,⟨⟨(R u84 Z903 84),(R (R Z5551 u93 93) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1969 102),(R Z6940 u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3578,(R (R Z4835 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R Z5593 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7076 u80 80),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3649⟩,⟨⟨Z247,(R Z5045 u124 124),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5855 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2658,(R (R Z7472 u52 52) u80 80),Z2658,Z2658⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨Z519,(R Z5313 u93 93),Z519,Z519⟩,⟨Z1386,Z6260,Z1386,Z1386⟩,(R u63 (R u57 Z3019 57) 63),Z4347⟩,⟨⟨(R u7 Z725 7),Z5437,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1728,(R Z6644 u111 111),Z1728,Z1728⟩,Z3428,(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4944,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5640 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7205 u28 28) u92 92),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3776⟩,⟨⟨(R u71 Z328 71),(R Z5206 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z6004,Z1191,Z1191⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7594 u28 28) u92 92) u111 111),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4074 u100 100)⟩,⟨⟨Z602,(R (R Z5336 u93 93) u117 117),Z602,Z602⟩,⟨(R u126 Z1544 126),(R Z6348 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4403 u93 93)⟩,⟨⟨(R u1 Z819 1),(R (R Z5479 u107 107) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1787,Z6766,Z1787,Z1787⟩,Z3493,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4966 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5694 u100 100) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2535 121),(R Z7293 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3827⟩,⟨⟨(R u65 Z418 65),(R (R Z5233 u93 93) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z6100,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2839 63),(R (R Z7734 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4224⟩,⟨⟨(R Z650 u93 93),(R Z5382 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6428,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z3325,(R Z4463 u124 124)⟩,⟨⟨Z883,(R (R Z5512 u93 93) u107 107),Z883,Z883⟩,⟨(R Z1894 u38 38),(R (R Z6847 u28 28) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3534,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨Z156,(R (R Z4998 u100 100) u117 117),Z156,Z156⟩,⟨Z1114,(R (R Z5808 u107 107) u120 120),Z1114,Z1114⟩,⟨(R Z2607 u122 122),Z7382,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3868⟩,⟨⟨(R Z465 u42 42),(R (R Z5283 u107 107) u124 124),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6188,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2945 57),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4298 u117 117)⟩,⟨⟨Z695,(R Z5410 u124 124),Z695,Z695⟩,⟨(R u1 Z1663 1),(R Z6524 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3376,(R Z4636 u117 117)⟩,⟨⟨Z907,(R Z5560 u93 93),Z907,Z907⟩,⟨(R u7 Z1993 7),(R (R Z6993 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3593,(R (R (R Z4846 u76 76) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4923 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5619 u107 107),Z969,Z969⟩,⟨(R Z2212 u44 44),Z7101,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3661⟩,⟨⟨(R Z271 u38 38),(R (R Z5051 u117 117) u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5863 u117 117) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2663,(R (R Z7525 u28 28) u92 92),Z2663,Z2663⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5319,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1391 u92 92),(R Z6284 u111 111),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4359 u120 120)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5441 u124 124),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u106 Z1746 106),Z6672,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3443,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4949 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5645 u124 124),Z1023,Z1023⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R Z7248 u28 28) u92 92),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3784⟩,⟨⟨(R u7 Z336 7),(R Z5213 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1202,Z6028,Z1202,Z1202⟩,⟨Z2826,(R (R Z7645 u28 28) u92 92),Z2826,Z2826⟩,Z4100⟩,⟨⟨Z618,(R Z5343 u107 107),Z618,Z618⟩,⟨Z1553,(R (R Z6364 u28 28) u92 92),Z1553,Z1553⟩,(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5486 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6794,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3501,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4973 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5699 u100 100) u120 120),Z1082,Z1082⟩,⟨(R u121 Z2548 121),Z7326,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨(R u65 Z427 65),Z5242,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z6120,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z7740 u28 28) u92 92),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4247 u124 124)⟩,⟨⟨Z654,(R (R Z5387 u107 107) u120 120),Z654,Z654⟩,⟨Z1606,(R (R Z6456 u28 28) u92 92),Z1606,Z1606⟩,Z3335,(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u84 Z891 84),(R (R Z5518 u93 93) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6898 u111 111),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3550,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5023 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1123,Z1123⟩,⟨(R Z2612 u122 122),(R Z7433 u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3882⟩,⟨⟨Z483,(R Z5289 u120 120),Z483,Z483⟩,⟨(R (R Z1336 u92 92) u122 122),Z6204,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u121 Z2954 121),(R Z7832 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4303 u120 120)⟩,⟨⟨(R Z703 u110 110),(R Z5418 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3384,(R Z4679 u117 117)⟩,⟨⟨Z915,(R (R Z5564 u93 93) u124 124),Z915,Z915⟩,⟨Z2083,(R (R Z7000 u28 28) u92 92),Z2083,Z2083⟩,Z3609,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4933 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R (R Z5623 u107 107) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z2297 46),(R (R (R Z7135 u28 28) u52 52) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3718⟩,⟨⟨(R Z294 u72 72),(R Z5194 u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1165 71),Z5964,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z7568 u28 28) u92 92),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨Z548,(R Z5324 u120 120),Z548,Z548⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6304 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3033 57),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z775,(R Z5449 u100 100),Z775,Z775⟩,⟨(R u106 Z1758 106),Z6717,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3452,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4954 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5675 u100 100) u107 107),Z1044,Z1044⟩,⟨(R u63 Z2418 63),(R (R (R Z7254 u28 28) u92 92) u111 111),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3801⟩,⟨⟨(R u7 Z342 7),(R Z5219 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),Z6052,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u63 Z2830 63),Z7659,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4108 u117 117)⟩,⟨⟨Z625,(R Z5348 u117 117),Z625,Z625⟩,⟨Z1559,Z6380,Z1559,Z1559⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4436 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5497 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6818,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z3519,(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4977 u93 93) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5705 u100 100) u120 120) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7353 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z436,(R (R Z5249 u100 100) u107 107),Z436,Z436⟩,⟨(R u121 Z1271 121),Z6144,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z7746 u28 28) u52 52) u92 92),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,Z4263⟩,⟨⟨(R u46 Z661 46),(R Z5393 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6472,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3351,(R Z4590 u107 107)⟩,⟨⟨Z897,(R (R Z5527 u93 93) u100 100),Z897,Z897⟩,⟨(R u102 Z1957 102),Z6920,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3568,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5030,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5828 u117 117),Z1127,Z1127⟩,⟨(R Z2635 u52 52),(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3886⟩,⟨⟨(R Z487 u76 76),(R Z5300 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z6228 u52 52),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u121 Z2958 121),(R Z4313 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5425 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3390,(R Z4687 u124 124)⟩,⟨⟨(R Z938 u20 20),(R (R Z5575 u93 93) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7020 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3615,(R (R Z4881 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4894 u76 76) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7065 u111 111),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3633⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5042,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5835 u120 120) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2647,(R (R (R Z7452 u28 28) u80 80) u92 92),Z2647,Z2647⟩,(R Z3985 u76 76)⟩,⟨⟨Z514,(R (R Z5307 u117 117) u120 120),Z514,Z514⟩,⟨(R Z1365 u28 28),Z6248,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2963 121),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5431 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6620 u111 111),Z1706,Z1706⟩,Z3424,(R (R Z4709 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4939,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1012 84),(R Z5630 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2310,(R (R Z7178 u28 28) u92 92),Z2310,Z2310⟩,Z3756⟩,⟨⟨(R u71 Z324 71),Z5202,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7589 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4064⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5332 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R Z6324 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4399 u93 93)⟩,⟨⟨Z811,(R Z5476 u107 107),Z811,Z811⟩,⟨Z1771,Z6742,Z1771,Z1771⟩,Z3488,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4962 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R Z5683 u100 100) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2515 57),(R Z7276 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3821⟩,⟨⟨(R u1 Z398 1),(R Z5229 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z6076,Z1235,Z1235⟩,⟨(R u63 Z2836 63),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4191⟩,⟨⟨(R Z646 u93 93),(R Z5358 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,Z6416,Z1574,Z1574⟩,Z3321,(R Z4455 u117 117)⟩,⟨⟨Z871,(R (R Z5504 u117 117) u124 124),Z871,Z871⟩,⟨Z1885,(R (R Z6842 u28 28) u92 92),Z1885,Z1885⟩,Z3528,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4988 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5804 u107 107) u120 120),Z1108,Z1108⟩,⟨Z2590,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2590,Z2590⟩,Z3863⟩,⟨⟨Z454,(R Z5279 u107 107),Z454,Z454⟩,⟨Z1296,(R Z6176 u80 80),Z1296,Z1296⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7753 u28 28) u92 92),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4292⟩,⟨⟨Z683,(R Z5406 u124 124),Z683,Z683⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z6500,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z3372,Z4631⟩,⟨⟨(R u84 Z904 84),(R (R Z5553 u93 93) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6961 u28 28) u92 92),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3579,(R (R Z4836 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z5594 u100 100) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2200,(R (R Z7079 u80 80) u111 111),Z2200,Z2200⟩,Z3651⟩,⟨⟨Z268,(R Z5047 u117 117),Z268,Z268⟩,⟨(R u7 Z1145 7),(R (R Z5857 u117 117) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2660,(R Z7473 u80 80),Z2660,Z2660⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z531,Z5314,Z531,Z531⟩,⟨(R Z1388 u92 92),Z6264,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z3020 57),Z4352⟩,⟨⟨(R u71 Z742 71),Z5438,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6648 u52 52),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3433,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨Z35,Z4946,Z35,Z35⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5641 u124 124),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7217 u28 28) u92 92),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3778⟩,⟨⟨(R u71 Z330 71),(R Z5208 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,Z6008,Z1196,Z1196⟩,⟨(R u126 Z2816 126),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4089⟩,⟨⟨Z605,(R (R Z5337 u93 93) u120 120),Z605,Z605⟩,⟨(R u126 Z1545 126),Z6352,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z3197 126),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u1 Z823 1),Z5482,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z6769 u28 28) u92 92),Z1788,Z1788⟩,Z3495,(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4967 u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5695 u100 100) u120 120),Z1076,Z1076⟩,⟨(R u121 Z2541 121),(R Z7301 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨(R u65 Z421 65),(R Z5235 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z6104,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2840 63),(R (R Z7735 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4232⟩,⟨⟨(R Z651 u93 93),(R Z5384 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6440 u111 111),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z3326,(R Z4464 u124 124)⟩,⟨⟨Z884,(R Z5513 u93 93),Z884,Z884⟩,⟨(R Z1895 u38 38),(R Z6883 u52 52),(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3545,(R (R Z4810 u76 76) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z4999 u100 100) u120 120),Z159,Z159⟩,⟨Z1116,(R (R Z5809 u107 107) u124 124),Z1116,Z1116⟩,⟨(R Z2608 u122 122),(R (R (R Z7413 u28 28) u80 80) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3875⟩,⟨⟨Z472,Z5286,Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6192,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2946 57),Z7797,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4299 u117 117)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5412 u117 117) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z6536 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3378,(R Z4643 u124 124)⟩,⟨⟨Z908,(R Z5561 u93 93),Z908,Z908⟩,⟨(R u7 Z1995 7),(R (R Z6994 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3594,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5620 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2213 u44 44),(R (R Z7128 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3663⟩,⟨⟨(R u102 Z291 102),(R (R Z5052 u117 117) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1158 71),(R (R Z5864 u117 117) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2664,(R (R (R Z7529 u28 28) u52 52) u92 92),Z2664,Z2664⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5321,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1392 u92 92),(R Z6288 u52 52),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4360 u120 120)⟩,⟨⟨Z764,(R (R Z5445 u100 100) u107 107),Z764,Z764⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6704 u52 52) u111 111),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z3445,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4950 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5647 u117 117) u120 120),Z1025,Z1025⟩,⟨(R u63 Z2413 63),(R (R Z7249 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3786⟩,⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z6036,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2827 63),(R (R Z7646 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4103⟩,⟨⟨Z620,Z5344,Z620,Z620⟩,⟨Z1554,Z6368,Z1554,Z1554⟩,(R u63 Z3231 63),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u65 Z845 65),Z5494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6795,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3503,(R Z4791 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4974 u93 93),Z87,Z87⟩,⟨Z1088,(R (R Z5700 u100 100) u124 124),Z1088,Z1088⟩,⟨(R Z2556 u117 117),(R (R Z7333 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3835⟩,⟨⟨(R u65 Z428 65),(R Z5243 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z6124,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7741 u28 28) u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u46 Z656 46),(R (R Z5388 u107 107) u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1614,Z6460,Z1614,Z1614⟩,Z3337,(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R Z5519 u93 93) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6907 u28 28) u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3563,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5024 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1124,(R Z5824 u117 117),Z1124,Z1124⟩,⟨Z2613,(R Z7438 u80 80),Z2613,Z2613⟩,Z3883⟩,⟨⟨(R u106 Z484 106),(R Z5290 u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1337 u92 92) u122 122),Z6208,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u121 Z2955 121),(R Z7841 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4304 u120 120)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5419 u93 93) u100 100),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3385,(R Z4681 u120 120)⟩,⟨⟨Z917,(R Z5572 u93 93),Z917,Z917⟩,⟨(R u57 Z2095 57),Z7003,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3610,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4934 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1003 84),Z5626,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u46 Z2299 46),(R Z7149 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3722⟩,⟨⟨(R u7 Z305 7),Z5195,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5968,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2732,Z7572,Z2732,Z2732⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z551,(R Z5325 u124 124),Z551,Z551⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6308 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3034 57),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z779,(R (R Z5450 u100 100) u117 117),Z779,Z779⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,Z3469,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4957 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1046,Z1046⟩,⟨(R u63 Z2420 63),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3803⟩,⟨⟨Z387,(R Z5222 u93 93),Z387,Z387⟩,⟨(R u84 Z1209 84),Z6056,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2831,Z7672,Z2831,Z2831⟩,(R Z4112 u120 120)⟩,⟨⟨Z626,(R Z5349 u120 120),Z626,Z626⟩,⟨(R u63 Z1560 63),Z6400,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z3317,Z4447⟩,⟨⟨(R u65 Z856 65),(R Z5499 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6829 u28 28) u92 92),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3521,(R (R Z4796 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5792 u107 107) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7354 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z440,(R Z5252 u100 100),Z440,Z440⟩,⟨(R u121 Z1276 121),Z6148,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z7747 u28 28) u92 92),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4266 u100 100)⟩,⟨⟨Z663,(R Z5394 u120 120),Z663,Z663⟩,⟨Z1634,(R Z6484 u111 111),Z1634,Z1634⟩,Z3352,(R Z4599 u107 107)⟩,⟨⟨Z899,(R (R (R Z5528 u93 93) u100 100) u117 117),Z899,Z899⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6926,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3570,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5031,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5829 u120 120),Z1128,Z1128⟩,⟨(R Z2637 u52 52),(R (R (R Z7446 u28 28) u80 80) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z3895 u76 76)⟩,⟨⟨Z493,(R Z5301 u124 124),Z493,Z493⟩,⟨Z1341,Z6232,Z1341,Z1341⟩,(R u121 Z2959 121),(R Z4315 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5426 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3412,(R Z4688 u124 124)⟩,⟨⟨(R Z940 u20 20),(R (R Z5577 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7021,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3616,(R Z4889 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24576 ok24576)
