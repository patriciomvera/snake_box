import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31681 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704904928591900) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 9150620988537844842550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 138000118136840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986798647)) (node (node (lf 385041) (lf 9150620974244193681436) (lf 385041) (lf 385041)) (node (lf 4094074917) (lf 14227947604) (lf 4094074917) (lf 4094074917)) (node (lf 6241869853) (lf 1130514567882424352) (lf 6241869853) (lf 6241869853)) (lf 3293443)) (node (node (lf 1310868) (lf 1080958476085968940) (lf 1310868) (lf 1310868)) (node (lf 5033746499) (lf 112158642618444) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 7231979437793722482700) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473723)) (node (node (lf 15100813471) (lf 1080962874132480052) (lf 15100813471) (lf 15100813471)) (node (lf 13691871426) (lf 123153758814298) (lf 13691871426) (lf 13691871426)) (lf 61030076833871) (lf 3252619))) (node (node (node (lf 1597587) (lf 819740900128636956) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 16107044922) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038939215151174) (lf 1130507969470382092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140754200477940)) (node (node (lf 2214731789) (lf 819749697295401004) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 16107044954) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701915) (lf 1130514568285077542) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 10470252690) (lf 1116991671687921716) (lf 10470252690) (lf 10470252690)) (node (lf 55531042086981) (lf 116556688998484) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1071975465952673814) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)) (node (node (lf 15235080355) (lf 117659958689846) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1026943868799320160) (lf 7449731147) (lf 7449731147)) (lf 1657386792527921200) (lf 3359103))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 123151745499194) (lf 3288719399) (lf 3288719399)) (node (lf 14564384981) (lf 137999044263958) (lf 14564384981) (lf 14564384981)) (lf 2105595)) (node (node (lf 3422773267) (lf 131952938975276) (lf 3422773267) (lf 3422773267)) (node (lf 33539064422427) (lf 136354877866086) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457348696) (lf 1130514568956166192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490077)) (node (node (lf 86322065875085) (lf 8265060178308352278580) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 116556689129556) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 7305766430581369323562) (lf 61030076604459) (lf 61030076604459)) (lf 3539291)) (node (node (lf 11611185285) (lf 918834387998048310) (lf 11611185285) (lf 11611185285)) (node (lf 1974479) (lf 125352782151780) (lf 1974479) (lf 1974479)) (lf 679987) (lf 100064014286859))) (node (node (node (lf 221195) (lf 8855392004271011168284) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 136347898544186) (lf 16174686353) (lf 16174686353)) (node (lf 2040025) (lf 1130496975293464602) (lf 2040025) (lf 2040025)) (lf 14093884496544902529118)) (node (node (lf 117110136283283) (lf 8412679162496524402732) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 1008918473160212556) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 1130525565549002822) (lf 15369789603) (lf 15369789603)) (lf 3244331)) (node (node (lf 6375596055) (lf 9150548929844295155764) (lf 6375596055) (lf 6375596055)) (node (lf 1777863) (lf 1026938371241181270) (lf 1777863) (lf 1777863)) (node (lf 7315497005) (lf 8781623065464292442182) (lf 7315497005) (lf 7315497005)) (lf 3359083)) (node (node (lf 12282290339) (lf 1008906378532306998) (lf 12282290339) (lf 12282290339)) (node (lf 14430150867) (lf 16845283350) (lf 14430150867) (lf 14430150867)) (lf 958565) (lf 1106046)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (node (lf 11544125602) (lf 100064014712886) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834291348) (lf 138002265882632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130743)) (node (node (lf 647199) (lf 1116978477951549468) (lf 647199) (lf 647199)) (node (lf 93091568025196665124454420) (lf 14362034262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820749) (lf 1130496975964553252) (lf 6241820749) (lf 6241820749)) (lf 3482023)) (node (node (lf 1769632) (lf 1080958477025542188) (lf 1769632) (lf 1769632)) (node (lf 13356277955) (lf 963886874530332756) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 8191327223218675843084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277119)) (node (node (lf 1335331) (lf 1116991672091082804) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 126450951569498) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192058063) (lf 3449251))) (node (node (node (lf 872488965) (lf 819740901202378780) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 1008918473160097850) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061571270) (lf 1130525561656688652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 3288604689) (lf 11543199788) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1130500274902138922) (lf 69825364451407) (lf 69825364451407)) (lf 3293455)) (node (node (lf 18143888236557) (lf 117659824472116) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 8855446078252865290324) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 8781505953182282924068) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391829)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 1035951068054077536) (lf 1695947) (lf 1695947)) (lf 17248952497) (lf 3473791))) (node (node (node (lf 73735) (lf 10470015004) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1080989262411497530) (lf 4228243499) (lf 4228243499)) (node (lf 15101272279) (lf 138000118136854) (lf 15101272279) (lf 15101272279)) (lf 2105581)) (node (node (lf 14161191059) (lf 8265060173910305767468) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1032298) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 1130511271360757822) (lf 15101321433) (lf 15101321433)) (lf 3244321)) (node (node (lf 8117414157133615939732) (lf 9150503893848021368884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1026938369496268886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261412394) (lf 8191237178713918963774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440993)) (node (node (lf 15369281669) (lf 8486457137089800208438) (lf 15369281669) (lf 15369281669)) (node (lf 16175079629) (lf 1080990361923174502) (lf 16175079629) (lf 16175079629)) (lf 2056439) (lf 9060565050))) (node (node (node (lf 42334217805837) (lf 9150548916650155622428) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905995) (lf 1130512368456482842) (lf 52232909905995) (lf 52232909905995)) (lf 17249018097)) (node (node (lf 12147925125) (lf 1008900881645305900) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 1008918473831350348) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 14966595743) (lf 1080962874132348980) (lf 14966595743) (lf 14966595743)) (node (lf 50033081294923) (lf 1035945570495938646) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 1071975465952804952) (lf 15906676941) (lf 15906676941)) (lf 3285391)) (node (node (lf 11879637157) (lf 100064014581814) (lf 11879637157) (lf 11879637157)) (node (lf 14430134419) (lf 138000118751274) (lf 14430134419) (lf 14430134419)) (lf 2007269) (lf 1117009264881107028)))) (node (node (node (node (lf 1106053) (lf 810733700873879580) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 13690830906) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 137998104707084) (lf 52232775721031) (lf 52232775721031)) (lf 1117028512710705334)) (node (node (lf 1302673) (lf 810742498040643628) (lf 1302673) (lf 1302673)) (node (lf 103915996881045) (lf 14362165334) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 50029725442067) (lf 7896026217641687826484) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 8855401042256591503444) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482311) (lf 891817184522125334) (lf 57731273482311) (lf 57731273482311)) (lf 3211591)) (node (node (lf 3422904355) (lf 1008906378532044854) (lf 3422904355) (lf 3422904355)) (node (lf 13758980237) (lf 131948912394330) (lf 13758980237) (lf 13758980237)) (lf 131957436235982) (lf 3219847))) (node (node (node (lf 1409392645) (lf 85767947239452) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 116554273030202) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101254) (lf 1130493676355878932) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1007675)) (node (node (lf 11879587985) (lf 112161729380396) (lf 11879587985) (lf 11879587985)) (node (lf 135252682399922) (lf 15033417824) (lf 135252682399922) (lf 135252682399922)) (node (lf 123710025162911) (lf 1130512369530224682) (lf 123710025162911) (lf 123710025162911)) (lf 3211543)) (node (node (lf 51129237069837) (lf 126455917625396) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369609413) (lf 8855464092651374805076) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 8781505954281794551846) (lf 62129454243941) (lf 62129454243941)) (lf 3359063)) (node (node (lf 10773348923200854310916) (lf 12214845494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (lf 974947) (lf 1116987273641295879))) (node (node (node (lf 1368199) (lf 8412634117704157593628) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 1080990361923141690) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 138001997414422) (lf 15101272277) (lf 15101272277)) (lf 1941725)) (node (node (lf 46731190509587) (lf 9150503889449974857772) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548349) (lf 954875277229064268) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 999903578733396030) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227941)) (node (node (lf 1302559) (lf 8265096207105371308084) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 1117010363385856086) (lf 15503777987) (lf 15503777987)) (node (lf 7315742821) (lf 8191246185913173721150) (lf 7315742821) (lf 7315742821)) (lf 3391845)) (node (node (lf 125906229436549) (lf 963870381855916086) (lf 125906229436549) (lf 125906229436549)) (node (lf 1974417) (lf 1080990362862747750) (lf 1974417) (lf 1974417)) (lf 2056419) (lf 14362402902))) (node (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 131955086458956) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961290) (lf 1130534358689366042) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162371)) (node (node (lf 117108525670533) (lf 1026915280154820652) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251522628260181950494) (lf 8855464088253328293964) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162520133) (lf 138003608305758) (lf 59930162520133) (lf 59930162520133)) (lf 3277107)) (node (node (lf 999903581619609754) (lf 9150593965840568942644) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 58829979639883) (lf 9150666042126304673878) (lf 58829979639883) (lf 58829979639883)) (lf 1957999) (lf 3441009)) (node (node (lf 1360036) (lf 8855446061760190873654) (lf 1360036) (lf 1360036)) (node (lf 48933972254741) (lf 138004682154094) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079) (lf 9060728922)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 15033172026) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232641470487) (lf 1130494775330652172) (lf 52232641470487) (lf 52232641470487)) (lf 8121032793)) (node (node (lf 1695903) (lf 100067101294636) (lf 1695903) (lf 1695903)) (node (lf 9002857884217955877012) (lf 15033172058) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 8486322028001467220020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1035944469373599828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 108858631045142) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 12013838499) (lf 1116992771199549494) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 131949851967578) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457) (lf 3441021))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 1117009263874179130) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882133) (lf 1130512368053829652) (lf 66526426882133) (lf 66526426882133)) (lf 893021)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 8120623157) (lf 136354743648356) (lf 8120623157) (lf 8120623157)) (node (lf 1008928926440472734) (lf 138000118644778) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162395)) (node (node (lf 85837127663781805736280076) (lf 12080627764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369543813) (lf 9150621005030519259220) (lf 15369543813) (lf 15369543813)) (node (lf 61030211084363) (lf 972868785957175334) (lf 61030211084363) (lf 61030211084363)) (lf 3391835)) (node (node (lf 99517413499043) (lf 8412634131997808754742) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (lf 1007699) (lf 1080962874132037639))) (node (node (node (lf 1188959098322862084) (lf 8265096193911231774748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369155862660497424) (lf 136347495776314) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711885013) (lf 138004682096662) (lf 16711885013) (lf 16711885013)) (lf 69826975227999)) (node (node (lf 12147925139) (lf 8855392013067104190508) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 954875278302806092) (lf 4094074925) (lf 4094074925)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3260711)) (node (node (lf 2080595991) (lf 954862085505450036) (lf 2080595991) (lf 2080595991)) (node (lf 127007486173379) (lf 8855446079352376918102) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 999903577860980798) (lf 7584194637) (lf 7584194637)) (lf 3539301)) (node (node (lf 10847144907794593103878) (lf 963870382929657910) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 136347898544234) (lf 6107603027) (lf 6107603027)) (lf 1859763) (lf 1106026))) (node (node (node (lf 918828892453732493) (lf 9150593952646429409308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 14227816532) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1130500274231050272) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 1035922479409578028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819284126) (lf 9150621000632472748108) (lf 12819284126) (lf 12819284126)) (node (lf 107598678076773038304280644) (lf 1071961172301299720) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)) (node (node (lf 10625756950164884652048) (lf 9150611980239078457396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385855918090) (lf 1035951066443415642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856929839) (lf 3391859)) (node (node (lf 32438747504683) (lf 8855464076158700388406) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726246480931749908) (lf 137999044263944) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800679) (lf 94568469331996))))) (node (node (node (node (node (lf 286725) (lf 8855211860285916020764) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1035927978309894198) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406036) (lf 138000520839176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986667575)) (node (node (lf 647185) (lf 1035913684658733084) (lf 647185) (lf 647185)) (node (lf 4094074901) (lf 131955623329876) (lf 4094074901) (lf 4094074901)) (node (lf 6510321749) (lf 1130525562998865952) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 14496825492) (lf 1116987273641803820) (lf 14496825492) (lf 14496825492)) (node (lf 6644359235) (lf 9150666036628746534988) (lf 6644359235) (lf 6644359235)) (node (lf 1099008066820260036) (lf 7305766414088694906892) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506491)) (node (node (lf 10805813393) (lf 98964503085108) (lf 10805813393) (lf 10805813393)) (node (lf 13826089154) (lf 125351439925338) (lf 13826089154) (lf 13826089154)) (lf 69826438324303) (lf 3375481))) (node (node (node (lf 1597603) (lf 8264961085922410414108) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 16643981370) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284696)) (node (node (lf 3288473613) (lf 8855256905078282829868) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 16643981402) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034719) (lf 1130525563401519142) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 10604470418) (lf 98964502691892) (lf 10604470418) (lf 10604470418)) (node (lf 13758931139) (lf 8412724220483030745172) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 8191210137324945391642) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)) (node (node (lf 12013887651) (lf 12214550582) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1035951066711900256) (lf 6375989319) (lf 6375989319)) (lf 17248952559) (lf 3383707))) (node (node (node (lf 13221666949) (lf 10469851164) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 126450683035706) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043093) (lf 137999446966294) (lf 136903762043093) (lf 136903762043093)) (lf 2056429)) (node (node (lf 5570256915) (lf 136350985551916) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 15436071014) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517664) (lf 1130525564072607792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522845)) (node (node (lf 88521223348365) (lf 8486421107193269551156) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 8191210146121038413866) (lf 58830516477995) (lf 58830516477995)) (lf 3277151)) (node (node (lf 15369347237) (lf 7896161326730020814902) (lf 15369347237) (lf 15369347237)) (node (lf 1843405) (lf 9150666049822886068324) (lf 1843405) (lf 1843405)) (lf 111830139851395718072385586) (lf 1105978))) (node (node (node (lf 352267) (lf 9150539909450900865052) (lf 352267) (lf 352267)) (node (lf 131953275011216) (lf 116561923440716) (lf 131953275011216) (lf 131953275011216)) (node (lf 52233044189259) (lf 1130500273828397082) (lf 52233044189259) (lf 52233044189259)) (lf 14093884496544902529086)) (node (node (lf 10537312389) (lf 9150548925446248644652) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 1117004865827717196) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 138001997692998) (lf 15504007363) (lf 15504007363)) (lf 3260715)) (node (node (lf 6375858207) (lf 963869284760207412) (lf 6375858207) (lf 6375858207)) (node (lf 1777861) (lf 1035945569153761366) (lf 1777861) (lf 1777861)) (node (lf 16175177957) (lf 999907975907491910) (lf 16175177957) (lf 16175177957)) (lf 3391851)) (node (node (lf 15503515811) (lf 1026920777310224438) (lf 15503515811) (lf 15503515811)) (node (lf 14295916739) (lf 137999447662624) (lf 14295916739) (lf 14295916739)) (lf 958549) (lf 1032203)))) (node (node (node (node (lf 548883) (lf 7527082315773431414812) (lf 548883) (lf 548883)) (node (lf 1409195) (lf 9150666024534118629430) (lf 1409195) (lf 1409195)) (node (lf 1761367) (lf 138003608223752) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 647215) (lf 6715425585324827770924) (lf 647215) (lf 647215)) (node (lf 103915996995749) (lf 123159664394326) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241820701) (lf 1130500274499485732) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 14496825492) (lf 1116987274044571692) (lf 14496825492) (lf 14496825492)) (node (lf 13624713411) (lf 8265105231896812109908) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 8191210134026410508308) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3350935)) (node (node (lf 2617548835) (lf 12214288438) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601103884) (lf 1080990361923141722) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 131957436235982) (lf 3473785))) (node (node (node (lf 1409359877) (lf 8855256896282189807644) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 112157300195386) (lf 97318390292645) (lf 97318390292645)) (node (lf 999917878962176198) (lf 1130534357749841932) (lf 999917878962176198) (lf 999917878962176198)) (lf 1040507)) (node (node (lf 10805715085) (lf 94564040261676) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161687) (lf 15033253984) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825364418639) (lf 855777395541000234) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 33537319477275) (lf 12080332852) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840311491) (lf 9150593983432754987092) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 972867686445547556) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424597)) (node (node (lf 55528357404707) (lf 12214681654) (lf 55528357404707) (lf 55528357404707)) (node (lf 1695943) (lf 1080987063388291168) (lf 1695943) (lf 1695943)) (lf 1153054011731837104) (lf 3506559))) (node (node (node (lf 188423) (lf 7822338307344378200092) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1117018059967332410) (lf 7449468971) (lf 7449468971)) (node (lf 16711885015) (lf 138000520839190) (lf 16711885015) (lf 16711885015)) (lf 2105565)) (node (node (lf 12013756563) (lf 8412634126500250615852) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 136355548954736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025179297) (lf 1130512370872401982) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 8117414157133615939724) (lf 918833288486420532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511622) (lf 1035945568885227606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 109412288167125515646877738) (lf 8781532989073698357310) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490145)) (node (node (lf 99517413499013) (lf 954863183674900534) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174915729) (lf 1117019159479009382) (lf 16174915729) (lf 16174915729)) (lf 2023651) (lf 9060728890))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084881145884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1130514567479771162) (lf 52232909905947) (lf 52232909905947)) (lf 17249018081)) (node (node (lf 14295408773) (lf 9150593961442522431532) (lf 14295408773) (lf 14295408773)) (node (lf 11732412989545260630046) (lf 9150593979034708475980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 59930430972003) (lf 138002266128458) (lf 59930430972003) (lf 59930430972003)) (lf 3178801)) (node (node (lf 12819095707) (lf 98964502954036) (lf 12819095707) (lf 12819095707)) (node (lf 58829174317131) (lf 1080981565830152278) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676909) (lf 1071978764487688286) (lf 15906676909) (lf 15906676909)) (lf 3309935)) (node (node (lf 11812520100) (lf 8412724203990356328502) (lf 11812520100) (lf 11812520100)) (node (lf 1744981) (lf 138000521404464) (lf 1744981) (lf 1744981)) (lf 2007253) (lf 1008923973335646294)))) (node (node (node (node (lf 1204357) (lf 8264952078723155656732) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 14227767354) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1130488178260787212) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 1695889) (lf 8855247897879028072492) (lf 1695889) (lf 1695889)) (node (lf 1098981675319574692) (lf 131955757547606) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101304989) (lf 1130525563267301412) (lf 15101304989) (lf 15101304989)) (lf 3260681)) (node (node (lf 50031738724379) (lf 819754094268170292) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 9150548947436481200212) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 972881979022753814) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 6644129827) (lf 1035927976698921014) (lf 6644129827) (lf 6644129827)) (node (lf 112713566560397) (lf 136347495776346) (lf 112713566560397) (lf 112713566560397)) (lf 16040902862) (lf 3375485))) (node (node (node (lf 2483134469) (lf 85770363158556) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 1008922871206674490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951430) (lf 1130494775867523092) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007725)) (node (node (lf 1319057) (lf 116559775957036) (lf 1319057) (lf 1319057)) (node (lf 135252212596902) (lf 126459138850916) (lf 135252212596902) (lf 135252212596902)) (node (lf 123160269340878) (lf 1130514568553513002) (lf 123160269340878) (lf 123160269340878)) (lf 3227927)) (node (node (lf 18143888187405) (lf 12080463924) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 9150611997831264501844) (lf 13758931077) (lf 13758931077)) (node (lf 66527500755045) (lf 7969885243834116915238) (lf 66527500755045) (lf 66527500755045)) (lf 3424599)) (node (node (lf 11611185315) (lf 7822338321638029361206) (lf 11611185315) (lf 11611185315)) (node (lf 14966972619) (lf 1080987064327864416) (lf 14966972619) (lf 14966972619)) (lf 974931) (lf 12080021511))) (node (node (node (lf 1630343) (lf 918820093004709916) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1117019159478976570) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 138002265882646) (lf 15101272277) (lf 15101272277)) (lf 1941693)) (node (node (lf 46732801187861) (lf 918828890439909420) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 8265096220299510841420) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 1130525565012131902) (lf 1859683) (lf 1859683)) (lf 3162407)) (node (node (lf 2214846491) (lf 8486457135990288580660) (lf 2214846491) (lf 2214846491)) (node (lf 14430101703) (lf 117656200626262) (lf 14430101703) (lf 14430101703)) (node (lf 7315742797) (lf 891817186803892286) (lf 7315742797) (lf 7315742797)) (lf 3424613)) (node (node (lf 8412526040113556504708) (lf 8265105215404137693238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080987069697327248) (lf 1117019159881777254) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2056403) (lf 15033491552))) (node (node (node (lf 774704907479523460) (lf 8486511165991677591580) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961242) (lf 1130493677161185312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075)) (node (node (lf 117110136348821) (lf 8855464070661142249516) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564854) (lf 9150611993433217990732) (lf 1564854) (lf 1564854)) (node (lf 59930430971973) (lf 1130534363252768862) (lf 59930430971973) (lf 59930430971973)) (lf 3424565)) (node (node (lf 1318945) (lf 1008905281033994292) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 1080981566769725526) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929895) (lf 3457393)) (node (node (lf 1441958) (lf 1008906380545622070) (lf 1441958) (lf 1441958)) (node (lf 102762974726248130400632900) (lf 137998104625160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147495) (lf 1117015861950873696)))) (node (node (node (node (lf 1335431) (lf 7527091322972686172188) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 15301640250) (lf 33538124898341) (lf 33538124898341)) (node (lf 65427317907527) (lf 1130496974353940492) (lf 65427317907527) (lf 65427317907527)) (lf 13872496543863466164312)) (node (node (lf 113260302041222) (lf 7527091331768779194412) (lf 113260302041222) (lf 113260302041222)) (node (lf 1098981675319459988) (lf 15301640282) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 85232590957989897477251082) (lf 9150404814656219037748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 116555346821204) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1071965570347876374) (lf 56631493189671) (lf 56631493189671)) (lf 3195211)) (node (node (lf 15235063971) (lf 100064014319670) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 136347898544218) (lf 1695823) (lf 1695823)) (lf 1657386792662171752) (lf 3473789))) (node (node (node (lf 10000375941) (lf 10469720092) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 117653784674362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 1130514567077117972) (lf 66526963769431) (lf 66526963769431)) (lf 892989)) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 20938407988) (lf 15301853284) (lf 20938407988) (lf 20938407988)) (node (lf 122609909481630) (lf 1130534359763107882) (lf 122609909481630) (lf 122609909481630)) (lf 3195163)) (node (node (lf 85837127663780156267462668) (lf 7822338320538517733428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 1035944470984310868) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930565173323) (lf 999890383721447462) (lf 59930565173323) (lf 59930565173323)) (lf 3440987)) (node (node (lf 125905692565667) (lf 8486421108292781178934) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1035953267077333092) (lf 16040845519) (lf 16040845519)) (lf 1007667) (lf 1080962874132037643))) (node (node (node (lf 145136138895364) (lf 8412670146501176623132) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879686289) (lf 8456585274) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 1130491477735243802) (lf 16711950553) (lf 16711950553)) (lf 69826975227967)) (node (node (lf 14295408787) (lf 9150539918246993887276) (lf 14295408787) (lf 14295408787)) (node (lf 4094074909) (lf 8855392030659290234956) (lf 4094074909) (lf 4094074909)) (node (lf 7181459491) (lf 1130525565414785092) (lf 7181459491) (lf 7181459491)) (lf 3309863)) (node (node (lf 4228112411) (lf 963869282344288308) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 9150593984532266614870) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 8781650082664010203198) (lf 7584194605) (lf 7584194605)) (lf 3359079)) (node (node (lf 10847144912192639614982) (lf 8855401025763917086774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933395) (lf 1117024657439916144) (lf 5704933395) (lf 5704933395)) (lf 1728691) (lf 16107233392))) (node (node (node (lf 918828892453707908) (lf 1026906484061798428) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094074931) (lf 123159530176596) (lf 4094074931) (lf 4094074931)) (node (lf 6510321755) (lf 1130507970812559392) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 8855473077860397006892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 1035940072937799756) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 999907975236206600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 10625756950164884652048) (lf 8855473082258443518004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 123152416637018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826572574823) (lf 3424627)) (node (node (lf 58827026571307) (lf 9150611981338590085174) (lf 58827026571307) (lf 58827026571307)) (node (lf 102762974726248130400518164) (lf 137999446966280) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800663) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 548869) (lf 9150359765465805717532) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1080963973644107830) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 138001460477960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130791)) (node (node (lf 385035) (lf 1116978477548781596) (lf 385035) (lf 385035)) (node (lf 3557072917) (lf 136353669906516) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 1130534359092019232) (lf 6510321741) (lf 6510321741)) (lf 3326211)) (node (node (lf 14496825492) (lf 94566456573996) (lf 14496825492) (lf 14496825492)) (node (lf 5570650179) (lf 1080976069211586636) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260004) (lf 8191210129628363997196) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522875)) (node (node (lf 15100813469) (lf 9150666023434607001652) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 1117018059967332442) (lf 1679437) (lf 1679437)) (lf 69826438324271) (lf 3408249))) (node (node (node (lf 873787397950718084) (lf 8412535038512355262492) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307651596) (lf 1032250) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511405016791359471638) (lf 1130514566540247052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 136905708437720)) (node (node (lf 2214731785) (lf 9150404810258172526636) (lf 2214731785) (lf 2214731785)) (node (lf 3691307031) (lf 1032282) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701911) (lf 137999850209318) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 1286173) (lf 112162266251316) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 8486511196778003169364) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846534) (lf 8191327230915257237530) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490125)) (node (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 8855473106447699329120) (lf 7449731143) (lf 7449731143)) (lf 16175194289) (lf 3408255))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 7114276922) (lf 7449485359) (lf 7449485359)) (node (lf 14564384981) (lf 137999715434518) (lf 14564384981) (lf 14564384981)) (lf 2056413)) (node (node (lf 10403094675) (lf 11543756844) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 16107044970) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457348640) (lf 138000521297968) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178785)) (node (node (lf 6936696433977169445004) (lf 918833287144243252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 1080980467258097748) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 8781505956480817807402) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3318163)) (node (node (lf 12148056197) (lf 8265096208204882935862) (lf 12148056197) (lf 12148056197)) (node (lf 1974477) (lf 1080989263351119972) (lf 1974477) (lf 1974477)) (lf 2056437) (lf 475147))) (node (node (node (lf 614411) (lf 963856089278496796) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 1130507970409906202) (lf 52233044189211) (lf 52233044189211)) (lf 14093884496544902398014)) (node (node (lf 12147990677) (lf 963864886713696300) (lf 12147990677) (lf 12147990677)) (node (lf 103915929829532) (lf 8412724216084984234060) (lf 103915929829532) (lf 103915929829532)) (node (lf 15504007331) (lf 1130534361642156102) (lf 15504007331) (lf 15504007331)) (lf 3309867)) (node (node (lf 10805829787) (lf 1008905279020679220) (lf 10805829787) (lf 10805829787)) (node (lf 14497136836) (lf 8855473100950141190230) (lf 14497136836) (lf 14497136836)) (node (lf 16175177933) (lf 8781650087062056714310) (lf 16175177933) (lf 16175177933)) (lf 3441003)) (node (node (lf 15503646887) (lf 1035927976699183158) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 137999716098084) (lf 14295916691) (lf 14295916691)) (lf 958517) (lf 963886877550231636)))) (node (node (node (node (lf 548899) (lf 7822230220953321111580) (lf 548899) (lf 548899)) (node (lf 11544125602) (lf 1080963974583681078) (lf 11544125602) (lf 11544125602)) (node (lf 52232775721043) (lf 16845176840) (lf 52232775721043) (lf 52232775721043)) (lf 16577781943)) (node (node (lf 81605370723245044590002182) (lf 98967589650476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915996995733) (lf 125358687682646) (lf 103915996995733) (lf 103915996995733)) (node (lf 6241755165) (lf 1130507971080994852) (lf 6241755165) (lf 6241755165)) (lf 3178761)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8412679184486756958292) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 891803990382395414) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 2885984291) (lf 963870381587251254) (lf 2885984291) (lf 2885984291)) (node (lf 13758980293) (lf 1117019159478976602) (lf 13758980293) (lf 13758980293)) (lf 16108085478) (lf 3506553))) (node (node (node (lf 2483101701) (lf 819740902544556060) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1117004865827602490) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568621101266) (lf 137998641578004) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1007723)) (node (node (lf 11879456909) (lf 1080958476085575724) (lf 11879456909) (lf 11879456909)) (node (lf 104465887019174) (lf 131956428636256) (lf 104465887019174) (lf 104465887019174)) (node (lf 105785658228184424664121374) (lf 1130507971483648042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195157)) (node (node (lf 51129505521691) (lf 123157382692916) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182403) (lf 1008922873220038740) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 7305766428382346068006) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490133)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1827023) (lf 1117015860944126048) (lf 1827023) (lf 1827023)) (lf 974965) (lf 11543085063))) (node (node (node (lf 319495) (lf 918820091930968092) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 125352782102586) (lf 4228243495) (lf 4228243495)) (node (lf 1777879) (lf 138001460477974) (lf 1777879) (lf 1777879)) (lf 2105533)) (node (node (lf 945853788618653843) (lf 918828889097732140) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 94905178124558541550665754) (lf 16107159664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321377) (lf 1130514569895690302) (lf 15101321377) (lf 15101321377)) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 7896161325630509187124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 117654858448982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 7453376422963449479230) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 125906229502117) (lf 8855392018564662329398) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974497) (lf 126452293779558) (lf 1974497) (lf 1974497)) (lf 2023635) (lf 13691314252))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483659063324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92484965266054652776169490) (lf 126457528238156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232909840411) (lf 1130525562596212762) (lf 52232909840411) (lf 52232909840411)) (lf 17248952545)) (node (node (lf 14295670933) (lf 1008900882987483180) (lf 14295670933) (lf 14295670933)) (node (lf 11732696719070832476190) (lf 8486529206778466173004) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731139264581) (lf 1130534361910591562) (lf 57731139264581) (lf 57731139264581)) (lf 3244337)) (node (node (lf 14966579355) (lf 8486511179185817124916) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 1117010363385987158) (lf 50032947060803) (lf 50032947060803)) (lf 15906480301) (lf 3375473)) (node (node (lf 11812520100) (lf 8486511180285328752694) (lf 11812520100) (lf 11812520100)) (node (lf 48933972369477) (lf 138001460928574) (lf 48933972369477) (lf 48933972369477)) (lf 2007221) (lf 1035945568885194763)))) (node (node (node (node (lf 1335429) (lf 8855247889082935050268) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 14362001466) (lf 33538393350187) (lf 33538393350187)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (lf 8121147497)) (node (node (lf 1302663) (lf 9150395803058917769260) (lf 1302663) (lf 1302663)) (node (lf 1098981675319574676) (lf 136353804124246) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 50031738707987) (lf 8264961099116549947444) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1008922871206723668) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 999903577189629974) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 11208532131) (lf 100062672142390) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 8456585306) (lf 121509793849485) (lf 121509793849485)) (lf 1974385) (lf 3391869))) (node (node (node (lf 2483200005) (lf 112160655638556) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 1026937269984591930) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 1130496974890811412) (lf 1777753) (lf 1777753)) (lf 1007709)) (node (node (lf 1450129) (lf 117659287601196) (lf 1450129) (lf 1450129)) (node (lf 135252682399910) (lf 15301689444) (lf 135252682399910) (lf 135252682399910)) (node (lf 123160269340830) (lf 1130522265135022122) (lf 123160269340830) (lf 123160269340830)) (lf 3277079)) (node (node (lf 33537319477261) (lf 131953475846196) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369674949) (lf 1035944469642133588) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642343) (lf 8191246172719034187814) (lf 66528037642343) (lf 66528037642343)) (lf 3490135)) (node (node (lf 12148056227) (lf 918834385582129206) (lf 12148056227) (lf 12148056227)) (node (lf 16040714443) (lf 1117015861346893920) (lf 16040714443) (lf 16040714443)) (lf 974899) (lf 12080701492))) (node (node (node (lf 1188959098322862084) (lf 8855355975473992138780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369121227842879504) (lf 126452293746746) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711885013) (lf 138003608223766) (lf 16711885013) (lf 16711885013)) (lf 1810621)) (node (node (lf 10182836931262867980292) (lf 8412670155297269645356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094124077) (lf 8412670172889455689804) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 138001460822078) (lf 6913040483) (lf 6913040483)) (lf 3211559)) (node (node (lf 2214846487) (lf 8855392017465150701620) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 7315742765) (lf 8781541996272953114686) (lf 7315742765) (lf 7315742765)) (lf 3457381)) (node (node (lf 1368103) (lf 8412679167994082541622) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1117024657037197418) (lf 1728595) (lf 1728595)) (lf 2056371) (lf 15301927012))) (node (node (node (lf 918820095555379332) (lf 1008892085552283676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282388643) (lf 13691240524) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 1130494776672829472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195139)) (node (node (lf 117110136283269) (lf 9150611975841031946284) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564830) (lf 1035940071595622476) (lf 1564830) (lf 1564830)) (node (lf 57731139018789) (lf 138004682096744) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)) (node (node (lf 53328528777233) (lf 1026919678201331764) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 1117010363788755030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826572574827) (lf 3482023)) (node (node (lf 1441956) (lf 8486529194683838267446) (lf 1441956) (lf 1441956)) (node (lf 102762974726248130400632852) (lf 137998641561608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147479) (lf 126452897923174)))) (node (node (node (node (lf 1597575) (lf 7822239228152575868956) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 15435874362) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1130500272888872972) (lf 52232641372183) (lf 52232641372183)) (lf 141303956299993)) (node (node (lf 1187857) (lf 8412535047308448284716) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 15435874394) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130511269750145062) (lf 53332690034775) (lf 53332690034775)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 819754096684089396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 1080980466318393428) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 999917870841004054) (lf 61029808136231) (lf 61029808136231)) (lf 3244363)) (node (node (lf 11476983971) (lf 112162400469046) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (lf 13577312605488510992432) (lf 3506557))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1117010363385823290) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 1130525562193559572) (lf 66526963769429) (lf 66526963769429)) (lf 761917)) (node (node (lf 3422724115) (lf 126455380754476) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 15435907174) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 1130507971886301232) (lf 1843297) (lf 1843297)) (lf 3244315)) (node (node (lf 88521223397525) (lf 7896125296833490157620) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 1080980466318524500) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930564976683) (lf 8781650069469870669862) (lf 59930564976683) (lf 59930564976683)) (lf 3473755)) (node (node (lf 125906229436579) (lf 8855355989767643299894) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695949) (lf 1080989262411546724) (lf 1695949) (lf 1695949)) (lf 811091) (lf 12214919222))) (node (node (node (lf 145136608681990) (lf 8486457122796149047324) (lf 145136608681990) (lf 145136608681990)) (node (lf 16174686381) (lf 1117024657037197370) (lf 16174686381) (lf 16174686381)) (node (lf 1843417) (lf 1130493676758532122) (lf 1843417) (lf 1843417)) (lf 69826975096895)) (node (node (lf 99516339626131) (lf 954857687458938924) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 9150539935839179931724) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 1130534361507938372) (lf 15504023779) (lf 15504023779)) (lf 3162411)) (node (node (lf 6375596059) (lf 8265105214304626065460) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 8486529212276024311894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 1071961172301643838) (lf 7315693645) (lf 7315693645)) (lf 3408231)) (node (node (lf 10847144912193109417990) (lf 9150548930943806783542) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107619411) (lf 16845283336) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450) (lf 16643981319))) (node (node (node (lf 139271) (lf 9150611967044938924060) (lf 139271) (lf 139271)) (node (lf 3557187621) (lf 125358553464916) (lf 3557187621) (lf 3557187621)) (node (lf 6241869909) (lf 1130511269347491872) (lf 6241869909) (lf 6241869909)) (lf 3260675)) (node (node (lf 10256777044239291965446) (lf 9150620983040286703660) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4765294659) (lf 1080976068272013388) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 999917870841004040) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391803)) (node (node (lf 1297089471455674384) (lf 9150620987438333214772) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 113263389532354) (lf 1080987063388209242) (lf 113263389532354) (lf 113263389532354)) (lf 69826572574799) (lf 3473779)) (node (node (lf 58827831877675) (lf 1035927976967716918) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 137999715434504) (lf 117112149942421) (lf 117112149942421)) (lf 8523800631) (lf 774704903854850076))))) (node (node (node (node (node (lf 286731) (lf 6715425576528734748700) (lf 286731) (lf 286731)) (node (lf 11544125602) (lf 1116992771199942710) (lf 11544125602) (lf 11544125602)) (node (lf 9003002017000365523092) (lf 138001997414408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130775)) (node (node (lf 647179) (lf 1080949680932519964) (lf 647179) (lf 647179)) (node (lf 33538661720085) (lf 14228111444) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 1130494776941264932) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1769620) (lf 9150666019036560490540) (lf 1769620) (lf 1769620)) (node (lf 6644392003) (lf 1117004866230616140) (lf 6644392003) (lf 6644392003)) (node (lf 1099004218327990436) (lf 8781505939988143390732) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244351)) (node (node (lf 1008894837821505680) (lf 1080962875072053300) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12249124504285601153036) (lf 125352782102618) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 110621361578709332299202606) (lf 3424633))) (node (node (node (lf 1089541) (lf 8486322014807327686684) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 112156226453562) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881991) (lf 999876090942701580) (lf 122610110881991) (lf 122610110881991)) (lf 140754200461528)) (node (node (lf 3288473609) (lf 819749698637578284) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 125359358771296) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451415) (lf 1130534359494672422) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 1008922871877861460) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846502) (lf 7231979450987862016036) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (lf 16175177905) (lf 3441023))) (node (node (node (lf 882795696851353733) (lf 136349911810076) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154468903) (lf 8456454202) (lf 3154468903) (lf 3154468903)) (node (lf 15101272279) (lf 137999849668630) (lf 15101272279) (lf 15101272279)) (lf 2056381)) (node (node (lf 12013707411) (lf 7822338316140471222316) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401323098144) (lf 1130534360165761072) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553)) (node (node (lf 8117288054694580748428) (lf 8855355988668131672116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 1117009264277127252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 109412288176133265261609002) (lf 8781650071668893925418) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408225)) (node (node (lf 15369412773) (lf 8412670160794827784246) (lf 15369412773) (lf 15369412773)) (node (lf 1679505) (lf 1117018060370149476) (lf 1679505) (lf 1679505)) (lf 2007219) (lf 9060433978))) (node (node (node (lf 1155085) (lf 8855401011470265925660) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 13690945612) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 1130511268944838682) (lf 51133398212635) (lf 51133398212635)) (lf 14093884496544365527102)) (node (node (lf 14295474325) (lf 94565114265644) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130522267282505802) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440941)) (node (node (lf 12819112095) (lf 1035926877187555380) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 9150621006130030886998) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1071967769371410506) (lf 16175177901) (lf 16175177901)) (lf 3457387)) (node (node (lf 1035927981061849222) (lf 100062672404534) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 137999850315814) (lf 14430134467) (lf 14430134467)) (lf 2040053) (lf 1008922873824018516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896017197248293535772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400994) (lf 1116992771602710582) (lf 1400994) (lf 1400994)) (node (lf 48934106587207) (lf 138004682096648) (lf 48934106587207) (lf 48934106587207)) (lf 16577650871)) (node (node (lf 1187975) (lf 7527082324569524437036) (lf 1187975) (lf 1187975)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 32437539397651) (lf 7527091336166825705524) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 8486466160781729382484) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616163) (lf 91266444738582) (lf 61029942616163) (lf 61029942616163)) (lf 3162439)) (node (node (lf 2886000675) (lf 100061598400566) (lf 2886000675) (lf 2886000675)) (node (lf 15906480331) (lf 126452293746778) (lf 15906480331) (lf 15906480331)) (lf 16108085454) (lf 3187075))) (node (node (node (lf 4630585349) (lf 10469457948) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 112158642372666) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068102) (lf 1130491477332590612) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007707)) (node (node (lf 1187981) (lf 94566456180780) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161190) (lf 136354475212896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105785658223678075989245982) (lf 1130511270018580522) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162391)) (node (node (lf 15944730714125) (lf 125356405981236) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867589) (lf 1026937270387376212) (lf 14295867589) (lf 14295867589)) (node (lf 9076870067985174806694) (lf 855775195645329446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285)) (node (node (lf 10773132750418740527108) (lf 136351656640566) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1958095) (lf 123153758896224) (lf 1958095) (lf 1958095)) (lf 1007735) (lf 11543830572))) (node (node (node (lf 581639) (lf 8265060165114212745244) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 126450951569466) (lf 7449468967) (lf 7449468967)) (node (lf 16711885015) (lf 138001863180310) (lf 16711885015) (lf 16711885015)) (lf 2007229)) (node (node (lf 1220629) (lf 8855355984270085161004) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 16644030584) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272225) (lf 1130522266477199422) (lf 15101272225) (lf 15101272225)) (lf 3195173)) (node (node (lf 8117414157133615890572) (lf 954862083089530932) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14430036163) (lf 1080981565830021206) (lf 14430036163) (lf 14430036163)) (node (lf 7584194667) (lf 7969885257028256448574) (lf 7584194667) (lf 7584194667)) (lf 3375461)) (node (node (lf 125905692565637) (lf 954863185017077814) (lf 125905692565637) (lf 125905692565637)) (node (lf 1843345) (lf 9150666050922397696102) (lf 1843345) (lf 1843345)) (lf 2023603) (lf 14228185172))) (node (node (node (lf 81000834017446539126980612) (lf 1116978477548650524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 13691076684) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 137999044902938) (lf 50033349713947) (lf 50033349713947)) (lf 141303889133792)) (node (node (lf 99516339626117) (lf 8486529189186280128556) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732696719070564040734) (lf 1026932872340865100) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731139264549) (lf 1130534362850115672) (lf 57731139264549) (lf 57731139264549)) (lf 3309873)) (node (node (lf 14966841503) (lf 8855446060660679245876) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 117656200757334) (lf 58829979623499) (lf 58829979623499)) (lf 1080994217999302828) (lf 3408241)) (node (node (lf 11812520100) (lf 1008906379203444790) (lf 11812520100) (lf 11812520100)) (node (lf 46734814781461) (lf 138003608412254) (lf 46734814781461) (lf 46734814781461)) (lf 2023543) (lf 126452897726554)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 737338) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470535) (lf 1130493675819008012) (lf 52232641470535) (lf 52232641470535)) (lf 8121147481)) (node (node (lf 1695879) (lf 810742499382820908) (lf 1695879) (lf 1695879)) (node (lf 1098977826827436180) (lf 14362329174) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 8412535051706494795828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1026937269984641108) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127239) (lf 104460584468502) (lf 65427989127239) (lf 65427989127239)) (lf 3293511)) (node (node (lf 11476967587) (lf 1080963973643714614) (lf 11476967587) (lf 11476967587)) (node (lf 13758931085) (lf 1117024657037197402) (lf 13758931085) (lf 13758931085)) (lf 62129856946281) (lf 3416479))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 1080980466318344250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348821) (lf 1130507970007253012) (lf 53332287348821) (lf 53332287348821)) (lf 1007677)) (node (node (lf 1204243) (lf 11543461932) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 131956697071716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269275294) (lf 1130525563669954602) (lf 123160269275294) (lf 123160269275294)) (lf 3293463)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 8855473099850629562452) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642341) (lf 8191327237512327004198) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 15369281699) (lf 8265060179407863906358) (lf 15369281699) (lf 15369281699)) (node (lf 14966972615) (lf 8855473108646722584676) (lf 14966972615) (lf 14966972615)) (lf 1007715) (lf 12080021515))) (node (node (node (lf 1188959098322862084) (lf 9150503880653881835548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11216124826914795126800) (lf 131948912394298) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777877) (lf 16845176854) (lf 1777877) (lf 1777877)) (lf 9445858999802391134396)) (node (node (lf 10537312403) (lf 954857686116761644) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 8486457149184428113996) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 1071961172771455038) (lf 7181475939) (lf 7181475939)) (lf 3227943)) (node (node (lf 4228128799) (lf 9150539922645040398388) (lf 4228128799) (lf 4228128799)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 7584194661) (lf 8191327250706466537534) (lf 7584194661) (lf 7584194661)) (lf 3506533)) (node (node (lf 10846928735012479320070) (lf 8486466144289054965814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839167571) (lf 131949851967594) (lf 5839167571) (lf 5839167571)) (lf 1859795) (lf 15436144742))) (node (node (node (lf 918828891648401540) (lf 8855446047466539712540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 1130496975696117792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3219847)) (node (node (lf 7822230220957683957892) (lf 1026915281496997932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819284126) (lf 8855473095452583051340) (lf 12819284126) (lf 12819284126)) (node (lf 59930162274341) (lf 122052099096584) (lf 59930162274341) (lf 59930162274341)) (lf 3522869)) (node (node (lf 1297054836638056464) (lf 8855464075059188760628) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99740291179273090748661770) (lf 1026943867054456922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856929871) (lf 3359091)) (node (node (lf 1400875) (lf 1026920777712959542) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 16844505096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147447) (lf 6715389547731715719196)))) (node (node (node (node (lf 1335443) (lf 7896026204447548293148) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 868410) (lf 33538124898317) (lf 33538124898317)) (node (lf 65427317907479) (lf 855760903269236748) (lf 65427317907479) (lf 65427317907479)) (lf 1153058410315284696)) (node (node (lf 1140957193) (lf 8486322023603420708908) (lf 1140957193) (lf 1140957193)) (node (lf 4228309043) (lf 868442) (lf 4228309043) (lf 4228309043)) (node (lf 53332690034767) (lf 1130512369261789222) (lf 53332690034767) (lf 53332690034767)) (lf 3293453)) (node (node (lf 10604478619) (lf 12080070708) (lf 10604478619) (lf 10604478619)) (node (lf 55531042021443) (lf 1117009263874228308) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 118754235842582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260747)) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (lf 1657386792662171696) (lf 3539325))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 117656200593466) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 1130534358286712852) (lf 123709622509781) (lf 123709622509781)) (lf 14020074998952721350716)) (node (node (lf 1812127763) (lf 11543593004) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 131956831289446) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 1130512369932877872) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 88521223397517) (lf 918833286070501428) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 1117009263874359380) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801099) (lf 7231979454286396899370) (lf 61030076801099) (lf 61030076801099)) (lf 3490139)) (node (node (lf 12148121765) (lf 9150503894947532996662) (lf 12148121765) (lf 12148121765)) (node (lf 1843407) (lf 1117018059967381604) (lf 1843407) (lf 1843407)) (lf 811059) (lf 12214255627))) (node (node (node (lf 106507) (lf 954848890023739420) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 131949851967546) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 1130494776270176282) (lf 16711950553) (lf 16711950553)) (lf 69826438225983)) (node (node (lf 117108525670547) (lf 963864884297777196) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058221) (lf 9150548943038434689100) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130514570432561222) (lf 15369789635) (lf 15369789635)) (lf 3195179)) (node (node (lf 4228112407) (lf 8855401024664405458996) (lf 4228112407) (lf 4228112407)) (node (lf 1630405) (lf 8855464093750886432854) (lf 1630405) (lf 1630405)) (node (lf 7315693613) (lf 972886378143219782) (lf 7315693613) (lf 7315693613)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 963870384271835190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151123) (lf 137998105485324) (lf 5839151123) (lf 5839151123)) (lf 991349) (lf 16644104312))) (node (node (node (lf 253969) (lf 8855473069064303984668) (lf 253969) (lf 253969)) (node (lf 3557187605) (lf 126458065109076) (lf 3557187605) (lf 3557187605)) (node (lf 6241869901) (lf 1130512368859136032) (lf 6241869901) (lf 6241869901)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 1035922480751755308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 7010528436916257636364) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955)) (node (node (lf 10805829789) (lf 1035926878798266420) (lf 10805829789) (lf 10805829789)) (node (lf 13826097355) (lf 1117015860944044122) (lf 13826097355) (lf 13826097355)) (lf 69826438324327) (lf 3506547)) (node (node (lf 90067113590792198824411146) (lf 8855473083357955145782) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 137999849668616) (lf 121510330671253) (lf 121510330671253)) (lf 7986798679) (lf 8412490002516081475612))))))
set_option maxRecDepth 524288 in
private def p31681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a61d3812911cd01f603e803d033a19fc32186411c120bd40a8816f02d6059c179829d03ca16ac7158c4b1c52315a715ce2b074e37940258e2f18f2318c6548c03017e092c0528da69c63388c0464e2f809637941228e2f1c4a389c108859900e632e40928dfe9c5f012c62d8bfb017e029c6d3cda7011938b63c086b29c57330c6788e298b32389e5668ac50afe2afa712c0a90ff9388e3598e1b8f021a926d3c6a71b4e03e2377c41d1699095e35482570d061bba70ac15902ba3152708c005069137f62a08c529bcb01840318c6080fb01f417a46b18286377a03ec6470c86067411a867f012205440b7816b02ce1ac4031824b00fa322c6228c5d18e6324c05483a711ce30c6092812700e600ec618407d8cfe0674358824b00c6059c0b7815100fa31e46258cc3074e1eb460148e7809637f23d6c04b005a029436ec055011a1afe35f868c80fb19fc0ce86b1031a059c0b5816f02a202643238643046a084c36e807d015219dc6f98c808dbb092c03188e70dd619cc35086dd04021eb446285830119239e12582548d63059c0b5816f02a232a46308c49196e31dc1228061017e012c1d380a9011a1a9433d86b31c220bca33bc24b00c60e842a088e704021b7c33b86a3011a02a462d846d190519fe32386430cfe38546fb86b10d7308d40cec19d041d1ac6179867f0d72385464a822d1976063414e8c59009638046428de51c3603e435886770cea018c7108e23005a303a711c00f05f60e0467682ff060233741af8ce49c430634031839707223374676803905fe003a70fc50d069938760b582f49c3702dc05f8df918e13866120804d011a1a9433d82f30dae0a740eb4e17853a0bca70ac2f502a21ae433f822f1976018c1188cc7047e05bc6798ddd18b2012c0b38c850152023435086730dd6384e10882549c230a7407c4de99bd21ff2707c15901f1383609f811e9bf70d5429246b9985619fc7058e01190a028402f86470c861ae465d823b05ea05bc0b58cf318b231c4094804b1bba37946fd808d048e07a465346b9985619fc7058e01190a02846f2805f042208ac1078c95003e008c0198df918e204a403586970ce61ae417a809902de0e0c6798c5919da02fc23681189c17191c3218e079c0e08e2704c09105e9381e11e8e05832e083a6f4cddd1bd119fe700867e9c071e443514e0182ce0bd233fc67f041632ec6428de505ea02440b7816b19e631646388ddd1bc238040528c0e9c0302fc02580631bf602340fc81fb14b6045c52286b9094219cc36281789bf702fc0258dfa9bff018c11f80a902ee023435f86c49bb317542e48051056637626fec0bf011a37ee35086a30d4a19cc33b867b0d8a1aec35981790232127407d4df982d6048a6f3c69100b9239635a87690db1237e07c80550ff71abc3c7868c8cff0bd433f87fb11c919fe6f385d30b9202440b7816b02ce33cc62c8c71017e19fc6768dad19ca10cc20e88de9bef37441794df58f461dda472c5d30b9205bc0b58cf318b231c42368ced1b5a3394219841d11c937ce1c8837e9be31adc0c781d70d061b6a3fdc6470c8a174c2e48091013205bc0b5816719e631c464284a708da37846768dad06fe10cc3fd8391029537be6d684329bdb1e943b1c7970ec537ae36d808d0d061aa26f4cd9519e5379e0a882f49bcb055462c4de3831e075a3fec255011a1c7e37586bf8f1e1a8233fcc71190a37846ee80610c8e191423687fd0232052c0a486bf007601dc33f83850e3e0dd417f839719b937860928127025230fc6158ddf807601ca6eec3a3073e376e6728dad19d9376604a82f89baf112421647738b3a1a2634487729bab17c43318d799af2186a6e9c6450ba6171419a84009ba317542e482b29b9f164c04c82f48c4717ac19784950801110e2f584430c45067e0cf81a10bb91a2e345878c9b9b044c09b4dcb8be21bca6e4c2e101ca371e2f6826f052937060b782f4898b18fc2628dc10f2937160cc80249b8717f43324dc18f2e1d1a6dfc5eb07c2111424b80e708051bce3158664833718fc0cd86f28ef71dec2e1472b8f121caa6dec5e70c0a18826ddc73f0e9a1c0a39bc7a30e6d36e62f3861e8e631e8c3984db78f121bca273c01f0042139a3b6c62b0cc2166c3d087a30ed936d630d8db3898236c63c387890e9136be2f485030ca21002104c19704110df6188837c9b5b0ec4188838295db2bb46d685310a6e2be26d6cb030a662bda576caf315e214d457646278cd6189a6d5c6d30f1e1baa6d4c7151b4f1da435a4da582d212da6d1c5e10a02368631f875303371e243cc41998332066c2ee4d9f8b96175c2164d9d8c0a18926cdc08f012a061a6ccc5e70c4d10c6058826286fb0ec41be442b886217342154d97981211b46054d938bda071c28544b58616364a259c4b5013212ca6cac169099a0eb425b4d93871a0ea41be4d9183a206f40124d8f8932195a6c6c47f0c5e0dbc2a98d8b88e218fc39b8d898f461e4a6c3c7850ea31e5c3a84d858c7e1ba43ba879a9b07124432b4d818bb617340f282b29aff18bc23f836f08ed35f623d84729af70efc1e7809a9af31e0c6bbc7a30f412c465888b2908722d62588c43b087a2c426bac84505ae28826b9c2dd118135c61f183e5004915e62bb8579011935be0ce81e69adb11ec317849d07ba11c230dc5df0c35) (ReplayFast.packedGroup 6 0x3332702ccbd0552312a645cc8b1c0a32a275dcebb18e108ae0cb822a9d770b1c65d471987063302355c6ab06961c2e38587189d7308b41054e499c92023274cc0a5013e31d474c8c189d6f02e46234eb599520b1c65e422b84560832759c2c7022d1a6e024809f00d6015c73c869a9d6302fc07c4ead88f60f7424e84729bf716242e885c91bf53aae107823a8dfb1e5c37e4e2d809202940aa817701f238b43644ea98d6a1da438a834a9ca31c4c1a446e5815a08c472846818dca003c3a286809d4702640b6858f18aa197c62c4e9b8c7e1e143cb87949c4b17242e984328d7f1afc02b478786020d1a39cc5a50b1d1a2e345872c8e6b1e5c39c47298f121e1a36ac7350e9a1eaa2e2c7970e51035606a8dcf1d3617147518cbd189a012c7548c7b02aa3aac04c816d19a61b54656820f033a008c64d838304823334032839f1c491b560548063047e3ab466c858f0b26165428682570daa0e8c64d852319953ab61d38eac9d573a8c6268ea918f605540258cbd0c8e1914091811f003e006401080c5029e083c6568eab19b23ab41cd83a11d5f0e0c6664ead847e018c7124eab875e02bc04d4ea982ca048c706801f041e191c3218239117d3a9e1078cac9d473a742ea85c90561171674d8dcf01aa3a9c0ce8ea903ca22fc32385c50b9219043218235038618846378ab51d462af2754cc651d3b3a7450f4ea7943e3a6c63285d50b923a861578e9c9d3f01346f181d71c7a318274dcdcf1c3a37446314dcf81aa3a6c70e80d51d360bcc06a8e9b0baa172415982f502de31b462081511c02316c0f48dcf033a31745fc867f18c237941d3824b0f593a7674f89aa9d373a6c12e88be9d3717542e482b1143e17142e886410c8626ac5628ac905d231341528c9b03d218842828cd5158e14dc55a4e978772163a06ac0d5143d12a628681f984b216542c540d59d3638740fc80d514123a6c2ea85c90566191c2e285d50ba2190c74381e918ba0a4c75041f984223a6c1058c6103f237946ec80d50952084c10e8c63182638040568c5b1882399c0258bf9014a00b43d6805507361a3404d878f02de1abc63684ab01f919962fd84a50cc912a61088e9b041631840fc8de501aa317417a8c410baa17240a8816f02ce31b462d84a91d2e279a254c04b094e12a407e86b50ed21a9c04680a517f13a6e74d80d59d3a3a9c06a829d1d520a9462646ad999a0e8466c40d5853a3aa4626804b042217142e4864119363aac646819503d230141068621197a3a5465680a7042e0154610868f02821e4461b86ad0172035415c8ac69d570a7475482111d56048c0b2820b195a0874610814102013aae2ea86470b8a06a4149829d1d52031461b828512653aa60b582f89d4f3a7470b8c649d4b00bc02c4ea38a662b1a750c9830a0a06b45e04e9d9d3a3a7e1748ac89d3b0b9c74dc5d50b920ac44d54e9982ca383274bc2b31b9e07a403e40d5828230dc06a8125023e0484048801300e53a56014802b184230dc0a0c0c502820482749c26b05d20b32358c0ab0d613a26630854118d5365e6cb8bf89ba30bcc7448dd09d2317442e48e8f8a56164a746c3af01353a2e11f8241192d3a261298e879c72373e17981e51b9d301e0258e85047e095c603805d18153a16025805d1801301e1d1839f180e3a1466f4e7387460e7c7394ddf8122377a733ce671882054c6214e038402023470186de9d0b39ac741c02900a93a066598dad196138660c78e189cff0dfc7358385005201b273ec04d1bc6077428e8cb09cf703e462440a3814e028c5f94e798f021a4273bc04d1cc539d61d083a51ce732846d68c9e9ce3012c0468e2301fd39be205841d0976328a37dc7a30df539b615289fc9cd736b41bf8391184539a605480a717f5389e55e8e270af62b22733c15502b2316a732c4131699398e01580549cc317542e4816705660be272fcca10a3a337a671c51d0a2a338a72ecc5f18d614746d68c689cb7144c6524d898b8618fc6c487769cb31e843324e578bbe372c3d0c63f1b121e8272acd770e9d37d62e18df50e9d394e0578e51807a01ca727c1b303d91b56031804d031e38ec10086d50f221b7a70dce1b0dad39362ba8b8e9c97054c094808d00da3926350878f0d2d391e01f80769be70ea46f9468787420e9466f46838e32023434386aa8ce71b4c36d86730d061a3438b8e109c8b016400181d88cf719ec352808c9c87023435086a50ce619ec34687131c23384402c4e41811a0d2435287810e2538fe117820a9c7b06241074e3b831e076271cc07d1bed38de180841d069938d628a8cc49c57007c1074e299c1a31e2705c3a1074a37e66608dad197d19de6ca8c78848b36b4670407d80fa382c105867f0cee306c70082449b4f02dc05f8df918c1091665480a300be091463b82f502a205bc0b58c49196e38a463046778cfe01f470586470c8a018c1258e2b1c020bcc17a829d02a205bc0b5814b1b4e085c71b83a70146085c33b8c431c6a310271bcc8318da38d609487f88cef012c1258063011a1a9433d86b301f219dc05f8c6c8cef012c07c80fd001202fc20e867718d236b46354da7982a30446148c130152012c1d380bf1b4d38ce02a800101f1095e12b808c9c5719fc03e8c1d1c0238aa717c3a9013538ae125806318f20bd4050815102de05ac6258cc318c6)) (q (ReplayFast.packedGroup 6 0xe9c1d18ddd0b26163c718c523185f3b4466f48df80c6017c0328c1b0d3737cc65941fb833a05940b58151009207ec6568c77014a237c34d808c91bf067404c8251048632ec3e2c73919511a6e3498165033a31dc05280870f8907ee34d80870d2605ac0a8804903f6000474a80f9049238c20fdc69b010e1a4c0a8804903f6048405b88de8d3705940528e69013e39fc63c41fb82ca07ec762816b03f63b840928edf010e1a4c08680d502ca0544024808d0d421a943538c2f0f1e1e043b4869b0d8a1acc384821703fa03f463c8cbd02f212941784ee1849208fc65e41fb824a3b7c0b58151013201240fd8e7f185e0234124824b1d931ce466c4c2f810e1a4c0b2816b02a201242ea85c90d421a94353878f0f021da436286b301f203f405c8c2f1d9205e425282b113d130be60a8141185d39fe08680d502ca02640528c151be639fc64041fb824a043406a81510092027c34d81fb0db93b7e0ce80870d2605940b6816b02a201246698c83196e029403182491dbe02343e2c6a10d4a1e3c3c086c50d661f1276fc19d02da32dc03180991dba33a46d6838319c2008418583a50242336c6798125005e37cc2c78c290b4a1a6c10b8cc2810f1a4c0b6816b010e0a8c6694edd81320e741d08ce119e63b6e29185929da733cc739c54119d1021e042816502d6054404c8049010e3a6464d8c751ce61efc6038c970416083c108801f004604841c181251942019476987910d3201ac60c8eb91932090c3fe4ed38d8e05da603c0850f7e39cc0b58c9b1d320544024806304921b723dfc029005630640a08c328e1f01247524087813206743878087073e0e9c1d18ddd1d02164c2c7852319be0e0c73585a5004200a465f8121042e049434d470f82ca05ac02487bf0e1e1e3c3468c07005a3b4c63d80a500a93b561288cba9da70a8c3494e7f8a823b32603c69302d6301c1518c8c980f05ac349819d1c221efc38a87690d6a1c4c3c086a50e1e1e3c3468697053a043406a816502da054404c8095032a079c0f48ed31daa01942a08ea30b1e148c2ca82a318f639fc65e80a503f6301a76cc19d0c82190c2ca85ab0a4632c465f8ccb04923b5e05382589da702642e885c91b5a1494769858e9dab0a8c6664ed381323b461e2837e8f7f0a74349816b00921efc1518e1e9d9f02640248c911b5a0e0c64782fb1d8710741a34e1f813202546668dad0706332c01182fb083a387c0f34ebd883a28fa3dfc19d0d26043406a816b0f7e1504708c2a319591efe14e869302d601243df8e110a1a38dc75185230546332a751c2a319b1384604c809503ce164c0ca8c948f7f01940ce869302ca05ac0a880991c22164c032819d0092143471b8523199631fc3df8cb09c2333646428cbb0f7f09243d64693810a043406a816502da05ac0a88049188e310c6268c55033a029475f8c4900c6092404686a10d4a1e3c3c0868d0e261efc14e8e1118a615043498c589c23026404a80491b5a0e0c628802305f6079c28683488f7f05b462a8ebf02d631340428c47033a31241248165188602940a8804900c6023435387690e121a943c087130d421e3c34686931d7a3162349c0990092164c291850d1c223142042c16502da05ac0a88049010a1a4c6218c4d18aa02941268ebf0f7e3b0c04686a50f021b5c3e0cde303ae38f462447bf82d61a4c626824d02ca310c05280850baa17240ea82b7021a03540248c4b0f7e3a8a349c1650f821a4c762c0a51cd231e2349c08502a21a4c12688e49c67378c0eb8e3d18ed239602486950e8a1b6c0eb80090006237a3e0c08502da05440248693049a23943e086950e8a1b6c6f181d71c7a32da34ac0490d2a1adc71948e58d260934042816502a20124052809f182a050475c8c2f18ee02e46f188e501f11f06349824d010a054404c80490f821da435386d903ae0774003850d011a164c453c3a71bb91f06349824d010a05ac2ea85c903aa0adc08680d502ca054404c80491d8a3b2476787c1114e09742c78a0d190a15cc2bc8e1b9c360772453c99b0416229c0fe8c769d9f059404c865f1d9b1ce46424ec5810a05ac2ea85c903aa0adc4d14693810a05ac2ea85c903aa0adc0b2816d02a2012474a8c7b19a6029402a868d0d221a4c3c787810ed21abc3648ec901f203f44f480b7094a3b12765cc811b5a31fa764c6cb0d6a054402480f901fa02dc24e8ec5824204940bc4ebd8cbe0bba3f1c08d05de1a9c3b487088f8b054402480f902ee02dc75e4085810a043406a816502d601246218c4d014a09347628e051d461f1417487e29d4705ac626816d18aa3afc0a8808d0ffa1a84108878f04161bac624825903fa16547518a249d8f1ce462c4ec59d8a3044014816d18aa3afc0b58c4d049a059462180a502a2012476186dc9d8b05b462a8ebf02d631341268165188602940a880491d860234350878f0d1a05047318c2c9d87018c02f8c491d833ae46084ebf873e0e8c6298dad18a102160b2816b00920aa474a8c7b014a0154346868f0f1e1e4435086af0d3239fc0428241048e32f4656820b1d72083c1088c21003e01ac75ec125024139fe0b5816518f602940b68cd302a2012473f8c37017203ec20e8ccb1b5a3334032839f011939fe0b5816518f602940b68cd302a202640248141018a3084090805f024a02341cf83a31cfe) (ReplayFast.packedGroup 6 0x333202ec04900b931760438c5d0b2a067465b816f193a312412c8e791d0932d616388a898bb021c04c8c5d074e0e7c1d18ddd1c62164a62ec595010a021c0ce8de502a2012462e871f193b3b841218cac98bb3a1c0434c57814e169463c471f811a1c7c12c498d873e0e8c66687e39b5a332a3e0c7c1049e094464d47c1994e093466c47179be630aa122c24519d11c1e2368cc08d2b0d8465a4579995a32cc32f846d171d01b60308c9d183200bc094806c83b7197c16382ec825b1504522408783b6021c0428151009231046238c5500c21a5475f812d189215e462c824f0e0e1a7c053809f1d82312a383c51518ad15e604380851882076c62a8099188e3afc34a806102a201242c9858f0a1a160434f82410af11a7e6f581d8825b021c0ed8c551d7e311c34a8085188201840a880990092091c0968c590b26163c28681d90db61d14354808d0b03029c2bcc5a5189504b60438c47048e076c62a8ebf0d2a0214620806117c2054402486290af2314c2368541172a291432c865f05820b246268e611886029404686a30f221aec36f871b04020de41bd856100160c141838d89025a04622bcc695013201246d6838318a20bec28e83490e2e1d1436d81d883b7021c6238695010a3104030816f189a09340b48c43014a17542e482b702a20264024857903b214342c085931896316428e8c511b5a314c1d0808d0d421a8c3c787910d2e1b7c0ed8c49058e150410245818d2a0214620806118860294626815100923a747628c590b023b2234ac189031e083c62445798092021c0b78c4d010a310462381691886029434a8061049a17542e482b702a2026436d86d30e8a1e3c35486eb0d3e381412c8e9d0b2a15e42c78c588d3f021c0b48c43014a02146208061188e05bc626824d02a2012436d87450d52023436b87810e0e1b8434f809903b631240c782c705da08142c18ec683b70214620806102d2310c052820b1d7208440ed8c108d2b0184126815101321f0436d86d30dae1d143c787810d521bac383808d05d60b1c624820f0416008c108838304aa314c62583a11d8d021e2ea85c9010e1a5462e82e705520adc74f87e31c66027c6f782a9049a0544024898d198630a475c8eb11be232da4c6c0bf0552093404c8049131a0b1c74c81dd03ae14340c48593041e32ec32f89b09d33054436d86d70e8a1e0435b870701fe0bbc2538c329c670aa4126815111c937a61d083a51d951f8e043869518ba0aa42ea85c905ce0adc74f824d0092029c6d587e31bde37a46794def855238cc74f4de980c209346f48cb7058e263c4cd8e99132937a60a88099041e082c011821107061ff41d08ce88fc7012412682a9014e36ac74f8061010a05446f7898d1bd2197c1d387e29bd337a475d8ecd8422082a6d5c0990b26163c28685951b56077274fc24d010a054404c89911d3e1b4c36b878f0f021bac38382ef0cbe31c42c785951d6e3b5c6314eb781321ce24c6c98d131d31760428eb718ca317434a4ec9849e0124053808d0d421a943c787810dd61b5c12c81d90b2a15cc2868e269d8b090404c85930b1e14342ca81d91b5736ac12c4eb7810e02147308eb718b53a9e0b4816f18f531761528c5c8ef31e5c3bc85c298bb31740a880491d8a3a9c0eb4ec5813209041278ec919793ade34a808701323984179829d1bde09041278ecd18f137be02481511bdd3a9e36d87450d6e3ac274cc15101323a640ee86db0e8a1aa404683710b0633a46798dad1d213a6604c850d0afe164c6794e33855209340a8804902d237be75886b50ed21b647194dd7842207fa4c8cc6d02d2316a4c6c49b0b92174c4cd84a1094e26446eb898c8d2b021c63a81691946398464d85d50b920adc0428c5f01321a5464b820f00460e0c650846d1867268c552869d85d2285a34ac08718ea05a46518e611936021462f85c90ba60b1c5128a1708da129c6508def1429021e6fb8086845f01240fd4087845e1a54043422f8d2a05cc0428171014a05440248c5f193602fc758869d1c5a1acc60c8125024e1e0461987071bbe08bc64b82491d070b1c1754695854a1a52117c21100923ae41178c99190e090c016825500aa39e673c86ec8d3b021462f8061014a0544024812902ee39fc36582c70ed2325c34e820b042200a40354e7f817e0184363811698bb06240c78ea6980f0e5c03a46c78d7a1aec3c087910d661b1c07d87bf82f2102c25e84b28d2b0a8c64d41fb805a01520edc029180d021e052808502a2322c0438c6303b6317411581fb18c1076e052808502a20264024818b11ca1a54127874518e21b6c0ed408782a2322c04380a500923ac4357878f0d1a1efc7418c1c9917029412088e48f7f01240a88eb10d6a1da436c86af0f1e1a3405280990f7e239402a824f000600b446f81db83b614342c94c07825201aa46fccbb045632523dfc151014a07ee12388e4810f054402480871d621abc35a878f0ed21a3436c81fa8d27164c66341fb814a054404c804911ca01541208247049e000c0168c8b03b63ae428685931975021e052808502a22394120824718c63ae4630408582a202640b68165010a1a4c04381fb194631d46038c970416083c108801f004604841c18125194201943df8e9902ee38b43658eb70ed230cc34e814100d630620fdc099033a3b7c46f81fb073e))) (q (q (ReplayFast.packedGroup 6 0x301c35287810d661c6c36f8e2719d230a41808e3085db1a4c1c68dff010a021c0ce8de50d5605440248719011a1a943c086b30d461e4438d86df0d7618a417d8ddd058e387c71382ed02d231545f78ce9017e150408b811d14b60814101837709020b74237865b1c67064c0c88be18ac23622176c2c7010a021c0ce8de502a2012404686a30f221c6c36f86bb0c520bb46298c4317c2150452d8a45040a080c1bb865b08ce11bc00481930322158408b812b1b110bb60428087033a37940a88049011a1a943c086b305d938c62a0820300d20dda176c15100920bb2713c15100920bb462c4e1f858e0d142e485d3093610cc705865f18b233b420e846d1475382e2e9849b0b920d142198a47147e11b420e8c529bff021c0ce80851bdf03547448c709bd33094615846d06f715041bd4c078122301a6eec5d1068a0e342e98319002e0214043819d1bca1aac0a880490d261c6404686a70ed21d0c350878f0d8a024465d8c61196630bc63b8c5d072e01d40928c7c998b0b1415f8d8898fb05440bb4c5d810e067463b808518c2054460d812902ed30be0a88169189232dc20e865f08da12ba38cc2491da90e363558693010a021c0ce8de502a20264024837f071a37cc1c28719197632bc12889918e1e023238cc6ab0d260214043819d1bca05440248249011a1c643878cdd18ce197c163849b068a17242e984331d7a313a387c6a10f1e1a343874719810a021c0ce8de50d5605440248249011a1a843c7868d0e3205a47528cda8e330214043819d1bca1aac0a8804904920234350878f0d1a1c647528c7c8e3309243558085010e06746f280490e32313c6088c41005e392a38cc085010e06746f286ab02a20124124808d0d4a1e0435986a10f1e1a341768ea518cd1aae3498345010e0674042815100920e941d1868718e232ec33f8cf31be633640b48c2b058e321462c81291cfd1a4e75b805c8d07102c291c0bf01f5107e1c18cb285df3a9c669816719050176043808502a20264024805d18c60bbc65e816f00fa312c66185931db602fc2868cbf0746107475480fa85df021c02e809905de382c663858f1db632fc1ce8ed119810bbe043819d00ba32a4124808518c60b1c5f58de502a202640248629011a1a8c3c886bb0dbe1c6c1778cbf1b5a33041b98edb198e150452d8a45040a080c1bb865b08ce11bc00481930322158408b83a785ba36221b9c249058e002c006811d06e60812177c085010e06746f2805d195209240a88049011a1a943c0871301323314177834905f60c0438c42ef81321434289869285db02fc15180f88583197c1764219883a197c51f405d810a021c0ce8de502a2026410c85930b1e143429185950582090c02e816905de0bac0428087033a379412181510092023435187910d7602646348ce11962314416380bf023a095c23682171cd6337a177c09905de33841cf8c2e85df02641d1839d1da233a202ec2c10486026410c858f010e164c291850d00ba02140ce8de502a231fc175839d1da23202175c0491c850b0610c80870132164c291850d00ba02140ce8de502a2012475382c118ee31fc641823f0746310c046841d0d550b0602e8ea70432021c04c85930a461434042819d1bca05440248167189a32746658cd3083a0e8c341834a843301740428087033a37940a880490c5201f464e82eb1d4e31945f68cd9195a334c1558c4d011a02fc351857d0f22150423686bb0dbe1c6c08e811906f22e541bd82c90582123432c800d060e0c1410c820085d7021c0ce807d193a01740428de502a2012420f82ab011a0bac3528c5b18ee1e041638a25143e1c4c2a083a685570e8415542eb82d20174043807d033a327420f80851bca0544024808d0d4e1da438482ef0cbe264465b8c55058e0a8c17542ef810a021c0ce8de500fa32740a88049011a1a9c3b4870905da0bbc62482c718810bbe0428087033a379403e8c9d02a2012404686a70ed21c2415182ee883f0214043819d1bca05440248c851d7605a462c8cf31bba023435387690e123a8c17543a785560264024865f0afe107c0b48c811b5a0e0c1d38c7e883f02640248ce91b5a0e0c67083a785f60d22155cde9074e3172153c2ab054e362220cc65f017e11b429f8539023a046425684af058a121c20f84191b1131761d2816904891bb66d68ce8843308646c4457d82a2263404686a50f021c4c6668e1f1b5a0a74665841d1ce115de043819d195a02146f28099009200b40c6800f04020bec2a08eae80bb017404380990b1e01f432386ed18ba067464e80851bca054402486430afa15dc6388cbb1d7632d450b8a1f047237bc3fe4577810a021c0ce8de502a201242bb457d810a021c0ce8de502a2012466c85778ffa15dc2be8ac898bb02642c78c5d19b2166466a4c5d8132163c043819d010a317450f8e9d1d7607947134c5d842202642c78087033a02140a880910092317450b8a250aea31c465d8de1042e30ac6ff8def9be60dc46764c5d8132163c0428087033a3aec0fe859919711bb6043809900ba163c03e819d010a1bb45668aa114422b140fe8c61195a045408982e91c5a3122376c087033a026402e858f00fa327404281510092379412b8acd14422b142c18ebb19b11a1e3438ce5073a33b202ec05d18ba08fc2ca86910f021bb412c4deb9be6) (ReplayFast.packedGroup 6 0x244024812702520da41d08e6b187630943728ddf19220844016818d03fe1b843c0869100ad0da6094808b0222044c6ed8de118560dc41b48211046228ac1018c951c421b843c08678987b3a041d08cba985f043c02e8085010e06746f2809900923b6c6588c070dc21e046f3471582e205bc043819d0e2a30bc61cc7191c6130be0b8816f0e2a044c092810f00ba0214043819d1bca05440488049011a1a8435186a50f1e1e443c086c50d761b7c38d86b311ce301c6d68c2f190a3a9c64083730a820ddc101838500d2084403c8c14985f0444089812500ba0214043819d1bca05440938129185e0e3420584b3097a05f2617cc2d18221b946174c07824a31fc09381291872308c3728ddf180e323a473c085010e06746f281510092023435287810d6631247088eb08e2b0494087805d010a021c0ce8de502a2026476d8c7f18a232c46658129049215f661186e50f5a323a0b8c10f00ba0214043819d1bca054402482ed0b0a05c4349867f0496023435287810d6615f470b8c548afb15f4043819d021e0bb404281710d2619fc125805d0b0a37940a8846d0e2a36b464088e718a51c560878085010e06746f2815118fe239c628457d810a021c0ce8de500ba043c2c2815100920bb40b886930cfe092c04686a30f221b7c09281130e2a15f46704715822604940428087033a379402e810f0b0a054402482ed02e21a4c33f824b011a1a943c087130d461e4436f846d0e2a36b46408c53024e04a461d8c250dca377c1088dd68e2b11b404c8c7f19be1aae0948e6a8b0b026439c88a719c23b74376457d990636b4093812919d230f461485411bbe084410145779996334c6d6846d19990bb6740846d196d043e0428087033a37940a880490d261aac0878c7118c2336c125808c821f0bb43498087033a16140878577148a1c540b78cad19b215f4627c54119991c562c2810f0aee29145238693068a02142e885c902e219fc2bf8525148515de2c2810f05da054402485770e2a05bc7538e7f18991c562c286ab0d260214043819d1bca054402481710cfe313c046824b0e2a387e05f8c48989f15dc2c28e27017e313a2bbc5850d561a4c088857702de1c5470f458585da1a4c1a28087033a17242e9817302ce05a41778cad19b215f46268433083a33342a0846d1699043e08782ed0d561a4c0428087033a37940a880491cc23a140468e43068a17242e9843302e2161433f4e85810a021c0ce8de502a2012435086a30f1e1e4434686bb023239e600080569cc3043c17686ab0d260214043819d1bca054402481151c4e023438a8e4382de38c6656824b19b11c56043819d010a054404c804902e219fc1258c49196e1074236838d19661ad41c1876905f61c541a34e2785da054435086a50f1e1e0436286b31c4e05bc75387bf989a1efc1c64e278d4a1e04359808502a201240b88c4f1c2f385c7584c4f813231542368c5307061c3c1858c4e8afb0214043819d1bca1aac0a8804905da1a4c66c8cad0496023404c83830e1e0c2c664410f85da1a4c1a28085010e06746f280490b92174c089810f1c4e05cc0b3816905de31342198cad19b210741258b4d0a8215f2713c57702de1a4c2bb867f068a021c0ce85c90ba610cc70f85858496312465b841d169a16145a94e1f80ba021c09282ed0d5602140ce8de502a2012404686a10d4a1e3c3c0868d0d66387c0948c45071a107461486e50f5a324a622c04918221b940fd8c449c3f054402482ef1886377620e80fa8aef049417686ab0d2601740428087033a37940a88049195a336463d824b024e04a40468c3718421a8c3728ddf0f22323410886750dbe15da6ebc085010e06746f281ff0406063464a8c930a823b3a66dc693010a02646ff83830e1e0c2c6334c7d98fa31da62ec38506fd30be6248c11188a377c603c18d1bad0e3602480fa85db0214043819d1bca1aac0a880490d261c6404686a70ed21d0c350878f0d8a0e346ff82ed197632cc6178c7718ba301c63e4c3188363622603c6a10f1e1a3402e8087033a012409286e503f63222176c693071a37fc0428087033a3794355815100921c6404686a30f221b7c1638c0703fe08441764c078d260214043819d1bca1aac0a880490e320234350878f0d1a000c02c42ed85da1a4c1c68dff058e0214043819d1bca1aac0a880490d261c6404686a30f221aec350878f0d1a017404881e900b20004014802d022e31cc6188c16932301244c842ed8d260e346ff82c7010a021c0ce8de50d5605440248719011a1a943c087130d461e4438d86df0d7602440b482ed180e336c62a8cf319d20bfc05f8541022e080c1bb812504220e1403480791851301e0248e0b0cbe33746768c5905fe3b0a176c1690d260e346ff82c7010a021c0ce8de50d5605440248719011a1a8c3c886bb0cea0bb40138043008a00fc6038e0b0cbe33b462c8c95060202fc0c6800e980f315461e8c29017e04bc08b42ed82d21a4c1c68dff058e0214043819d1bca1aac0a880490e32023435187910dbe0bb40c482051c3e3b4a176c1690d260e346ff82c705da0214043819d1bca1aac0a880490e32023435187910d76025401280b7023a301c705846d0cbe33b2603c693071a37fc1638151010a021c0ce8de50d56012438c808d0d461e4435d809505da009405b8117024a)) (q (ReplayFast.packedGroup 6 0x2640438057014e02040b8808b00ba05a40b3819d195a32c46248cb71976197c1648b5308261a52164c0870102067402e8169196208662e485d306c210b20b8c58f1db6169465f408b80ae027c04c80811cd601740b48167014e021c0ce85c90ba615dc1768305058e022c0b8821919d2197c164842d19ce104c51f42c98102026402b809f1cd608641b08cde8433020402e81690132021c02b80a7013e022c0b8819d05da059c2bb8151858e150450f408b82a2163a040c05d02d2059c02b809f010e06742e485d3068a10cc1648081083215f41638a451476291c2c085410cbe022c10c8c548b0333cc20e8c588afb174c2e483450866334c6268cd9184210746f98c4f169910662e985c9068a10cc6568c49196e32ec20e865f16a5020616485d300ba05a42e483450866059c02b809f014e021c0ce82ef060a0c1c1638219011611b40408cc284331c5c10c83699be630a2045cced19d2197c7054081810e067402b809f00ba05a41778167060e0b1c18280bf059202040428de5060211b46798541011607a4649430799a630842368dea860b0aac6f98c1085df32dc60d846d0d350b262e9805d02d217241a2843302ce015c0538087033a02642c785810592169475a8cc3083a28ea164c057014e02642c7805d02d2027c0a8c5a5183a330c6f98706821f1694654405d80ae029402e8c7f06c2042202ec057014a027c60a8df31902021c0ce8c7700ba32142a085c90ba60d14180810f05ce05bc1778c43086611b4377410f80ae029404f8c151be63204043819d18ee01746428541014e31e404080851bca31ec1638c43017e022c0f48c7281170124016818d0d02081202ec057014a026462b858e80af021c0428099021e015c6348dad1db637fa02bc10f00ba0214043819d1bca054404c80490116015c0b381690d22161404686a30d4e1e443b486bb0dbe1c6c3a1857d1db60b2408c86ab1c3d0b262be8dad0c5210641b48c07017e047416b82c705922fb46698ccd0a820dec1bc8b95001a0c14183848d0cb22f84100436998b20da466c44198c522fa46568e81189232dc65d80bf0cbe04745ca82d7083115f66288cb119960da605f82c70239015e045810f010a021c0ce8de502a20264024857d02de1a44349805706d236b433c86ab0d761e44351808d0f7e1ab41638a47148a1b1c2c18c848d57046408d80bf058e313233cc099010e043c0b78691010a06746f28151009230f433c808c80af1a4c2be816f0116043c0428087033a37940a8809900921c5402b86ab1b5a1efc35680bf058e291c522811d0b061af43c086b31d463ac2355cc7f0d561a1a02bc7150d260264043810f0afa05bc348808b00ba02140ce8de502a20244024808d0d421a8c3c787910d1a1aec36f871b14561eb46d68c07017e04741638ccd00ae0dea603cc4d18a6239e1b9837a8f5b332c1638c068e2b1a4c04c8087021e15f40b78691033a30f447346938132021c087857d02de1a440ce8edb19620da466582c7185d15f6045810f010a021c0ce8de502a2026402486930afa1a4433f824b1892369c38a81190d7a1e043598e168e2b021c0ce857d0d26026408786910cfe092c63b8c4900ba054402481250252306c3728c89005a0154346878f0d5e385a2bec693010e01740878585011602140ce8de502a2012404686a30f221aec38d87150cfe15f408c800b017e31446248dad06f6314a2bec57d1b5a017463e8085010e06746f281510092023435187910e361a843c7868d01161eb46408cdb06f51eb66d68125010a021c0ce8de502a2012404686a30f221c6c350878f0d1a022c02e8129188a336c1bd8c250dca1eb46484cdb8092015e00280568afb0494087805d010a021c0ce8de502a231fc62881290af931f60928085010e06746f2815118ee31240948c1b0dca1eb464447158d461e4438d86df0d7637940a88715023604640058c7d058e332c66c8dad06f6333263ec6a70ed21d0c6568cb118ee32dc65d865f095a12fc34a471582a202440928715145631f46658c7b1b5a049c0948ccd186e30842a0803b06f20e1403a4c7d858e301c5238a451b5a197c7394a2b990a33646f082c70422047400481fe8e2b32b465b8cbb022b197c552408b821e01740428087033a37940a880990092022c0b381690aee1a441768585058e023435186a70f221da435d86df0e361c2434981151b5a05c41558715017e045a38ac2c705e20b0467442f189020b1c314854108da11bc1b98a5b040608141bb8bef0cb60b7471942ab98aa11b4629417199e611b46ed4115833a0bb41638ce519c2314432f82a305e1022e087808702a202640b8816f01161a4408a871506d236b476d86ad058e1efc36382aa8f7f31641d08c528d8f012473f436982de043c0428087033a37940a8804918fe31441b480bf0d8d1c560ce8cb11db630f2348c6910492092c6658edb19b11a460ce8cad19623b6c38c4115811605c40b7810f010a021c0ce8de502a20264024808d0d461e4435d86df06d236b476d8679022a045c00480bf040a37f462c411582e2022c33c86a50f021acc350878f0d8a05bc0a88115058e1efc63d46798d421e3c3628087033a31f21b4cc511962332c05f8eb28117044c38a808b185e0da4155c2ab19090da6043819d021e30f40458113024a01740428de50132) (ReplayFast.packedGroup 6 0xc1e0888085196104461a2839d02210c0e121824d1931092e02b83bb0976102c0248787068a04460428cb2810f0eec39c406d817e0aa4738405d810e01b40888dad19c2017418182f119a6092c0a98e011905092e679824b074a018402b8049011a1a943c086b305f20a747588c5485e30c0c030815b05e10c0e04f836885e333cc1258dad19c20e94024808d0d421e3c34b846b198637cc1d4839318510176043806d19e604446d68ce1074a018465b82f1049e334c0ad805c85e3107c088c08700da33cc02b85d10b9233a4088809d014a029c04f8c83198630a47008cd31d7232dc2a082c70f92026c1d58ce10a4a33c42898a4e85831474527411180da33a40888cd3049f015c17a4111810e01b467983a100c201240ad8251011a1a8c3c886bb0dbe1c6c088819d196e150416382f1040a002408b4111810e01b467983a100c2056c0248251011a1a8c3c886df1946044465b8541058e063c102411180da021c67983a100c2056c0248251011a0444661824f0b3233c2127c2510e3d044635187910cea1a843c7869700da01840248eb90416083c6148211031200a4040c30300d60db403ec111001d01b604380570102093c03682c1099e027c18382ed00f9133e1278087010201b4160867b0496229c0ae806100920234350878f0d2e133c03e8cbd0afa0c1a1c9c21707250b060ae8061058e0b0402b8051013a38ba160c249114e012404686a70ed21c2423582c10cb11a461e3809a8cb3229c1248049011a1a843c78697198e1c5c2bec21707520e4e62e830280db020402b806d05da1962036c24f010e0e4c33d824b010236b4453815d00c2015c024808d0d421a943c787810d2e133c2be8df3096a0ea41bf8383070a007417d809b0d2202cc28e806d18e915f66658c9f1c3232fa267c46b01010e4e04385c9010236b42e8852f049e05740308057058e0e4c32f8a5514b615cc52f83a90af90e4e1c9809f0e2d0e4e653818f0492229c024808d0d421a8c3c787910d1a1b7c0ff846b198e161c10b830b18560e4c1c0446b80ae0bb61d480b5099e0e0a127c05705da093c0ce82f51959093e127846b010119ee33f8cd8849f0bb40408dad010e229c0ae8061009232ec64b8cad049e107c33d86d7049e015c17c829d1cf919666f986928b0f01247528cdc85db020404388a702ba0184024841f05da067438c808d096a1c3c657441f80ae027404f82ef041e006c71742ed810e0b9c3e08081114e05740308049011a1a843c78697083e0bb4235c20f004611961d48382860700a403742ed8cbe021c453806102ba0b9c3e08049011a1aa43a2876b0d4a1e0438985c9010236b42e8852f08ca11ac31482ed17d2325c28e8bcd14aa161c16282bf0a9e012434d834b060630c220fc0611976082c10782110046065c1c08c95070a0e44016806f18550206043846d19da229c0ae806100ae01240408cb30496107c32c8ccd05f20a7435e808d0d4a1e0435986948d7b02947008c808cb332cc163865f0f96026c05a8658883f021c2368ced010232cc12588a702ba018402485d10b920eac20f808d014a32047008ccd058e197c52d86bd0756337c6fd8ceb0a26295220fc08708da0204659815d00ae012435287810d66076c20f8ccc83b71a9c3b4870903b633b235eca5f0ae6149452a4081810e11b467688a702ba018404080a7013e330475c8c2483b7092c0ae81da883f0be414e8694860b0a846504081809206741078ca1032e093c040408780ae021c11fc3b507060074182858e810f0ebc20f8ce9010e018402b858f0b4a330c1648cb71c2a08fc05385930a1a01243558ce11db6328c0c78e3b0d3e1b5c1b887810dc20812355c0a7073a0baa34dc04906911a5675882aa80bb01240ce820f1946065c126805d19251a4e053809f18391a460248e508d03029c1d1851905d5107e23680570d020ebc2c7857d083d1a062368057075e163c2be867980ae0ebc2c785a50592196404d805100a63a42164c20f00360b2232cccc11966191c32180af184a08e420cc21719690c1620c837e8593191c321820b041e026c0cb82c8810f021c02b830505ea334a2cac59504b10c161638305196e161600d820e810f0ebc02b858f010e15f61bf83830796133e00e809a810f021c2368057083f0bd4666408788da0b1c043801b003a025c107841e860b015c3238643058e32dc105820f032e0ebc18244198796026a043c46d00ae191c32182c7010e0bb4105820f032e086466f83ab060b163c04d85a5059302bc11e4219841e008c1da8382810f0b1c02b8087011702cc746408787460d14236806100920ebc0428cb318ee0bbc1bf80a500520e1472582430f8902161d785d10b920674747408199220176046802d0d7d015e04c808500ae029c04f805d18c6304c6f987391bfd017602b809f014e021c04c805d02ce05a40408e6b011605c4164821919a633a467982c702590866164808b00ae027c04c80811cd601740b38305148a291c10c865f189d08660458305148e02640438057014e02040b8805d18b2086451d8413094a33bc2678a408433021c02e809900ae029c040817119ca05a410c4305859202640438057014e02040b8808b013e39ac02e816902ce17242e982c7189a33646668541060a10b47328cce860b01740b3808105920b1c1b08cca8593)))) (q (q (q (ReplayFast.packedGroup 6 0x102c0368d9502fa310a08bc0570976102c02481170a4504c602e805706961ce40988ca3194e197c05a87f1013504c60ad806100920d2c39c87c1011a04c402983a780ae0db2098c7c100ba015c2e885c90a5e1c3c098851d0fde2e245218b8f058e197c2ba8cb70dc62e2a098c6a30f221b7c35d815b00ba01843148cf317e2043c05a82c7031e2914523811b023a07fc521865d145602ec06180c104220b742aa851b1b1230fc09886b118550d2e1d787c1074e0eac1a543a780ba17442e483450a5e0e9c6518ca70cbe396c5c743a782b60184024808d0d4a1e0436b805d074e14745218b8f058e0ba432f8cb71c7a077a1d3c15b00c2012404686a30f221c6c36f86bb00ba18a46798bf1021e0ea40ed82c706e7063c1b98a45148e046c08e81ff06ea14f42a1865d091a030c06083a68e3f1e4438d47159cf20472387c5d10b923384672852f0cbe2e3c5238b950fe215cc1638b990dc632c2001c049011a1a843c7868d00b2000c34f46e38416097c04d44c9807e01d2257c65f095d0d2e02e85d10b923384672852f0cbe291c5ca8b8f058e15cc6588b9904ba082a0bcc51919e9045e1a2834706960bec18083831cbe33b203ecc211d7232b202ec05700ba01f408b809d014a1bbc1d68202822f015c17a86e302f20674264811700fa332c65e8dad1db63274356870e8dc705e402b8117016a1af20bccdf702f1081605f838c82f305e42b884c900fa332c38a8dad0d5905e603e867b049e017403e811700ae12ec25b8739099212f420580611936332c65e86ef1b5a0b247458153199a3134656870f06e202fc0c7838d0d5e1ad43c787690d8a1b8c0bc811304091c5e223842e8e2b1f04387c05d00ae045c25d840b00fa01840248c4d017e0564383c08d1c4603ea377cd9518f513261a2805d00ae045c264469b821a399a264c4b7097617242e984c9085d02061d2834500ae12ec205804901020bec18083831cbe0d2a101cdd9013502061d2808080fb017402b85d50b920b9c03e809d014a029c04f86770b320b1c34d83ad0d7a39ac6ca8c8118fe31d40298203056e310c64286c785521aa62a089948d37017403e80a5013e1aa405386770b320b1c04e8057022e1af46f9869a8d7b014404d46a99b2a305234dc3450ba21724748852f1b2a32046428c750a820b022cccd9518ee3ae460a458b99763ae46154117875a017203ec07d0d06017203ec15b00ba015c0248117073612ec25b840b097a01f462980bf01f61abc3c786c51b2a05f4640407d80fa045c1638371143d11ae3578d950f1e3214362817c840717442e4859308d614aa0c9c345073a19e4343411780fa09240ad805d00c2015c024808d0d461a943c887810d761b7c38d86b30326080c08b8cdf076e16646294203832601f4124806102b6012404686a50f021acc350878f0dd60b9c02e82030a46162c2c785930d363b62291c057040612ec20580490a46316234dc25302e1162e02e8057040612dc25d840b00fa0924030815b0092023435287810d6619640c7806d18b209541e6858a84ab0124286869e80db056c030806c84070edc1dd8ce4832701f4124806102b6012404686a30f221aec36f871b04aa045c030815b0092023435287810e261a843c7868d19b61a6c2898cea822f0b1c124815b00c218a4237846706e615041bb82050406296c1c28561001206340c981910422196c08b812505ba01a46c48bdf17ca1a5601e807a84ab095433c8cec84ab01f4124806102b6012404686a50f021c4c35187910dbe1aec02e837304a901f602e807d0d070ecc02b8307896e08be1e1837e80fb056c02e8057010e08bc03e83a50d0e0e8461e8053033a1efc6ca8e7505523204645846b198101f6117825102b6017403080570092023435287810e261acc03e819d19660c1c65883b70b323122183c30104ab0eb4040c05700920c1a03ec22f04a2056c02e824b00fa020402e815b00c2095232cc0570092327c1db8c470b331a0c25d457d881603ea12ac2510092095404644cf9c26083207ec0491c0a03f4625425580ae082c1088255076e0b2212ac6a10f1e1bac1288255197d0206128806102b6012404686a50f021b5c350878f0d1a0d140408ca11cbe3912040c0610092023404081fa860f12ec205834683f71a843c7868d0092083c0cb81fb190d02061808049011a1a943c0871300ae0c1a03ec0610092023402e805704563ae4105820f0422006c0c4807d08d6020466f446b876e0db605a809a81031a8c3c886750d421e3c34b80610092323c611802d010101f60308049011a1a8c3c886750d421e3c34b836d005a107c6508c19060201f220fc0490a3a1a7a1b6c6a30f2219d4350878f0d2e01840248c91182e0c04014807d80fa01aa125c25100c2056c024808d0d4a1e0438980571966325c1b68cb1076e092c624436d80ae012418083078a3a0d3420583ad097508be02e808705ce17542e48cbb19da0674653822f06e20adc62c8d95017e0aa46428995022638b2117ccbb033a0b9c3e0815b00c2012404686a10f1e1a34117424b897602fc154840b1ce108be0248059005200b46158e3f1929043e350878f0d1a08bc46f408782b6018402483bb010e067476d858f19620c1c12587130f021a940468243021d021e02b83bb02b6021c18182c9192e31241b4c2a911c9) (ReplayFast.packedGroup 6 0xb1c5228a47023a046c0058009017604940ff8211042e084c07e812d03b615fc178834d081612ea096cc3f18563254020815c81fb01741638a4700c2024c1d683a905e237a432f8073187e010464a4085800a054c030804901020304000819d193a0234350878f0dd6017465d8c9d153e2a942ba8258800b054c030804901020304000819d193a023435187910dbe1aec0028085075e164c76d850d05d6332a042c05100ba018402b82c7023a00240ff8217075e08fc2c9809b0cf214340578edb0d56308a002c19d075e164c76d850d05d632c2000c15300ba018402480fd0f82023435086a30f1e1e4434686bb0e3602140028001199619ec6d68ccd06f60bfc1af8cc88003054c030805d058e0474000805580920152002c08502a6018402480fd0f820234350878f0d1a00141ba41158ba217242934005810a054c030804901fa1f0404686a50f021acc060805d0c82190c0028ca70cb20dcc6514005810a054c030804901fa1f0404686a10f1e1bac04080c100ba1904321811503f200140968b950ae616ac5cc412d8af60962002c08100c2012404686a10f1e1a340028dda822b021407e805d19763a041b3824b022a04b20fcc08d0d421e3c375869f0312133a042c15300c2012407e87c1011a1a943c086d70d461e4436f86bb0d421e3c3468081068a02140fc82c7193619ec28e8e3a83f317242e8852f00ba01845228a47023a046c5218009017604942bf81ff187e161c1088217008630ac0aec0af00e502162e480fd0ba20d1429787c102a6020402e80610092021464d8cad0cf614745c4869f171e06242ba8117841a084412b408581fa054c03080490f82023404281fb192d021607e815300c201243e0808d0d421e3c3758081010a16542e485d1068a14bc02e81170a3a1a6c20d411780c2012404686a50f021acc3898081022e33cc3408cf4810b03f42e485d1068a14bc0a9806100921f0404686a30f221c6c04083ad07520574042820a82bb32ec178851d0af103f60a980c100c2012407e815d1dc20234350878f0d1a07e41bacccb04ab0d7c7528cc883f30184024808d0d461e4436f86bb075e020402e82c7023a046c004812503fe084410b821306ea012404686a10f1e1bac12a81f882bb0ebc060805702ba0b24656415d82a60ebc04080c1048612a20a9c15b02a61bbc0ae43759832394c6434251858e285a07ec345075e3a42042c2110dc5020612780c100ba01840248cbd02b602146638251011a1a8c35287910f021aec36f871b0d66020465f8df901fa06744738ca881fb0eac65e8cc702b601743208643193203f466183738cbe16ac5ca85d10b922e642b98527171d02060608cbd02b601840248085198e094404686a50f021c4c02e8373198e146c1d68080810b030465e815b010a0dce0ce8374810b03041d78cbd02b62fac02e806100ae012431483031932023435186a50f221e0435d86df0e361acc0428df9059203f46548eb506e6330a042c0c1197a056c1a2808506eb12bc6544027858e0aa44c7400580b20184024808d0d461e4438d86bb00ba009c002800100520dd408c86e318560e14092821100f51b8e03086b180921ff207ec0570976102c07e44a98952015c164469b9c9a2e2228dc3450b9217442978cbd1932331c661865f0a3a2e3a257c06100920304770808d0d461e4435d86a10f1e1a340fb805d1d6a1c52254c06100920234350878f0dd6325c2548002895b330c20e8c4a88372e645c8857f171504c665e81db198d030602b813100a203041cd836c8183030434d8e011b2a0572060c05705ea0304098819d00a2017402b836d082f0eb41d780c3021e0e9c0ed812c874f0eac66541db858e197c523410f875e0eac67240c3875632c2060c24f0262030402883a6818304c40ce8061009203041d78c39011a030c1d68cd281871a8c3c8871b075e04c40ce83ad05e10306098819d00ba018402b8049075e30e404686a30f221c6c0608cad0cf60bb42358ccc81830184024808d0d461e4438d86df0d760174314810f058e29145238991023a046c32f865d19ba002c00480c301822fc425a81ff03b60b742aa85430a360dd2087c6a70ed21d0c35187910e3604c40ce805d00c2015c314810f17d2197c25782ed148e2e54256841b082e32cc16282bf0a7e14e41808375090a3622291c4bb0e2e12da096cce1196e33cc6d682c7025a33a2178c05d00c233cc65b82f119d211ae180837a8697291c52084a5147505760ad815d19a504c602b82f50261081670d808c8263017402b8131016a08141cd87390d5a11ac3f142058262018402b80490696334c37783ad02a61ce425d87c1081602343528781189a1acc102434b826202d402e805702ba0d2c39c846b1996014c04d451b891a3622235c67b193617442e483450a3a14bc3f7809a869704c464d806100920ea41d583af199a332c3e0867b06021474720413180ba015c2ea85c902b604c41cd834b096e1ce425e851b045e36b415b87bf08d639d415489e90b06279a235c46b0a4508be1cd8057045e12da28dc39b00ae12dc1a2822f845e1a1a1a5c39b0696229c67983a507421bb4387434b87361ce2098c15b00c2012409883ad0e721f0404686a50f021c4c35981170102196409883ad02b6018402480570e721f0404686a10f1e1b1425b84bd0976)) (q (ReplayFast.packedGroup 6 0x7e40b1800b0f8207fc0c98057024602dc2ea85c9056e02941a286870182043c105822f84221ac20c9c5d30b920d1421985d10a5e01946768c5319d2397c20e87ec821f33047028c4b095a019473840c183fe029402b8123003e02dc02e83450d0e01240c980c1021e018c0c78e5f0d3d0176107805c83ff0d14343800118e231ac62f81110a3a01940008c63014e0124150820482c7000402b83af02c608bc0288edb18d2047c091809b018a07fa117c3af0016015c117811f02460064062824484ab0dc4619424b86d23142122c057013607fe323864503fd08be181800118c6317c0538c4102be0da2101c46908c636220b1c3af00ae191c3228163023e048c00c80c5013607fe05980af029d07ee650836918a5076e02b85c90ba6057c0ab8005188612ec25b84cb085d029602b80a5014e38a4349419386020e74032830300ae048c05b8049011a1a8435186a50f1e1e443c0868d0cea1acc36b819303b607e66238e6f01f5076e02b8123018a02dc024818f001e00ac61682a91bc5064e02b8123018a30d473b8c9682c70ebc005800118c631ac12180650b261434355811182ae00146ca8c5a81fb3b8464e8ca88107398c61a400b8002035402b807f0106319433d81230042002c2a0808988ca3332005c00b010701fc02b808901fa0674041816281fb0224000805701fa04446d6838318d20084091411181fa01fc044805701060442098c04918b232ec653815f055237c4098417180ae048c05b800101aa012403283a10a82325c62482a901f21ad43b486a7011a029404f8c771c1a306a087c00500ae048c05b8049197633cc0988063114e1ad43b486a7021e0232088c00100ae31a406180530416096c04d40fd8112015c07e84bb096e0d142e485d30e2d03f603f808900ae020c07e410f814a027c08840fd8b9217441a2852f0002015c6388c5f18da02d432f851d0fea026a041c6470c8a020a061c0011bdd022600080d500ae03f40ce80890186043a044c09700fe06740b180570246007c04485d10b920d1429241638002035402b8c7105da3a2207ec001075a035402b80fd021e058c091801f041e030e061854105da0eac66f4163875631a207ec05705da0004002807f0f82035402b85d50b92058c09182b7003e02dc107805d014a027c06081110a8232047068c24818317242e883450a5e32dc07e80c082c70e6c00080d518e2317c6358e8900ca3ae41078c130312027c20f405d8736000406a804900ba018c04686a50f021acc09885411942045462941318092316408a8ca680bb0e6c024805d192e312403282a9011a388c73d412d9876018c01586dc823b057c62c8c53023315046244115855203e2088cc851c1a30aa07eccbb0a3a325a060ccbb192e312404ec65f0552280a044c5d50b920ac40f34087849a325a042c51918dd020e08f81230032031404d80ad0162053a03fc3af0e71002e000805718ca002c656405d8002015c6358cb3001738ac091400582be058c62a400180ae000404e8005001638e41d7820280170014000809f014a020c03f809d00ba018402b80491c020bb417c8c81182a0a7475c8dd9013631dc1d583af18fe19fc235871d0f021acc7588c42800b000405380a500ba001400580850cee04c466140858016015c02e80050ba21724042805105da021c33d836d199a0eac1d3854119aa14942898b88810f015c02e8001010a0bb4005809d058e291435e83ad010e076c739408780ae0004002809d010a1af41d68cf307560eb402e8e25077e0d2a042c00b00ba000404f8005010a308433d8df3199a150454f400b80ba00040538005014a002c33b8cbd198e32a4661819d0cbe32640438e35171d021e00080a700160014654819d0229002e02b805d0002027c00280a50ba217242c5859900fa0214028819d196e0bb41b683ab082e32e429285130af1001602b83af0e7200040538005197a0b1c02e809d0f8e026a000c24f00ba002c1288001010e229c3568cd31b5a08ba043c00b00020e6c02b808700a23b6c11f808919960e7466640898736163c02b823f00ba0b1c33c8a4506d6026c1e58a26810f0004044839b00ae01240438085131a334c66584bb0816313405f838d0d5e1e3c3468254810f021c00580010736015c1ce83a30182334c1838ccc818300041d1839d0182017416380fd0d06064a07ec1f70c8e190c6748df3047230a410b88aa810f00041cd80c100ae021c0b8823f073a3302043c0c1197a021602e800d8baa1724006400b800201742ea85c90016229c04083a5074230f40ce8245045e36b415b8c33199902062ea85c90cf632ec0ce800d855e30ca005c0010182015c0048cad00163a041b3839f010e32da005c3a302221a0c65b400987360b22002c2c919510006127808101820174030804902a600040ce8c9d011a1a8c3c886bb0dbe1c6c002808501fa002433d8ccb1b5a33342a0837b06f2002c0068385023208040928211042e308408dc0af00f1002620b8c9d02a60184163811d0236002405d80bf024a07fc1088217042639ac603812c81fb0214002815300c2012404080c10002067464e808d0d461e4438d86a10f1e1a5c02e80fd0cf611ac6668df307520e4c61040fd810a00140a98061009202040608001033a327404686a50f021c4c35187910e361b7c35d805d00ae) (ReplayFast.packedGroup 6 0x3b12004c20b04220024181815b00c2002c0008bff1cd2003602687fc801700046014007800e02642c980030baa17240068169056e002c0b4850d0606325c65b8c49009a02fc1548e9903b9003600380030baa172415b800d058e00045ff8bf70552262a006c3031952325c63b8c49009a02a41548daa800f17542e4800719660b1c15783051315001e0038d950002365c0064007875e001c64b82c7143e285c1b7846d1422328c1e184b6800f000c0268007075e12dc02c82c700fa003202cc3af096e12f41818ca918ee02a4006805900fb287c1b783c3142101660ad80610baa1724089817b0d961da4353808d06e23a82003c04d00060c0c0ad806100b201f41638081001a11b464180a9143e0dc404686a70ed21c240034081800a330a03ec06705de003202cc6470c8a190c11c814b00b20b1c03e8a1708da1064614407d98f23074661812908da20c202ccc1b18ee32dc094846d107500ae0008c011b2e0942003c2a11d05000e0008bf9010a0004604807f0f82000c32386450baa172415b802b02d2001c1158eb9029601840008bff17ee303c5fd8bfd17e6013415483a1006604a405088291c960dbc41040078baa172415b807f000d00ae2ea85c9056e01fc0008bff17ee303c6cb8c0b055200aa02bc2c70d51001e00080571801000e0008bf90006083c00d805d000607dc02c807d045632340198c9b009a01fc356867b199a01843e0820f0312332c180851d189a02fc0ac800f0cea1e443518711011a38dc050800680b3000c107801b00b2017605a83ab01350166001820f003601642ea85c9056e01fc2e8852f00ba32846298ced1cbe0274674405d80fe17242ea82b70102017461940818b9217442978081194e327c6518ca508da144c4f240818ba61724219808113ca2744671858119c90206314846d08de119c6798bef19c627f44c98a030a7e14e4037c2c5057e196c6c44059816a0eb404d402f9c9201ba001c00302a604446324003800617542e482b700fe37bc01780590102333464d867b189a15041528082810b00046024083817e063c026834513ce15dc1db84bb081603fc35a87690db2077c28a8cd4810317542e482b700060b1c0408ca118a633b4026818f017e0aa44cd89950cbe15fc67481df076e12ec36d840b0e8a1adc07f40818baa172415b8057858e015a02ec46d05560aa46514059805e01fc2ea85c9056e17442978059199a326c665867b189a14742a08e6c80b3172403f85d10a5e00bc6f785d5056e0b1c02c8ca118a633b472f82a913250166017807f1bde17542e482b7058e01642e485d10a5e01741518c4680bb0aa46288c5902320b0202cc5c90ba214bc4ca89930a82329c0bc8ce480af00045ff8bf70d8e303a017c001180100ae32f89e8804f197415e82c30405002e2ea85c9056e00045ff8bf7180a365c013400588da0032001c0030492091c64d4003810e32b2000c24f0002015c0018c6502460084044800100063134632800b014a3a5406a8065000a326c0ce8cad01fa150433d802f0056012436e402f87360e7476d8cca800b000c6268005005705840aa80078dde334a002c00b000632f40008c4d18ca015c09180c5186e029473b868d0f1e1abc350824100ca02dc024808d01f60e6c1cf840b0976334a001c00b00ae00ac6d68003033a03f411f80051b5a000402b802f000e31a2017c057000e000402b804918c631046f28c71014e0e9404686a50f021c4c1d4838305f60d1c205841d097631b2001c02b1b5a000c002c0050766076a001c00b060600ac6d68367000637e464f80a70495000e005802b00ae000c003c12300421192001c303005e0d9c000804918e2318c62f8e5d074a029c0018673000e0762017cdad0002015c02483b504320e0c010830b0246319c6318c6918be318401780a700b21a343c786d3010a38ea015c00101aa058c040819d023a058c040819d0186015c09180c50016029438c805d0092020c66f8c3b196600ac0318115011a0e6c453810f19d1045602486be8107058c040819d0186015c09180c50016029438c804900ca020c046839b0d0e0e7c1d08cf3021f12ec6ca84270205020e00080d5033a0124350878f0d1a043c2a08082821f1a843c7868d0092398c61f408180ba058c00580570f82043c08f808102be055c0028c5118860edc0c284b68103002c0b187c1021e02940fd81630f82002c087800101aa045c0fb811507420dc404041158416019402b8123016e0294024808d0d4a1e04359811500ca08ba08ac0491896045464c411780ae048c05b81710261043e0008c710186318c6358c5f00ca0e8408880a700020354024808d0d4a1e0436b8c41055208140eb85730312045a02ec1630016000406a805d033a030c052811d0186015c09180c50e320d143438049021e064c0968cb28327015c09180b70e32000406a804900ca046404686a50f021acc1d6857d0975043e0618057024602dc1a2868700020354024810f00ca023435287810d6604640c985410b0203ea0c9c0491bba32da08cc11918b1043e0248cb318a633a4031841d0e0d03066608ca90a82331a02ec34500ba00141d681da80bb002c0b187c103fe015c09180b7003e172405283450ba6017429181630f82002c0ff80a500ae048c00f80b700ba0d1434380490326023435287810d66))) (q (q (ReplayFast.packedGroup 6 0x1e9a1fdc45f092613421fcc0e500d90fde247807c87eb18241f9c66900b10f2e2ba81dc876701f42eb8088874f02bc1e943a3832e0e7e0be8764873b1764041439b82be04b21c9c6071b710e3623d84c286f717143a881970b7a077a1bcc1cd01410dde307843286eb09bc1a44373866a0dc61f0807e86db0cd4040436b8232055412a436987c202321aec26f01450d36228807c86970cec04143498c1e0ac21a3c15902590c4e307830d889a10b2183c74709810c16307844508590c0e19a8dae86031384012424d8942093217cc72b04310bc62ac838685df138426f802485db051c08e4257887a0864067814f02e6131a032c06500c6153c12b42c788fa0b1a175c0f301410b3e073808c827305cc09c42cd823a09a437d81f885973a6c30d42c984d207e2163c3d9040506c605981b0858b15b41cc42c18152061a15fc3150626177215ec2e100c10ade1d78590856b172c02c42ad84de01820cdc19b04810aae2d28262840316a42d38656836313340c34179831a08040bc81b0855311041f08622846f0eac0064233846e194c11942a79b42091205fc30f061a177202ac0550ff602fa14dc6691b3105e60bc86e0853304b40b184c0852f183c1574295855a173c15a42938c563962144c62b1cad0176029805c84db18c474942598c56375202dc62b1b850126024805a84af18b42a442558c5a152a128c62d0a8d093e3168544849b18bc23a424b8c5e11c2123c5e109f909162f084fe8403018c1004243809e0d2207cc06506ed012e02580f884831794144423f8bc60fda117c5e307f508ae2f183f88433178c1fa42178c561982102c6310595080e317847683ff18bc23941fb8c5e35f20fcc631059d079e31882cc83bf178c1f941dd8c56198a0edc62b0ccd07666b9884483af178428041978bc213e20c9c5e109f5009e2f38026831f1e243bd41898f121cca0bec7890ea504963cb812482f71e5c39041798f021b4206ac78f01a905de386870482e31c3437b416d8e1a1b0a0b1c74d0e9505863a6873e82bf1d34396415b8e9a1c920acc74d0d8105563ba876682a71dd43af41518eea1c8a0a5c7750ea9043e3d1810e828f1e8c3b041458f461d6a07fc76901fd03ee3c880fa82831e4436741318f3e18fa096c79d0c7d04963ca863e823b1e4c31f41198f3618fa08bc7990c7d04563bf85c282231df42e1410f8eee170a07fc6f104d9003e342800e81fb19f400740fb8cea003a06ac671001d02fe05f804b1c1d030e3178eac818318ac33240b78c0e110a054c5e70c4d029e2f38d9c814b17a428240a38bda0a5a050c5ed0531027602881e6811b17ac20140898bd2140a043c5e90a1502162f48506810717a428440818bd6102203fc5eb080901f62f5840080df17ac203406d8bda0a52035c5ed053501862f6829280b3179c31040578bce1892026c0511add00060008c0c80631dd4374402f828e19540a240278896181c30f400d80a60d72004cdf70007000460480030012019408680d5000217542e48c0518062fdc01382430096057c734800d0416067410882b704aa1ff2013c06502ca047c09e81251c1a00046018bf701462fcc5fa82430096057c018802700d61a643c886a3011a0e7c6ca8c0a804f0004108821704163002006c0650002300c7348bf717f6012c0af800d17ea02e4013816d18160e7c04686a10d4a1e3c3c086c50d6605f407c80fb053a1274619402780022fdc0258065023e04940bb86c90d961e043b486b30d4e03ec046840b07360e7c25d8c0a801b00046008c0317ba191c3148643028203145f982390246085c45f88b702da2314454853d0a86009c6054009800604346e78009033a0032015c02106850026001800902ca048c00f820f021a0354006c001181230042a0807f181d00260008c05000617542e482b7021a03540008bff18122fec5fb804d049a01940ab82a900fe303c1d085411802082c1158eb9041e08445fe8bf3003e0284019802f02460dbc0b689e90cbe302a001c00117f202140008c09000606740008c0100560b1c02c83bb143e285c2c7836f078a2842003c357085d000e001800117f100161d7858e800702140018d95000e17542e4800519da33a432f82af060a26c2002c0070baa172403e800519462fbc15782a100ad000e00380030606056c03085d50b9200246508cc119da320402680a9056e314c74e82a9131626c416385830aea32cc76682568013000c00385d50b920adc004820b001a31d45f18c8518860aa402b400d842217542e482b71866119c237830302b60184314806d01523a741b8806f0a7e14e40068be7188e015c02582570aea0a9c15f8a2480df0034653406d8baa172415b8c9917d6331c70280579866119c237862900de3a72004c5d50b920adc181800900da31d463b8c8518860aa402b406d9866119c237815b00c218a40548e9d06e20464025808d0d4e1da438480810a8214fc29c8be9192e0aa4036898b136217ec662408182b6329c65d82a91d0501be29f8539131601bc4d8407d800a33ca02cc001181e0544600400981823ad450f40078006191c32180070416083c00d8197047a00240558e8d0006001c107800903120c0c2ea85c90132164c15b850d02d200045ff8c0b17ee01340ec80bf05523a62004c003000e083c0c48009001600045ff8e69009a) (ReplayFast.packedGroup 6 0x14e629c82408fdf1fbc120482b8a6618fa3fec5530ff7154453547f584ba070c11a47f18afe24c23f7c5c104551fb62a9855115e51fae2a9855110a11f9e0af822e8fcb17d454b47e3857226c23e5c59501110e6e1cd822e8f93182c29247c78c5a135c2a887c59b42064a321c62d09ae154432147c189a602223dfc17d08d51eb62fd84a705251e8e20184c08f3f130c3cecdb10c351c0638089328f3712945a447998bbe17844bc47978fbe0ae43de47958ae629fa3c9c735060d1e461698a168f1f0b4c51147898572267a3c3c2b913451e061f380248eff08bc0ef828507dd1df6059817f01351dee0f2852884af12643c2878d0b8a058c12b46e38dc61bd23bbc22b0eeb057c3ab47618ec224da3b9c3e900491dae29a863e8ed30cc42e447678636022212cc57b0a6a09623b2c5c104311d8616d88468ebf1cac14182188eb71354298855709f91d560e180868ea717e42bd82168e7b1cf459e474d813a07c23a5c6050a491d16562857b15791d0e16d883a8e7f0b6c422473d8af62cd239cc2db10911cce2ba857f17491cb62ba857f166d1c9625084a516111c8e2ba857f12f5169e1ec85a68e430fa42ee471d894e2d5a38dcbad09422e4a38cc43d045d0b2616982c88e2f15cc59d471582be1e342f3471385722062387c33f039e020a386c5df0bc6255a384c57b08e51b7e21d86de8e0f18ac09287850bcd1c161cf81928e030b6c42146f78f0a186a37ac91f05ae2022378c92705b620da377cab90ddb0ae44d346eb857220aa374c54f0aa22cc21b5c62d0aa20daa166c2d305990dae26b836a859b18c416646e385a60b6c41746e1857226aa36fc57b094a1a7a36ec43d086e258236dc62b0c5a260a36cc6d912ea153c4bb46d98aae15444c045c3891a170a203c531080d00762fc801c8d77154435d44258bea1092351c2d70d45187e2ba861e8c5317ac314441f8a9e107a1fdc18507f5062e016818a849b11ec126434d891e0d32235c55108d516662a7859887f30b841fc446f8a6211ba204c483081106c60b481b08daf008c04e46d3823205441c346d188c23662367c5fb042d1b2e220807c8d931d8c3b7859c8857113421546c78aae065a362c5d90a551b0e2ed82b287770eec0b784b68d83010407b46bf94260b5c41b46bd85ae20e2359c47d0d651aee190846a8d6f178c2458a5912062bfc5df86310642170a35ac6b50d6e15642ab8aee8d6f1ad45de855d15f91ad62a785530aa22bc2212c43907ae1092359c48b09122132358c2db05ba2252357c48f01191ab62ff85f50bf62f4a355c55708de064c26b8af48d5302b411882628d4f034c20046a596720c8457c46a389023732350c4e500491a7e2f88d79042d197e16f865e8d37065404e440789aa11bc2bd84068d3315740cb46978d2e1f9c21d87e48d2f10f421c87ea8d271254037468d88fa0f640ef445f88be131a1c1c5d700dd00762bd851e8013025c028801d07060022284c47d0a111a2e26b855103251a1e26e80a48d0b175c2e5842e8cc317b4330452d89aa065a294c52d0b9614a2341c5f1042d1a06067867f82e6040233ec563011119e623d82928cef0f5c0ef467580a60f84217467380a633f467b841519f5199e230805708c219c43028d990cd2199c3eb4671812e025425b4667812e014c028850d0b2219963328d3b1a6a144c69e46658cca358c28a8d648ccb146428e8d6a8cc70bd414a441985c61062330c2e11b1d197e2b581cd073b0e74030465d89ba14aa32dc017003a008c6b8807e8cb3111c2338d7a8c8704640aa824e8c831e143a881968c7f17cc30d462987c2189e30785dc846f08dc1b2462588aa188a310c4d7032d187e2a784a10c3e16f42d9824f1bda085a30fc4a10a9e107c2d345e78be2186a1f7c5bd07de0912200c4830801170e16e85c28b93137404445c38ac201a41c5c11902a20e2a1d1c5570aea135c1d1824e8b5309cc07080a08b4f11ec250824a8b3315cc26c824e8b2b0c9c19c80248057004c015458b807e01ea2c3c17d0ee1160e18d807e8b03120c2f1826b05d20692283c5530a0d15f626a85e11b1115e622f84c288b7116c6dc4577822a152e0af81de8a930dbc6b6454788ae02322a2c44d06ae0d922a1c11303cd14e60a586f48a5f182c0034523891e10fc1b4451b89ae064a285c36f049514261ec82188a0f135c0fe836f04a914160b8872e8a070464344859a8a03055438044ff8ee6046227ec1190296065a27dc1fd09b20bb227cc15504a10bb61768250899f1e840ee41a58c620b540d244cb8c62069225ec68b04310be617c811689770e6c0ef44af8bbe186c3c28751024a16dc0c944ad8b6216f421044a98c5615542bf81250f4a11ca0d2c55503fa047437d82048347068c0d285dc892702d41e9418b831606ba23bc0e900d511d6056822d00ed11ce2fc81dc816302c40b3809a88e302c40b4809a88df155c20b446d9ad234e428e8d5e88d7135c12244698d121e2a233c0530855118e68c8d1b0a2a343207cc54101f1117e0b1812c8887032c0914045808a00921d2c3a50a26090a213c26f05c201b220fc1610f561cf40aa8575049e16c410b441b815a01da20cc49900e2053a054c45f0151105e26a819288130f5c21b8218880f14840a2874e88030f5c20044058986100e0b187aa880310dc06082190e56)) (q (ReplayFast.packedGroup 6 0x2c3621d8b0c8ddb1bb449749e188fa278264fc0e70a8d327630585dd0d43138c35044e589ca078c2954c1b8636306a64dc32900dd1e1e2ba8786993310ec4944c898aa232221b4c44106d1325e0da81c50049325630681e509c60d4429547e38fc624e2649c60f05651f9e19087e70d7532462af85511205323e1e28a728f8f37d420b47878a6e085228dc7871255086e19086bb0eea1a3210ac55f0bc20854092811d0f8e1dbc0a3859d0426320a10ac2150ede1d443b1851b0436320a473c5e10c5a239a644c61b1b0e146a62ec7510b8a146c644821883f712740fd41158c06099c08a436b8c5a0daa521ca4316592fee5fd892c8e671ccc62e8bb2991b099c301818e9643120c23d8b20880b10143794c8b91620b64492436b86de0daa644c0cf03520282382c5b303f508860d48060842b135c2ce821504421c14641444b8c0e112a478c8f10a9e15542a888f2990f118402b4c33986624e25a7c4a1094a2d3a642c0e708b20232610c4a11841320e26b825099030b6445d4c7f8b9a015a63ec62d1b42188263dc60900ad2c76241847b16392c5e241847b162d31e6317862d17212e0e317862d170513e608c84d709f125de1978c2a8d230ef434848e792ee045a472c8e511cd31de2f087c698eb0f5c5444c7386421d5a25bc42d085e0edc25b4c71863619f2637c54f0aaa2302636c0b504c531ae0e3808498d30f9c2ee4c678e6e07fa632c0ef03a20282631c0cf00d902ae39d872b0d1900fe055803f029931861b7859898bf0ce40424c5d8ae62ea2225c44b00ad316e24284831275316609287a5042d315e15c8a048ed718b40924469983211a43b54ad989ba2b6262ac4dd01092b661ab87c8928b18344a24a458ac61a1a4a2c3570a55235e5228ad0912322442b0855311ad224656c8555118d223e44789451121314e1ec81fa815705240a680ab00ed2dee1ec8d7e95a718bc3168b7a95a32b4c242847b15a12b4e569847f162923a62d984ba919323a42a98555119123a6574856111d131460e48086989f0cac0414bf597ea24da626c4e1036e020a625c5fd03b93126241847d16fd2cee2f98b3a8e33120c38c4c4788f62c7a3c9c47b0f2531162f885f70be6280a3c9c0c3093a1e4a621c4d90ae60942620c58f0a49256e4ad896b093a258a4adc4a50942256a4a2c561128930fe242847b127d30f62fb85f5134130ee317862d172530e6317862d153d30de242847b136930d62328398963715d43414b0186de187a482c9050aa615544694905920a15845804909963615542a789088d970f843654c3385b22312466c8cd0aa615542a788ce98630cd46154c03980615542a78906985f30bc2a9855511a130be481856115fd30b6252843b0f461a0a615c49701ce115c0404c298c1a079426e85269847308c612c5530aaa22c2611c8bf0ac229ba610c4a515112f7e1b78bde8d9f129c3674c1d8c12116402b4c1b87aa01f260cc57b0a6a166a60bcaaf0572269260ac33517d11da62b4876898270ae44514c118ad2303e19d8088981b129421d869e9817278423f89b6889f113c0534c0988c2029a603c60700ad296e3178a5a8da701a43694c05958a156c45f4c0397aa156c4814b1b97ae156c4824afd890611ec58d4901835a368a0a2c4d508de1d3c0a58d77028a1e2c3a9801d08221daa466c8cd15fa15844804853890e1214429438186160e02466c5590ab62332478cc030ab6155c4784c03977a157c4804c018be60b2a5ffc2d9117d21ee2b18086900321ec2af880084970f741254bfd85b222f25fdc2d911711e6e250879a97f336dc5fbc5bf0481201616c880497eb0b64461403b807602b40394bf3894e12845ad4813928211fc4b248119022204c2408964902311ec243881097e3361c30d4bef907611ec41e42cb8bbe0b2a5aac4a716a92fb6240848715312f9e5f38aae97d713840db80a497d3158c2e44afb8be217cc57d47ff8aa215543ff4a3f8aa228fa5f3c487108d2f965f28857090a21e25f2c48d090e2baa572cae5090a121c4284be397c629a4246883c97c71214243883495cb2b942468870931b15fc4c68ded08e52f866d985e697bf26346f68aee97bb157c09247578c42152e2a58756974b0f641eb8b509307260c40449d185b627424cdc48b13352e262768d889703157c45f4b5388fa120c5bd4b4d8aba0c8425d4b4988fa120c54c4b09825a36240af827f04312bbe2bf85f9042d296e1ec84ba949f0c841bd4a4588fa12242418ae0948711f42418b80947f155445d437f87520dfa51dc17d082d17062e082408fcf1f9c3ab4a2b894a085a19fc48310450c0604380a5067e0c024f3c60d056512ee2f184ba93a30b643fc499b890620f23b2c1171b6e1cac3b28240932b183c21647f184c2026a214c60b06ae10a21c4c7f112710dae19085530bc604b408b836b02b605f41c4821d0d75264e08c8155131926463048058931f10e421e8b5491cb1544472498d89b215fc127488f8aaa154c447498385ba22324c0c2d9116525de0be86ba92eb099c12048e791ce157c2ae88cc91cf23c42b08aee91cb15542a988ca844f3614113485994f6121c41b484b91ca239c425848510b1239e243848d15a5239624484830916213a46fc03d00e9229e35988a69157218c2468adc914f298c246883690632a143c4c789124d) (q (ReplayFast.packedGroup 6 0x6fc13146438bc2190a709c5cf0bb21492708c1e503e5383e6fb87a49c1b118463d46c58b9e1b12705c57102790c062b483009c0b15a40444dff837e2c526fec0db088a041a1c1c49506760e0c1a54dfb8c5a154c24681248b0b08ec2c2809a97e32fc4310487990c6120c43c4bef890e120c42d4bed97da2fba056c23b015a01d26fcc2df037e08d26fbc2dd090e04926fac3210c4137c622681049bdf06a40fa4deb83aa07aa6f4c2b91341379e1a9842e94770a0c1428a3b022d13266fa8196815f02bc1cb84c89bcb155c27ec4d509f9378e0c084b109a131f62a88c7c9bc3007c04e4ddf966214cc59b4ddd8aba0e2a6edc5fd0c560ba416b84ce9bb315cc2cd43a784a60e9a111c2d50445375e1bd86f69bab070c6e8c56b0149373e24a833b00f91c8639080249b9b22f455e81fd1439370e1f0860f085d36ee25086829b6b17d424e8db49b67194432a8238860b0f841824db18a46123c21f804300f936b6174826b0409142e1ee850a9a6f15d41284d258ad2021a68ec49700dd1db6298857b0bf21db2157c5cd055d1c165618a1d05d226a210bc4a11aee1cdc38282169a13125404047e98bc6122c09243b184d6079a116c6e5045a069a006c3b1062200323edc99d057224923cbc0ed00d50e3624e838c856b071c3cb80610ca6193415a80a48f2f173c2ec80590c92029238accd5004a0364036470b838e13740308653014919ce1eb84390e2a0862257c5e1095e16c42d787c48ccf03b422b807e861f158c0e38beb1b260294051830f00860364012442781e6109a25cc5db0b9e10b2203c407054212e20a2c5350289198e32a808c82a7054c3d444f9838e0ab225cc7091caa11ba233c04d03d9102e16b8124874f135c0a581550fd2064a1c8c391074d050e6dd81fe827b178427c409f977e157457f400f8e16003a014c02900ab1ed402882b90cc61ef2014c7df08c2041c3f08097012a12e43e980190022119c07b87d1094a19cc333840b1a3a014469b8109054a04f40a18d251a12027c014805488cf025404780e7030e042212cc2590fa60f7c21d843d0fa2119c3e7425984b20f7e3e987df0cce181c3cb42598f6a09643e9861307be1e5e3e884a50fc10f7e307879684b31f4c2ef80510f6a0ae43de860d052a1f5c3f082e70c56372c12c87a50fb607cc12e83c50f5e1f3416c8561090a049205cc0b907be108a167c497059d36ae24284c09b4f044c0614c9f892e327a6d2c26905a6079a6cec3350cf9119e04b8445021236942334d979b421a626c7c48b045d321602885d90b960aca4e8c63104d2043a3f9c265021d12f625e861a8fd327440d481f704691a5e19a85c88817102c34b87e9086e1fca641c1a3041d1ce639c8938880f17e420342c580e20b1258ac2e11629093e2a8824e98cb125c64249d18aa2320a4cdc2e118c921664cd8858930727444c1470f8ada1c3a335c56b0ea918862a88620869715a41a543fb8cd60fea5bfc56b16fd1e662f2879897bb17845ee44038982100c3794d8784ba06fc0fa4d7f88fe045a6bec2df037e01826bcc08917d616526b9c2df0cad35be0d481d69acb114c3574d63889a041a3e0c1170e56086425d827f06361f046c44d3d9a7a2f542ac8afe9a7b153c2a98b028e43334c3904b9596de2ebc24e8b949a7726542ed8348987f17342e780cc902730fc409432d89be0cb40444cf199e2299c2448a789a73305c4964a5b88fa296a69ac29503d2029468dc5d90b960ac267ec4490d0932de2f88cb699f70c24669452b8c1a14aa5bfc4e103760292585cbf316162dfa67bc3e7063131a63078c6899eb035c0664cbf8d5a32fa679c4a505312c860d28b6c8b4f074459040ab8156169a111c1fd044533c623e847f14c5002e6e8800a948f18bc3188a4694530cb41f1806e944f289c520847f1451289e23d8485144d33be6778b2b090a2b72677c48309122baa676c563014933ae4598483117133a62ed806c8e1b17943864cb78d5a32da590c2e1164119c6338846699cf17641fc4ce199c2242a313c26f0c4d339616a826c99c7268c25089a499bf0b545124b219b22335466f45dd8c1a334c2ee4a439642290a670cbd903fa298266fc0dd00d91c86307872099bb02942ec806099b702942ec84df09c2028466cc0dd0049335613882730049334e13a82770049333e10b85f915812d4651182e9135d2c2e2528b508e4b1c9458545a98b5202841388024999b26ac2bf89a887130e244994ccb94b215fc529413f827e0402664c595198f183c1f482770bb90eee24b8d71004a037c046414f829e05340bf8122852f0eec14b84b2962b039403542af8bb60aba166c5e505992c2e58584a71629331650982e9133d330e55184a1155d031e06380c90bb918262f88608858b12641624cc1933a0ba45084663812a198a65fc5f316d1240616c8900997b0f6423e89dc8fcb179c3f2861a997717c42fa8b729973129c58d425583ee09525ffcbff126532de2fc8b6684ab0d9c12a4cb591fa06b44be424f89ae093a659c47d091226d2658c6e1126532be315862d168132b664b8060995311f454f4c7587b231d2653c609159d319e48381ad13092776633811c8c1317ec2fe89dc88b7181422d40ff8c12116a07ec0ff01f9116e335845a994b37d42374ca388de2b0210ac5310ae60852650c4970119) (ReplayFast.packedGroup 6 0x193c26682e317da18c42ef8a99107a0d1c268c44d1c5104de2668a190c260b7c2688137143a3604003413785be184c171864f026e284c21e84d1142e18a40af878d0ca620ac50d844d1ac633ec3aa41378032195432382b913161f0c0d04019899a0b7c1718137002200646cd81010212111407b413785be247c76784cd05be0b8c408864f0caa191c168844d125a24ac089853b0342249c314872f02da38a409b453b9d9e0b7c4958113099a24b431882e31022184c32785df05a224342fb826b1d8e20c41ec843d0c520be43938737021e0b1c29d89329d8f184c16f8ecf1256044c31884cd05c620442ef865505a20aa470d8925125e157409881771d8e3a2a314c43d0a1106861f083690d9638ec19286291d46334c0d08c929d9f0b7c1718808840718c46c4818f0dfe1cec0fc853d040533260438687014a0c6c42084d30be615da327c0cf1ac5172632786470ca62dfc2e484dd19913b3641e843d106d3a160578e84839f073c0444ebd8042005c07b4cfb8c1e389c1f4835f085d18a66e18cfb0c51073e17781cf010d19660138aa28287122c08983d902860ec2268c98b1d7a247a266c64d0892195426684d10cb13b2e0d981c100491336266844902113b261f083f69d8f247c136890c826704cc1c54ec58bc6179449347cb8bb209dc3e54ec394fe15fc5404ec1974e2eb45778bb49d7f2aec2a88ac89d7b0ae45114ebb93f215445024eb9956e154456246758fb629ca12cc2590ce9141628282409c6f19340134c839c6e2aea2e3c5cf0b8e320a6edc5cf190717542ed8c828243155c6ed40cb81960482507c6090c06283a75bcb0b17353a8e06d80eb0049293e2ae8a4e9d270b6c74941538a62054a003c60b000d28ae2fd8a2a9a6f153c69b42238aaa088a285c47f0a151db62ab876c9c77115c751435b8c160d6a155c2111c7502d605a82aa9937125464d4dc3888a370a1c8c3a907210dce2208372997f184c65f4db187c236c266dc2e119b5333e3418cce8aef178c2bb475f8c7a1d7a75ac277056531ce2b38eaa91cf1544639436b88fa0daa3c3c62b0f0d1d5e2ae88e68e0f15443ab413f8bbe1c1a062c0c5027d085631682148fcf12243f34c8d8bca3232313c5ed0c4d32fe2f88cbe85e3121417847f58ad61fd2759c51b154537160208dc48d87173436142c1858204221c6c4d50a6610e41c64dd7890a0c8421e8dd69d6303b41b44eaf890623a47374c7187aa175c63881de9d5b12142634ea984a61682753c4d51c9214c43ba8e6a880712942014ea5894a0ba41494e958be614cc2af82ca871b3a5433b412b818604ac1c646418596186c2db86408da319a43684ea381d60cdc03f459b8ab2166a750c5e305f13a7e192807c9d3b039c0854e9b88ba042a4eec4810226277274cc1c31a49293e2448a4e9d2b1dd40cb47c998820ebc3e44d8f81a6363a749c0d3091604da443cb990226221a748c9351d1f26b415c8aca9d1b3a345e7857f17a93a362ba857b17953a2e3f18ace9d132f4c5ed857317b13a1e0f88c5501392e062a88b809b0b2a1c069884884530b74034848d1b0a08a2742c20f04653a0e32a864b00b2173c036415389aa1d4c0a9801c8b0f15ec2c34e03892a01f2031c0631c053a0613482d3048139fe24d89949cfb044c1d84e7b81ca042a73cc3ed1b1139de318826b0ef139d60fe82c89c9310dc7244c438bb209dc13a85950cf90e863fc82d5105d0e6e2f1839a81f30e8407c440b8c62102a3c0c1fd18851406064878084a3123c076808d0bb60f8c1f28c97014508161288501040939ce1a7860f07c217ac19b8cd3000237f4649819f0049394e17781cd1ca50d1e16b83470d4516a616f81cd0b510ede30581e505660a542ed842d085e38241db816f0135001e22680069ce32c2c5da42078046081a737c43d0595360e17780849af311341b2466d8aca19b46c14c519af22fac177859518a139b616f8cd5014139ae19086989cd30cf43494c5f89ba317a733c26f01d2028a3bdc3570ef539962d985af09160be26f1c26f0692112415682f50c9a19546f1435b89c60d6c2924e638082041a730c0a50ca60ab272fc26f192539762f88aa49cb709bc6be4e59893a2dca5a5cb4b094a2de272bcb7d169e2e6272ac5cd0bb60ac22c3c5570a6213542cd8587032d0de61f08dce81bb0b7c13980dd06f1089e16e856100d212341134d738bda35ca621c54f188534261978d089ca715ac0414e518b96173418142eb85c20baa726c1fd04d60ba416a82049c9710e47244d6f863635ba724c3d7064212240ef4c498b9e0fe243cc8790916121c5954c479892311c5954cbd8c5e178c65e46718ad6070c34342ff8ce200a207cc2ff01f1391621d843d14ed011605f80449c8709840fa4e419c5638ec446413d83fa04f2265c2d504d6132a6fcc56704ba37e271fc44d021138f6553843d14f938ee71582d5123d38de4d382e9143538d644c88a905d223125a8cb51159d38ce5438ab1087a2b3a34dc69b03e938c6542884701a624da717c8b3117210f44614e2d99a60d22715c2d905a622a21d2c2fd074938a60b9810897731a945dc4e27808603da268c18109a138961af80889c2b38540f94d2586623492711c0d304553886242845e8f830f5c3e04e1f87ae10e410c4e1b866a1b2a70cc5530975385e18d86ca9c2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c2d885b30a961a623e1ca4f0ded1ef61328c628f6b135c31347af9cee13c434646e78ada01c411d43a78d12155c1d3859c8cd306a4051462784d617dc0c7439f86de0e7a28cc439097914360048cac88db18bc6c544158652380a1efc00901de336217fc5af0b7212f217bc3d71d410a960e6856b19b90a8605080978bb61aba04acd5d1a6214646aa408f8c5e35fa02cc4151a29015617180710ada08f2029c55d1bad014624587dc80532e2425d401b8aba13546cb401181e60b846748d1c8013006c004808f00a23854008401b80aa1f7c23080a905fd002600487d700a2014c1ef8528802301440f8400980b2014404a87bd190a002429981f103e61f540d4825304ba0f140e38d9d0cfa1ebc3e687b50f9e0c6c16c8489054200443738db70e561fbc33b80cf1ac61f42008c50d0f5d002604b80950f7a321402c80510022006c0f881f304ba1ebc00481d31b3a1f3c15082a508ba113401442a580a6014423642a1887a0f343e9400980a207c40d4829505ce3214361800900a6189c0e387d10faa1f842af84170e9e052c6bb878b1b96179c20984111a31025604a8051053a07c417b82a105490bde17b80588a1b1f6411187c285ef14cc17b42a180a20a8c1508d0e812f143404b859287bf16940f942f78faa071c15c87b4854b0bdc02882a51a5d01663ef866901520f7c02c48038aa231723eec4390ced1dce20e8d208e831054689473b89aa14c40cb472f8bc21d6a390c80305b6224a1d9c33508aa36e4324864b07651c0e24b808087fb172c2e684550605031e2f580c707fa37121cfc621073e093a164c95b0592259237fc5f50be22a5a2e9c60f085e1a142e985db0c511ace2f085e3166513de27b88608d47114424780808cb335c4037464f89120c846ee462998d21c8220ac415083a104c6a744159aa210546ab45c99d4601fa2d5c3dd14f114f654b8a93151e2a242bd8dba8a772a2c21c8a7a833b067411c4007800e0f9c3b94509890229e227bc6b3091a2b6a268c167030d133606486c0897f249416d883489472c445d88b71086e2d0a24fcb9d16be12945e2439383c207aa175c2df037e01aa166c73317550b264b984a712b90b1e5aa8ba0854b0a9468b402f81ae00ba13bc8ab0916122442b425997a62f6c2988bc684933a3474441cf8ad6073c5bf85948467176c1f183e5192e0baa10bc41108263442101c20315e6158447a42038abe157446841ff992223d42aa8bbe8343157c2ae88b082f307840f8415984ee0332031c4571a11009e21a810480330064266864d00c6009c557406380c6193400c8658827709740d04063803238dc0318a850caa386c00c8e371572018c542813b0aba080a09dce370032056456580630c9a0b8c09d8a23022618bc2668bed059a179432982d104ba16ac2b88acf042e04720bac25d03e9056600c80631c6e2a140bc8ac10caa0b8c31784cd17da0b342f282d102b22ae42988e171bc9056632a801900c638dc70d8a84827704ec42340638c9a018c21a8393059a006426682e31446211c089825918a61d040b684d11d25018e1668019099a0b8c16f821100c638dc5118113108d018e5f6864d004e0f641f585e505a2288c42387dd1c62056428482331b4a0b24393872f04921cdc0b6817103fe0b1c7498e81093e128c29e8175031a018a227c5570af90b3671b82cc86f317842ab840a868f178463e42cd85be006449b41a185c6194c0e1875516fe3a120bcc01905be38dc49b84cd00320b8c71b8be702f20b7c32982d10bca288c5518aaf0c62044c0d08e31150a0f6412c8c530e7605846db872b1d0208ac0d48687025a13dc55c425999862b3a0acc6ff0e061cac0ac81610a123a4c25f8c5284670f640898631197a0be425f83468343006471b8a2302f22a8c08984cd155e0b8c5f38653159e08cc0d08ac6849b11141bc4233944618c42f282d1059a04b408e8161042e09342a08ac684070aa453941a18aa2154c55c8a7309ba303a0bcc2e30032113c423413b816e20da09bc3d90979019e4d3855d133900660bc84cd05c62fb409b86310032193c30985df05be195432382d10572080c22086cb06d20c94154825903423acc4d38819133a036c089855d1d96102c09682cd0ede05640fb813b00ce08cc129825d1d2214dc2d041a1888209640d0420382f2080c26682e317da04dc318864f0bbe14ec2e4883714fa38fc0b983470aae157454183c514c5172629d84cd05c62fb4327843d0c5217143a384d1098d14ee26682e317da04dc318864f0bbe0b7c168851b153629e421e844d021205cc29d85570aba2a841e28a668a770be42bc83d51cfd05e626682e317da080c09b86310c9e195432982d11c3605e453c843d0eaa3a6454f831b14ce079e2a9839a82f3195416f80191c3613341718bed040604dc13486310c9e194c168821103ce044c0bc41e785c6194c41b8ecd07b2070c664417982f21c0c0ac84d10d4505e627482690c62184c2ef81e705920b9c124853b07b210f431482f90e5e1cac0b6873b058e05c409d853d02f23a0229dc7cf10620d2413b8c5082f300cc0bc42038c26133416f853b1a72133454c86551c3629ec1ec813705c62fb43e980190b922aa42f982e3107a044c13485df05a237542698203155514ee2668aa7099a14ec2ab855d155a0f14534453b826e) (ReplayFast.packedGroup 6 0xfa43798c210e4a232463a8ea087d3177c3d287ab024a058c4648c2109810c363078e3f07d206c418640938052158c04380a51a360d8c04947498052158c30684dd03ca389432e46e5916e0b7441d46d58b2a0bbc04446c58b8a0494117889084c30cd422b826082df05bc25b45dd889a379a2cbc363020d15e606b81028a77391429d4511919210f4448450f84de0c3a11cc8df0471098619680890bae13842e44099810e02941a082ee812707d4084826109a100be0498099030d00a601783cd0051139e1eb8b4c8987154c1b78992895b22ec16a8a1a884711ec2418b18880b120c2428ad6880322f416a8a1c87d70b6c0698ea08743139c66342cf887610f4587402987422a9c1d08abb00520e840178d15084624bc22b83c514d61214546843b0bbe286c16985290ac222ec12e81f5036607043ea82cf07d500a61d08029154d0626252848308021a04202402986aa00a41d08abb1436391453e8a8d031224bc6e483eb907e0fac54d418987ae1294241862b0be6177c287826902e6130c3a387490ef2062428884ac80530e840148ab28a571dd41224529894a18ac14c43a18a6600a456186190741108e22b842181da2514192865a874317c431583550a6600a42ef8aa9151e0e8450e8841153a0fae0898792874328746e4893119f629fc1bbc45701ce041a1aac44d021238046ca8d3a868b0e8416b82dd11510b1e2468ad485130b1c5bb41578bd61f542ee40b987820a22025c62b090612942ef811d025a0a4c2bc8d770e62057c0ab8a2b1c3e0f5c33b80b90842108c0258da9074903d65868b2281c303d4070433d892a0ca6159808d00fa0ca460742b3892a0f8c3ea8c0f067a020214bc47d0906290210ccc5100dd00a6017802903ca0d5c3bd82b30d8a0d1410c84b1052d0d162cb85d706ae0dda014c02f079a00a2159c58906aa14a2144c3d1013500a664a81e50c1a3ad464e802f1a320b9c01481e50bbe325470881f104a609740d482b313061b941f5862b0a562e041448345107a29ec45c822914d21594197849518690d162f885df087619e4544428985122a2c1a28a988513260c5f68c21051114ae3158aa7151a2ad441f88bb018228fc70743eb95923afc42488c50c5a08a417cc3c514e908663f88e10805300bc68b83eb192a07943068eb51c2207c413081a90fba346415986c1005210d4268810a805309744c181e5005224a4496852b127100a61f581e50bbe216430a82190c560be41eb852b005222e413f86d485f320e445a80d30abe1d9210cc3eb152e21246c288c507ae08642af85bb05f10ace3068e010566040407187de9a33079414a4d1783ca2a9c546852b1575345622083e11b860c146fe8e3b02120d4c1a7802508e207840f94d138a662afa688c3250049343e0c28e9c8dab157c750434587ba183415984a70bb20d12017c02f0a6614dc36a8abe9a13052c61c81188dab18340f28c951d6a38440f88c4318d91abe31886ae8a570f5c252843b0c1a0d142ec82b2868b17c4306852b0a4e0d142b884210daa1a0a67dc2d304d2120c1eb802899bb111c3ebc109030306043eb4cbd888e32b60c28108928b32b465280250e4f036408340e181c20092017cab7128a1c9c01749d1891611f44364727992a07943068eb51c2207c462186a9879e098a287c5f30bbe0f5c08080cf08121c9c6bb89d10a1e1a0a017c02f156d0c1e25285df060d00be29a8cbd156638440f281f1192a0a547048e011c3a098c354802f1885336e2ac8e208a0b0b6c4974307860e14140924cd98c56133a664cab507962aea65ec83f197a332466ac60d03ca334e13782b2999332f40f28ab703e2286c6648487154d332649782d70c6206a42ef8ab50a9e045c6db8e81019e034c53e8cc388ae041a65ecab7128b14d4559459783ca2512282c597185908661eb80d30a0a0862656c1e1036a07c2652c1c51ccd32763ee81f0992f2fbc24588709157194403e43e787ce22aa128c45304a110fe21f8ec897bb0b745ee47af87b21eba357c2d517b908ce07982330d5d19e6250867884db044c240826c990b19bc3304c7d8aea0e9a136c11d0df609b2082c185020931a6076835c98c7096c04d41cb85be1e5c03681cb0372176c64d871498bb125c04683e5029d314e23d8db48dcf0b8c37340c783c20092004c009018d196600486588ba700242e94629801218a22e4c0090b91001e004800698a300246e24233801208ca621c0091d95303e0048ea2839f00240e747cb80121f2a3f8c0090fe12e860048e7284a3002412845a9801216a25c4c0091b052d560048c4292cb0024736495b8012394a280c0090a011a8600486a09157002464e43b780120eda022c009008920ae0048e2c8bbb00242ee42ef80120bba045c00901150c3e004830e8e2b002438a4811801231423bec0090ef91fbe0048cda8b4f00242d343bb80120eea3f0c00919a91f7e0048cd28d23002434847dd8012325a180c00906011656004859488e3002423840b1801202c23ecc0091b21026e004809a8faf00246bd4025801200923eac0091ae11f4e2b68d728fa306a434544f384ca028a278c4d50bfe3292275c5f507ae09ac2788029805213ac279857689e317d41eb82cb0c361e142e28e7709e219da363c5370c7a0c843e185b10b66152c36347cf81ca10623e6c4890642)) (q (ReplayFast.packedGroup 6 0xa41b58c150ed22fa418d85291266223c36d838b079a3054014861310621a9c745438b8bbe24244878807111601a416e838a8a530dac3b48c150052244c014871306d629143b48c15057206a4014895f0052184c2ef86191062308c2e0436b80520f14341836b0fb61234404436b93061a0c1b583c511ca00a4309896712523a2c30c85df0a5221d24b3c60b07c20d5c6fe8e3b1af213946884875879a24b2370c85310e91a0e15c868300522062341c3c50d06123401487da8d070ae401483c505b6177c4af88e5025a056c09287a50c261b8474587db12ce22640348227122e0f3467186829287398c0e949178a820e1a1b5c3c500520dac4848943122e24ec246880c922f00a4489c2b912110dae1b5875780521e221b5c969101225a449983c500520dac32c891300520f144b4893313061d5c3ed4913878a25a4499862d125e13d401485df0fb6170c446436b921e245c44582dd06d6244a4b4c969078a00a415c881b104a20a43fb81ad05b21d5a4b4c2b9078a00a44b3861901a626ac4d387e71339259e44c81ad134d257e315862d1411170606982db022e0fac6db85c092ab122c40c49459b4211aa4a1c48b09120ae44054909921226cc246881c9213122c244881a920b29ac246883e91f72fbc64b8b2291f30b6416e8806854b0b7c15244679bf206fc12e84668eab17d42fb89d6827715842a988f8815f159c12e813b0eaa070c057823c847308e411a47f5827609740e184670fe923261f287d8915b230416c89349157184c7484887910e297a42ac61300523a423f8c1c716290da660783688f772e1c24e8b608f73044c73a47a7891a12044da47a191762ad47268a1a8f2722ec55a81fd14351dee16e88ba8e43230416a8a2083231c840c882dd10291d9e245848910a91d962dc81de8ebf12ec1cd83d701a62442353c6131a7222342c0891e8cbb296c28d433f89160cfa228c8bb156a286c228883e8cb30ae449744f980521bb2228c48b09950fa623e89e286ab158c13040bd866a02f218ec32b1c09096e12d81f4859f1dd41f442c38eca2f242a98af683130cd40c441058b52041403e419184f20b64390409385b637ea014c793012600a41aa80cc831311441a685a9020b0f8c1f285d081fb12143d08a2a819b0cd422b823709be0f8c6d740bd810a021c2eb84df09c21944607806e8127033404980290f2602f407e85350312254a07ec18912a902f60148189019a1e4c3bd80290126033405e82d109f224d205ec0290126033407e8659017a261a07ec09318f200a4066835506360ce419880fd1266257c4a3843907ae1d9a07ec1c7020902f60148093019a0d54335865912be10e406689330126224c2aa835512be0f5c3c9872300520b3c63c8cbf053a177c05e83c3009625ba05ec93309b2224c3dc87bb119a251c2448ea11b120bb425d84a9006e0b0c0c880bd063a03f232cc1c7194a0d7406c8b88859f25ec0c4c1c702d73294082c35d1cc2036417740cd819a14d40498029020a197453f4105819a0d540828535012600a432e8cbf151e10e41eb875f0f4e2ff42b581c303ea34d455e82e707962b0a082c0cd0a6a1e4c56180cd0a6a1e4c3a48355031205ac21c83d70a6a11741e18765020a1224536410587d63a8442080cf0209062606687930a6a0d540c482cf08722d5a0c4c355019a1e4c65f853502d60a740c4876500962aa20c4ccbf0a6a1d240b58029053a15a474c877500961a9c23e8b7882d714d454740cd8126033416c82db031205ac5414189812600a422e88c1108a15ac0c28579102105ae066809306aa32ec0148b11159a19646ea8d1b155a2a4c1738188819b024c3c98355019a2a0c049816b0fbf10e454947cb8ca620420b5c09307861f2c0b5848914e11f2e04983c30f570ac4562416b8f56024c63c8cbb15262b141eb84d902d51eae0498abe8ecf122470c46a787ae10e40b584bb09a61d9a066c0931506024c1aa8b110f2600a40668c7919762dcc5d98bd117ae0f5c24184d902d624242a98e99160905ae2ef8b08819b024c1aa8b11197600a414e80cd02d623343538dd505ce346a353c2b116d606245d542b18aa629c20b5ca9300962ab2066c093005215a41988beb0f96204470285d70b960ac4173869102d6033406b884515261a9c5564793812600a432ec60d03ca30a474b865c8ef714d449847758a9e156c47c47478e8e25b23b2c54f0ab22bd2202c40515ce122459247498c5618b45e647479286259c580897e8d8b251c499836f12d1196616c82d3115917460e481b7004908663ea82188b53021404385d71155143e6e386550cb1131e26f84e101c10fa65e4855511f5024e1e6809286c703842d44219981e359204cc0130682026419685e90112175c2e885cb043105be06f8d1c8127024c0148b550ac620440108c15066a004c5f587d51b3a172c158816f08ae08da0b7c44102de10b2049c0930052158c40880d7020202e60bf80b8812700a4049830d84ba070c0fa40938052158c40887490a1e024c18681a913060f1442580210bbe0d8c11b810702120c6c06781731872186436287470f4a131c464839b164a2cb43928aef164d0d8e0148563078a02e43a48cbf0a1e177c21a83630112346c17381671872040406783e9120a049408b87471b6e1d9416484c112e51d967408a2487d3) (ReplayFast.packedGroup 6 0x20244938933005230f436d85350bbe04746bb83cb028e15d40328b1b053e0a8c49485df025a057c08e873107ae014470f84ab084a362401b80d1009e0bf412184db001d084e15c80310d761d7c1f5829910ce14d436a88cd0052257c41389fd0426280a1f5c00515b1084e2ef81190d1214d401485750b3e18642ef811d1aee2c6c24d8147088e184c41885c107d60f542de84291a6e084c44f475f857200a443386d50062233435d88190052257c3af47f781a6387a3afc535005218643af899e85331b544c187f70062001443385350daa233435d8029057224cc36d829915b213ea14cc807053210f421c895c900f25644a8880712990a662ef881f12e60b2414c481f925a201c49447f78062001443385350d761b540148823103e0b6c47c87f6904724cc48a891d1232201c56c8910903f00c400288670a6a1b5446686bb0052207c56c89c90556209c014895f006223342ef812d02be17046c781a9063602142708e86903f257c43a8877104620b440f8807105121de2ef812d02be034c3af8e1f087a274a43ac9c5139e272c40389c28ebf177c096815f0ebe034c2e0831b1c3e06a462a89d690cf00a401888aa90c327ac243882490b70c6c2a248518bbe27c450689db103a33ca420c2d704d920764f8843b13b5001e3058006900f15d46164801900221dc2408b7c900310ec243886686672e7421d8b5e800f0d5c6bc84e50666001a3ffc7ff10c2121c59447ff8906122c43b47f9938e10e44ea47ef8bea17dc4ed477b8aea2eea3aac3350cd51c7649882db10811b5636a80290d762dfc0e1874c8e27141441f46d5806219c434046bb80621a02022c02b00891ae6588853701e91a0601486131d2214dc37645a788820dc22a3c33510f5086e19b8041010100c61e2803083db1f5410d403183da0ddc01883d103da05d40e088df03661f542d386550437151c22b8e9f181d07b61e280311b0e00c434082e30052086c12e85670ce2070c0f6804d0469086e30c821a8d3710e44e9421b80621a04171856704ba00a432e81a904351a0601880af0d0200c41e28d870c3206a4014821b8c261bb441887db1962086c28d468182ea00c232ec6b903dd169e12e85671c0d0fa654b8439150d0c3e34d81f2858f0fa44e3413b962e2a9a094c129058d03d64c780f4817317cc3aa4031827602e40b780310ac600a43098811061e3a2a0b7c563092e367419a80990bae05bc1774031879a02e409d8563006219744cd87ef037a1b5401085a68cfb2d2c250871c8cbb176413882730b2a19f2018ce41078a30e4014803111ae17262ef84fb1962146c26187da86ab392c54740b982760d5405c84b581ca04021bec37d096a0d922e1c5330e0904ee1e6813a86ab00c42e142c7858e216a09dc13b06aa00c42e4813a8c9f1dec41f45c98996170e01485c286ff0f842e4834f06fe1a1467b45c38dda14cc27dc9a9057224c2155c9ed087a272209dc613006200a409d8e8b158614cc55d8563061e204209dc3c510960d1461c80290062177c2e18563102204ec27d82b9184604c40bb811b061e0aaa27dc345006200a461185df09f50c3e139830e89f733344d5889909f6262a09dc84b068a29b409d8c390bbe04c40bb81250f4a311438281dd199a37346d68a1c8b8721640148529068a30e40188c450bbe04943d285c30a66320c0ee857f1569170e0148529068a00c462285df0e0a2aa433c8a9c8b130b5450c40f381e60b8400880ab80da0cdc19287e0806302ac1bb803087bf316c4a88489128102ae1e680aa86d732cc4cf40ab878a235c05540ef81de07140da836a871720c42418d3881570f3430c83c507162fa4522831b038e184c014883118463a2c69c87db0a361974055836f17fd03be17082bd00d603bc3f0438b871600c41d8c3f9162a03942e785d904e61f741a885250b121df4080436b85c20daa1c5c3c511ca184c61c80290bbe20c43768e8b1a721f6c1c58e2b067e1a9c5ff438b8642117c340839a86d71f841ef806c867f262c16a889885571a9c49942299c560aac445404b8052012c4d0403186d608a41288031078a2f8a114c03119e20f2411442f99032122c4cf422990b200c2112c33f138a121c40e412989161224428403186d600c40e38a4480630d14018838b0052177c42187f910322124316811d0df63934417411b8b8622ca018c3cd068a0dac2658c390bbe14a4096815b023a1bec09287a500520bcc018820b0c2a186432782f9045207743d083c50236089445488b9117e22c41d88dad08be04a448b4225844a01a43418cff122e2a0217cc5df005230e429481190296320c0fa871303522a1c56486bb05f1193e4cf89a711320f14341899c80630d141b58031099703b46614223844622742a888a0844715542af89f6806300a461c82530bbe14a40188223045328944d888c509962b22018cc390a5200c2111c5df023a1bec01482230f42269a111c6150bbe0a4c30c82290445170e5098e4d150108a608e86fb078a08a445488b9116622c41d8845f0252193a114c225045213d42e142259422393453742238052338a018c5df023200c408e86fb04a618640148c831c6a1c4c5128a8713622b24135822303fa13d411281f9025e0e6a389c0290bbe33146418e35078a3304341c3210b8514a65c08a3f15690e2e3ff880086d7))) (q (q (ReplayFast.packedGroup 6 0x2c52286cbaf09062d0227cc47b090e21b227bc8250902278a070c0e10fba01aa26dc27101c239a43f0421399aa084c1fc85cf0bb203bc1d7c351075e384a25ac35709690a5e67584db16a607f414b44db89b607f4518847b146513ae24189e089b72bf459344b58c161f221d7c3af188112ae4e387e91049117e53b87e9107111461e188a686b716ac53b421384260b3e22e87d68587320c66442ab8fc2117a109c4cb11e2001c2ef8859187204943b782a3089a0d5c3058213077a1a1462042a3987a14ec1654213889a0d5c1b280050b420d6c1298343038a07d2093c8530dc21234574404f866e0c9407080318faa3592007c0810caa01aa003c0310052049c4558127001e013c00380290a6a30c4109819116fe375433584d30636165406b84290c7a18dc4988aa9135229fc54e85f704ce10f41ec857684c30b4c50e42138ce239020c8cbfd126104ce4c08926824f013c00382d1038e0aac03040d1990224ba027c04f01a2001c01887211bfe1a02068c007006235d2027c1910a6e001c0278dff0959013e29b80070097286c16b883e800f00a40278535024e001c1bf84fa800f001c10982430265001e02785350052001c13084fa800f00a410980070062049c130800f08a20344027853505861d5c30a80290c2634e40258e8a84c30dfc0934213824e30c413082cf001d049e014804f0a6e269c003c127009e14dc01486ed0996001a09ec5751455001e093804f0a6e2e0c00381270322013a003c2a3027a049c0278537000e04ec0278127042614dc2ef811d0df637fc3d08aba877f1df425a42a3827a117409981bd830a39ea09ec04f024e14d429b8ab2824f0a8c0938c31001d049e151813d066a315409381bd0faa199a151c3bf0052184c151883088a3113456c83af0efa0422151c2a3027a19c41df82b9126600a43538938877f01cc09ec04f0a6a0dfc09e436d92da120c4a942cf88ae03b4328836c8587153416187690d0e070c46642c385863a6416742a386fe003c121c45d195904f601484fa809f00c401486131d2200c4014813d08a227e475d804f140a18b41df89f104860fe46ff80f301de173c2ec82fd139a0d442418e0b0a4904f6018824308a204f44788dff05721b6209ec03110aa114412183bf00620fe46ff80f301de31e415183511c2615c45568ab7150628844608ac5090604f2228c0310052184c1bf8e9084870efc00784510956132c12144ab88a200c4151445f8e2a007c286445186fe003a223c0ed0a450efe309802900620efc7484429830a3a6a212cb3d168a23647268a36877f0efc20dc45d078f039408343bf86fe00c4128813305450dfe0e382ab0146018406c87ca860f2f142998bd085fb281445181fd132d0b2619180ee8557176413882730b2a31aa118c23108350a8e6898ab683f30f7425389dc8267003c039800700620a8c0fc85370266274453e413388ba14dc5c18031054604cc2ef81170e5629f429b81d115190a8e3058357077e33f462041f98062001c22e8c79026607e414cca83091621120fcc5df022e1cac0188a931506074670f80cf020d04ce1e186b4800f003c0398006824f074462f407389ba0414635870b064e1f82003c2430a6e20fc0078243042614dc039812706ae001c6bc8b83063618642ef81170e5629f45538a6b0e3204cc22f4127801e090c10980310d7214dc0398ab514fa14dc00780290c5a177c08b872b026205dc4d38a8d154e102422f80cf024e0bac3c9845114360a7c0fc42138062084a121c031108a00c45418031001e084c1218357000e35e418d803118f201cc0078299087a2ab214cc5df07362adc0678a7105d61a0c4604243806201cc5888031005226b463c85df156e2a4c2758a20842717b42a686b511e20b7c0df8d7d05d6176c2ec827104e6376c074802504760d4419183910631064629b84f88237046c54341058392317a068c0d10d362712068c43d0876270a039c031109601cc3ff87690a6e23ea04cc9290872249a028c36f0a35013e01489f90a6627fa007c6d500621aec007856907860f1c3b483311c0a137c027847900a201ce3ff853500cb0194241848b10e50196592848710b9013e35d800f0662381426f83c70ad21b54027849500a302640398c34809f1aec0078d25035200c41e187690daa00a402785350eea1d2449882b9104e177c4e482ab0b81013e0d48c79126a315c375804f0572177c4f889cd087a1702027c5551825003e35d800f009e0144032884d031211ec427406588fe12140c4886a80a31234240848703122b82027c00f009e0144406848910150146245848d1275013e0148913001d00de3b384f6801f1b5401888cd0d76003c01b89830a6a30e419a80310bbe04746bb8737009e0ae4499805108820fac764874680a301440c482c880a32c6c4a589630a1625aa027c535066a00c4014804f08820fac76489e513da27f44dd8b011405013e0c480291872013c50489ef13b210ec183404f8052013c4ef89f3138215244f4404f8a6a0cd458d867d0d2e194422b8104806f00c435d800f18721b5446685df032200dc4498947102a1b143694037866a17a401b844107c2374c72885a903320dfa01bc03118f200a40c482b910a1003e36a898310ce14d401886bb0426003c1f58930801f1b5401888cd10ce084c014890d1272) (ReplayFast.packedGroup 6 0x1d743b785210706167232dc35b044113261e6812a8443135c31687510ef21a2c132822087231bf441f8a9b1906012c73e8a1a86b731d41ad43798602094409541b983722592180c12b000e184c1bc82b90cb220c449483d708720e4418043798cb2135c2a882b90b8e2024095848f08a618b400386f506f20c6c1978347091a1f6a1bcc2b9101217dc2ef807d0a360f5424082ef1b110d8e31684d7032e306c087434b8c5a135c264422f8b8a0b7c0e6865f00c201ac18d827304e2033c0748025045e0cac41b86bf1bf6298a1a0c33b06821b4c46486928257171c09585f706fe0d2a007c0ed08ae0cd403f865b1192003a1a5c62d000e177c265853b10b2186c3c287830f8e0d8c29486bd06950d8e003853b0c361e1442c8363151a2a4c41c837914290d8e003861b0f0a171442c862d0bbe0d8c2a7812505d6033c70f86be8f8f001c265853b0c361e1442c862d0bbe1f1c6c3834a8f8f001c30d87830f0a18b42ef8d870a521af609282d10d7a193a343c62d024a37ec3fd412b8b8e17dc0038613057234e440486870c361e143818e91057224a42fb861b0f0a1cd43c681630c5a121c2a782cb0256146a381c6130572202469c8487000e177c3818659078a02bc3ed8e411bf51c0e3a8862d0d162f740d481751119160e26b862d0ea21de431083d50b051a1e64c892c8b8f171c0c2868701ca3a6a343c2b90b8e17dc00389290853184c2148377019e20c421c83d7097a1224180c3c30ce90a8618e87d90601013e351804f03720a822e3c5f70e06171c31680070c26177c53d8a8b1a720f5c07282e100da01ac01b82eb0fe209940d48aa90a522a9c26c87c68b8f0ae4381853b0c5a17dc00386130c361e143a885c50d0e1f242e387a7076215542a987f10f9719d474c888c8f4f0dfc41845c78c5a17dc30986eb076215442e38a3e8dd720c453e82e10fa201aa343c5f70e0614ec003861b0f0a171415c86130c7a1f3434386eb0f4e037449447a78cee1d9e18d866a8dd71fc472046878bee1c0c29d80070c361e143b187510d0e1f2c3b3868b0dd606a458a8e408d0f17dc381853b000e186c3c286870f6a2a32343c6130e061f3431e82d10bee14ec003861b0f0a17143c182b90c5a177c20480cf0ece1a1c3d347cd9062039417586c48b13162445c47cb8b8a1f2606780e50572249c20489288f6b29945278a768e07039c3818435020d152637b8c2b06361d4439a86210a911c0e07385f7000e186c3c2873508ae1c0c18d8bf10a9325dc6188a6b154e2a342a48a9a8ecf12b42e3c2eb0cb1021e0e6808685df099c3b340f18fc2018206fc0f101be0bba12fc56704be171c11a47a792522494725892680ab3aa402a47a1891e386a3c9c899134a267c4d489a709063a52233c03708cd1dd666689b08ed3298c1b78a788563153c158426184c224c23b3c26b123d1d7e1d88a688eaf22c416a8a108e93376454147478ae6166a375c5510dd51cee2a989bc8e63099403047198aaa154c44d470b838e3492375cc8909ae2fc40d4831b04a91aee2b18d92898f1aec22f438384a637aa1b1c62d000e177c5418aad1d720d8c16883b086c71e0c3c2862d15062ab42418687156d037606e81ce811f1e9c40d808f10410d2e45a8839151615546fb43418696131c1c140878ad60cb45bf808706820d8a26dc5db09b5024e2f280928dcf114c68746e1887a1f3236cc5f5141d1b5621d8c5286030c7418044df8aae1cea18ec4df06391ace2ef86b28da70f8c64d46c78bca28ea12bc48304ad0bb631682ec8b5b10f475743c78b5a39921d8c4831cdd0e4624488e684ab1b9c12a82c4806f00dc1c8843507620f1c1a243b1886a0b440df8dff1afa1e5c35f85db087214bc34d4391806e001c1c883450d0a1fc46e48b15095a0cfc0d485f719110e4601b82d10bda19c40df8dff1b0e0bac6be87970d7e012c6ba80e90bb6176436385e90ada0aac1d8832306a2376c18c839104751b1645982d514251af6343868285bb206416e88988d7722d416e88388d0f135c34346b993160b5c40c46a7907a0b5c50c469b8d7a285234bc85f1c3e2192343c3d70fe6200a342c8bf05aa287a341c8b305ba20da340c83505ba22c2333c84905ba231230cc8bf05ba210a30ac5e90f861afa2f4ca1105ae20d22e0ca1f05ae210a2cbc2ab076311741a8832306c900de01b8d87006e0bac0748d7d05be00160028e1306a20aaa151c20f0dcd010e021834280e717546be403780e6335401b83cd0545046e2ef811d0df6046a151c0370a5230e400384cb0b2e0a8c1d888588b2f0d5c6bc85970c160d5c272844d01d2140429744258bb60f941f187dd01450cce641855f1c69084e6628a86806f33541098007066600dc3f78425096a186c3c28751000e2adc541848b108a2c540d4868b158912d63ef8a82884b09443f788f1000e109455b861b0f0a1d4425a88450b432c546b78010896b121c556442581da11e421a808d1002176c1fc40378666084c21284791d6212d467383c3006d109623c8eb10b3d0cce47882130b420ccc12887ef000e177c63c811d05961bec3ef842486671fbc00385df18f2045c165881d06662a845628a2115260f743da45ab955a10f454145a1842631e447885df0232052c00383571af22adc562831b0c41109621289cc8b3f2c7455645238fa2)) (q (ReplayFast.packedGroup 6 0x77600c862d000e177c53e8a830dd21afc08c80370f2a0e9a0ecc467015505ee41d840b142d044624a8eb08157007c095800702f604440ec83c3130631bc31685f70156093442c822f0595076600f83c3025636fc0bd811118de18b42fb80070c26390469c83b11061044600f811104220e1430982b90f95044600f856d025600640bd862d0bee001c30985df05723a4432c84d71d1631f42ba87a903ba0a7c08882a910620f6449541cf888a0f84701417b878a007a055c983055202aa0a8c6710fe904d63a1892a815718b42fb86131a7220c432c85510761007e0a8837f02f604ac0558151003e06f409a88cd088e18b400385df03b204640a584f3006e073c1588a6b11621e1c53a41d98d021b941b786830d020764333864f06420e8a0dec44903790ac63168df515362aec2618ab2839f29f43b48a871d86190a0a8c01f039e05ec46680070c2605443f18e910aea229c4c1862d0c26177c2818e9082a3007c0e7812b0156001c21f833502a1073e309817b025636fc31681cf19e20ac4161ce8b07d61722158c12b0156007c0bd81cf0892001c6458c33115a15d428d836f07d60df42c68d66839f05ec0958dbf003e001c67881cf191604cc61980d1115a15d41908787073e22da0a8c983087e0c6c0a8417b879a02aa09ac447114d007e15882a50562007c09a80ab0c5a17dc00385df0ffa37fc453817b024a045c3b787a502fa00dc0398d7d09e6099416184d7068e36241f68dd914fd0ac600f81350156001c17784c9114e18b42fb85df0ce20f3415882b9024a24d4498875d09b215cc29081c305e307540f841cf8ffa18b42ef82b9022e249c492892f02fa37d200fc01f054a14440e7804b0bd2144400f80071aea04d435f83211bea1d3c6bb81470bee001c01b82f10aea0f2c1cf869c839f007c28880730155007e2888135015612fc0e787130ad619c440881c3003e1d320e7c007079a073a288cdff099113ce5418ab71bea29c2264c0ab02560bbc1c4c56b030a37c406b881085e32a945668c6115850bbe3098675015604d400383cd0cb2073e30988311d16146c74883210aea0e7a09ac135015604ac21f831b1b7e111c003833502a1063e246847f1075054615c87db0cb220242468346826b02ac0958dbf088e132208dc73f1269014602883a28157001c09a818f039e0d145f18c250156046c5348a7b0c5a177c117811702fa37d41bf8e3c823704d4055818f184a073c5f183450c5a10f408d40ab831e073c5f1812b026a0d1461284350c5a177c15c811902a20bbc0768eb106e2195405542ef984a2024492888d00d224ac1b78386839f04d40c7812b1b7e073c288800705e229ec53482ef0912073c31685df022e05f458a8df5038e38f2178c6130c5a177c21e822f14c60394242811702fa1e9c37541cf8d8a10f42c4418f8712073c178812b003204d431685f7000e177c5f182eb1d9a0a9471e86870aa2135c1a38c770ede045c0d4806104ca063c1f680371b0e1d2453f4389839e0bc409a82eb0d7e10f435342eb81da0baa0e7c135045e0bc45f184f30256001c15c87db1bfa0e240e7865887130d1c495831b06de15141c4864289e70bc4264c2b90de90bc66ff82ef825636fc09a822f8c2634e421e8830826b18b42fb8007045e309409a8be3068a0b2a11ece41059504d609a87f10479098616582f115a108f60958dbf045e30942fb80071c8218b430d878905e21e12117c13504c2021c11e8be30bee001c2ef861b045e1e12130c23d17c618b42fb80070c260bbc2fb80070c3608f409581350ce21c7422684bf0f161a2400381c3015e34ac1408747126908f609a80dd025636fc31685f7000e184c30d8785047a1e2413082f18bbe04941d8848914d10bbe16582618aa619d211ec5f7000e186c3c18135025618b42ef823d05de0bc41ec810f09b219c413042f18f2224aa11ecdbf0f1104d631685f7000e04d411e852905e22a9c5358485095a0b2a178c5f7000e0bc45f1834502f50bc62fb82f0847b17dc00384c917c605ec264812b026a001c02585f70c361e1464481a90c2a111411e44c99bfe04d2178c0070c361e143a88522826b001c09a82f0898f1bc43e184be85e317dc3098d390cb220c402987da826b04ac2fb80071b7e2f8c09a817b8c5a177c30d82cb0f0a1a1c3f54135825636fc2fb80070c2612fc30d87850f1a05ec0b182b91a721c0c28d8809126a0dbc756813505e111460c287ce847b0b7c2ef80ed0e62160a039c073047908ce229823287232ddc2408870860303b436984db07f104ae180837f0255074623e883a825704ac2e38007072217dc30982b910622024494848b0872186c3c285c508ba07421c8c12b03120c021bcc5690676373c62682b286030c041bc8a7d151a171c1c8423d8bda0b7c2b382eb037e09746be866d01d208f412f8074872310e42fb80070c360e443c243838b8a177c1eb8e1f0ef2033c279430186f20c0409585c70bee001c2ef84c90706114426387850c3610e441c88b5152600dc2458215151d131e26b85510c5a131c22f83d705a239dc3f4882e88a32a0c459803714fe114410a438389ae154431680070bbe0b7c1c1845f0f0a186c21c88391afa122c34d82651cf20d1a22fc5510c5a08841eb869b08bd0e0e16f84d70aa2001c2ef8a83006e06fc53f85730cb6) (ReplayFast.packedGroup 6 0x5404340518142014400f8015037a1ae2050c05100ce18b400a80070bbe02e405089d5138e1fe41eb80370c3627d43c284d90ef20e0c13281bf07f2088c16e84aa8143037402880b900ce18b400a80070aa20284072c2cb133e10e44d040a18172007c00a80070bbe0b44050899f1342117c21c86f681bb00544d3801501e2014405c8067003e18b400385df01ba04640a5808681bb1ae4013c18501ca2c540d4802719110286228833e80a3019c3098831003e001c02883c30fb50146376861306423a2c1e680511d21021e4ce8df5133d019e00f8251003e005400380670fb601ce1e1801e80cf1bb41bb811308a6184c2ef8347063610fc1fb89a107aa146c6c684a71d15013e31681390249007e00a8613009e007c0338073044a0e2c1fc8273054101ce22b837880cf013c00a8067010e01cc0a44087803e005404384eb0299021e033801f009e0054003811101da02e4369830110c2322426d866880cf007c02780150c260e2c69c848712ee206200fc04f002a019c043801f0292013c03380870142005406e80071132155409f89b081430b7c050408780ce18b40438121002a0cfc0a480370f25053600a899e824300544d28015009e019c04380070242267c16f843d134e18b42a88c77059606a42d9806b019e3a82090c6b905be01c4072849908320fe40a6817f0885021e0338073009d019e02780150c5a001c309808700ce34e41178831024204ac0a8816d8aaa22620a8c2cb0b5a17cc18d84fb09ba3812095c6130c5a05443388e9109f6153c6004121809e3a647204067810e005431680070c261bb469c88310aa2019c1a383b1063617cc2fa84fb0a8a2682033c613010e20c411786ed009e005400380670f0a186c31f85b30bea13ec383885b1341021e02780150c5a001c3098121049a021c69c89a10bea10ec16585550a9e3a440a88898810f0cec24a80871c82039c1628a2908c9048602780150c2634e4095843b024104ae3768551009e0054316800702560d1c165831b0bea073c4d0412b809e005400380670f0a186c2fa812185522682033c7630ea218ec4d38e4109ae1884345831b03520954089404f802a019c00a81210292001c00a812b009e1c6409f80151361013e0038015009e0484095816d0c5a0b7c0e6865f00d60c6c06781b9138a079c4db41b98cbe0c6c00a80070c5a26744cf85530b5905b631686131a721f6c4188553076216b42f9831b09f6151461e412b809e005409580dd8d72037419f412b8242013c00a80071c8205243ed8671025613ec3b887290c7d05264d2843d133d04e625f890d0126206205cc037017104860908015009e001c007862d0bbe1f6c2a9812d0232056c344812b1862206428d836f070e01a444c412b8c2605443388e910e8e13ea090c04f002a30c4043c2dd010e044e48682db1031013e00a804f00cf30dc605404f802a001c089801500ce013c35c82eb0c5a177c078811902aa26744d388991316141c4d14113934a26744d386e1133d013e00a8007133a013c4d340f18aa2154c4dc4067802a18b400385df134a267403389a7121a013c40c82db068e04b408c831b02c205544d1836f049e35b44d085450ee9013e4d286e1133e36fc4d08c3d0876152200ac0f106fe005200fc0ed0681005600f8ab5002a14a402780f1022601cc54081210c32210c61c8a1f0fd21e9401b83c9157a2b1456482e90e11048600f80f1009e01cc5408491030a03941708149021a32a400f8a1f1872005434288bf0bbe04c40bb8ce51591044e00f8ab5002a22fc2fb80071556044c5408483087a186c3c286af143d044e00f8ab5002a14a402780f100e703b4031404f803e29bc07880150bee001c2ef804f04a22a0424483210f8610e454881bd0c3200dc55e8d090a59014e61c8da2809f22fc2fb80070bbe2aac2428053150203b43428c39143e04c408c82cb02da052c21d85a11522210c6f88a9f00d2044c09c4015809e03c416f80a1003e013c07881cb0256177c4218ab51592287c00a8a81091600dc0398ac50e8a048200ac0ed08a635940dc8015056506e607684531aca1b4c0dc82b28397007c078804f025617dc00385df156a2aac2e08c39143e072c540843d0762186c3c28a9f0b8a1eba0e5c0ed0395013e02782a501e1013e095801f108629bc2468ab503a2013c078844715020c8401b8073157a30e42e0872f1589013e0e8801f14de2ad42ae812b1086123454880f1009e2a04190838d006e2af2027c2df08a603b402741d1803e29bc55a85f7000e2aac0298a8105d603c2095cdff01e3007c65840ab88721f0a025c3d704ad007e055801f0e16007c1e180f1009614a4095801f0156044431685f7000e184c42c834503a20f141658e2f0b56085401b81d9955210f453f41d194fa0ec455340f181560b8400f80e502560fe42ec827301de1264191834f19ee37cc0a7404b8256007c0558019009602860e680a101d203644ad832b01e102860e6856d014207442ec8c4e83a3073405089650bb21c3a0bdc48b03a1012e00f83c3000e04ac00f80ab1bfe044431685f710b207640bd8ab71c7a012c2a782ca82f7001c095801f01560764088856d1bfe21640ee862d0aa2135c0bd85df087a2ab401b8aa90d4e2864397811707da189a0bdc551003217dc2ef861b0f0a08843c283d902f5)))) (q (q (q (ReplayFast.packedGroup 6 0x12b436286850fce1d5a056c5e101e1028654b89a105d2285204bcb450e2e2d02026c62b18b100ee0de818e805b1c941494005807635f42e78c87005a0f0c00240498aae15745814039815a08d2016c03b1b0e048401d8005055635f413885d90baa176c0df821105e609e433787d3064600540168b51044a09246948d4b19f200e4024402d8ada1634107823b072a163c1ac8318800b00ec0df8d7d04e20844179812104f200540508b51000a09242c68d2919f200b4024c0490d1e05040d7818b031a34c40268d44800b00ec0df8d7d04e20484050800480f7155c2ae8a70807701ec1e6803a80c300545a8809c80bf045c3df822880670054670805f16a230e4179827900c2349c13284ef006608740c6808d0f6222940d785fd0d9a36241ed80d480f7048403d8097038e02e415540978076025c09480a902f5072e26a8b3482f723c461c8015068a1acc1248b5101ba04943d2825708e62b3a094c07b007604842cb40dd81ba2c7c2408862809f05ec027407b86fe00ec054807b190600ec04b81290d66005404e407b8076025c453807a828730e400a85e104922d4408b811d02fa35dc12b847317b22d1c1118df5160d01ee0a181cd024201ec01d8097068a0bcc05482c303520a2403585e1022e05f416081cb15da088c1638321048a135443f8a51171609b44ff42c79bbe2d0a160c5e1022e05f46d18255082e16c42df86a505960b0453f42898e0a0a2426a8c3904a90b0e0a1806104e21d32160c3ed064209cc2be8a6c84e72bec3528601137d050e13985e1039a048401d8097068a029c00a8c3b04ee045c0be83cf057206a4155835106ca0c6c2358142812f114c04b42b984c607d204bc0ed012d09ce22e803b80fe00ea090c1c508ed03c62f18cab01e22cba03fcc0908c20a6c152810901660b0201dc07f068a0bcc01d81a9036a071c0e286b3002a30ec106887916a202746488117023a05f46bb8121019611ac226831b06ca0d3c15542218c12088212bc015158108a659f8aff09ce2db20d2cbb516ea2c1c7248b46819705b42598d4319c21824379409d949627ec5df826b019501ae3158631183e20cc5178069115d00ee01d806104e207c40fa809d00d603a42d282250e2900ee035803b00fe0d14179801510f22d440d28150807700ec0fa41a598760dfc3598c03024a1e940308271041a01ac07481a504521c520d2c2490b1a34a46a28d0719c2087438488fc825f16045df40e1947a2c8447140cb9496069447a408d84ae236a03fc34505e603b43cb806d036a071c2ed85cf04e600540468b5101c21b4c34a8be50406032c0978445064a01fa097c16d096633446918d0b1a0a04bc43488890f5a21ba046c459011a192c6dc42598c12133a111c22304b1016e2f0862b04aa04940dc87a50526016c2fd85f913ad0ac61908a84854b093c18742a18abe155c46042899906170c5a8425f97a62e9c2528b6684af2cfc0d28a38812f025c03642558bc21f12127c09104c5088609287a507960884126cbad094a2db2119c57b174508be63b8da30d56105c1908b34845317642e783ae844b0d447094223860e14d429b8bba837306e404742218c120a4a0f3c8e311d622944858603080507762208325069e0d920e8c5730ef5073e3a98bc6839b07342ad85590aae232a0e6c1cd11e6158457841cd8aba157c46741cb987214c429b888117a628045c6884114a506e60dc81bd0a621e6c3dd41bd8cfa2e3c24e8b688373063c2988288831f19f45d441898ab6157c5e1416d961639c475b849d16e905464838bd514ba2ec45058b430b022f6a0a6c8f3173a27e45e28b31177a1604524412197b2281c30c871b024105260a482ca8287050c50341498c323224327414398722f645df888514b22e4c2f0884080ff33a403f4139892a0e62095c5cd063104864428b3f14b2050c5c9411385ae07e205cc56906560e72047c08f017104462ec831881e328d40fe88d481cb07f446d40dd891611f443740b996b22ecc2538e56811f2d3c72c8e56810f02cc1e9407389b215fc57784110a3d019e53e8439151901460c78a67090220d2027c509106d009e1e382ca803f17d421d82ca802b00544d58073003e0054028836a803f007c1bf8026803f007c1e18087002a013c114808f004e18b430982c2809f00540478027003e001c05c83c30bbe019c027875d0226184c3388e91025613ec0e1861709b215cc17885208173007c0438389004d023e1e6801e810f014400f8015010e023c1e18908810f021c028862d002a001c04780b901ba0b740b680e481bb021c15280268143097c03a8c72811f021c20d801e810f014400a8613011e021c4aa8830810f007c00a8007010d023e00f83c300a2007c3168015000e184c0438113011e268441885f508720b2a047c0150aa62672043c9a10bea10a2033c54f0e75014600f8189004f007c0338051004e005404381bd05f1009e00a801f00a2019c04382f9002a007c0288067010e0b1c033801f000e02e4013408788f218e431e80070bbe114c0768081063608cc27b862102fa018c047406780a200543098067010e20c423e851a810f36fc40c848d05521f6a033c051003e00540038613134217d40338831091610a440c406786ee2064240851a80a300544d3801f0786001c02885df0aa218b408c814b00ce) (ReplayFast.packedGroup 6 0x241c2ab88f4800b001432980330056071c522805e805700cc1e68033078a01e400284cb05c20b7c03f86b305a2212c015801501c200b4037808b00c215fc35b88848057001417082f305be00cc02d807900d6132c425807f0d66191c2f6801501c200ac0da828b008e182c0228544808f082416881250f4a032a015c00505be00cc170807f0996212c16882f300b601e403586b3002a038408b872b024a1e941058047063600ac051826500da0232015c02b05be191c2f6828d01d20d0c1f380ca808f00cc0f881e3000a0b7c170807f0996212c16882f300b601ac030801514e604b40ad854504b215c404780a3008e08943f0408f802a0364074802506a204ac1b28367086a0e1c423806903cd01e600282e105be01fc03bc01516a101b608384350d1a2a8a02fcbeb0e99016e34a8e4300f100ce019845d00be041a019c00505a20b8416f8033099601fc1bf86b3002a300c124806e8067001416f803308ba0f3c15c82910302042a019c0050c9a36f41bf805b06360b7c17082d109961acc03681a9002a300c43c8033158d01b600282df00b9016e00282df05c201fc002805b00da1174083406d85be0a4435481f480b700143298d9305e60b7c170865505a201b400a858d11e209245a88cd700de03b402d406f802a2d4461c8879005a049404587a508e60182036c0050ca6364c16f82e10caa0b4402f8015187223c45a8805b02a21acc43c80610a8a0882030c015159d017e00282df0522017663681f480b71094037403b949607f447a403398722514030402d967e1b145a38b390952236a008c02d029d0016008841b000900b603b80910245004600280ef0022361c00880330da200b2019c3270d7500b600282f300be0044011820d00da04a461c801501e60f44056812101c200cc18d830b06120c8c7238cef011e00ec02d805d09aa00b408c814b032e09142898d4d1a82340c2a0821d1205023e61c82f31aba35146838d5519c203940458517099e087c4614033800a017c008801501e601b4011820d02520f4417d8017078a0bcc05680e1024230e46778077011e00ec02d805d09aa00b408c814b14e60c8434c8d3f048a34040d48032811f30e46a58d450d4a338407285f906421d5c267406d800a004400a80f316a2084c15a83c505360fcc2258333086a173c05082bd00da06a406780b9187210d446b82f68117294c02ec8fd17962f4c5d385811401016e59f8b390afe2d1a01dcccb14c100b6342857f19be242a008c02d0646017c01680050046017418e817b00220354088803b017e053201dc05f005a30e4002802300ba0c7447882f30022081c06a80ad02f6044404e8141023a1cdc09287a5002a0924225808b0022050418e8385096600ec6a88d591a92350c1d2851309ea13b4388805b0e3e2e3c5b48ba901f235b201dc08f007615cc3848b9482230c74179867b1aba04440dc84b31ab504461a7844b0222321206ac005002200b4011805d063a23c40bd8c39002a2d443828c83042613542f0844b014217fc06a83d7028602740a082f70f7a36220a1c00500be00b400a8b5102f6008c02e80d50022084c00a8b51063a112c05083d70e0a17fc64185e109aa081c0a185310e4223c461c81b90966351c17e8297053e36220a1c4611ad1050604b8483059a1ccc119850c82230e3c08840e5967e039451c40bf83a22ad204bc0970e5a1cf202ec1bf054500b60028dff005a02fc02e408b86c2022a02ec2a500ba0c3a06ac435011502fe1a8802c813b1c843428573080100b6011817b005a06fc3a6402d800a017c0a0817b028600b4045cc4900ad00b60108023028216542b7820d000a017c0bd814308961ad418d80f305e602740018c390bda10d43a682a50352022c056818b00da02fc06785ef0c3a02e432b847907360354016809683170a3c7418123007d022e64182130e0a028404585e109aa09141eb85ff019e1d3c3f9806c82870084011859501e600541798b51049235746ff8cef0d6a054409085310802050a0bdc00500be04a20a0c005013a044608883f8825f14542898d2c8257138c09585248223176c088409d80be0c5c04e874b0752124c187409d800a0c2c008831706ce0054011805f05e62d4469e8c6b0252092404e8d4b1aba06fc5dc82231a52263427a8bbe813b00545a882490d6633bc69e82f3041a054404e8d45028633842c486850c3e2a8a094c22507f1017e179800500be04a4001814101de04bc2b285a30cc1050600280ef000a017c09483b9061200440a0817b07e618142c9417b8046083c6fc8c39002a0c5418482f3000615c42f68b5119de30bc1a7835118d618440b686b302420afc25980cb1ab203541328d490f4a13b45d2832104e61de20a0c05f025f0ee41a8859082530c44077412194962f1c4fd88f5166604bc5cf40f182320e6c25d814b07dd038631c8c9100c1035661c86c5024a1e94543872503b5017e06a80e1000a0b2402f40e1800a04a41fc40d580be0f141da858e8117320c109870501420f5c26a852b047d017e02f80f10009017e002805f1cf605fc045405f800a0fe42ec8dff01aa00545a88c390fe2176c4728b150352099421a8457089a1acc6778061011a038436c83d702420c6c02f857709ae1a12094c5db0bb2048618c80ee81e30fe42e78c8681ab00141da83be8173)) (q (ReplayFast.packedGroup 6 0x336c75685af0f39011626a801b01a60112079c43d064239ac41e85bd1c45036619080d880db12bc09f81ad00d903a60698672803b1d4c208801c808b16e402240e58c6a0bfa06ec3e30829032e1fe83b2818f18b426140c58bf63a9205ecba11b85023e29986c6810b1784278406d91da234c37088dc800f0054003805d83ca07c2003c007011e017406f808480bb0cd4003c0070cd6001c43d805c800f023c00382e30ad637445bf85d70bb23aac40880c519e9001e18d808f002a032c6118327067201b406e8e411872001c21a80f3018d001e00380610be6101405e40dd86720c9c06e8435011e00540c280c78af2031c0f840dd811e032c7208c391846001c65e8cbf19e20b2a036c0cb18460c6c00a8c391c820f3446b80dd19da17642eb853b00da0c4a06ec007017b04fc03080d916750186030861a815f097432e408f817a023a04bc2cb027e291a047c0cb015e04440728cbf114e037400385df01f23744269812105a230e4092875d03ea07c412981d501d210e404b808f0a422cda090c0dd0196039400388a7197e02bc08880f91ba2134c33583390ad6177c01c81f503ee094c09084390de2025c65782ed011e2cf2090c12101d21c0438e8a930e7215cc3648d36824318ac3168b6e81d30fa454980e9152103e637182cb01f232ba057c0af01b9039606e80190ad619ac19c80e5007104463d585590a9e29ba07cc76701b3177c06c87850c3616bc47440d98b8a036207acd851271037602e80f510960054065800719da21ec18d80f9197e037421a81f50212346c01780b081bb260c30d87850b8a044406e82ca8223224444786771b1e20e207cc5cb0bae11346cf8e3f0bba11c40fa40f588ba0f3408480f3886207d206fc5d701be3472077c933112e1e0449140e98aea023a072cb7f041d03861f084450c1e12da06ec5b903be32ba06cc765024903561078038819705ac00a40c995e62e141b78bbe807b00f411840bf817e2b6c2b088d8817f156c2ac88c6813f1fb404f40ad95ee15745db409d813a21bc23f8856813b12342408ae2811f177c27f401b8642006a033cb6d175a10dc59f404f809e23442ac8906808f13e41c8400b96560c845754005801633540024033908e0b5c511400b80ce023c01980ad013a00140058e5b008d02b607680ac808f037402340ad817e002c0028e5b06ba071c01581a9068a02b2019c3c5006502fe031803281731cac5428ba5045502b63598c3b157203745658da11945027638580338066023e6e4800480d72c1c5a38bd317b63a9c5da40679c1a0012019c033000a38fc700837480770cd42d44033800a3834005803b04ee001472d8c2f18720d141bf8ab90d6600cc1e6816d024a04b43d2815f034a028c04740338016001472d803b06fe00ca01dc0ed000a371c3268991000a396c1ae81c711ca06a461c83450016019c04e86b304ee0f340b6806b007604940968bb90f4a057c0d280a395de2b1a04ec00506ba019c0058e5b038e23940e281b503520d14287831b079a01ae5f28c391572178403540678016001472d835d038e019a019c345187209dc01940918bc20a9a047cb6716722be47248ba6811b04b408c815f029609142de84d504562ce201dcc3b15e621f447a803b044d022e1588a72807700ec5df407f96ce2ce421b8ba680671acc0198aca80d73684122846b09aa2f2a033c051008f2b2c55c8047158100ce55c80331509013e2b0855b1605002e0058e5b000900de280842c80170dfc01b807f000a002c027806b000a019c005406b997e001400580ed06ba06a461c842711ca00a40a4825115ca3224093404f87c21114076806a80170014027808f036a17b41ba8e5f03d23804005810107420232027c0051b92001401488e5011e06a461c834501160f34027408b997e177c425808b023203d40a58c77082e2d8c00f8ba2811f00142f6835d055a191c047860f0742334c0f0808c811f30e400282ad05a209bc15e88e50052013c1e68cbf0a76022a046c60f04de17b465283751b8218a42808025062a10ca045c84b059501fe1e2804e80f31a0c527868080d7198c6e3404f800a013c0358067886a1082027c037000a32942c6806b086a09bc2f6804f0c1e0dd472f87271c12098c0f085d3004a38e415f404f800a00a40358dc900ce14ec1a288f100fe06a41e18c39009e01e463b82551b460fc40e540799872177c03c804f1b4208ba03fc005005201ac6e480670a7623c41ae80cf07860d1403c807f09ae135455e4079997e30e42ef8299024a045c08e875d0f4a1cac39b8079011602340398a92811b177c14c81170e562e4434b8b6b03f2295a045cbd717322d144438b7b160901fe1a28c390bbe0fa402781170a0605f404b85750af639ac57a407995ee2d947258b3680df03244ca806d9b820d22035c037000a01ac2138345005230e4478806f00da0f0c5f6406d80da0b2a037c345005201444788c390bbe0b2c08e813f0be62bec0a3806f179a29545c7850711fd01ae0028dc900d501be5dd8bc5149a23dc3c08bc080db04fc2f98ac280d700dc478804f18720d1400280290bbe04c409f82cb02ee16d465f85f31cba0dd452a888305ce150a030c2610f09017e3af8a6280b7178427e4047958e0854461404586421ddc7354033958229cc190875a805b318c0f7402b8312) (ReplayFast.packedGroup 6 0xfc168805509d2073401485e10352060465f80ab1856327c18d83d5015a052c3c5861b187205446d1834b102609a451340ab835200a4055418381ce10c4085403f807e01540c0cc6d1c2100fe02a803f0352004201fc0550022115c01f810682ef078413181f2807f00a402a84e908ae0734067804101ce074c4c18be30046060c11b831b1b4618ac0bb40118036039c24b8c2b193e00fc19b83e5002105de56184d5082e09543ac85bb02e209044b9843b12c50156002805482eb0d4c1d6842a82870784727405580aa046e30681e51d6a3254621805c81572f8c0c1809398ee054202ac05519ba01541e68055048601541e1801b038206cc02a8093011f123c0f6405580aa026c055805501c2015403280ab089a0ef471f8d63011e05ea070c44d077a38fc0fa80b188e202c2047c1e10c1e070404740b1816234ea055c0550c1e006c0d981c1089a38fc6b1808f9b2a00da032c305088a03840b4810880ab01541e2802900aa097408d853b0fca1e143a88cbf02a601940fa81a900f615741e0877d0202033c079407b882e29b43e18a7e80ab0194171811b0a7632fc014861b0f0a1e2c3a8868900f601c40a1855700aa06a42378c89157901ee65f802902a601ec055818c80cb019408d8029078a21640bb855d011d019608d853b197e00a430d87850ea217140c080650a7600a430d87850b8a06040c4411b8236056e4bb8174823705ac00d81b3038207b43288655023609741e8820f0471046e0b5801b0352046c0ad404b8096186a0c1c07b095d054e31e86390c6a063a04dce3f02fe060c307809b0bba0bd472a4143955a2a0c0258a92803b178453f814314ee135413e801d0ef210342078152803b1d743d2801c831f14ec030418d997e00a429d892703171f0c49241458c5e24fa0a1ca7f028a29da074c2cb095e0a1407240ab997e00a429d861b0f0a17143da81430156387c14180e8828729fc5438143150505ee71f817b052a02c40f5418190b2155c0c0893483132164371853b0c361e142e282cb0c621b6c1428a15143210245094181908a2a4c3fb8a8280cb105c38e8065095d024e00288a70052024c02280e8812712fc37880ab012505ee30780051ac63ad43604177914e006c0d48cbf0a76131c257417585c630ac22b8c9f066e0c942eb85db07ca0eec62181e1034e07ac23a814e815b13a412381d709aa155c056416b8ada1254197845700c601f406e80db0bae176c1598c4303c207ac1168c3482b7006c0d48be3005203a463b855d095e0546548843b1555046e39c811b0e3a051404940538636014a0a7c45701ce31720a6ca7908f629ea0a4c11717f209520a1c5e70f161a2460c407380e615f20a0cd530a3a34ba09bc49508ae0ca207acab1150e03d42048a9680bf12946d5401b800e006c535800500bd04ae0f08c9280bf001c00d8905107e141455a80150bbe01745598a9b018e2aea00dc01b05a20054156805e825310ec087c4a517c102ae2fa80aa812724a416d883880bf1b8c00dc015012631a44538093002a006c634835d019e00a402f80f394ca29d43398a6280bf024c00a801b18d20ab416f8029000e0dd46f18dc108560d5c61c8afb11ca017a049c0510126005400d805d197e03cc014883514d224945328a6d087618fc3c285c50fee298c22b810f14e2155c165862f14cd043e0fa825d1a5606b4458409381e6006c00a8e3f1ac600bc04980cf00ba00a45318a6914da299c21e85f3026d03ce00d8015005201741e680e98bbe29d45368a710c56155c2bd850281b320d4531892514ca0d6c0698518811f20d4531892514ca03a453a407384fa095200dc01b17c6001400d8073011e0364558843b152d036600a8073011e157406c8a470052007c54b40d9802a00a42ae801b011e2a2c2fa8ad30595023e00a801b1c7e358c017808f0127370c1828dfd01d60d3c23883930049023e00d80730c2638cc00a801b1c7e05cc2ae802901b212bc53d8927035a03e44598175150501ce00d855d002a00a4315808f0126005402e855d0bbe18ac08b817d024a00540148073003e2a3c20b8121035a2a4c0ba88b480e7006c2ae8015005204fc2ef862b024a1e943ae85f115162aa40398aaa812724b400f8928811f005468a801b002a1574014813f1d9a177c31581170e5605f4092876f086a0edc094808f01e605d40a1401b80a20054087801b0052212402e8c6912720f345618acd1592024c3b787468037043c00a80290bbe006c02e8045800a15740148cbf008a249c53f84d5079a2a0c1ad8a790c5e095413e844e808b15742ef80d9087224a441c8045151d006e5238449150e006c1db8ac2821f0014028801500ba0054014812b0aba05041e6862b0bbe04943d2813f086a17c40878a8f157e2af465c8a9c828300a405e412b802a017400a80290aba229c0a088a7005204fc21a812b1c7e06c425c410f8c56045c0be811d091e135427e8417063601f41ea810f04fa202448f892b022624a205ec0bd087d050631585df0aba04943b783cd0282050e53f8c1915050506315855d0bbe045c395801b06a904ae1a48e011c7d023e31585df011e22cc00d88bc811f18ac2ae85df022e36dc09481ad011e2fdc12a4129924e006c498408f8c56034c0478a7e824f37a44944123824a04863b78c18822306b425740f98bbe))) (q (q (ReplayFast.packedGroup 6 0x2ed42af81ad0c56178408c814b00ce002e1e2800a808b00040128031000a0fd40458079011a01cc022893680e70fd419083c5000229ca022c00500e6135464885e1008a18ac5ba890b086e06b403540458bc2046408b814b0e560114122408d8002009401883f5011601e42f084e900ba06a40ff8c3b0232052c033807b8642323a033c5e108d6019c035407987ea311a039c48311fa157c03c4031800a00040188073006a3834029876080e700040188073000a38345fa8aaf02362b04567876d094a2a52039ce0d159500c67068030809306b412a4031806200142748049006f00d471f844d00a600bc05880371286038201bc03500a6358c2268e3f0c1e07d40e081b1006d0126012808d000a00040478557012601244b88ba716b614c41eb85ff188e30ec26a80728093023c00080491876001400089370906155c2f0812d02be1354298825500020a1403d40938aae00042f08b2b16262ce46238b4700eb17fc2bd8074808b06b41428044811f0004565408d8062046c708824f0d21022e0008a8481030f5c2ff857680bf2abc542863d0102017c33b896081030a0c03dc409152901e62f08cb500fe01ae07885b70b72152c1224031804a0004706808b006100fe315857b01f900c60008e0d0062046c0128005007e1d845658ac1155e026c035403f9c1a0094018811b007e0004677804918761cba024c001158100fe0008e0d009233bc0028079007e128c71f8175010d01e63158bda80eb1294026406b952a2a147538a7280bf25c436e8956807f178408c811702961cac02f84df007d017e4c2877f168500c60008e0d004a022c01840458812238a018c025030200040028e0d17ea33bc274807b0bc2011401880351ac638fc02980cf005e30ec0588def011900c6677803100fe128c397862b16ea2ed421b8b46808b10d42268031806218ac0358b74806333bc2f080450232045c018814b0e56319c298803f96721dfc4be403199de178409680f102c62d1c5958add00be2c4a012c025079a0094018801101d602b4047401188a6123c6b2808107c60cdc00882188063009401880eb011e078463681f28063114c2478081079e0cdc0bb8030804b01e401f8cc301d605ac012825d07a2050c03a81ed041e36ca012c079007e05ac22b8c7b0002330c07580db004a00143b0811b17ca01242f08c3b023a1cdc6bb8249158e024c3214025806a370c1a78024812705b404c8ccf012502b60d9817881270dbc5cd403f8126115c031832f0552037401f82368157057409c409995be2bac51688571b4e2b8a049cc1d000201e46618093006a0774607409389d201ec6618c3b0bc205b45f28005130604746bb803f08ae04240b984c51d8100fe06d80eb007d01162f0804509fa23f203dc1cd07ea080a03ccc9f00221f5419b8c2a80db09345ec40458bc2011427e897c80cb07944f34055835a01462f08148808b157c4804001800a000466e8055008a000402880230052216471f8d63089a00bc067817b03ca02c41e282a11306184c03281d91c6613543158def04a901964c18065027e0394013884880cb04cc4938111116501865a4814c80a7183c6b1844d01ae038c0128501069e10ba028c055034213a40008023005200d402289830036229c0d481d3095e10d473140458136000201ac2750255008e01480bd00c900060028000803b033c33f879e80030074000805500520a7402283c3197e14ec30d87850ea2171439a8023126224b43db8929111a1ecc15d892709aa10242af86f900a2064c01a831f035603ec05d80c31255008e65f853b0c361e142e285e1004618cc2af88b3117222f445a840909aa0f5c13f87788047186c3c287510046105c0c9819114fe2aa42db83b08047008c0d68cea80a31d44296836d06f5011602a81e500ba06a400e800100a214ec01487e50f0635dc37f8c8915922aac0228a9080a338441e486a8808b03041738294803b000422b833d0c4600460f086c28003001402a81a100020044014801d1306006c45381a9095e185c020804501b101061e686a91c2100760148001002201540c2804108ba042c2bc80e3007e32fc0c2845d0216033c1e68051096a02641f480f30c56007421c83210b0e2a3a028ccbf03421f943c2875100f6008c4938a4f124901060008cf0807f18340f286a11c2202d4293401180aa00a40088dc90dfe14ec0d0801b1096186c0d484af00f21e12008c03f035201540d0853b0052004472084ae802300a401f81a900aa18f4008403f80ba32fc02a81a10a7600a40a9861b0f0a1d4403d8023007e062c099403f8052054c29d805503420184320862f028a0c844a74023850206b407488b28023068429d801107be12ba008c1a10a7601b452185f102a500060028001079a000402a86e71306068401481810022033c011403d8e4624ca011c01b0352260c0d085e100a230e408b82551b6e16fc26a82411261004600d81a90d4601440294001800a17ac02a802909d200fc22b80ab0022000401e81070082074c0118195046e07cc1ff8200807b01540d481a100523844720803d029e2f8c04984ae802302ac02a80108157115c02a84e90caa02ac10d81d3032a0b9422b80e7193e042c70082ae8157195400d8c2b066e05e40f6403f807e195402a80ab003630ac19b81ed08ae07840c181ea8157) (ReplayFast.packedGroup 6 0x2292037c9330afe2622014c02913f501b60f181f080d700044d740678c2601960008e90802b00544d7403d8aaa07f4135803c80bf0f74646405d8bfa0ba433c4059800220c2009c0130e81014e00086ec809712943d18a2a809300040938a94808f019c3588816807b0ba4102403b8822107468f40379a66104c686403580020052014c1ad000a246a001c2f30005009e22c8c7f18c9004e10b80588023125c70d4001800a0002003c56b09c206ec041400180020f34003809b0021001e009800104ba004401a844d1ac607d401d8ebd03821b0441583d1007900060088cdd0026009c0038027005200440008035006e358c71f8053156e2a9c3898a6b007605cc53e843d01f100de01b8010804f004c00880270ad6070c408844d04b607d401e8d348077370c1a78c0e804f000455c844b002300441e68027002600ec003c1c3000d00ee009800100762a9c241848714fa056c41f403b804e00045468029154e04a455d4027804e00441868012804f00441fa80728023004c00881c3004e001e6928006804f004c01380ff002200ec22e8e990cd61c3469e831b048630ec13b8761020e045c06780b8804f004c00886710386383401d8e990cd6001c18d8dd51a362b2c54a82e71a7a33bc0138ace807b0424083816701ae061a018c0490f1e2482013c70d0c5632dc7468027099e1e942e2805e804f17ec060870907962e8a008c00100222aea00ecbbf01921662008c001002600c40088a7d151a2adc013811b1566007453584390ab211a2008c031091e000407f8013004e056c00880eb03da06cc00d8ab8806338340008a8d154e2ae454d80290da9009e1e180130236000401382e300e225dc5468ab3154e17fc03a80290a76012c53e40278026046c7068001008e05ac5468ab30bfe2ae4014883f0a7629f41eb84bd01a624ba009c2cf0025008e19a834c803f2f3c5ed8b971606031c5ea401d800202a455c40138002004c00e801f01162a9a00fc03100260004553803b14f614ec5458bfb003a018401487e50f0a17142b188110bea387c63880cf02b204040b280970d22308a00ec01d00f6007401d806100620074009803b00ba00a429d8bfb00f201ac04b401d802600045534013803e008c2b18beb0026007c0118563006200a400e8a9716aa204401d843b150e290c3f283d70f0a171439a80f518e233d4552810d03f50076018801f00462d5403280cd00c200a4066853b1c8204fc013807f0be2129400e8672804f043c53b40238046007c01880291c1a01bc03688c518662b342ad8035089a358c0298ac9007a033c424862d150e38cc013406f88f2386c04d885880db00c42f8862b0046007c014805d00d6390409f83b1086a00f4541808f14fd00f61f08e1b06e60c0c32885d900de2042011c01f006200a402e8023007a2b0c4b18987087602343f2403d804600c400f805d0052024c2438483090a020401e8c0d129a203c036893c812718ac018801f00d6017465f8029007614ec11e40238062007c02e8cbf0052008c4628a9718662b342ad843b0076290c04b40238062007c02e8093090600ec2cf802314ed024e3158031003e017465f8029007614ec049806b0595024e29d87e50f0635dc09982830ce614f2047c5df024502363c2876301dd0206198833507bd008e21d8029094a1a7c2bd803b0845007e018801f004600d422680531286038400d4023800200a455d8a8d087612943f2878d02c6130424283c514d5007e01880290002034455d8ab70c5617c445d855b076206040118abb01a2020400f8487090a04ec41f897714d5007e00f855b093e2d7c21d8be0803f18ac2ef8125003e2d7c0908b5c810323cc47b88e10dbe23ba018c0311c1a2aba018c081006201d4045c56317d6004e40883d1002600844158e3f00a61342040ce0d126e00c42f28e0d00ea158c5aa8bf50076019461d88c30116311c0408b75168e1ab421b87c0811715545634081987604943d28ac1152a1294051403180623834039807b9c7e00d46b18053086207d40e4850103620c4a018ce0d126e01d402e80750bca00ec7068bf5006101b606f8c1080bb183402e8c9503ca3ad42e84031849201b424180311686236c5898b3914722cfc5158ded0f0101b61248c031876049408c807b0f4a055465b804d1456097c0368b7111c61e0451e403b88ae033401d8dd3192a041426e81b702ad01ee5ec8ce100f62f4a03fca910aaa22d203dc4d905d901e62fa85f316ad008e000802314f901d6706807380022ae2035cc6f1809019e358880480930b4c49b40418a7211ba018cbb509062d1a012c5e10aae01d2005cc6303e5000600583cd000200c400580ff15822b2c0128a85159e161c1908040806300c400540458abe0122020c3c314e500c608d804080170094002800100620fd40058bf50ec22a14557825d023607d404d8ac1035213540338321078a01144a440678c7614ac02f404589aa18f431b827b14e62a5419084370101002e01280050016183c01a8d631c7e1134029802f016207d4266899502d212da005c03107ea0094000804504ba046c0fa81a9188e2a140338bb500162e9c26a862b012215741e28aea80cf01ec12e8c4703ea06a4033855d191d019e2f0806b086e01fc5ba84d50c560242022c03107ea00940028001011601e4022897111d6)) (q (ReplayFast.packedGroup 6 0x3c00880a3012e0c3400d855d00fd004600280730002003c1e28e8e801f153c0144009800a01ca001c01900020f8400380030882002401a800f00460cd400883731b3a151c60a8047011e033c26981a9015a028c052804d005500d64b38019015a00146df808b0012000400c8003000a02a401280070156006c2f080730c5604746bb83cd182e00b42508aef005100ae014806d0056012c038806f0079002600180070032013c02f80cf001210fc3d0831b003600d405680050152016402a86e7004900d60048db106ae182c24784e503d9002622083e10a5e017c22080351c36374c3288e51001100d60028019000602a43cc801b015a017c0678007009e110400083e100ea016418d808f022e36dc01a8067010225d40244035809e02b400d80a900b21e6408c868900b600d42cd857b00ca011402540758032006c056805f019e000c003804f00b201546df802480b318ac2dd806500b2024c025405f8032000c003804f08820f841b983711942006c18d8025005a18bc002804712ce02b402ac4d501221cbc0334041812a017c0414035811201f401a808505b200040208267012901362f2804d0335014604f8051093a015201fc47b08fe01ea01ec2d5007900ee1b784a700e9009604e8007004a122c01c4037807e00ec01b84628077144c01d403f807e118c2098d60806f00dc20985151abd01361348267009900d604281ad0111007e01a801e80df00d403740ad806a2b02018c0350061011e01a8046813b00d404e4033806a00ca027c035009d02ae01a8202815300d45fa40a5806a30ea051c035185d027e01a8bf2813700d45114099806a2aba04bc0351595025601a89be811300d44684085806a2522041c03515bd01fe01a8a7280fb00d4581407b806a2baa039c035126d01c601a892080db00d448d4069806a230a032c0351215018e01a8ace80b300d45ed4055806a2dd2028c0351769013601a8998809700d44c44049806a282a01cc035108d00ae01a8894805300d4563401b800a006a013c029015200a4545802b00c2121c0138838805700a40248001134200a40258a970bfa00ac5498a8b000a24a42f285310af62a3464384610b9600e46ea88cd116a0b64610804c80972a2c0258a8f00562a4c54b84b3184215ec2c68d6a80973024014404998122a3a015c6d1005300140244007800e115463f8624800f0f0c4bb802d00020cbc24a82a908ae018c076807d019e0f54003854d0ad215b401a8be713061e64317812d023a04c408b81610df605c40158059009600a4120826700e100a601481ad09de3234471404b80a2015402580290c06238a02cc92d102e24846d389608097045c0be811d00a20154014890304ce01ea015cbbf12f221f452587b911e9001e01a806301da24dc22b83c506f21254197845700fa001c03180ed12ee17941e18be701d602ac1b3898307aa00b4154802b00e611b424e8068800f018c0768001055200d449b8ca7006a288c01689770786018c0768137065e001c01a801b17ce1b8c24a845700fa0f5406e80db0c5e09a41e28c4300ca01b42278ac0805b02142258085005a032c5528a89004a01fc0308a99086e012c04286d115422a942ba8a9e805b2a940428083153600b422d8a9d07f60f3424d876d154100b60028001153624ac042802d010a11845448aa5153217ec4d185e10c56020c0538027153a00941ad806100b1020e041807f800a02a403f4083810a1b4454c8a9f1076121c042808301121794550801d0f4a2a9409e844b15110226002892a810b001403f4083800a04d2033c06718cd016e298805a80b313541338115010a113c0af8287081100fe20887728027004c5478095025e0502012c001133e020c5418005124e01645438c09089602a42308a7f14ee018453d80570b9600fc53e84070502009201fc0a914f6112c53b80051d8a020c54180391baa298c05f8133007d020e368806a80130cb460784e101120024052406b800a0162034c2790091014e01a806a80730cc470285cb00ad00b63688aa0803f252440b8069112900762a7876a8037014c041897880331104603400383ba000c36580190ca2006c2d380db1886197200dc01b06a6000c21f82a904ba124a00dcd790007026c19283e11c76000c076896480070aa46df84411872026c00d83350636000400c83e10dc600745f1852f0006181c04f879915820264397801f0ace02ba001c44107c214bc6df82a9003a2f8c37180a31872026c00d8335063638ec00180190bd610b40d1849b007215343248567016e1e64560811d1aee025c00f401d9b7e1104051809b00060f842f5852f003a1774216819f096200b200ec6e30552006c19a831b000217bc303809d013e1e645a883cd0492007466c822281470c941b4809b07c238ec6df82a90032194406a409b80060c941f084410bd6026c0cc8c0f020d026e6df84410136036c61f811f02ca040a04dc325188502664fd8b9f170a2f1c02e8a4a80070aa400086450d960e0400140978e5e073a049c1ad0081023e23c807d00c1016e29b8ac0803b30e435a879900362b0404e8761003e016c08e81470039011626a8044811b0ba4625408b80023a2a041c0010ddd0206033898480ff0004759407b8aa20d8a03cc62f022501d620f850a80e7000469c40719d0200044cc40298052) (q (ReplayFast.packedGroup 4 0x64001800f06ca002415b810700261b5c0214009802a006400187d70002006c1b284b3016600141de83970b1a00240bf8107002637847134009801219243268585001607a40ce401b803231b40fa8005001e398c0e9819503e5003e00a800f0032000c2e58dd518da0c3a009c2f300261c1405080370cc90006603800080330a6c000401598f60002008c4610001003e02b8000801336640004003814e000600080110eaa0022000c00500120004003807e800301cc03480090006009c00883850ac2018c007816f000200b2007c029012e00240018027001e018a000c3cd007e02a43178015023a1cdc6bb81170012000c1e68051007e1b3c000824a802b00240018011079a014425985e5010a012c00f8015184e162c5f440158012000c1e68051015a2f7c01440018c5e002400180290a1614fc00080408023005400486e70012000c01380630132004403f84850136006c2ae85e1000a00c40628052802b006c008807f0aba00b400d85e10012000c013803900c601e404d4011800e0026008809700d6026c014800900c615d42f18025006600743d2808d00a500260008008801f00ec016400980ee00440048097002a018c12182790062179400780610bfa33642ba802880230f34029800f000a1c3403180310136026402e802c801f) (ReplayFast.packedGroup 1 0x4408487d7003200041bb8007005e021a000c01900061f5c000801b000a0024006835f075608dc0438021002e0b1407b8106801300043eb84b3002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31681 : (runProg 6 (evenMask 217) (s31681,get4 s31681 0) p31681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h75 h76 h84 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31681 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4933 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5501,Z1046,Z1046⟩,⟨Z2183,(R Z5984 u68 68),Z2183,Z2183⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z305 7),Z5049,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1299 28),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2358 62),Z6328,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3325⟩,⟨⟨(R (R u76 (R (R Z593 u68 68) u75 75) 76) u92 92),(R Z5307 u117 117),(R (R u76 (R (R Z593 u68 68) u75 75) 76) u92 92),(R (R u76 (R (R Z593 u68 68) u75 75) 76) u92 92)⟩,⟨(R u1 Z1672 1),(R (R Z5749 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,Z7001,Z2586,Z2586⟩,Z3594⟩,⟨⟨(R u76 Z791 76),(R Z5412 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5822 u109 109) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2837,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4958 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1087,Z1087⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u7 Z336 7),(R Z5218 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2404,Z6428,Z2404,Z2404⟩,Z3382⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5338 u93 93),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1729,(R (R Z5767 u109 109) u127 127),Z1729,Z1729⟩,⟨Z2635,(R Z7289 u75 75),Z2635,Z2635⟩,Z3672⟩,⟨⟨(R u65 Z853 65),(R (R Z5434 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5842 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2904 u40 40) u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4986 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2270 100),(R Z6172 u75 75),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z404 1),(R (R Z5244 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1455,(R (R Z5645 u32 32) u96 96),Z1455,Z1455⟩,⟨(R (R Z2475 u40 40) u64 64),Z6512,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3456⟩,⟨⟨Z683,Z5366,Z683,Z683⟩,⟨Z1758,(R (R Z5785 u117 117) u127 127),Z1758,Z1758⟩,⟨Z2735,Z7653,Z2735,Z2735⟩,Z3741⟩,⟨⟨(R u84 Z902 84),(R Z5463 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5859 u117 117) u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u57 Z2947 57),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5018,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1227 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6248,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3232 u64 64)⟩,⟨⟨Z476,Z5279,Z476,Z476⟩,⟨(R u126 Z1545 126),(R Z5725 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),Z6644,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z5388,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5806 u127 127),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u62 Z2792 62),Z7829,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3801⟩,⟨⟨(R u84 Z945 84),(R Z5481 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2112 121),(R Z5886 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4939 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5505 u117 117) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2188,(R Z6008 u68 68),Z2188,Z2188⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z315 7),(R Z5056 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1313,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1313,Z1313⟩,⟨(R u62 Z2365 62),Z6356,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3335⟩,⟨⟨(R (R u76 (R (R Z597 u68 68) u75 75) 76) u92 92),(R Z5311 u127 127),(R (R u76 (R (R Z597 u68 68) u75 75) 76) u92 92),(R (R u76 (R (R Z597 u68 68) u75 75) 76) u92 92)⟩,⟨(R u65 Z1689 65),(R Z5753 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z7031,Z2611,Z2611⟩,Z3610⟩,⟨⟨Z811,(R Z5417 u127 127),Z811,Z811⟩,⟨Z1949,(R (R Z5828 u109 109) u117 117),Z1949,Z1949⟩,Z2857,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4962 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R Z5535 u93 93),Z1102,Z1102⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,Z3124⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5633 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2415,Z6452,Z2415,Z2415⟩,Z3388⟩,⟨⟨Z654,(R (R Z5343 u32 32) u96 96),Z654,Z654⟩,⟨Z1743,Z5771,Z1743,Z1743⟩,⟨(R Z2662 u116 116),Z7538,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3708⟩,⟨⟨Z864,(R (R Z5438 u32 32) u96 96),Z864,Z864⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5846 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u104 Z2924 104),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5574 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2275 76),(R Z6188 u75 75),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z422 65),Z5261,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1464,Z1464⟩,⟨(R u104 Z2485 104),Z6572,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3471⟩,⟨⟨Z701,Z5371,Z701,Z701⟩,⟨(R Z1788 u36 36),(R Z5790 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2743,Z7773,Z2743,Z2743⟩,Z3760⟩,⟨⟨(R u84 Z906 84),Z5468,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2070 104),(R Z5863 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z2954 121),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨Z267,Z5027,Z267,Z267⟩,⟨(R u57 Z1242 57),(R (R Z5601 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2306,Z6268,Z2306,Z2306⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z480 76),(R Z5294 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,(R Z5734 u117 117),Z1566,Z1566⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R Z5394 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1873,(R Z5810 u127 127),Z1873,Z1873⟩,⟨(R u126 Z2815 126),(R Z7851 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3823⟩,⟨⟨(R u84 Z997 84),(R (R Z5487 u109 109) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2125 121),Z5906,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2996 121) 126),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4944 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1076,Z1076⟩,⟨Z2194,(R Z6036 u75 75),Z2194,Z2194⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5204 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1331,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1331,Z1331⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3353⟩,⟨⟨Z606,Z5318,Z606,Z606⟩,⟨(R u65 Z1698 65),Z5758,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2616,(R Z7258 u75 75),Z2616,Z2616⟩,Z3644⟩,⟨⟨(R u1 Z828 1),(R Z5424 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1954 104),(R (R Z5832 u109 109) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z2876 u87 87) u127 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u93 93) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5543 u93 93) u109 109),Z1114,Z1114⟩,⟨(R Z2240 u75 75),Z6116,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5236 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5637 u32 32) u96 96) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2434,Z6468,Z2434,Z2434⟩,Z3424⟩,⟨⟨Z661,(R (R Z5347 u32 32) u96 96),Z661,Z661⟩,⟨(R u100 Z1750 100),Z5776,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,Z7604,Z2667,Z2667⟩,Z3716⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5442 u32 32) u96 96) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2939 57),Z4245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5578 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2279 100),(R Z6208 u75 75),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z447,Z5266,Z447,Z447⟩,⟨Z1500,(R Z5709 u109 109),Z1500,Z1500⟩,⟨Z2503,Z6589,Z2503,Z2503⟩,Z3491⟩,⟨⟨Z705,Z5375,Z705,Z705⟩,⟨(R u100 Z1794 100),(R Z5794 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2777 62),Z7779,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3776⟩,⟨⟨Z910,(R Z5473 u109 109),Z910,Z910⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5867 u127 127),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u121 Z2958 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z5036,Z293,Z293⟩,⟨(R u121 Z1270 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2316,Z6292,Z2316,Z2316⟩,Z3317⟩,⟨⟨Z484,(R Z5299 u117 117),Z484,Z484⟩,⟨Z1579,Z5740,Z1579,Z1579⟩,⟨Z2566,(R Z6704 u116 116),Z2566,Z2566⟩,Z3559⟩,⟨⟨(R Z754 u75 75),Z5401,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1885,Z5814,Z1885,Z1885⟩,Z2825,Z3828⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5491,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z2151,Z5950,Z2151,Z2151⟩,(R u57 Z3019 57),(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4953 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1080,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1080,Z1080⟩,⟨Z2202,Z6052,Z2202,Z2202⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z331 71),(R (R Z5209 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1339,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1339,Z1339⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3373⟩,⟨⟨Z621,Z5322,Z621,Z621⟩,⟨Z1706,(R Z5763 u109 109),Z1706,Z1706⟩,⟨Z2623,(R (R Z7276 u75 75) u116 116),Z2623,Z2623⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R Z5429 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R (R Z5836 u109 109) u127 127),Z1975,Z1975⟩,Z2885,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4982 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R Z5549 u93 93),Z1126,Z1126⟩,⟨Z2245,Z6144,Z2245,Z2245⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z5240 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1398 28),(R (R Z5641 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2452 u127 127),(R Z6488 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3441⟩,⟨⟨Z676,(R (R (R Z5351 u32 32) u96 96) u127 127),Z676,Z676⟩,⟨(R u100 Z1754 100),Z5781,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2722,(R Z7628 u116 116),Z2722,Z2722⟩,Z3735⟩,⟨⟨Z895,Z5458,Z895,Z895⟩,⟨(R u71 Z2022 71),Z5855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2943 57),Z4301⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5014,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5582 u93 93) u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u76 Z2284 76),(R Z6232 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3228⟩,⟨⟨(R u76 Z469 76),Z5274,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1518 62),(R Z5713 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R Z5381 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1803,Z5799,Z1803,Z1803⟩,⟨(R u62 Z2786 62),(R Z7794 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3783⟩,⟨⟨(R Z940 u20 20),(R Z5477 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121),(R (R (R Z4454 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5040,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1288,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1288,Z1288⟩,⟨Z2348,Z6308,Z2348,Z2348⟩,Z3321⟩,⟨⟨(R Z514 u12 12),(R Z5303 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5745,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2581,(R Z6855 u68 68),Z2581,Z2581⟩,Z3582⟩,⟨⟨(R Z780 u12 12),Z5406,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1895,(R Z5818 u109 109),Z1895,Z1895⟩,Z2829,Z3835⟩,⟨⟨Z1025,Z5496,Z1025,Z1025⟩,⟨Z2161,(R Z5968 u68 68),Z2161,Z2161⟩,(R u57 Z3029 57),(R (R Z4924 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4934,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,(R Z5502 u127 127),Z1047,Z1047⟩,⟨Z2185,(R Z5988 u68 68),Z2185,Z2185⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z306 7),(R Z5050 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1300 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2360 62),Z6340,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3326⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R Z5308 u117 117),(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R u1 Z1675 1),Z5750,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u116 116),Z7002,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3595⟩,⟨⟨(R u76 Z795 76),(R (R Z5414 u117 117) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2839,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4959,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1098,Z1098⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z337 7),Z5219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2405,Z6440,Z2405,Z2405⟩,Z3384⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z5339 u93 93) u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u100 Z1739 100),Z5768,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2658,Z7367,Z2658,Z2658⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z5843 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u104 Z2912 104),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2271,(R Z6176 u75 75),Z2271,Z2271⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z5245 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1458,Z1458⟩,⟨(R Z2477 u64 64),Z6524,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3458⟩,⟨⟨Z689,Z5368,Z689,Z689⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨Z2738,Z7657,Z2738,Z2738⟩,Z3754⟩,⟨⟨(R u84 Z903 84),Z5464,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5860,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u57 Z2948 57),(R (R (R Z4370 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5019,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5598 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2297,Z6252,Z2297,Z2297⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z477 76),Z5283,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),(R Z5730 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R Z6648 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3522⟩,⟨⟨(R u7 Z725 7),(R Z5389 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5807 u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2809 126),(R Z7830 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3803⟩,⟨⟨(R u84 Z947 84),(R Z5482 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2117 121),Z5894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4941,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5506,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2189,(R Z6020 u68 68),Z2189,Z2189⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z316 7),Z5193,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1319,(R (R Z5618 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u62 Z2367 62),Z6360,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3337⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R Z5312 u127 127),(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R u65 Z1692 65),Z5754,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),Z7142,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u40 40),(R Z5829 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z2872 u117 117) u127 127),Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4963,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5538 u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2237 u75 75),Z6100,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z5227 u93 93) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1360,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1360,Z1360⟩,⟨Z2418,Z6457,Z2418,Z2418⟩,Z3390⟩,⟨⟨Z655,(R (R (R Z5344 u32 32) u96 96) u109 109),Z655,Z655⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z7562 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3710⟩,⟨⟨Z871,(R (R (R Z5439 u32 32) u96 96) u117 117),Z871,Z871⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5847 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R Z2926 u116 116),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5575 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2276 100),(R Z6192 u75 75),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z430 65),Z5262,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R (R Z5650 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2487,Z6576,Z2487,Z2487⟩,Z3472⟩,⟨⟨Z702,(R Z5372 u127 127),Z702,Z702⟩,⟨(R Z1790 u36 36),(R Z5791 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2744,Z7775,Z2744,Z2744⟩,Z3762⟩,⟨⟨Z907,(R Z5469 u117 117),Z907,Z907⟩,⟨(R u104 Z2072 104),(R Z5864 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2955 121),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5029 u109 109),Z268,Z268⟩,⟨(R u57 Z1248 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z481 76),Z5296,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1574 u32 32),Z5736,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2561,(R Z6668 u116 116),Z2561,Z2561⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R (R Z5396 u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1874,(R Z5811 u117 117),Z1874,Z1874⟩,⟨(R u126 Z2816 126),(R Z7852 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3824⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5488,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z2136,Z5910,Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4945,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1077,Z1077⟩,⟨Z2196,Z6040,Z2196,Z2196⟩,Z3071⟩,⟨⟨(R u71 Z322 71),Z5205,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1336 u92 92),(R (R Z5622 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2390 126),Z6392,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3355⟩,⟨⟨Z609,(R Z5319 u109 109),Z609,Z609⟩,⟨(R u65 Z1700 65),Z5759,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z7261 u75 75),Z2619,Z2619⟩,Z3645⟩,⟨⟨(R u1 Z830 1),(R Z5426 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1957,(R (R Z5833 u109 109) u117 117),Z1957,Z1957⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4978 u93 93) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1123,(R Z5544 u93 93),Z1123,Z1123⟩,⟨(R Z2241 u75 75),Z6120,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5237 u32 32) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5638 u32 32) u96 96),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6472,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3425⟩,⟨⟨Z663,(R (R (R Z5348 u32 32) u96 96) u117 117),Z663,Z663⟩,⟨(R u100 Z1751 100),Z5777,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2668,Z7614,Z2668,Z2668⟩,Z3719⟩,⟨⟨(R u84 Z891 84),Z5454,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2018 71),(R Z5851 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2940 57),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5579 u93 93),Z1182,Z1182⟩,⟨(R u76 Z2281 76),(R Z6212 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3208 126)⟩,⟨⟨Z459,(R Z5267 u127 127),Z459,Z459⟩,⟨(R u62 Z1507 62),Z5710,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2507,Z6592,Z2507,Z2507⟩,Z3498⟩,⟨⟨(R u7 Z707 7),Z5377,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1796 100),(R (R Z5795 u109 109) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u62 Z2780 62),(R Z7780 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3778⟩,⟨⟨Z915,Z5474,Z915,Z915⟩,⟨(R u104 Z2080 104),(R Z5868 u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u121 Z2959 121),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5037,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1271 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2318,Z6296,Z2318,Z2318⟩,Z3318⟩,⟨⟨Z485,Z5300,Z485,Z485⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),Z5741,(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2572,Z6708,Z2572,Z2572⟩,Z3566⟩,⟨⟨Z758,(R Z5402 u127 127),Z758,Z758⟩,⟨Z1888,(R Z5815 u127 127),Z1888,Z1888⟩,Z2826,Z3829⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R Z5493 u127 127),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨Z2157,(R Z5956 u68 68),Z2157,Z2157⟩,(R u57 Z3020 57),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1081,Z1081⟩,⟨Z2206,Z6056,Z2206,Z2206⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5211,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1340 u92 92),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,Z3375⟩,⟨⟨Z623,Z5325,Z623,Z623⟩,⟨Z1712,(R (R Z5764 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2629,(R Z7277 u75 75),Z2629,Z2629⟩,Z3663⟩,⟨⟨(R u65 Z847 65),(R (R Z5430 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,(R (R Z5837 u109 109) u127 127),Z1977,Z1977⟩,(R (R Z2899 u40 40) u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z5551 u93 93) u109 109),Z1127,Z1127⟩,⟨Z2248,Z6148,Z2248,Z2248⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z5241 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6492,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3443⟩,⟨⟨Z677,Z5363,Z677,Z677⟩,⟨Z1755,(R Z5782 u127 127),Z1755,Z1755⟩,⟨Z2725,(R Z7630 u116 116),Z2725,Z2725⟩,Z3737⟩,⟨⟨Z897,Z5459,Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5856 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2944 57),Z4303⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5015,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1220 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2285 100),Z6236,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3229⟩,⟨⟨(R u76 Z470 76),Z5275,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1519 62),Z5714,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2525 57),Z6620,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R Z5382 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,Z5800,Z1805,Z1805⟩,⟨(R u62 Z2787 62),Z7795,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3784⟩,⟨⟨(R Z941 u20 20),Z5478,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2093 57),(R Z5872 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2963 121),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5043 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1289 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u62 Z2351 62),Z6316,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨(R Z515 u12 12),Z5304,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,(R Z5746 u127 127),Z1659,Z1659⟩,⟨Z2582,(R Z6866 u68 68),Z2582,Z2582⟩,Z3589⟩,⟨⟨(R Z782 u32 32),Z5409,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,(R (R Z5819 u109 109) u117 117),Z1897,Z1897⟩,Z2830,Z3837⟩,⟨⟨Z1027,Z5497,Z1027,Z1027⟩,⟨Z2162,(R Z5972 u68 68),Z2162,Z2162⟩,(R u57 Z3030 57),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R Z5503 u117 117),Z1049,Z1049⟩,⟨Z2186,(R Z5996 u68 68),Z2186,Z2186⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z309 7),(R Z5052 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1302 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2362 62),Z6348,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3327⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R Z5309 u117 117) u127 127),(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R u1 Z1677 1),(R Z5751 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2608 u116 116),Z7006,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3596⟩,⟨⟨(R u76 Z797 76),Z5415,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,(R Z5826 u109 109),Z1924,Z1924⟩,Z2840,Z3859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1100,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1100,Z1100⟩,⟨Z2213,Z6080,Z2213,Z2213⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z339 7),Z5220,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1349 28),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2407,(R Z6444 u116 116),Z2407,Z2407⟩,Z3385⟩,⟨⟨Z652,(R (R Z5341 u32 32) u96 96),Z652,Z652⟩,⟨(R u100 Z1740 100),Z5769,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2660 u116 116),Z7392,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3677⟩,⟨⟨(R u65 Z856 65),(R (R Z5436 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z5844,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u104 Z2914 104),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4988 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2272 76),(R Z6180 u75 75),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1459,Z1459⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6528 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3469⟩,⟨⟨Z699,(R Z5369 u117 117),Z699,Z699⟩,⟨Z1765,(R Z5787 u127 127),Z1765,Z1765⟩,⟨Z2740,Z7659,Z2740,Z2740⟩,Z3756⟩,⟨⟨(R u84 Z904 84),Z5466,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5861 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u121 Z2950 121),(R (R (R Z4371 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5025 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z5599 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2299,Z6260,Z2299,Z2299⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z478 76),(R Z5284 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5732,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2548 121),Z6652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R Z5390 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5808,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u126 Z2812 126),Z7831,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3805⟩,⟨⟨(R u84 Z952 84),(R Z5483 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2119 121),Z5898,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2972 57) 62),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4942,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5507 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2190,(R (R Z6024 u68 68) u116 116),Z2190,Z2190⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5195 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1320,(R (R Z5619 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u62 Z2368 62),Z6368,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3351⟩,⟨⟨Z599,(R (R Z5314 u32 32) u96 96),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5755,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7220 u75 75),Z2613,Z2613⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R Z5422 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1951 104),(R Z5830 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4965 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5540 u93 93),Z1105,Z1105⟩,⟨(R Z2238 u75 75),(R Z6104 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z363 71),(R Z5232 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5635 u32 32) u96 96),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2425,Z6460,Z2425,Z2425⟩,Z3413⟩,⟨⟨Z656,(R (R Z5345 u32 32) u96 96),Z656,Z656⟩,⟨Z1746,(R Z5773 u127 127),Z1746,Z1746⟩,⟨(R Z2664 u116 116),Z7598,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3713⟩,⟨⟨Z882,(R (R Z5440 u32 32) u96 96),Z882,Z882⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5848 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z2933 57),(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5004 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6200 u75 75),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z436 u75 75),(R Z5264 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1470,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1470,Z1470⟩,⟨(R u104 Z2489 104),Z6580,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3488⟩,⟨⟨Z703,Z5373,Z703,Z703⟩,⟨Z1791,(R (R Z5792 u109 109) u117 117),Z1791,Z1791⟩,⟨Z2772,Z7776,Z2772,Z2772⟩,Z3763⟩,⟨⟨Z908,Z5470,Z908,Z908⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5865 u117 117) u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u121 Z2956 121),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z5030 u109 109),Z269,Z269⟩,⟨Z1256,(R (R Z5603 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2310,Z6284,Z2310,Z2310⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z482 76),(R Z5297 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1577 u32 32),Z5738,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2563,Z6672,Z2563,Z2563⟩,Z3547⟩,⟨⟨(R u71 Z746 71),Z5398,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,(R Z5812 u117 117),Z1876,Z1876⟩,(R u126 Z2818 126),Z3826⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5489,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2138,Z5918,Z2138,Z2138⟩,(R u126 (R u121 Z2998 121) 126),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4949,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1078,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1078,Z1078⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z327 71),Z5206,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1337 u92 92),(R (R Z5623 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3357⟩,⟨⟨Z618,Z5320,Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5761 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z7262 u75 75),Z2620,Z2620⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R Z5427 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1959,Z1959⟩,Z2878,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4980 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R Z5545 u93 93),Z1124,Z1124⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,(R u62 Z3182 62)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5238 u32 32) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6480,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3427⟩,⟨⟨Z666,(R (R Z5349 u32 32) u96 96),Z666,Z666⟩,⟨(R u100 Z1752 100),(R Z5779 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2671,Z7615,Z2671,Z2671⟩,Z3722⟩,⟨⟨(R u84 Z892 84),(R Z5456 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2019 71),(R Z5852 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2941 57),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5009,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5580 u93 93) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2282 100),(R Z6224 u75 75),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z461 u12 12),Z5271,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1509 62),Z5711,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),(R Z6596 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩,⟨⟨(R u7 Z710 7),Z5379,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2781 62),Z7781,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3780⟩,⟨⟨Z917,Z5475,Z917,Z917⟩,⟨Z2083,(R Z5869 u117 117),Z2083,Z2083⟩,(R u121 Z2960 121),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5038 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1276 121),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z6300,Z2319,Z2319⟩,Z3319⟩,⟨⟨Z486,Z5301,Z486,Z486⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z5743 u117 117),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2576,(R Z6712 u116 116),Z2576,Z2576⟩,Z3568⟩,⟨⟨Z773,(R Z5404 u117 117),Z773,Z773⟩,⟨Z1893,(R Z5816 u127 127),Z1893,Z1893⟩,Z2827,Z3830⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5494,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨Z2159,(R Z5960 u68 68),Z2159,Z2159⟩,(R u57 Z3021 57),(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1082,Z1082⟩,⟨Z2207,Z6060,Z2207,Z2207⟩,Z3103⟩,⟨⟨Z334,Z5216,Z334,Z334⟩,⟨Z1341,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1341,Z1341⟩,⟨Z2402,Z6420,Z2402,Z2402⟩,Z3376⟩,⟨⟨Z625,(R Z5326 u127 127),Z625,Z625⟩,⟨Z1717,(R Z5765 u109 109),Z1717,Z1717⟩,⟨Z2632,(R Z7287 u75 75),Z2632,Z2632⟩,Z3665⟩,⟨⟨(R u65 Z849 65),(R (R Z5432 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2900 u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4984 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5557 u93 93),Z1128,Z1128⟩,⟨Z2254,Z6160,Z2254,Z2254⟩,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z395 1),(R (R Z5242 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1449,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1449,Z1449⟩,⟨Z2454,Z6500,Z2454,Z2454⟩,Z3445⟩,⟨⟨Z679,Z5364,Z679,Z679⟩,⟨Z1756,(R Z5783 u117 117),Z1756,Z1756⟩,⟨Z2729,Z7631,Z2729,Z2729⟩,Z3738⟩,⟨⟨Z899,Z5461,Z899,Z899⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5857 u117 117),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u57 Z2945 57),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5016,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1221 84),(R Z5584 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6240,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3230⟩,⟨⟨Z472,(R Z5276 u127 127),Z472,Z472⟩,⟨(R u62 Z1520 62),Z5715,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),Z6628,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩,⟨⟨(R u7 Z720 7),Z5383,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z5802,Z1817,Z1817⟩,⟨(R u62 Z2789 62),(R Z7796 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3786⟩,⟨⟨(R Z942 u20 20),Z5479,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5874 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2964 121),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5045,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z1290 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2354 62),Z6320,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3323⟩,⟨⟨(R Z518 u12 12),Z5305,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5747 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,(R Z6878 u68 68),Z2584,Z2584⟩,Z3591⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5410,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5820 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2833,Z3839⟩,⟨⟨Z1032,(R Z5499 u117 117),Z1032,Z1032⟩,⟨Z2171,(R Z5976 u68 68),Z2171,Z2171⟩,(R u57 Z3031 57),(R Z4929 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4937,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5504 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2187,(R Z6004 u68 68),Z2187,Z2187⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z310 7),(R Z5055 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1305,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1305,Z1305⟩,⟨(R u62 Z2364 62),Z6352,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3328⟩,⟨⟨(R (R u76 (R (R Z596 u68 68) u75 75) 76) u92 92),Z5310,(R (R u76 (R (R Z596 u68 68) u75 75) 76) u92 92),(R (R u76 (R (R Z596 u68 68) u75 75) 76) u92 92)⟩,⟨(R u1 Z1678 1),(R Z5752 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2610 u116 116),Z7008,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3609⟩,⟨⟨(R Z808 u96 96),(R Z5416 u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1948 u40 40),(R (R Z5827 u109 109) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2850,Z3860⟩⟩,⟨⟨⟨Z35,Z4961,Z35,Z35⟩,⟨Z1101,(R (R Z5534 u93 93) u109 109),Z1101,Z1101⟩,⟨Z2220,Z6089,Z2220,Z2220⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z340 7),(R Z5221 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,(R (R Z5632 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2413,Z6448,Z2413,Z2413⟩,Z3386⟩,⟨⟨Z653,(R (R Z5342 u32 32) u96 96),Z653,Z653⟩,⟨(R u100 Z1741 100),(R Z5770 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2661 u116 116),Z7531,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3707⟩,⟨⟨Z859,(R (R Z5437 u32 32) u96 96),Z859,Z859⟩,⟨(R u7 Z1997 7),Z5845,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u104 Z2920 104),Z3883⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4989 u32 32) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1141 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2273 100),(R Z6184 u75 75),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z421 65),Z5258,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1461,Z1461⟩,⟨(R (R Z2480 u40 40) u64 64),Z6532,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3470⟩,⟨⟨Z700,Z5370,Z700,Z700⟩,⟨(R Z1787 u36 36),(R Z5788 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2741,Z7686,Z2741,Z2741⟩,Z3759⟩,⟨⟨(R u84 Z905 84),Z5467,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5862 u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u121 Z2953 121),(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨Z247,Z5026,Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z6264,Z2304,Z2304⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z479 76),(R (R Z5288 u109 109) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6660,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3530⟩,⟨⟨(R u71 Z739 71),(R Z5392 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R Z7842 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3806⟩,⟨⟨(R Z969 u87 87),(R (R Z5484 u109 109) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2123 121),Z5902,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2992 121) 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4943,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5508 u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2191,(R Z6028 u68 68),Z2191,Z2191⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z319 71),Z5197,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1322,(R (R Z5620 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3352⟩,⟨⟨Z605,Z5316,Z605,Z605⟩,⟨(R u65 Z1695 65),Z5756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2614,(R (R Z7225 u75 75) u116 116),Z2614,Z2614⟩,Z3642⟩,⟨⟨(R u1 Z823 1),(R (R Z5423 u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1953 104),(R (R Z5831 u109 109) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R (R Z5541 u93 93) u127 127),Z1108,Z1108⟩,⟨(R Z2239 u75 75),Z6112,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5234 u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1389 u92 92),(R (R Z5636 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2427,Z6464,Z2427,Z2427⟩,Z3422⟩,⟨⟨Z657,(R (R Z5346 u32 32) u96 96),Z657,Z657⟩,⟨(R u100 Z1749 100),(R Z5775 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2665,(R Z7603 u116 116),Z2665,Z2665⟩,Z3715⟩,⟨⟨(R Z885 u20 20),(R (R Z5441 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5849 u117 117) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z2938 57),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5005,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2278 76),(R Z6204 u75 75),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3206 126)⟩,⟨⟨Z440,Z5265,Z440,Z440⟩,⟨Z1472,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1472,Z1472⟩,⟨(R u104 Z2498 104),Z6588,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3489⟩,⟨⟨Z704,(R Z5374 u109 109),Z704,Z704⟩,⟨(R u100 Z1793 100),(R Z5793 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u62 Z2774 62),Z7778,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3775⟩,⟨⟨Z909,(R Z5472 u127 127),Z909,Z909⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5866,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u121 Z2957 121),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5034 u109 109),Z270,Z270⟩,⟨(R u121 Z1265 121),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,(R Z6288 u116 116),Z2313,Z2313⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z483,Z5298,Z483,Z483⟩,⟨(R Z1578 u32 32),(R Z5739 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2564,Z6700,Z2564,Z2564⟩,Z3550⟩,⟨⟨(R u71 Z751 71),Z5400,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R (R Z5813 u117 117) u127 127),Z1879,Z1879⟩,(R Z2821 u117 117),Z3827⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5490 u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2145,Z5942,Z2145,Z2145⟩,Z3018,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1079,Z1079⟩,⟨Z2200,Z6048,Z2200,Z2200⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z329 71),(R Z5207 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1338 u92 92),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372⟩,⟨⟨Z620,Z5321,Z620,Z620⟩,⟨(R u65 Z1704 65),(R Z5762 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2621,(R (R Z7263 u75 75) u116 116),Z2621,Z2621⟩,Z3649⟩,⟨⟨(R u65 Z843 65),(R Z5428 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),(R Z5835 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2879,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4981 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R Z5548 u93 93),Z1125,Z1125⟩,⟨Z2243,Z6136,Z2243,Z2243⟩,(R u62 Z3183 62)⟩,⟨⟨Z387,(R (R (R Z5239 u32 32) u96 96) u109 109),Z387,Z387⟩,⟨(R Z1393 u75 75),(R (R Z5640 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6484,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3428⟩,⟨⟨Z675,(R (R Z5350 u32 32) u96 96),Z675,Z675⟩,⟨(R u100 Z1753 100),Z5780,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2677,Z7627,Z2677,Z2677⟩,Z3733⟩,⟨⟨(R u84 Z894 84),Z5457,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2021 71),Z5854,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2942 57),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5010,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1206 u32 32),(R (R Z5581 u93 93) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z6228 u75 75) u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u76 Z467 76),(R Z5273 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1510 62),Z5712,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),Z6597,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩,⟨⟨(R u7 Z713 7),Z5380,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2783 62),Z7791,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3782⟩,⟨⟨(R Z938 u20 20),Z5476,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z5870 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5039,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z6304,Z2320,Z2320⟩,Z3320⟩,⟨⟨Z491,(R Z5302 u127 127),Z491,Z491⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5744,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2579,(R (R Z6761 u68 68) u75 75),Z2579,Z2579⟩,Z3570⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5405,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1894,(R Z5817 u109 109),Z1894,Z1894⟩,Z2828,Z3833⟩,⟨⟨Z1023,(R Z5495 u117 117),Z1023,Z1023⟩,⟨Z2160,(R (R Z5964 u68 68) u75 75),Z2160,Z2160⟩,(R u57 Z3022 57),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4957,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1084,Z1084⟩,⟨Z2208,Z6067,Z2208,Z2208⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z335 7),Z5217,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1342 28),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2403,Z6424,Z2403,Z2403⟩,Z3378⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z5327 u32 32) u93 93) u96 96),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1720,(R Z5766 u109 109),Z1720,Z1720⟩,⟨Z2634,(R (R Z7288 u75 75) u116 116),Z2634,Z2634⟩,Z3666⟩,⟨⟨(R u65 Z851 65),(R (R Z5433 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2902 u40 40) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4985 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,Z6168,Z2269,Z2269⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,(R (R Z5644 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2461,Z6508,Z2461,Z2461⟩,Z3446⟩,⟨⟨Z680,(R Z5365 u109 109),Z680,Z680⟩,⟨Z1757,(R Z5784 u117 117),Z1757,Z1757⟩,⟨Z2731,Z7652,Z2731,Z2731⟩,Z3739⟩,⟨⟨(R u84 Z901 84),Z5462,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5858 u117 117),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u57 Z2946 57),(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,(R (R Z5585 u93 93) u127 127),Z1224,Z1224⟩,⟨(R u76 Z2287 76),Z6244,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3231⟩,⟨⟨Z473,(R Z5277 u109 109),Z473,Z473⟩,⟨(R u126 Z1544 126),Z5723,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6632,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩,⟨⟨(R u7 Z722 7),Z5387,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5804,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 Z2790 62),(R Z7828 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3789⟩,⟨⟨Z943,(R Z5480 u127 127),Z943,Z943⟩,⟨(R u57 Z2099 57),Z5878,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5048,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1291 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2356 62),Z6324,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3324⟩,⟨⟨Z519,(R Z5306 u127 127),Z519,Z519⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6973,Z2585,Z2585⟩,Z3593⟩,⟨⟨(R u76 Z785 76),(R Z5411 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5821 u109 109),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2836,Z3840⟩,⟨⟨Z1044,Z5500,Z1044,Z1044⟩,⟨Z2180,(R Z5980 u68 68),Z2180,Z2180⟩,(R u57 Z3032 57),Z4931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31681 ok31681)
