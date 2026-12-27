import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918836587893719098) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 1116978477951549468) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974477) (lf 138000118136858) (lf 1974477) (lf 1974477)) (node (lf 16577781943) (lf 765688909446594572) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017453136398098442) (lf 119856096591962) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 8043744286519220420662) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486510676) (lf 1130514569895690302) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3277089) (lf 747680004065935382) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 963880279876485192) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 8191029983444245594120) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473755) (lf 111057654333472) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1117024657439916144) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 7453367386077380771848) (lf 69826572574799) (lf 69826572574799)) (node (lf 868363) (lf 891809490222497840) (lf 868363) (lf 868363)))) (node (node (node (lf 1335435) (lf 105562445267008) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 138001997414432) (lf 14430134419) (lf 14430134419)) (node (lf 8523604031) (lf 882786895388688404) (lf 8523604031) (lf 8523604031))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 16711606453) (lf 7527136375461634375738) (lf 16711606453) (lf 16711606453)) (node (lf 1558297154224209946) (lf 138001997692998) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506477) (lf 7305658333195195957270) (lf 3506477) (lf 3506477))) (node (node (lf 85232590831888008332066826) (lf 116560715481146) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571876035) (lf 8486466156383682871372) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 765686706262507528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457383) (lf 7305703376888051138596) (lf 3457383) (lf 3457383))) (node (node (lf 3691372583) (lf 15435907174) (lf 3691372583) (lf 3691372583)) (node (lf 927853687049044106) (lf 1130514566271811592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211049) (lf 1071931485487693832) (lf 7584211049) (lf 7584211049)) (node (lf 918820095219302428) (lf 999906876395864132) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 188423) (lf 1026932874287022156) (lf 188423) (lf 188423)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 7010501419716539875348) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 117658213859356) (lf 11879456909) (lf 11879456909)) (node (lf 137451504287914) (lf 981886980462428218) (lf 137451504287914) (lf 137451504287914)) (node (lf 14832738461) (lf 6272523563778688778248) (lf 14832738461) (lf 14832738461)) (node (lf 3244351) (lf 107756703186970) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 12885770304) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 8855419057754612645974) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 738665112659066888) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375481) (lf 7969786164642314584102) (lf 3375481) (lf 3375481))) (node (node (lf 7046832165) (lf 810733703289798684) (lf 7046832165) (lf 7046832165)) (node (lf 15906480325) (lf 1130500272888872972) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 675616911664529420) (lf 2056437) (lf 2056437)) (lf 1026915282369413164))) (node (node (node (lf 1138699) (lf 981902375839809622) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 7379535399074901999670) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1130514568553513002) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 7305766418486741418004) (lf 3178773) (lf 3178773))) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583414) (lf 8855419045659984740416) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810649) (lf 7231790284410349322248) (lf 1810649) (lf 1810649)) (node (lf 3375437) (lf 1071947978161569818) (lf 3375437) (lf 3375437))) (node (node (lf 10625612834976808796176) (lf 119860458373196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 1080983765792981082) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 7969759126551875895304) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 13422878792) (lf 972868785957175334) (lf 13422878792) (lf 13422878792))) (node (node (lf 837764100167843978) (lf 864776898818342940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1827023) (lf 1130494776001740822) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 909804095509102604) (lf 2007253) (lf 2007253)) (lf 1080962874132037643)))) (node (node (node (node (lf 548871) (lf 1035930178205564986) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 8855256905078282829868) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646737) (lf 134703462531098) (lf 1646737) (lf 1646737)) (node (lf 8121032793) (lf 882782499758440460) (lf 8121032793) (lf 8121032793))) (node (node (lf 774704907479523466) (lf 1080989264223535204) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292339) (lf 8486484158687564480566) (lf 12819292339) (lf 12819292339)) (node (lf 136903762043093) (lf 1130534361105285182) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 972859988789903382) (lf 3260711) (lf 3260711))) (node (node (lf 963857191810515078) (lf 105565330604086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161600707) (lf 8855464086054305038408) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 738665108095582216) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 6778429477) (lf 136353804124246) (lf 6778429477) (lf 6778429477)) (node (lf 50033081294923) (lf 1103464381204840456) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324303) (lf 7453376393276635529224) (lf 69826438324303) (lf 69826438324303)) (node (lf 16644104312) (lf 7969885257028256448574) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1597603) (lf 918844284206678088) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 8043744281021662281772) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 138004682096672) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040449) (lf 999880487445151764) (lf 1040449) (lf 1040449))) (node (node (lf 1302663) (lf 131950456062064) (lf 1302663) (lf 1302663)) (node (lf 136352328237236) (lf 864793390150582330) (lf 136352328237236) (lf 136352328237236)) (node (lf 1126021967399051474) (lf 138002266128458) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3391797) (lf 7305766419586253045782) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 126456320278586) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 112158642618444) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 909801896485847048) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 7453367401470543560740) (lf 3457387) (lf 3457387))) (node (node (lf 127005875298467) (lf 16107044970) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 134699302060040) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 6051198665889813790732) (lf 132507192107185) (lf 132507192107185)) (node (lf 1035913685531148316) (lf 8191327255104513048646) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1237127) (lf 112159515033676) (lf 1237127) (lf 1237127)) (node (lf 131953275011216) (lf 819754096684089396) (lf 131953275011216) (lf 131953275011216)) (node (lf 9002984002601856041108) (lf 1130511269750145062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 8191093040436098662420) (lf 3227913) (lf 3227913))) (node (node (lf 1450129) (lf 10469851164) (lf 1450129) (lf 1450129)) (node (lf 69823350956091) (lf 1035930175990972474) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 7305541231908302716936) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178821) (lf 6979584026) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1035945569153761366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 7010510420318724866056) (lf 62129454227529) (lf 62129454227529)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 8486322014807327686684) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 855760899175301132) (lf 2023651) (lf 2023651)) (lf 1116987273641295883))) (node (node (node (lf 614411) (lf 1117010364392734806) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 837769593363054646) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1130534359763107882) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 882786897804951572) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 8855473088855513284672) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939)) (node (lf 3539277) (lf 999903577189629978) (lf 3539277) (lf 3539277))) (node (node (lf 2885984291) (lf 131955086458956) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177933) (lf 7305703361494888349704) (lf 16175177933) (lf 16175177933)) (node (lf 14228185172) (lf 7453277332776530870314) (lf 14228185172) (lf 14228185172))) (node (node (lf 26941055131661) (lf 9150485866255372320796) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1103489670912180246) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 6493992581253686394892) (lf 8121147479) (lf 8121147479)) (lf 98965375664180)))) (node (node (node (node (lf 548883) (lf 1116994970222805003) (lf 548883) (lf 548883)) (node (lf 1062946280693907596) (lf 837764095804915756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 16845176858) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 6051207677487115059220) (lf 2056411) (lf 2056411))) (node (node (lf 918828892453707914) (lf 125353654730852) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819292311) (lf 8855464076158700388406) (lf 12819292311) (lf 12819292311)) (node (lf 14564368585) (lf 1130522266879852612) (lf 14564368585) (lf 14564368585)) (node (lf 3195179) (lf 82470351667222) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 8855473093253559795784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 891787497707880456) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391845) (lf 8781397866791225835556) (lf 3391845) (lf 3391845))) (node (node (lf 125906229436579) (lf 14630600794) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 1130493675550572552) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 8781541966586139164680) (lf 132507192058063) (lf 132507192058063)) (node (lf 1032203) (lf 972881980096708670) (lf 1032203) (lf 1032203)))) (node (node (node (lf 2483101701) (lf 1035937874786959432) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 981879283881033772) (lf 4362477613) (lf 4362477613)) (node (lf 1531270608053633044) (lf 1130500274499485732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 765693303332274196) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 136348771008632) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8855337977568157040698) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1130534363252768862) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 8191246163922941165590) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 12483280954) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284611965122) (lf 1026937271729553492) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1108016365720846502) (lf 6272631650169745866760) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 972867686445547556) (lf 3309935) (lf 3309935))) (node (node (lf 126456052375686) (lf 16107159664) (lf 126456052375686) (lf 126456052375686)) (node (lf 1495237412451287052) (lf 1130484879725854732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (node (lf 1116978478823964700) (lf 1071965570348154950) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4899020805) (lf 112158642372619) (lf 4899020805) (lf 4899020805)) (node (lf 3959857203) (lf 918833288486420532) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1130522264866586662) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 7010510426915794632724) (lf 3244301) (lf 3244301))) (node (node (lf 3422724115) (lf 98967589650476) (lf 3422724115) (lf 3422724115)) (node (lf 96111964126363120197550110) (lf 8855337980866691924032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 630578721601978376) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 891802890870751258) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 1080981566769725526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258185) (lf 7969741112153366380552) (lf 7047258185) (lf 7047258185)) (node (lf 136348770959367) (lf 8191237165519779430438) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 58827831861283) (lf 7084387479601361141788) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 134700106727444) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 972854491231764492) (lf 2056403) (lf 2056403)) (lf 864790093830291508))) (node (node (node (lf 1155085) (lf 1035947770123173978) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 8043645207327418089526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 1130512369932877872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 891794097059708948) (lf 3162395) (lf 3162395))) (node (node (lf 116558702747794) (lf 109963242962996) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953567408) (lf 105561572851776) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 765702099425329184) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123534404) (lf 1080990361923174502) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906480301) (lf 7231979435594699227144) (lf 15906480301) (lf 15906480301)) (node (lf 14362001419) (lf 882798992432857130) (lf 14362001419) (lf 14362001419))) (node (node (lf 1351106279510458404) (lf 8043744272225569259548) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695949) (lf 1130514567211335702) (lf 1695949) (lf 1695949)) (node (lf 8523800631) (lf 6272640659568023879692) (lf 8523800631) (lf 8523800631)) (lf 981884783653765174)))) (node (node (node (node (lf 1204359) (lf 918839886428602432) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 138000118136864) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 738671705165348884) (lf 1941725) (lf 1941725))) (node (node (lf 647215) (lf 126453166358630) (lf 647215) (lf 647215)) (node (lf 105015642841255) (lf 100064014712886) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117012018962530504) (lf 1103500669249847366) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326251) (lf 7305649325995941199894) (lf 3326251) (lf 3326251))) (node (node (lf 50031738724379) (lf 131953610063926) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 109959619362888) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 74773770223624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539301) (lf 7969759141945038684196) (lf 3539301) (lf 3539301))) (node (node (lf 125356406513826) (lf 15301689444) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233317385855918090) (lf 1130507969201946632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16108085454) (lf 8191327221019652587528) (lf 16108085454) (lf 16108085454)) (node (lf 819740903416971292) (lf 891820485338775620) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 4630618117) (lf 1117002668079775816) (lf 4630618117) (lf 4630618117)) (node (lf 7583703057) (lf 9150611975841031946284) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 1130512369127571492) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227907) (lf 909808493555613716) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 954865384040333370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810637) (lf 630578716367486984) (lf 1810637) (lf 1810637)) (node (lf 3440955) (lf 90162369658906) (lf 3440955) (lf 3440955))) (node (node (lf 14765236364) (lf 117660629778496) (lf 14765236364) (lf 14765236364)) (node (lf 1026937276964864197) (lf 1117009264277127252) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9076870067985174806694) (lf 7305649318299359805448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 8191120071929467584550) (lf 3391859) (lf 3391859))) (node (node (lf 3288653833) (lf 8043555121041219354652) (lf 3288653833) (lf 3288653833)) (node (lf 13758980237) (lf 137998104789004) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059)) (node (lf 864785695783780396) (lf 999917871512141912) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 109960827576454) (lf 1080980466318344203) (lf 109960827576454) (lf 109960827576454)) (node (lf 12148170915) (lf 9150666023434607001652) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1130500274902138922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 747678908983590932) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 9150539929242110165056) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245099679) (lf 6051198663690790535176) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244363) (lf 882796790993436698) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 8855473103149164445786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032777) (lf 7010528434717234380808) (lf 8121032777) (lf 8121032777)) (node (lf 12080734260) (lf 8191246172719034187814) (lf 12080734260) (lf 12080734260))) (node (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1130500273425743892) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 765688905285763084) (lf 1728691) (lf 1728691)) (lf 981883684142137396))) (node (node (node (lf 42334217805837) (lf 1080983766665396314) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056213) (lf 900819989488533558) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882121) (lf 138000521297968) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 8191327227616722354196) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8486421118188385828936) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 91266444738592) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 1117019159881777254) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574827) (lf 8191210127429340741640) (lf 69826572574827) (lf 69826572574827)) (node (lf 15301959780) (lf 7305793455477668479024) (lf 15301959780) (lf 15301959780))) (node (node (lf 1351106279510409228) (lf 1035913684658733084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1974479) (lf 16441933850) (lf 1974479) (lf 1974479)) (node (lf 16712130791) (lf 7453232280287582666764) (lf 16712130791) (lf 16712130791)) (lf 1116992771199516683))))) (node (node (node (node (node (lf 155653) (lf 981886982408585274) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 6715425585324827770924) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679505) (lf 138000520839194) (lf 1679505) (lf 1679505)) (node (lf 16577650871) (lf 7453277316283856453644) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293082253) (lf 125351439925259) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248486494280) (lf 1130522266477199422) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293473) (lf 792716001010728982) (lf 3293473) (lf 3293473))) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 8486484168583169130568) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 675614717875765256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490139) (lf 118754235842592) (lf 3490139) (lf 3490139))) (node (node (lf 6778298403) (lf 126458199326806) (lf 6778298403) (lf 6778298403)) (node (lf 14564270217) (lf 1130480481410842632) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324327) (lf 7969876220142187741192) (lf 69826438324327) (lf 69826438324327)) (node (lf 1138794) (lf 972874283515314224) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1597579) (lf 1116998270033264704) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 918828890439909420) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 138002265882656) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 891794094777647124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 9329164394) (lf 1695889) (lf 1695889)) (node (lf 16711688375) (lf 7896071256936496496698) (lf 16711688375) (lf 16711688375)) (node (lf 1558295504352788506) (lf 1130534361642156102) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7453250300183650320406) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897477251082) (lf 117660227125306) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 8855464088253328293964) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 792708304429383688) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359083) (lf 7453277329477995986980) (lf 3359083) (lf 3359083))) (node (node (lf 6912663591) (lf 131956831289446) (lf 6912663591) (lf 6912663591)) (node (lf 981897982156300426) (lf 1103500665089097736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457)) (node (lf 954848892238331932) (lf 1071964470836527172) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 132504104607889) (lf 1080958477025542188) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 1130496976098770982) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163))) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 981886981804605498) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 108856349032474) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 131954281152576) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 981902374967394390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161895) (lf 8781388844198808289288) (lf 7584161895) (lf 7584161895)) (node (lf 3408249) (lf 792724800862027814) (lf 3408249) (lf 3408249))) (node (node (lf 7046733833) (lf 6863008536317934354460) (lf 7046733833) (lf 7046733833)) (node (lf 13758931085) (lf 1130507969470382092) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 738667307118837772) (lf 2007251) (lf 2007251)) (lf 94565113888779))) (node (node (node (lf 106507) (lf 1026938371845161046) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 7896044233139708969014) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1130522265135022122) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 855765300040679444) (lf 3195157) (lf 3195157))) (node (node (lf 10182981046450943836164) (lf 126455380754476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935583390) (lf 9150566950839874437184) (lf 105565935583390) (lf 105565935583390)) (node (lf 14899970264) (lf 7305577260705321746440) (lf 14899970264) (lf 14899970264)) (node (lf 3440973) (lf 792726996127137818) (lf 3440973) (lf 3440973))) (node (node (lf 1297071879269629968) (lf 125358016593996) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 57730333745223) (lf 1117012562812010586) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 8191120055436793167880) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 13422911560) (lf 999890383721447462) (lf 13422911560) (lf 13422911560))) (node (node (lf 102266058326154) (lf 7896107269240841109532) (lf 102266058326154) (lf 102266058326154)) (node (lf 1958095) (lf 1130496975025029142) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 972854491231813644) (lf 2007221) (lf 2007221)) (lf 1116991671687872523)))) (node (node (node (node (lf 155659) (lf 102263641948218) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 7084387488397454164012) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974417) (lf 138001997414426) (lf 1974417) (lf 1974417)) (node (lf 1693419988264484952) (lf 909804097522712588) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 918820095555379338) (lf 1117018059967332363) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12282388647) (lf 981884781439172662) (lf 12282388647) (lf 12282388647)) (node (lf 14564384969) (lf 1130512371275055172) (lf 14564384969) (lf 14564384969)) (node (lf 3309863) (lf 999881586956779542) (lf 3309863) (lf 3309863))) (node (node (lf 963870385950048390) (lf 109963377180726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 765686706262458376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 7453232293481722200100) (lf 3342687) (lf 3342687))) (node (node (lf 55528894341157) (lf 14362329174) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1130485978969063432) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324271) (lf 7969885227341442498568) (lf 69826438324271) (lf 69826438324271)) (node (lf 16644137080) (lf 8191246185913173721150) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 873787397950750854) (lf 918844284475113544) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1450033) (lf 8486466138791496826924) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1130494776941264932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991345) (lf 81370839990292) (lf 991345) (lf 991345))) (node (node (lf 1695879) (lf 131949851967499) (lf 1695879) (lf 1695879)) (node (lf 16644489396) (lf 8855301948771138011194) (lf 16644489396) (lf 16644489396)) (node (lf 1126021967399051466) (lf 1130534361910591562) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3424565) (lf 7969849206241004863510) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 12483117114) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 9150666036628746534988) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 972852292208558088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506539) (lf 882795693897973796) (lf 3506539) (lf 3506539))) (node (node (lf 100066766635142) (lf 16643981418) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 137997836943368) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 6124985642184786214924) (lf 16175194289) (lf 16175194289)) (node (lf 85771235967004) (lf 972886378143219782) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1368199) (lf 1080976068271767563) (lf 1368199) (lf 1368199)) (node (lf 131954281685136) (lf 9150449850652492824628) (lf 131954281685136) (lf 131954281685136)) (node (lf 9003002017000365523092) (lf 1103490771497566246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 738671709728833556) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 1035930177333149754) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382309134366) (lf 7453115184498247565320) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162439) (lf 747687700647411738) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 1035945570495938646) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161893) (lf 7231871349203642138632) (lf 7584161893) (lf 7584161893)) (node (lf 3219847) (lf 8191210143922015158310) (lf 3219847) (lf 3219847))) (node (node (lf 25841543503907) (lf 819740901202378780) (lf 25841543503907) (lf 25841543503907)) (node (lf 130305886822541) (lf 1130525561656688652) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 882782497342177292) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 1155211) (lf 1117010363385823243) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 837769594705231926) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798002144061571222) (lf 1130507971886301232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 7453376399873705295892) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 11543756844) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356162593) (lf 1035933475868033088) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 666607518621007880) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 107759119400986) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1117018059967381604) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 7453277314084833198088) (lf 16175177901) (lf 16175177901)) (node (lf 14227767307) (lf 7969786166841337839658) (lf 14227767307) (lf 14227767307))) (node (node (lf 24741897609229) (lf 900805695837372444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1130511268676403222) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7453223273088327909388) (lf 8121147447) (lf 8121147447)) (lf 837769590141796359)))) (node (node (node (node (lf 548899) (lf 1116994971498381370) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 837764097147093036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 138004682096666) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 7305586274501646270484) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 126453166194790) (lf 385041) (lf 385041)) (node (lf 16577454263) (lf 1035927976967716918) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 1130525565414785092) (lf 16711885013) (lf 16711885013)) (node (lf 3244331) (lf 6125057705276382412822) (lf 3244331) (lf 3244331))) (node (node (lf 50029859676187) (lf 119858981978166) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 9150620998433449492552) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 909801896485797896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424613) (lf 6494019616045590200356) (lf 3424613) (lf 3424613))) (node (node (lf 125906229502117) (lf 131956025983066) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 7969903241739952013320) (lf 131957436235982) (lf 131957436235982)) (node (lf 1138814) (lf 8781623061066245931070) (lf 1138814) (lf 1138814)))) (node (node (node (lf 4630585349) (lf 109960491778120) (lf 4630585349) (lf 4630585349)) (node (lf 3288702993) (lf 9150566939844758159404) (lf 3288702993) (lf 3288702993)) (node (lf 1531272257522401300) (lf 1130507971080994852) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 855765297221861396) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 900822188511789114) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 138004682096744) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 891795196571336726) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 116556689129556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1071983720075411622) (lf 6493992579054663139336) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342703) (lf 1071946878650482724) (lf 3342703) (lf 3342703))) (node (node (lf 3288653861) (lf 16644030584) (lf 3288653861) (lf 3288653861)) (node (lf 182524098150412) (lf 1130485979237498892) (lf 182524098150412) (lf 182524098150412)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (node (lf 85771236130844) (lf 972888577166475338) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 9740205138888510980100) (lf 963886877550231636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 8412670159695316156468) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130525563401519142) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 7305658332095684329492) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608856825886) (lf 9150485886046581620800) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967038159) (lf 5534689829625983565832) (lf 14967038159) (lf 14967038159)) (node (lf 3342663) (lf 765703198936973338) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 8486529214475047567450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 747672311913824264) (lf 66528037642313) (lf 66528037642313)) (node (lf 10470088732) (lf 882796793409601574) (lf 10470088732) (lf 10470088732))) (node (node (lf 90067113590792198824411146) (lf 7379535384781250838556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 137998641610772) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1071933684510310412) (lf 2056371) (lf 2056371)) (lf 900818890580885556))) (node (node (node (lf 24740152582149) (lf 1035947770391609434) (lf 24740152582149) (lf 24740152582149)) (node (lf 169328347742228) (lf 8486367065097252634678) (lf 169328347742228) (lf 169328347742228)) (node (lf 1777753) (lf 1130514568956166192) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7969903248337021779988) (lf 3195163) (lf 3195163))) (node (node (lf 116560313360530) (lf 112162266251316) (lf 116560313360530) (lf 116560313360530)) (node (lf 1597507) (lf 9150666030031676768320) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 90166933094432) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 125358553464916) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1117019159479009382) (lf 13490512069) (lf 13490512069)) (node (lf 1080994217999302828) (lf 7305766411889671651336) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 14630469643) (lf 891806191687614506) (lf 14630469643) (lf 14630469643))) (node (node (lf 11068262641749675245580) (lf 9150566931048665137180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16174932173) (lf 1130525562327777302) (lf 16174932173) (lf 16174932173)) (node (lf 7986798679) (lf 6494001588452941152268) (lf 7986798679) (lf 7986798679)) (lf 1026920779927552054)))) (node (node (node (node (lf 1335431) (lf 981890281211904064) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 900814491930394668) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 138000520839200) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 747678904554307604) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 81605370723245044590002182) (lf 131948912394251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 1080963974583681078) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1130522267014070342) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 7969732112650693017622) (lf 3375405) (lf 3375405))) (node (node (lf 50031738740763) (lf 12214845494) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 9150666034429723279432) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1071931485487054856) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359079) (lf 765702103586127908) (lf 3359079) (lf 3359079))) (node (node (lf 125356406571173) (lf 131956697071716) (lf 125356406571173) (lf 125356406571173)) (node (lf 99740291233317385788735498) (lf 1130511267736879112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 972852293282758664) (lf 131957436235982) (lf 131957436235982)) (node (lf 837755301926486044) (lf 909834883848290372) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4630814725) (lf 954875280248963148) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 1026915281496997932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1130514568150859812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 972858889278324756) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 109961632350236) (lf 3288473609) (lf 3288473609)) (node (lf 1126004372998078634) (lf 963872581952913466) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810589) (lf 630578716770140168) (lf 1810589) (lf 1810589)) (node (lf 3473723) (lf 91262015504410) (lf 3473723) (lf 3473723))) (node (node (lf 120956816359564) (lf 119859653066816) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630279) (lf 8412697199984778100822) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7453223270889304653832) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506547) (lf 765703203097755686) (lf 3506547) (lf 3506547))) (node (node (lf 7046832167) (lf 8412490002516081475612) (lf 7046832167) (lf 7046832167)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987)) (node (lf 918828887084204043) (lf 1071978764487688286) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13422895238) (lf 1117009263874179083) (lf 13422895238) (lf 13422895238)) (node (lf 12148170899) (lf 1080962875072053300) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130507971483648042) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 7305676346494193844244) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 954868682575216704) (lf 106115691372703) (lf 106115691372703)) (node (lf 1004422578034032798) (lf 6124985639985762959368) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260747) (lf 891803990382395418) (lf 3260747) (lf 3260747))) (node (node (lf 122058542669974) (lf 13422805064) (lf 122058542669974) (lf 122058542669974)) (node (lf 1646665) (lf 1035947769519194202) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 7231889363602151653384) (lf 61030076604459) (lf 61030076604459)) (node (lf 12214951990) (lf 891803992664358950) (lf 12214951990) (lf 12214951990))) (node (node (lf 102815948431523) (lf 837755301054070812) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 137998775828502) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 855760899175350284) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026919677798285323))) (node (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098977826827436180) (lf 8855355989767643299894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 972858890352525332) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 125356405981236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 9150503904843137646664) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277145) (lf 96764002959392) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 1117024657037197418) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929871) (lf 855758702970912776) (lf 62129856929871) (lf 62129856929871)) (node (lf 15436144742) (lf 7969876242132420296752) (lf 15436144742) (lf 15436144742))) (node (node (lf 97318390292645) (lf 1116978477548781596) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679561) (lf 16844587034) (lf 1679561) (lf 1679561)) (node (lf 16712130775) (lf 747674510937079820) (lf 16712130775) (lf 16712130775)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 286725) (lf 981886982677020730) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 810742499382820908) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915729) (lf 138001460477978) (lf 16174915729) (lf 16174915729)) (node (lf 1117028512710705334) (lf 7969786150348663422988) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112710479126669) (lf 125353654567012) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 963870384271835190) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 1130525565012131902) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 855766396733440022) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 12080627764) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 981894678385999944) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 8781325793804024987656) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162463) (lf 6272640672762163413028) (lf 3162463) (lf 3162463))) (node (node (lf 3557138469) (lf 14362165334) (lf 3557138469) (lf 3557138469)) (node (lf 972888033719779464) (lf 1103463281693196296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833871) (lf 8191237149027105013768) (lf 61030076833871) (lf 61030076833871)) (node (lf 16107233392) (lf 7305793463174249873470) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 1335443) (lf 105561572507659) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 138003608223776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040505) (lf 909808493555564564) (lf 1040505) (lf 1040505))) (node (node (lf 1302667) (lf 1117024657037197323) (lf 1302667) (lf 1302667)) (node (lf 16711688373) (lf 8043645209526441345082) (lf 16711688373) (lf 16711688373)) (node (lf 122610245066955) (lf 1130522267282505802) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 119859250413626) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 882780298318970888) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 7969786163542802956324) (lf 3391851) (lf 3391851))) (node (node (lf 56628003266595) (lf 136354877866086) (lf 56628003266595) (lf 56628003266595)) (node (lf 981896882577490058) (lf 1130522262853320712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584210993) (lf 666609712409772044) (lf 7584210993) (lf 7584210993)) (node (lf 981870490002604060) (lf 909835983359918150) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 581639) (lf 1026932874555457612) (lf 581639) (lf 581639)) (node (lf 105564995944592) (lf 1116987274044571692) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406084) (lf 1130500274633703462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 8486529196882861523002) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 7010393326728413020168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 111055640723482) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 8855464093750886432854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 6272640657369000624136) (lf 8121032807) (lf 8121032807)) (node (lf 3449251) (lf 8781442903887011250214) (lf 3449251) (lf 3449251))) (node (node (lf 7046832137) (lf 7084369465202851627036) (lf 7046832137) (lf 7046832137)) (node (lf 14832738445) (lf 1130511268005314572) (lf 14832738445) (lf 14832738445)) (node (lf 2007219) (lf 747674506507796492) (lf 2007219) (lf 2007219)) (lf 94567328989228))) (node (node (node (lf 221195) (lf 1035945571099918422) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1130525563669954602) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 7305793440084505690132) (lf 3227925) (lf 3227925))) (node (node (lf 10182981059645553156100) (lf 11543593004) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105565935550622) (lf 981890280339488832) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 7453151213295266594824) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 93465468026906) (lf 3457357) (lf 3457357))) (node (node (lf 1297071879269613584) (lf 126457528238156) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 48933166964745) (lf 1035953265735155812) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 765686710423339016) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 13691314252) (lf 8781650069469870669862) (lf 13691314252) (lf 13691314252))) (node (node (lf 1417261) (lf 8043681221830785957916) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1130500273559961622) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 6125057699778824273932) (lf 8523817079) (lf 8523817079)) (lf 1116991672963498036)))) (node (node (node (node (lf 548875) (lf 102263910383674) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 7379535393577343860780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080977173958426768) (lf 138002265882650) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712130777) (lf 675621309711040532) (lf 16712130777) (lf 16712130777))) (node (node (lf 918828891648401546) (lf 1117018061242564708) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388631) (lf 8855419040162426601526) (lf 12282388631) (lf 12282388631)) (node (lf 16711885015) (lf 1130514570298343492) (lf 16711885015) (lf 16711885015)) (node (lf 3457321) (lf 82470351618070) (lf 3457321) (lf 3457321))) (node (node (lf 963870386419851398) (lf 112162400469046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161633475) (lf 1026930674659786824) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 792708304429334536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 137997836304392) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 8191246156226359771144) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1032199) (lf 891817186803892286) (lf 1032199) (lf 1032199)))) (node (node (node (lf 872488965) (lf 981894679258415176) (lf 872488965) (lf 872488965)) (node (lf 3288719405) (lf 9150548925446248644652) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522515988) (lf 1103475378200330276) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991297) (lf 738671705165398036) (lf 991297) (lf 991297))) (node (node (lf 1695903) (lf 131950724497520) (lf 1695903) (lf 1695903)) (node (lf 16644571318) (lf 864793391492759610) (lf 16644571318) (lf 16644571318)) (node (lf 1126020867820241098) (lf 1130534362850115672) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 131953878499386) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 1117004866230616140) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 74773770272776) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539307) (lf 8191246171619522560036) (lf 3539307) (lf 3539307))) (node (node (lf 126455045701766) (lf 1032298) (lf 126455045701766) (lf 126455045701766)) (node (lf 182524098199620) (lf 1130534357481406472) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177905) (lf 6272559594774731063308) (lf 16175177905) (lf 16175177905)) (node (lf 1080949681804935196) (lf 999907975907491910) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1630343) (lf 1117004865827602443) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 864790092957876276) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1130512369261789222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 6272640663966070390804) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 102263037968442) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 7969624018563054534664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 765702099425329178) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 1080981565830152278) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 7305658325498614562824) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 7305793449980110340134) (lf 3416479) (lf 3416479))) (node (node (lf 58827831877675) (lf 9150404801462079504412) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 137998105378828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 891789696731136012) (lf 2023603) (lf 2023603)) (lf 94566456066059))) (node (node (node (lf 1400971) (lf 1117010364661170262) (lf 1400971) (lf 1400971)) (node (lf 169328347856916) (lf 7379562420672666271798) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076770979996205891734) (lf 1103489672657010736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 7969885233938512265236) (lf 3293463) (lf 3293463))) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592289) (lf 1080969471202246720) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 675614712641273864) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 118754235842586) (lf 3424597) (lf 3424597))) (node (node (lf 11208532131) (lf 13691240524) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 125352782151780) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 7969786148149640167432) (lf 15906676941) (lf 15906676941)) (node (lf 14228217940) (lf 792726999885283370) (lf 14228217940) (lf 14228217940))) (node (node (lf 26941055082509) (lf 7896161312436369653788) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1103490770423824406) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 7969732107153134878732) (lf 8523800679) (lf 8523800679)) (lf 837769595577647158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263642112058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 9150449846254446313516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 137999715434528) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 8191029990041315360788) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 1080990363735162982) (lf 647185) (lf 647185)) (node (lf 12282290327) (lf 8855473083357955145782) (lf 12282290327) (lf 12282290327)) (node (lf 136903762026697) (lf 1130534361507938372) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260715) (lf 6272631657866327261206) (lf 3260715) (lf 3260715))) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 1035937873914544200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820014244) (lf 972852292208508936) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457381) (lf 7010528450110397169700) (lf 3457381) (lf 3457381))) (node (node (lf 98967590576290) (lf 136354072559706) (lf 98967590576290) (lf 98967590576290)) (node (lf 99739700883462732043010058) (lf 1130496974085505032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085478) (lf 8191264170624869285896) (lf 16108085478) (lf 16108085478)) (node (lf 774704907143184412) (lf 7969885260326791331908) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1409392645) (lf 1080973869248479243) (lf 1409392645) (lf 1409392645)) (node (lf 7583703085) (lf 981879285223211052) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 1130511269615927332) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 882786895388737556) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629418) (lf 8043699252721969889338) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 5460866824533992112136) (lf 14832853149) (lf 14832853149)) (node (lf 3359035) (lf 909809595080851478) (lf 3359035) (lf 3359035))) (node (node (lf 10537304204) (lf 112163071557696) (lf 10537304204) (lf 10537304204)) (node (lf 1026937276696404162) (lf 9150666041026793046100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108012517094375590) (lf 7010501413119470108680) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3482023) (lf 7010528451209908797478) (lf 3482023) (lf 3482023))) (node (node (lf 2617548809) (lf 6641602571436743295004) (lf 2617548809) (lf 2617548809)) (node (lf 13758980293) (lf 134699569856524) (lf 13758980293) (lf 13758980293)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (node (lf 810742494416699403) (lf 999910174930747466) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 9664798854) (lf 1026937272333533268) (lf 9664798854) (lf 9664798854)) (node (lf 12282405043) (lf 954862085505450036) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 137999850209318) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7453232284685629177876) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608588390430) (lf 900825487046672448) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967038111) (lf 666607513386516488) (lf 14967038111) (lf 14967038111)) (node (lf 3408201) (lf 792724797103849498) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 13422641224) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 9150612001129799385178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098345) (lf 8781397851398063046664) (lf 8121098345) (lf 8121098345)) (node (lf 10469212171) (lf 7453376409769309945894) (lf 10469212171) (lf 10469212171))) (node (node (lf 90068884478223274941366282) (lf 8043618171436002656284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 137998641659924) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 738667307118886924) (lf 1859795) (lf 1859795)) (lf 918833285130780683))) (node (node (node (lf 24740957921293) (lf 119856096428122) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170917) (lf 864791191127326774) (lf 12148170917) (lf 12148170917)) (node (lf 48934106603593) (lf 1130522265537675312) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 8191264177221939052564) (lf 3244315) (lf 3244315))) (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4765294659) (lf 1080969472141819968) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 792724797103849504) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 9150666050922397696102) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 7453340364479616499720) (lf 1957999) (lf 1957999)) (node (lf 14630871130) (lf 972870984980430890) (lf 14630871130) (lf 14630871130))) (node (node (lf 1351106279510458380) (lf 981870489130188828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695945) (lf 137998776467478) (lf 1695945) (lf 1695945)) (node (lf 7986798647) (lf 7010510422517748121612) (lf 7986798647) (lf 7986798647)) (lf 1035927979182309430)))) (node (node (node (node (lf 1597575) (lf 1026926277485690944) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 138001460477984) (lf 14698602707) (lf 14698602707)) (node (lf 8523735135) (lf 765693303332225044) (lf 8523735135) (lf 8523735135))) (node (node (lf 1187979) (lf 136347495776267) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 1116992771602710582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130525565549002822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 6494001593950499291158) (lf 3440941) (lf 3440941))) (node (node (lf 50031738707987) (lf 105565599039546) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 1080973870188331080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 738665108095631368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408231) (lf 7010555471708161441828) (lf 3408231) (lf 3408231))) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1103490769484300296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 8781623031379431981064) (lf 16040902862) (lf 16040902862)) (node (lf 864776899690758172) (lf 8191327254005001420868) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1105927) (lf 963882479503720524) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 1130525563267301412) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 81370840039444) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 137451705688242) (lf 963872583295090746) (lf 137451705688242) (lf 137451705688242)) (node (lf 14832804045) (lf 6051162634893771505672) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 93461307195418) (lf 3506491) (lf 3506491))) (node (node (lf 120956816359564) (lf 125357211287616) (lf 120956816359564) (lf 120956816359564)) (node (lf 47834058006599) (lf 8486484176279750525014) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 7969732104954111623176) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539315) (lf 7305703377987562766374) (lf 3539315) (lf 3539315))) (node (node (lf 7046750217) (lf 8855211860285916020764) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 1666396739890462770) (lf 666609717644263436) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981879286095626284))) (node (node (node (lf 109960827576454) (lf 1117009265149542484) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550856883) (lf 1116991672091082804) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 1130511270018580522) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 8191147083631627206676) (lf 3293455) (lf 3293455))) (node (node (lf 945853788350218387) (lf 117659287601196) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015911309471) (lf 963875881829974080) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 6493920521460625080328) (lf 1827037) (lf 1827037)) (node (lf 3293515) (lf 909818389160312858) (lf 3293515) (lf 3293515))) (node (node (lf 10625612834976808796176) (lf 116561923440716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 119855224012890) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 7305676339897124077576) (lf 58830516477995) (lf 58830516477995)) (node (lf 12483387450) (lf 909818391173873702) (lf 12483387450) (lf 12483387450))) (node (node (lf 94569476931722) (lf 8043645193033766928412) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695947) (lf 137998775877654) (lf 1695947) (lf 1695947)) (node (lf 2040053) (lf 882782497342226444) (lf 2040053) (lf 2040053)) (lf 98963160465419))) (node (node (node (lf 81000833945388945089052676) (lf 1117012563684425818) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 918834387998048310) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 1130511271360757822) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211553) (lf 999880488116797460) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 126455917625396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6644359235) (lf 918844283602698312) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727339076) (lf 7453160220494521352200) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359067) (lf 107759119400992) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 14228111444) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 131949851967594) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574823) (lf 8781505937789120135176) (lf 69826572574823) (lf 69826572574823)) (node (lf 15435874315) (lf 882802290967740464) (lf 15435874315) (lf 15435874315))) (node (node (lf 97318390292621) (lf 9150666010240467468316) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174915785) (lf 137999715434522) (lf 16174915785) (lf 16174915785)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743)) (lf 864793392365174842))))) (node (node (node (node (node (lf 548869) (lf 1026922978950807610) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 8412535047308448284716) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974473) (lf 138001863180314) (lf 1974473) (lf 1974473)) (node (lf 2039929) (lf 792710507210866700) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 1080989262411497483) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 8412697182392592056374) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441764553) (lf 138001460822078) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227943) (lf 891795194289274902) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 102266795671606) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681093) (lf 74768938385416) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277151) (lf 6494001601647080685604) (lf 3277151) (lf 3277151))) (node (node (lf 6778363941) (lf 131955757547606) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 882780300735184904) (lf 61030076833839) (lf 61030076833839)) (node (lf 16107266160) (lf 882809987549134910) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1597587) (lf 105562445430848) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 8855392013067104190508) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 16845176864) (lf 1744981) (lf 1744981)) (node (lf 1040497) (lf 972858889278275604) (lf 1040497) (lf 1040497))) (node (node (lf 1695883) (lf 1117024658312331376) (lf 1695883) (lf 1695883)) (node (lf 12886393012) (lf 8486367067296275890234) (lf 12886393012) (lf 12886393012)) (node (lf 9224371956933029675210) (lf 1130525565817438282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 7969786155846221561878) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8855473095452583051340) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 891787497707929608) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 792723701350400036) (lf 3441003) (lf 3441003))) (node (node (lf 88859811120685952352403462) (lf 15436071014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 1130525561388253192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 666609712812425228) (lf 16175194349) (lf 16175194349)) (node (lf 1026906486276390940) (lf 8781560015069509140550) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1122439) (lf 112157300195339) (lf 1122439) (lf 1122439)) (node (lf 131954281685164) (lf 8412535051706494795828) (lf 131954281685164) (lf 131954281685164)) (node (lf 9003002018649834406036) (lf 1130507971215212582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 7969732111551181389844) (lf 3178761) (lf 3178761))) (node (node (lf 1187977) (lf 126454307012636) (lf 1187977) (lf 1187977)) (node (lf 35738356244527) (lf 1026922978078392378) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913148743045081579550) (lf 7231754255613330292744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3547567) (lf 118753161642010) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 12885934144) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 1026938371241181270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 6494001586253917896712) (lf 7047274569) (lf 7047274569)) (node (lf 3473785) (lf 7305766428382346068006) (lf 3473785) (lf 3473785))) (node (node (lf 1333122667527847972) (lf 8043600157037493141532) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15906480269) (lf 1130512367516958732) (lf 15906480269) (lf 15906480269)) (node (lf 2056439) (lf 765688905285713932) (lf 2056439) (lf 2056439)) (lf 1080958476085461003))) (node (node (node (lf 352267) (lf 1080981567373705302) (lf 352267) (lf 352267)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 138000118644778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 7969876226739257507860) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626131) (lf 131952938975276) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015844192414) (lf 1026926276613275712) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 7969660047360073564168) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 891809487940616218) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 13691076684) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 8855473108646722584676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 7010555456314998652936) (lf 16175177957) (lf 16175177957)) (node (lf 13691347020) (lf 1071947978162110502) (lf 13691347020) (lf 13691347020))) (node (node (lf 26941055131685) (lf 8855337961075482624028) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 6272631652368769122316) (lf 8121147495) (lf 8121147495)) (lf 98964502642699)))) (node (node (node (node (lf 286739) (lf 1080966172666970123) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 8043618180232095678508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 138003608223770) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 675621310113693716) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046286980976582794) (lf 125352782102539) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819292327) (lf 981884782781349942) (lf 12819292327) (lf 12819292327)) (node (lf 136903762043081) (lf 1103500669115629636) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522857) (lf 999881586956828694) (lf 3522857) (lf 3522857))) (node (node (lf 7896026205551422750854) (lf 116560447045686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 1035937872572366920) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 855758700152045576) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375461) (lf 747687705076613156) (lf 3375461) (lf 3375461))) (node (node (lf 125905692565667) (lf 126458467762266) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 137997836353544) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 891787499989942280) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1106046) (lf 8191327250706466537534) (lf 1106046) (lf 1106046)))) (node (node (node (lf 1409359877) (lf 1026930675263766600) (lf 1409359877) (lf 1409359877)) (node (lf 4362477615) (lf 963864886713696300) (lf 4362477615) (lf 4362477615)) (node (lf 12544182333624451366932) (lf 1130496975964553252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 925761) (lf 747678904554356756) (lf 925761) (lf 925761))) (node (node (lf 927828394321723526) (lf 136347898544139) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 16644571316) (lf 8486403096093294919738) (lf 16644571316) (lf 16644571316)) (node (lf 1810651) (lf 138003608305758) (lf 1810651) (lf 1810651)) (node (lf 3506485) (lf 882787997316579350) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 136351925076026) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 8043744303011894837332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 6125057697579801018376) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 891802893152731172) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 136355548954736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199564) (lf 1103463281961631756) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507124990128) (lf 6493920523659648335884) (lf 132507124990128) (lf 132507124990128)) (node (lf 1116978477548142603) (lf 8781650087062056714310) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 900818889976905780) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 6494001592850987663380) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 10470015004) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705583) (lf 1080966173606936634) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967070935) (lf 8190984947447971807240) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 792723697592205338) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 119860189937736) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 117656200757334) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032805) (lf 7453232278088559411208) (lf 8121032805) (lf 8121032805)) (node (lf 3383707) (lf 7969876236634862157862) (lf 3383707) (lf 3383707))) (node (node (lf 58827831894059) (lf 819740902544556060) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 909804095509053452) (lf 2056419) (lf 2056419)) (lf 94567329153068))) (node (node (node (lf 1663115) (lf 1026940571136852058) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 7896071254737473241142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061472918) (lf 1130511270421233712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 8191246162823429537812) (lf 3326231) (lf 3326231))) (node (node (lf 98966516703378) (lf 105565196386356) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953575601) (lf 1116998268758081600) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 747687700647411744) (lf 3473749) (lf 3473749))) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 9150666049822886068324) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 792708308187611144) (lf 15906676909) (lf 15906676909)) (node (lf 14362402902) (lf 7453340383171314171946) (lf 14362402902) (lf 14362402902))) (node (node (lf 11068262641749675245580) (lf 8043735265026314502172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1130512368188047382) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 738667311682322444) (lf 8523800663) (lf 8523800663)) (lf 918834388870463542)))) (node (node (node (node (lf 1138823) (lf 102263910547514) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 8486403088396713525292) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 137999849668640) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 675621314945531924) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 1117019160754192486) (lf 647199) (lf 647199)) (node (lf 16577388711) (lf 1035927978309894198) (lf 16577388711) (lf 16577388711)) (node (lf 16711885001) (lf 1130514570432561222) (lf 16711885001) (lf 16711885001)) (node (lf 3309867) (lf 6493992586751244533782) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 12214681654) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505183301) (lf 1080973869248757832) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 999873890375385096) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 7453250307880231714852) (lf 3506533) (lf 3506533))) (node (node (lf 125355869642914) (lf 14630764634) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1130500272620437512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 909801898499457032) (lf 131957436235982) (lf 131957436235982)) (node (lf 810733704162213916) (lf 8191246189211708604484) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 2483134469) (lf 1117002667811340360) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 8855464070661142249516) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1103490771363348516) (lf 119311307530389) (lf 119311307530389)) (node (lf 3219847) (lf 891794094777696276) (lf 3219847) (lf 3219847))) (node (node (lf 3288473613) (lf 102265050841116) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629402) (lf 918836585679126586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810645) (lf 5534653800828964536328) (lf 1810645) (lf 1810645)) (node (lf 3391803) (lf 972859989864153110) (lf 3391803) (lf 3391803))) (node (node (lf 14765236372) (lf 116561118134336) (lf 14765236372) (lf 14765236372)) (node (lf 1026937276964839618) (lf 1080980467258097748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 7231862342004387381256) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359091) (lf 7453250308979743342630) (lf 3359091) (lf 3359091))) (node (node (lf 7046750245) (lf 7895981168451274506268) (lf 7046750245) (lf 7046750245)) (node (lf 15906480331) (lf 137998104739852) (lf 15906480331) (lf 15906480331)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091)) (node (lf 837764098019508268) (lf 1071967769371410506) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 109960827576454) (lf 1035944471856726100) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550840499) (lf 1026919679543509044) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 8191102047635353419796) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405495) (lf 8855392024062220468288) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 666607513789169672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195211) (lf 855775192826560538) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 1035947768177016922) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584161865) (lf 6494019600652427411464) (lf 7584161865) (lf 7584161865)) (node (lf 10470121500) (lf 7969885243834116915238) (lf 10470121500) (lf 10470121500))) (node (node (lf 90068884532267570048622602) (lf 837755299711893532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 747674506507845644) (lf 1859763) (lf 1859763)) (lf 918833289358835764))) (node (node (node (lf 42333143932933) (lf 1080983764853276683) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170901) (lf 864791192469504054) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882133) (lf 1130525564072607792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 909808495569223700) (lf 3277083) (lf 3277083))) (node (node (lf 116560313417877) (lf 117659824472116) (lf 116560313417877) (lf 116560313417877)) (node (lf 5033730115) (lf 1116998269160849472) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 7010438362724686807048) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 891803990382395424) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 14227947604) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 1080990362862747750) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929895) (lf 7969849198544423469064) (lf 62129856929895) (lf 62129856929895)) (node (lf 15301927012) (lf 999892582744703018) (lf 15301927012) (lf 15301927012))) (node (node (lf 1351104630041640972) (lf 9150620974244193681436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174932169) (lf 1130534358420930582) (lf 16174932169) (lf 16174932169)) (node (lf 7986667575) (lf 7305658327697637818380) (lf 7986667575) (lf 7986667575)) (lf 100064887128118)))) (node (node (node (node (lf 1204363) (lf 1035933476740448320) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8855355984270085161004) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 138001863180320) (lf 14430134467) (lf 14430134467)) (node (lf 8523735103) (lf 855765297221812244) (lf 8523735103) (lf 8523735103))) (node (node (lf 1187975) (lf 136348770959466) (lf 1187975) (lf 1187975)) (node (lf 12953510069) (lf 7379562422871689527354) (lf 12953510069) (lf 12953510069)) (node (lf 1558297154224275530) (lf 134703462809670) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 7010510428015306260502) (lf 3457325) (lf 3457325))) (node (node (lf 85231410240267290920763402) (lf 109963645616186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853827) (lf 1117002667207360584) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 747672307484590088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 7231916400593078714404) (lf 3424615) (lf 3424615))) (node (node (lf 3691307043) (lf 15301853284) (lf 3691307043) (lf 3691307043)) (node (lf 8043708269824413548682) (lf 1130512367248523272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 999873891047030792) (lf 1974385) (lf 1974385)) (node (lf 900805696709787676) (lf 972885278631592004) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 73735) (lf 73735)) (node (lf 132504104607917) (lf 94566456573996) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237781) (lf 137999715991588) (lf 121510599237781) (lf 121510599237781)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391))) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 137451705688234) (lf 8486484160886587736122) (lf 137451705688234) (lf 137451705688234)) (node (lf 14832803997) (lf 6124949611188743929864) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 104457765650458) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 981902373625217110) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274597) (lf 8191093033839028895752) (lf 7047274597) (lf 7047274597)) (node (lf 3252619) (lf 7453277330577507614758) (lf 3252619) (lf 3252619))) (node (node (lf 3288637449) (lf 8412526031313100505116) (lf 3288637449) (lf 3288637449)) (node (lf 14832738501) (lf 1130496974353940492) (lf 14832738501) (lf 14832738501)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 1026915279751708683))) (node (node (node (lf 13422952585) (lf 981902375571374166) (lf 13422952585) (lf 13422952585)) (node (lf 12282388643) (lf 7084387493895012302902) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1130512369530224682) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 792714905257377812) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 119858310889516) (lf 1220629) (lf 1220629)) (node (lf 864796144299327646) (lf 981890278997311552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827033) (lf 7010429355525432049672) (lf 1827033) (lf 1827033)) (node (lf 3342667) (lf 999890383049900058) (lf 3342667) (lf 3342667))) (node (node (lf 1297054836638056464) (lf 117661435084876) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 57729259987013) (lf 9150666044325327929434) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098570) (lf 7453250292487068925960) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 12885426187) (lf 8781559997477323096102) (lf 12885426187) (lf 12885426187))) (node (node (lf 102266125508746) (lf 864776897476165660) (lf 102266125508746) (lf 102266125508746)) (node (lf 1695943) (lf 1130493676490096662) (lf 1695943) (lf 1695943)) (node (lf 2007269) (lf 891789696731185164) (lf 2007269) (lf 2007269)) (lf 98965375500340))) (node (node (node (lf 81000834017446539126980612) (lf 119855828156506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 954863185017077814) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854937160) (lf 1130512370872401982) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3244321) (lf 82465519779862) (lf 3244321) (lf 3244321))) (node (node (lf 10256777044239291965446) (lf 12080463924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13356277955) (lf 954873080621727816) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 7969669054559328321544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440987) (lf 108858631045152) (lf 3440987) (lf 3440987))) (node (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 136347898544234) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 7305793433487435923464) (lf 62129856897103) (lf 62129856897103)) (node (lf 15436177510) (lf 7969885249331675054128) (lf 15436177510) (lf 15436177510))) (node (node (lf 130304007577771) (lf 1080949680932519964) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758963857) (lf 137999849668634) (lf 13758963857) (lf 13758963857)) (node (lf 16577781975) (lf 7969759128750899150860) (lf 16577781975) (lf 16577781975)) (lf 900822189384204346))))))
set_option maxRecDepth 524288 in
private def p31143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4162004c61500d640dc10789b70c2200a484080a1015a04fc0ac808d01120e9c1d481270012055483a400982ce185481b820f0096019c111907f008200245188c0318ee31cc06983db093a156c1cc90610241420e3978676946306fc0f3863700aa2e8231bc22300ce18441ea855b1462075434886370cae026c05e8bfb093a3092004cc3117fa305461e8c3b01a602f400450818c26410a83fc615206e083c309904320fb00a430880ad02b205541d38be517be2f6c5f88bf303ce156c24e8a30a0eb41d45f14c35986a2e441b08c38a0eb306462c8c0118ca318405e821d00ca034c004c3db093a002281bc61320fd26de30a8613136e40dc035907520aa41f4107907f82ea078a01dc16900ce0f0c1dc8c95195600ec17b8014a0fb415483dc61305de41ae14782e0a0ab41d4620906b18ae06d482a507985d209f41705077835609f407d5075a06e26dc1028c7b20d641c462b81b920a941c6025906382da416614781aaa0af052407d50559fba2eb281bd037014a418a81bcbcf185202d4031907118d2415483180a902b205546588bf7182604ac0698041207a40dc82c809b043e315c0d5827d01f6415c3335063936e41bc6148bcf03ca184c17182e920c604ac6095063816a40dc031815d0cfa18dc327807b005a3fd45d650558c2a26dc838821318d22f3c61480b5206e018c835801b02da315c6098043043e04ac82a8bcf136e30a4609812b20e231a430a821302da315c10f8043005202d481b80630c2202b40ac8155074e32c45fb8cab207a034c24e9062a0e71d2c3395071979e26dc8378c29016a40dc03181e50c2618440fd81e3188200a401b8c13025601ec32686330ce241c417180ad02b205541d38cb117ee32ac069849d024141c64db82ef20df1854836c61304220854833c06d20cd41ae4db86150c26027405082e3047a030c1089069842a419e0b781e2a0cb1d2436550638242026c339863f8e96195a004c1210ce619dc31b863f0cae1b6c04d80090729418633b872f0db5417e08f905da0ae19c282ac61305c602bc17483cf20a7057404d9045a08a19ea820d041025601ac5e749b7a0a231a430989b7002e011c04f80a9175a0b8c60982ef1852410482a8c7a936f184c4db8c7b05de0b8c0508244936f414463489b703d22f3c0358c29208e2eb482a81270112414c8195055807e02f481b821700ce41540ac8cb1207a416e04d90598caa415e319867b02bd415630982e720a70a3c824c1b918ad411e05f8054945703540834a298cce1d2432346638cfa1d2c33149b78c2626dc5148a2b053e0b9a515ca2905de31ec4db8a2b0c26066c62081b318ae410e14782e6945341244dbca29136e414a514c6110f7a411c2e885c7014205640aa8cb117ee304c069904319563fcc651847108ae28a2829c6110ba2171c0ac815519622fdc609849d19563fcc651847108ae28ba828c613209f01b40ef504d87720e8a7f1c06f1fc526de30b86110ba2171c05080a5015a05640aa8cb1182630a4262849d208232ac7f983a308e226dc1dc81388e4b1d34392504b8522041a824c61305c50e061c0805aa08f30a481bc141182528ae5159039206d41163a48654a087304c6149041207a019430b8611093a26e409081390cee023431f83a90db60e5417b83c319294106093812b207f02245e7503d8c220f5c1e9903b99463fcc65550398c2602a41735037945640cc30982e100aa2eb41778c7b037206fc62b9035a05a3102819c61320630284173502f809640b60b681aaa0570554083405b808e016a515c6150b9e1704515902b175a011c02d83810a1940ae659828f037a315a51ec04b02da06b2515c6150b9e171c2e08cad145628f4286860f196628641b7837f175940a60148194a04f02fc02c4a3d8c2a18442e785c70b821434307832b064228f451987cb14420e941c78caa94570a4451550258c2e17442e0832d088928ae1478cad0c2a17442e785c70b822fdc2868cb30a6228ac811cfd308d928ae3088a2b08a611546588ca302b240861f584da94571514515501f8c56290a80ec5d10b8e0d4c1aa83eb08d5406e309859d015a0b8a194c5e1065212f42225011a0221ad280cc17702f2176a80bc5dd092a183a80ac7430d531d34354501382e600aa359c74f0d6540463a786a6a01f0a8c17346ed8e8a1bb237ec74f0df940362ee860ea017184c15e82bf04c60772355c7450d55402612180aea00f009401384f6a0071304801500582fa0772801c085027140062ef850d0c3211127ffc4751ffb103c2154ffb804e0cc27fcc2c11fef01b40b781dc9feb011c06280549fe701bc1f28307074d3fc606a80ee9fdf03bc7f6c02503310b0630982c09fd701341a985ff06a13fa63688fe78e5e19aa0b9c17102e6176a7f2c04d07ca0d427f1c3e7074d3f8613c80ee9fbf0fbc0574e798b9217542354e159cf2385422a8e6e9fbb011c02a47058e921c127edc5710c353f663098acc88df011c062805888d311bc2e584689faf137430d4fd5974212745d34fcf80de0c047e74fd387be01341b982ff06a53f4602383df06f60d4a1bfc047018e0dfc02b4fcf876a0f741cf4fcd832200aa7e5c4c10c353f263a187118e9a1c427e3c5d10b8615c47e2c4b90c353f0e1fa8409015d3f062ea85cb035614d27dfc419083600aa7dec413093d) (ReplayFast.packedGroup 6 0x448c33586690e5e1cfc32d8675023e0484163904d189d0b1e032813f0ba6171c24e8c5302b20a746238a75058e0e4404d516da09a31828b5c221042e31aa8b4c0ad07a20f5464e8cb122cf14ac2ce51658ab6329a8b1c03f00660db402950c18c2243028b0c22918d1457e05680a5007e013c3088c3b1fe60e9c61c82f30602115c61a8342a2bb44bc8168c2ea2b730bc0e18c66a05b02a4816503584fa02a481a51598a5630e40e18ca0987f06fc0e28c3ea2af0d841a251558a2e06b28a9c3db207945463088613151e0b24532514f98463fcc610514d987e44b4633514b983244b460a5045813641140b1514998d60a045f25147843e05ac033865b0d12026c0d385170b0a167481e8cb0a28b034c0a4806705660a0408f9123211a19d28a1ca75155118fe00a809b0c7e18d234bc7090d2d30c63098c3120ce31628a0c291220d44f689e8c12a25b05bc896513f874e30ea89ec2b318d144ee1d38c72a27305bc108513781aa412a369c6c50da507f6035861303fa077a852d0a5013544d6100816f032944ce32b809aa26331641598c6aa0d7184c835512f80da40da896c61300da07ec0f0512b851e0bc2815c0d5009240aa894c2b3023d449e05c80b3183630548888bb8a24b431c328512381a603ea890c2b303a5447e03381d2925724ac04d45918b22173c2e383df0a5d1ade3a686b6a23b00fc05c814302ba03ec846867ea2371cbc34a5119898a26b288bcbfd222b03041028244a227189c578511180d603041028088a1e743cc4d686291281443e0de8c10a1e7245c15190f2a20b23fc4bb80e11191190634b80150e121902346c6ad0e6a1a32495c72f0cb5245e4959105122e0b344d6510d814202a402a510b87c644262d585989257184c49551078c260bbc1705105a20e25043098c0505ce3014884815502b2303c88282aaa2130a94879d0f3135918ee31d8c44a20b130c30885c70ba226b44c884c5220a2612883c62913594416246846aa207197404d46eb8e9a1baa87ec3a719013f660f18c5a94eb0ba43098a7521fa3f62880c613155229d653a82c5059a2bc253aca99059229d287fc62f16f943f61658a68a1f718ac5be50f984a209aa87bd0b7190143d664083d5191143ce31289aaa1db18b45bf50eb878602327eacc010ab63032519cfd5171928b651984c51459418e1f180aea0c3085c10c8c42a07301046328c5f20c605448304bd7a1d62f5c14790cf172640460e28c5497af43ac115863b17ae42f4859905120fe1844309903905c20b9c17480ad02b216642cf90ed17c2310c8088c530082085c35290c187ae0f4c86050ed835605b486790ed175606fc61f4bd78c2e184c09b8bd7051e40cc17380a501122f4c4594bd78c2e04dc60b8bff17ae04a445950f1837e30aa877c0bf214543b60e081c517262e440b690e897ab0284052808897a72f545e98bb102522eda5e9c12f02562f4a5eacbd517f604b45dc50eba19e436a825c04902aa412a874c27903290ade12882b6a16742cc5ed814117b9439611590e4a1cf026c31f8690a1cb433c86e50e3837632a2870c3dd074d437e02380c700ad409e1ec83d5079e011c85b90a117920dec81350dd8c76436e0dc81bb175543663088c611fe6317a86bc611074642dc1d4802d00f943560b5851f034d434e39f8686a1a306cc0dc8b90a19f011c866c0c700a9432e0d98c14a17b184c85e50c98cfe431e39f8648a18b18445d08ff3173d18ee309863b217b055414882e68c6718cc33d81608c77002485e901117c218ec0a18c16a17b01945ff5011816202ec5c98047217918ee0048be1008226dc861821d0136195432c86330c7619ec3348c172022010430980fb04fa0b841748162a18718441ea83d92183313c7f98c4ca17f010404d908b020142f605d8055172540460698bfe856f09ac80882b68d6b1d3c35a50bb8a36147c65050b9815a0b9a85bc61100de3fcc1d183b9178d2dc628c8b70a16b02f405d8b8e95df2bbc3128af0a167050c0a48bfaa163313c28f8c968c9f1d2c32750af8c222ffc606851f1fe6302a30ec61d16b942b60618088a15709f417346858d0a42a63a5869080af0dec02b509187d64242853c1410256026c03e90a58caa1d2432650a380d60222826c3dd209942861ea83d9192d1916369809b0c8a197a84fc63b213b196404d509b8e7e1b3a84cc043008a313284bc16703c5425628f82f90691413603586112099424e17c845706914246308846509b5423e30883d507b241f66398ff318e126a62ad82f9093a0e6a4d1c9a31362160c4d446379fe63272004c0090c6e26da831c0d3180128c606990888d4b1a9404d49b987ba02ba31bd06f20a2012c30b86130c220a3c81982e703560294056813f02b200a40b3816d02720e9c83186371836300c5e08c3118b231dc639812b093a07ac4dc4637808241f4518863703ce07a45dd4a31808228c461d507d8c2e04e43088bbf185e300460c8c6118ca07b4095849d1371418e0aa80a520a241f45f140098096418c0045089a112026a846c73f0cd1422e334873f0cb1422632d8fe701f51a9632e823b0c87190c3525087a10e303c0a88bdaa10f05240a68bf2a10b173c2e3852f035942062ad8bf0a0ff01940338c00a0b31d2433340098012416282dc04120b541d60258054a0c3115c08050598096)) (q (ReplayFast.packedGroup 6 0x19404d86590e7e1b3c028861d0cb61cbc38386550e9219340008155014a184c8be862322f2127463081df03fa07948a38bc8a2fb0194052861318b6077c0fe81e5228e2f0a8bcc13f099145de311849d0991435e3088c5b18c2188c24e8b5a8c3b02b4052803f0c22184c1c383a700520bcc18081e318ba310c8bb90d880a30f6c8b8813f007e019404d865b0e5e1b0c32c873f0d9e19543a4864d0002055405680a50c2218747f983a3074e0ea41798301209a45e48bd8051178e04ac86b517b80ca31245de8033025601f2028c065007e147c1a2805106c2429c5e25179807e305c6108c1f22ef147c8ab461d827e18448a791750c3a32028bac62305660bb4169514f8c22184c8a78c1ca2e7156c5605171800205548a886110c2602e405d80b317f630746128c2918362ee40fe904d1832453e61182b30ab6127456040018002453a30ec49d0ab618728a8c00102ae453e5f081bd17e9445e30883d507b2453a538c1e503bd1d362ad8c5a8b0b056460e40018b0a000453847398e9a1ce42de4a8d83ca074a538c1bd184d1a2639f8669224516160008c16858f18443099151058a0b2c561419f8c22184c5388ae5059a2a92000c2c7033e1a24000422f815a4422000c22f058e00045ff80b9027e00fc891866703431d2433d8162833f0b1c117910f0003056405c813f015a029401f86110b0a2a3488b867f0d021cfc39786390cd2196c00081b90342067c6018c7700ca034c04d801507a60bcc89d4001817204fc056803f0002000c01680fd0372068463b809b08ae0f4c85b8c72a22f02e409f8162a1d706e482fc1bd18f12a362c2868984fa441a329c6490e7e19fc0b145858372194c60182ef0b09194e09f81b9017200fc03291230cd61cbc2c2865b0d1206d41779116858f08bc05c813f007e0b1c32981b9151a301463580d322464474333812702561d2488a8bc30c8e014c888803118652a3609f82c70ca608bc052803f0c2608940da81bd151a077c60880d322464474334812702561cfc2c286c105e20b441598bbf222230ba546c653058e06d40dc80f90ba6171c14e822f015a18442e78a8d21e6300c5fe912d1802161411f859918263f542ad8ff3215e14e454b857915292a3609f80b9044a06d4056803f0c2201940699123223a19ac334872f0e7e161432d86c105e208fc04d82d10b320acc08c9145151615ec5464653858e08bc09f803f17fe311c06991230ca644743348bbd024e1cfc3608bd520be310c1108fd985660b42163c22f017200fc30982c717fe311c3298bbd21d6049c5ea905f18860acc8878fd91239443e8088c44a0bf07f4100905ea1d7194c5de8bff017204fc05286130c620acc62181e303fa05bc82fd0f11889194e5ff8065045e02e409f80a50c2604ac0ae86310d020acc3978c430ca6077c0f2802d00f53f66032813f015a07f48888c4318560884159816917aa079411f81d30b321a4462b874b218644ca318c0d300ca417a163c0b9027e02b4054803f0c2e0a046028fd900ca034c16381270272443c0ae82f10cfe1a040fe873f0e5e316c31c86490cd2196c10f80fd0136113c3188053002a0d6c19e82f306a231fa318c0a1014a00c40198c3318fa081487542c7850218c2117c61305d208bc13e82e1058e0a0488786319fb2445460280d300ca02e405680a5007e18448b980530c8e1d24318801505e60e9c8b88c80a2e70284052802d00662f0c8a68c7ca2e3301403280b9027e00fc02986470c921d2439f86310cfe00540af82f722e231f27ecc0a50c26059c0b58fd8a22b03e40ad835b222a31f41b58c8389be320a88acc0501a603e40ad80b9027e00fc88a80fd0cce1d2433d815f22e30284052812b178645361e1808aa22b02b4054844f09be320c22a911518fd443e309827d05c20a0460280d301f2056c05c813f015a02a401f812702be19fc39f86490cd2443c07e835b089e137c641845506d631fc63e911585fe0d42887c6170272049c309827d05c20a0460280f902b6130c05c803f00a600c40dc911522910b1e1748613045e09f41708c47058a0b2c498422f85d202e407c813f007e0b1c2c28bff00ca448c333866b0e921cbc326865b221e026c1178c2b03863152117cbff00ca0ba405c80a1045e31148888245177a07948a3c02d228d443e05686110ba6173c2e390c32182315c629859d02b20a74623915114ea0e446278ff30a691616887813f037202e401f8065224619ac397865b0d1216140da91168b0b16148a6516f8a2e16728a6c1b5037a45328a3c12b00f54516634912d1881161601f813f224619ac39786950d12196c03280b9015a02840b5821f0136069c28b82450b3a07940ea81d3228e161415981591911445e09f80ad186205ac10f809b034e423c28b8c358b3a31ea163c2e90c2e04e4163911700ca185c09c803f027e445c89181b5037219a439f867501a6049c61a8121023e127488a8c3118ee07240ac9130a22b07f488a8c3d185e05648a28c32a22f06e40da9116986b049c05c813f186a1cbc340815e986b02e4325916f1869445e88b8c02a2df185c09c904d006230ec0dc916e986b185c09c8137007e013c02981b9036a30d461d916fa22a31ca61ac0ad014a18447f983a3074e0eec61a8087005243a2163c6170272049c05c80f9027e00fc5ff806501a6) (ReplayFast.packedGroup 6 0x322462d8223013602b405480a50c220e9c61a830118f944ee08a8580a21f088c5f18c6508ae2cfc2c58b428b03160416a907b0001421609f803f137a2f7422b80fc8b03049c0c18c27045e0b54000912f20fe04fc01f8c5b19123074111812b01362f0c32b911117aa1d2c61981e50c6a1a442c04c3d800244bc83f81d303ae05a46208c3d0ab6457a617cc27045e000405680a9014a18448aa83a7186a0c046034bc58c461322546c3a907451b265f18bb317be2f5418ec16915190b4601f80fc83070004897907f184e04fc01f822f187e026c32d872f0e0e196439f86690caa1d2433d8bc522aa0b446348c61183243f488782f90cae1d2c36b86350caa1d243648c2705aa0004897907f0142029401f8127222230bc018913b011631741d48361072a0c7408b818300290b461178bc522aa0004897907f184e04fc01f8c3f0136195c3a58691056642140e981e505a142161178001067602a40b3908485a308bc5e2915505660004897907f184e04fc01f8c3f0136196c39786c306760b5405080a90b9e171c29781b1048a09f417482d0a2bb0ba41225155800244bc8a6d0f31faa304a89fcbc9179e12741cdc55b073544ee05080a52299443e87b917718c943de000912f180204fc01f90f6a1fb00048978c19180204fc01f8617177e04e4095902d18ca43de0ab8be3224618c4162815ca05b1844311849d13e930fe1109160978b309c1178001225e41fc09f80ad0152029401f861107460e9c1da904d07522f146348c5d045230d404d4bc5984e0004897907f027e02a401f8221013630d46038bc5005a429c60f4c358cb21cfc36782f3005200fc1b091550689309e117833b000244bc09f83d907ae42846098c69136e32c48268c8902ae2f3c1598c2917ee04ac318422f845e0b524dec58518490b56000813f015a00fc16a8c03137a31ac0aa815900122f9463b859d22ce034c28b8c7918e20d9c1eb845701fa3fa41a349bd800244bc16a8c59180602b405286170c22184c15989bd211e31ec2cc916718f231c41b383d118e60e8c8268c1b07fa04e45e089d38256274a4dec001225e0b5462c8c03056602b43088613137a31c47f98c7322ce31ec578c55b0c3e2b32555c221056600440098125072607624dec001225e41fc16a8c59044204fc01f809b0cb21cfc36780ad014a184463c8367137a0d1417982f9227526f605685170a3230d216ac2d5038a309a360cff3194d1a263148b5c8b0300048978c5b20fe02b4052803f0c2200c40b4801503aa0bcc2ad90fc85ab00040568c3f0b3200244de82d505d632242d18c8685ab30fc00080ad0b32002417889bd046a44bc81e86150c262aac16a8c1318d2282c107816d000244bc89e8c13027e02a401f81ab04fa0a541688bf70d121b0216ac001015a02a40528611037e0b540d5915d220200a40b6855b227d0b56000912f20fe04fc01f85810136196c39786c30caa1d2433d861104fa0b54168857921e62b7c08c815c95570004897907f027e00fc6028c89205a16062bd858115e126f600080ad187e166400482f1225e184430989bd04622bd45708aab15da07346348c0118b6188c08e8119059a31940ab911d17c526f6000912f015a30fc2cc8009207a0bc409f803f0c2e185488782eb21ee3014038812b027208444de510fa0fe184c3528af515562bb42c4913d191143de05682eb1912443c1ea83d921ed443e1758c05000244bc83f813f007e40b604d81bf0cb230cc887873f205a2f9c334827d224530fe30a8c3f0b5d42868508ca307a232aa8a8cc8502ae2f9a61fd15102b230fa8bcc65501354546178915122f2184c0e282311822321c159891ca2fb41346405179800245c68979170a2a30004897915122e3071463351518c2a0004897915104224134056859d0a56167c83f813f007e085c61f8159228e45c41758c0b181a0f443525171842e1854000912f22a20844826859f20fe04fc01f86110c260bc48a382eb05661a945528aa90722455e0e28ca8a2a30004897861317ae0bc48a381c51822282c6335147838a321a505c2eb0566282a887cc33052a40b281ed16b0436316a61fc001187e40b414a828f02b5000681e910f015a442400050af817616ac60d503d800206e40de822f18f101467f98c7e800300040aa80511927324c1138229188d324e62b8225191101468b8800102aa4544052861300a2315c6148c891962324c63481e302de06d46204c939826019409f803f207a026c32b874b0d2219cc05680a1014a1844159816b03a60794820811f0246000c24e8cab07460ea48538c31a09a2f3a028d171000205548a8861100a2314c6428c0f186231941598c9307aa0f6431bc637194d324e6188c6502d6303c032813f015a029401f86110136195c32c874b0e7e1a4436781d90ab6329c7f983a7193a0bcc180851f22ae324a618c0a50c2618760f1816f036a30f2028d1710002055409f803f0c220f6c85782f100a2451c032809b0cb21cfc367861d1862305c6238c4f188a188c8bc4c31837206d4618517985d612745724051a15e01448a3cbff0372300a857c3db22e204fc05680a5007e18448a390f317fe452c83f8c011faa026c2ad8ff3074e19648578c0b05e60c0439f8c070d9e455a8a5d12d036a2ff28a3c051228e305c0da914aa28f0f6c8b8813f007e))) (q (q (ReplayFast.packedGroup 6 0xee11786c902ae0564002811d000244bc83f813f015a00fc3088613024e30bc16a831d1fe630f487a80d305662b0c56081250b1219d461489a90e7e04ac1c586390cd22f3c8918ab5007640d218ecc21184e428216ac127185e08bc0568001023a1b240ac8a7502ae001416a912f20fe04fc050803f0c22026c32a86570e921d2c32386730d221b5c578831d1fe6416c06981250566307464091150736001c029505b97ce2fc481dcaab07350c7663f82b3063930be11780ad00020474364815914ea44bc2c08c2e8d93000436480ad023a29d483d82d48d9308bc00082d5023a40ec002912f20fe04fc01f809b20f6196c39787070cae1d2c36b86910ce641fc09f861120b6048c09080110d920acc63f8c891fe60e6c64046c98cb61cbc38386c8a0b704fc05080a50c22049c3648af120b631fc60e8ff3025632045e1855b07320ea4045505b8c22184c159831d15862b047f990418c464592578cc291912410415981e5024a003c0e946c998b631945e28c688cbf197c04d46498566184c578415b97e612745f84005823a000409f80ad0c22056c0ac8157000a29d43648bd501323fcc8b390f5056630f43188648987b2fdc1ea8bf08133055c0ac811d000244bc83f813f1842417404c4bd5a25e317c8b3858094eb29d4110822318fe459c6444a75a25e316c62f9167187d1b26002815b02ae056408e8001225e41fc09f80ad007e184404d86570e9619cc34880991fe6459c34986c9023e003c06981d921022fda364c15b000a1a4c32a87490cf6056409f82b302be3072349c6590e7e19a432a87490cf60564000912f18b643dc60c409997de317c63f80d3225100160ad8157000a08bc04c8649a22e30a204cc001225e04742c08099022e046409382d520fe04fc05680a1015200fc09586c907aa42dc5f88bc9192e44445ea8c3b03ca00c40b481d30d261cfc31c86490cd2005402982d105e60d6c22783508d9304ac04c81170232184c4d49041179e0e441c481e5040a2adc0eb8c4100761a4c2c2c73f0c71160686c83d518d100160ad8159000244bc2c08005072f30fc8b0400582b605642c08119024e047416a8001225e41fc09f80a1014a00fc308809b0caa195c32c87490e961cfc323867b0ce61a4436b8669185e0c747f98005185216146118aab0ab60e5c0eb83a900f207940478bb8800b0464093815702b20b54000912f20fe04fc01f812b0d92448c13e8163187a00142ad82ed19010016000912f20fe00fc0ec8a75000a44540294c3d85da3222364cbb322221b2218ec127184204ac5e3911117aa0c7461c4c2f800244bc83f813f007e026c32c873f0cd219543a4867b023a0b5462d90d918d243f4888915a8b03049c08e82d5000202b42ce9167184204ac5e3911122b1056e08e82d5000244bc83f813f007e184c0c1903b0b02056c11789b70446026c32a86590e921cfc33d8669185e30f45f99079184930f66178001225e04740c1858102b608bc4db822305aa40ec83f813f0c22127461e8ff31846416c5f84c3d823a0004897907f027e308482d8bee985f0004897907f05aa047481d813f007e060c2c0815b045e26dc111809b0cae1d2c3488611024e046461e8c2f193930f608c8127000244bc83f82d5023a40ec09f803f030616040ad822f136e088c04d86590e7e1b3c32b874b0d22184424e90851fe6308c5f8812b179244445ea81e51879421624e80ad1842325c613c12b216d160600082d5023a40ec897818320fe04fc01f861102aa160415982210136309c32b874b0ce61a44117811f001e074c0ec81e5210a32746588ff322c94216000912f20fe04fc01f809b0cb61cbc361811d05aa028424e89a90c464574169503b815a18448849153193a45a43604c27824e0004897811d030605542c08221056641fc09f803f0c22026c32b874b0d2208bc6138c9d196230be6128ff30256329c5e5855b17aa07940eb4c278b020acc24e89a917d7188c30989309353184481d45818c2231fc6428ff3093a32020c1d0d9093a319208ec001225e41fc09f803f045e309c08e8c13180230bc111809a823b060c1178001225e1844309811d0b022b044d4815918b632248af855b190126a6308811d0c2616045608ac3135208bc19d85cf0b8e056c4db85830a5e2afa2c0c11d1352060c09f858117d605642c2863117cd2fae4d48c27045e0004897907f027e00fc0ad89b717d6026c111915101a62f8a5f5c581210a034c5f54581822e160208ed13b1352060c613822f000244bc83f813f007e04748bf809b22ee0cec30885c70ba211c40ad910f136d45fe4d48001225e41fc09f803f0caa195c3a4874b0c8e19cc090800301a6014c1b38bf4823b44ec4d48183184e08bc000912f20fe04fc01f811d210a026c8a8917782b2458662d822319114546000912f027e02b4052803f0c22056c4db822317c6319422b849d05a2318433583a70e5e0bcc18086d106860d8462e5085830604fc32a87490cf642140af8584a10b196439f86690caa1d2433d89a9030604fc01f861302b642145f5907982ba41e48914beb9352309c00080ad015202943088bf3093a2fc41d38c3506022faa4d4c183184e08bc000912f20fe04fc01f80f902aa454462d8c890446026c32b874b0dae457c4d48c80a2bf0004897907f184e04fc01f8183045e) (ReplayFast.packedGroup 6 0xfc309809b0cb21cfc3348beb18a60b9c13e829b22462fca32ec22f00ca052c32e422f816608ba32eccb1044618447f98c9d07b201bc01f809b0caa1d24326865d18ee41341ee83ff1795163e04c82d318ca01bc81b8c530cba163a169c09905a602e46124c158a322b22518cc531962173c2e38613193a14e430ec51f15910b4e65780991962329c1ea8065000200fc30982d3190a18746328223182a314c173827d0536421c518815a982b02645f5c58f157700043098a8d85de0b8a30ec61300da40dc30e8c5285a732bc04c8cb105a644bc3248c6485a732bc04c8cb107aa01940a5803f0452026c32b874b0d22314c1698c650ab60acc0b581d885a702646298caf19620f54032814b007e08a404d82d30b1f06e463b42d380da195c3a586350caa1d24326809900ca00fc30981fd03be078c5e581e502ce00b408ecc2f00f60e3408bc1170029026665780010b1e026455d82d3151a02cc08e818300112a3604c8caf0b1e2aec1698c89044601bc8a9814d00ca00fc308809b0caa1d243268c5d001231ac840811c87ff07a454642d3829a019415982d301662fac61842d38442012c0e486111fe601bc8a98001007e1854309809b0cb61cbc361865d210a188c169904d1f9e0f7460a8211074602bc5678a1307fe08dc6378ab306c231c2842d153044200fc04d86550e92193463d806f0c2230c4840c1e907ba2a365468c2ea0f3028c1254c49989a30d628c8c549577163c0008abb030630d255dc099195e2aec64482230c22163c7f9806f22a60534032803f0136195432c87490e7e193462e905d209a3f3c1ee83a3074e0ea41798c490a3e45ec60b505d989a40e60dc8c7098bb19742c7418380de18440c14abb995e171c308858f1fe6173c29c80990002184c1598abb0c462b2c5668577159e30561ee905c957726e432ec61100de00040c1c3dd019230541d340998c22163c7f98caf22a6053403280010b8e184c2e8865d19123174897818318b60b9c171809904fa0a6c1748be308e230640698457223a42fc08c8abb0b162af262ecc5d0b1e01bc308861320f132264db8c8898bb1974308858f1fe632bc8a9814d00ca00fc6348c4318b6089c04c909f0cd2000430982e704fa40e485e8be2986b413484049b998ae20560dc8c7a8cbb163c0378caf22a60534032803f0c22026432e804b225e060c61f809b1f9e0f7462e8c35074d026603780010c2602c4059809903c6006c4dc465d995e0b0c64986110b1e01bc8a9814d00ca00fc309809b0caa1d24326865d102a41e60f1802921c130be016807e902b188c657915300ca05341618c93007e026c32a87490c9a171c308858f1fe6173c29c806f0c26060c621851f1596046404c83dd005a2a3403e465d80de0194308861318d2077c0f181e5005205bc1d28c4107520ee4018807f179d163e657849d1956454c0a68065000200fc309907918c2088c2c7881519020b9c13e865d0136196432d873f0e5e19a4361908521ed205663086130566188c40b8815015e0324617458f995e1274655907918c2088c8a9814d00ca00fc2c7809b0cbb02e4611458f995e127483c8c61029a000401f86130cb21cfc334858f21fa32022c7c65d0e121cc432d872f0d8632ac1119153029a0acc31182d305d2163c63982eb1845163e1ef8c97014632ac125859f0b1e445628c8ca8a21f32ac2e785c70c26443a83cc49d20f1443e29c90b1159543de0008613189e443c64090f705c5443e111814d22ea308a83cc61300da41e287ec2e705c609f487b9085189d43de0dc82ef18e541e681b81e3189e05bc0da8c3a8d9301bc1f48611074e00743648598995f0f8c83c85990b5631dc0e28caea15f050461250858536448c0ad5081817602cc5e04c49807e1b3c1a28361189206e4637505d8c22417283cc49d000218441f18599206a417603783a7003a1b2281ac3e30b3216ac8ab8c728d27184c03681e300361a4a617cc7318c20b0c30a86130186308c1788c2797920844505c1e914151b26308806f0d920e8a349c6150c2601b40ef81e3015e05bc3494c1f889e042260ac01d015d2bc60f38bd6937b0f8c2e785c70c260b9c2ce829b0a691b2620280ae8d27030c10a46418c2601b40f180290c220fa41d3463187c6173c2e3806d206e001629a859c800302b400280bb016600046018bb7209a44248aa42f78b32459c2d58c7085ab17442e3833b08e2184462d8be318ca31a422b8623168508be8268bca823b32145e1849d22f902666328bbf093a45b2049c5ab18b1000600280b301720004897861118322ee48268c23013230a42ad8093058626f424e89908127001405c80b3177241346118001225e306404c8c290ab618443098c1d01260acc17b8ac1183e0e341e18ab68127001405c80b3177241346118001225e306404c8c290ab602ec60d809320fe185c60e914f056630940ab8bdd01a604748938c15026e05b410290e8823b00fc01881690c82076204cc005017202b48578598800b00040568611023a00146058ff322ce455201dc2b302490016002811d000244bc83f813f015a00fc30886130d9205640ab8a75045e00ec04c8ff305aa1a4c339874b0cae026c61e90f505662b0c56086310b1230a2349c1210246034c1598be685ab02b4000811d02b229d4897907f027e00fc2c086930135)) (q (ReplayFast.packedGroup 6 0x1d2439f86470d9e014c0038342937b0cec30880990002136c01885c70ba2137c23689bd228e31aa365c113195a00c404c8065007e1b2c64483d9156e2834367873f0cb2026c0a08c1b0372305a365c33b195a0012089c33b0c2202640008cad09b600c4032803f0b8e184c2e881130306442464490a11016088c648809b187e1b2c6404c918c2605048598c1d05360b9a61fc2f90096113c000803f0cb21cfc36783490a2e06b401089d78192274a405d12f0c22136c2e386130ba2316c365c4df05ce0a6c2364113867632b4018809900ca000401f800519120f6461f8ab70d9e1cfc32c809b0282044c0c18c22822700c419d8cad000a32241ec8065000230fc01f8099156e1b3c39f86590136044c08d81410d961d2432686170c260e1c40583b900e200b403e838f0272275a55bc3d90676184400084db089e00fc55b82f305f231448588ca5068d314630883a780de0e9a61fc613151a324a55bc3d90c22000426d844f007e0d0c1a483650a3e3142506c21d044e3112018c0990002174c2e38613058600c405880b9017602cc60d83b905662ee40358a0d07c2274c85b8c231842305c0269091213e0a745ee8c2915630a04509c55b14d1283601880b901662ee403580bb18360ee415980b1000232b44e9904d1015274e02580ae90170cec2e785c70c26001429c8c231852305c2ad861c877330640fe8bb8800b173c2e380048063026400086110c2a184c01881c90566202c1c3806f1fe60f9c1d18ab70772060c63890b7217a43f403881e9135216241088a1287732adc000880b00620acc1ec86c9077108de037861107ce0e9c180801d00020e8c15981c905861854309909f209a137c20083fb04220bc44e98c311562283411b8a9e98630d941b08c9093a7185c09c861318de2f0460d836113a50ee6037861101320f9c1d383010746185c3098c95077230c41b083fb185204e44e94ab78c220264000880b07ce136c227806f074e0c0417983a307523fcc01882210296019401f809b0caa19643a4873f0c9a1b3c55b8c8b0066060c63890b703d201fa55bc03f06860d941b084df1921202e01882b3029602640328001007e184461f83cf09b6113c650880b192e01348488bf101a603f433386690e921cfc33d8675023e308c0b1812b05d62f24639806b0c69202e0188c3f00020f3c159861307120e4455b880b101a100c05750fd8586184c6388c2105e243de1758aa8a17b10042cc509f8b9e171c2ce86350a69328619d83d1206a428261fc0310442052c04c8065000200fc308809b0cb21cfc3348c3f1942192464b909107d6427c5f84ca1987e00c41108065029600fc04d86590e7e19a404c903921e242f48b3910918e2071465050f18c22000481c84db089e00fc87090eb81a603f285ec09900620884032814b007e026c32c873f0cd20acc85790bd21d54386651909117ed08be0a58065045d42f681c82c30002174c2e386132212328c02690910c6a0a745fb908185021fb281cc3eb07de328a61fc031044201940a5803f0136196439f86cf013200043088c3f0c9232b426d844f194a44541a34ca586ca137c6524cad87c2026261fcc3f206a32aa61fc031044201940a5803f0136196439f86cf0cae1d2c348867301322aac08b4bf386ca32b208bc001007e18441f084db089e0d0c1a483650a2e16745f940318296026403286110c2600c403783e7074e00a408b81e3102b00041c390d907b21b2463441178c220f9c03783a70052184c0f1861100020f9c03783a705e60e1c01f90d9022e1b3c39f865901361b2461f403181320004049881500620f6485083d50b0201340369037218606e431a8c7280632054114814b01320194000803f0c22026c32c873f0d9e19a4018912f18c2317462f909107d6427c5f14c5da25e0be41f08117800200fc30884db089e0d0c1b28c5c80632054114814b0132420401881170132052c1148065007e026c32c873f0cd240e4857c001007e1844626909107d62f8484fc4db01a6113c07e5087807e452407f8be4a073000481c83eb0d25045e114814b022e313c0dc8c72822f019408b8bbb1889314626f8c50977701b430981e302de43c208bc2f9007e026c32c873f0d9e00043089086806301b4032803f013602640008613225a07f40ef81e303ca006c0b381170c6a00c464b463587d6047606480ae8063195c3a586350caa1d243268065007e30e45e380310239045e032803f0136195c3a586350caa1d243268bbb006206d46278bbd05f2045a5ddc6570e9618d432a87490c9a019401f8c3b17760be40168117822e01ea840c22900ca052c01f809b0cb21cfc36780010c223184621909f18be42441f5908117c5427e000803f0c220be4843c51f0692113c842c3e109b5205604c809318d201b481b8c5704362052840c4db01a60a04657c44f217d2fce26f8cac843731a4036903718ae06d48a240938296019401f83ef210244bc8b3859918be32bc5f986cf0e7e196404d821b0125420600083ef05a61a4c62181b918b132be2c7863118bd163e19d83d10b1d318e10d822518892fce308800107de136c227803f17e60be48b7834898bb137c6314bf38676163e3188c6085a70fbc884422f81a60a0485f40998c2232bc04c82d31fe632742c7822f0cba32148578beb9962088c1ec80650002) (q (ReplayFast.packedGroup 6 0xe5c17182e705d209f414d811705ee26dc0d080c9030602bc03588750272156c3d28c2302562f220d0c00118322f8c06480d3015e4474035812b177d045e032803f022e0684111809b0cb21cfc33483df0e990e5e01d804f225e012c115803100ca000401f82d305ee29d404d86590e7e19a4333887f0b160e5a333cc890192060c333458b8c22184c5ac43978c2231a462d8623019226a2169c3e107c6045c0d082d3043621c2169c3df18fd086e30886130566188c56141a187c60f7c651411787be317a01dc04f225e00c403280010c22184c19d803b05860b9c13e829b043644244db81a101a6045c16984db1016113c11190be843700ec02780010c260b9c14d827d225e00c41f189b70342045c1f082d2822f0cec2e385d1098611c408b41a18076013c000861305ce0a6c897803100ca00fc5f1818304462fc404d86c120ba195a08bc0650c22034c22b8b3f1686162c85f403b809e44bc0188065000200fc5459109072e026c32b86590e961cfc36b86cf151e086c01d865d0306068465282f90d82045a10dc065007e013c8978a8b22120e5c04d804b00620004308861304362d66159880502392a2e027912f00ca00fc54583e3072e026c5ac83e119092d6632b874b0dae0f8c027912f07c21972545c04f225e00c40328001007e0f8c1cb809b0cae1d2c36b8a8b151f316c64481830d823202545c065007e026c01886110c2642f410dc65b0e5e1c1c0188bc5043521fe897804b00620004308861310e2136c878818310e60acc56088050ab618d464b4873889e00fc62f846521d62f8a438c6110c2632746328cb11fe60acc8b98ca68077196439f86cf0cae1d2c36b8673009e44bc0188065000200fc308865d09b6113c0c183430342004401d465d806201946588c650cba1b04653474da2462fba360c2f907350b4e5f58c6485a3052c64841a18cb21cfc367912f18ba3182028c14b029a3212027c0010c262a3401880010c22013c06481a1079e442487a82d300a1068602780c900620194000803f0c2206846428c1d07c2050488484db19260b4c227809b18fe1964848873f17ce19a416841a1809e032401880010c2205340d0910919120b4c63f804d1fe6199e64080af0c771844036874d10e90b4e6448c470c22173c2e3833b0a3e14e44388873015d06860278c4700ca00fc1ee83df07c6320463f8c9319120be428f809b0cb21cfc367834506ce321a027c031000218442e985c70296013c31d82d30d820c747f99091053a30f416381a121860a045478589151506868788667034230a218ec611079e00c430b90a100de0e8c8268fcf09be0fec09c8c8b063a326c1b589e48d83000419d8183214118ee1e786110c76454c65883d907aa1b04641463b879e4422027c14b00ca00fc31d83e105a6324c04d86590e7e1b3c334804f156e42bc31d83e10296019401f800100620b4c649809b0cb21cfc3678669009e2adc32a87490cf6184426d844f0ba6171c117887f21220a745ee82c702c521fe610815f036a049c0958c3922222f1a027c6110002136c227803f21e2137c5f9804e8d0f08fc0ef463b80620004308863b22121a1c6298c570c46032443f89a9910202ba343c14b00ca00fc31d91091926026c32d872f0e0e00c430886130d0e0cec7f989a916b20acc560904115852d66026800116b2319461ac0c920852d660a5803117892aae095902c9353052c032803f0136195c3a586d70d2219cc01886110c26086c4d480c9056605ac5558395100a048c0e983a900f2049c0f2808f179d1a1e01880010c22173c2e386130a72320c86e851f10e22d5c55f8b5b0566188c2bc8c65187e2d6231dc3e319261a1c1ef863a8d0f00c430885cf0b8e0cec29c868718a6315c3118c3516b51a1e0a58065007e026c32c873f0d0e029c01886110c26437428f8abf16b60acc166862318ca425c0d350dd806218443098cb1043642f6159909f8c422b0a845c6cd20bb1d2c36b504380da02ba656c06f0745320e30885cf0b8e184c64e8ca30a72188c5ad8ac316ba21fc2bb82b316c2317c61fc61300da077c120c241015d26f631184cc8c7700c43088613193a3134651862315860acc62f912d036a30e2089cc4303fa2ef204ccc570a3a32ca027c33b06860d1c17982f918a242c465540318002184c018804f017202ec60e8a8d1835013e0008613009e410c04c804f225e044c65680310c2231fc6358ff322ce40f487a89bc8133013c0008cad0c2e184c06489d300d61d7409c81190ead013e08980990002320c2ba8c3f2116283482e9091216618ec02781b9211d013e2ba8065007e026c32a87490cf6013a168c0d305a1013e000804f0c260b8c17490dd02c6306a845cabb187f320c2ba81130062184463f8c3f1fe643d2641ccad006232246418c95991216742cc80010c260b9c17185cf0b8e102c1518535009a02bc3c986250f15320e04c8031195a184400084db2212044c2278065188e31fc6358c1d1fe642443499061028232045f38c5b137a0e44069816b05a2199c33587490e5e19ec34a815f0232076261fcc93137b044c04c8611000232b426d844f0062019401f8c7f21222f9c06981490d97026c84580fc822702643088001195a136c227803100ca00fc08986cb137a322400483d918d6320c60e821d06ca050404d86550cb2) (ReplayFast.packedGroup 6 0xf448b38c7e85a700fc32c873f0cd241da0d0c1a117ed0b1e6398c590ab631ea009c281020100060008013180607146084183a2d640f462c4001858e442c897801321e6000460981831fa90b1e00081832216004c8798c1317fe452c7ea41a18ab62f8a08bcc690a3e310a05dc2251885024e83286468063054c6074013802602e405d8c1b1576004c05c8031183902266238c890c22173c2e3853918fe147c5ab40318062004c05d80b91836004c05980b9077100ee83986cc80630acc01886110c262492009c03b0026022408b89b70012024c0dc90c2822f022400980010c2615d4173828f05860f3c64a4089802600ec01886110c26022408b809303420acc5608ac30b120bc4614823785d62a920d0c013022e454c30890f5191232147f983d90639045e0448013079e000408b804b22ce1b240d08c7f07a232020d0c3cf0b32000436480310c22184c1599035158220141c580af080a2ad208bc1170e9a068408b8089007600c400086110ba6171c30982b3046e0bc40cf8aa5053a0bac8488c20846f08dc08b81b918a508de0098117037243020d0c1170112004c1e780310c2e18441e883d7034232146408c1d00de41347e783a309be0fec09c8bc3186204ac4f241a180260f5c1e8803b00620acc0d08237194106860e486110c2a184c653904d04222f2c0f48a0e822f004c1e7803b0002045c17b86c907a231ca08bc03b18d6022400980310002174c2e3811718e218d41e98c7721220bc414e819f858e067a08bc01300760f441eb8c73046e31da044c013007600c400086110ba6171c04491530126045c1ec83d50b0201b481b81a1063a0bc488b8ff321220a7464082eb033d06863088636822f31a403690372091024e8478c7a8113004c01d80010112316c08b90d9070e0f4c0498c64822f20542c74089879e1a4a009c0130002184c173828f022e162c8084013822e00ec0188065000200fc3088465034244bc81e809b0cae1d2c33986910dae0e5c16a808905a6322463f8ff3190218ec2ad839b0732004400983a90242075409381e503d22f0c061808e85a70b4c81e846500ca184430982b3158220140928123001e034c09381d303ca07a485b880320b6086c2ad88712122325a044c2d5072e1194032803f022e00ec0d0912f207a026c32b874b0dae19543a4864d006218440448c890d823204037904d07ba0ffc5e1408985aa0e5c2328065007e045c01d81a1225e40f404d86590e7e1b3c32b874b0dae1a4433980310002184430982b315822b0c402812502460044007812703a607940f480891006086c2c1865d0692113c26d4803a15a2f3a044c6130c2200c4159880500ca028c1f083dd0cba022489f42d5872e1194032803f022e00ec0d0912f207a026c32d872f0e0e196439f866900620004308861518d2316c16a82d31006136c43886230b5e319c2d18b60900731a4018844f10e626f443842d5900606848978c5b072e119408b803b207a00c400082d5058e0bc40cf42d5a25e0194308827d052a0b545f184db01a632ba401c1a1225e316c1cb8c6908ca019401f8117007640f404d865b0e5e1c1c32b874b0dae00c41f08bc50cb90e5e2328065007e045c01d81a1225e40f404d86570e961a443399171228e012c01880650002184430982b3100a049400781d303d20f8c05780c3038a2f320d0c1170e9a200c2328065007e0e5c649809b0cb21cfc334803b006218542c58c57215e06846294803872e045c19d880310160acc3a6480b8b8e173c29c803b006218443098ac115862afc2c189b89007045c2c58bbb1885162e0dc8116872f119408b803b0b1645ac1cb874d8372311a1cbc065007e026c32b874b0d2219cc08b80310c22184c1598805024a048c007812703a607940f481b9072d162e1f181170076162c0dc8c428ccf0f8c2cc44658296050460e4397a15a2ef208bc03b022e0e5c004905f18890e5e08b803b07c631e41cb82f7037a31121cbc00107c6167430982e70b9e171c19d828f0a69045e01d803100ca00fc635814b0cce31ec114809b0cae19643a5873f0ce61a4436b8669022e31c431a8397225e40ec62c439787be31ac63d814b00621854622846518ee068631185af0c222d742e785c716c215dc2988b5a822f00ec635814b00ca00fc3338c7b0452026c32c873f0d9e195c3a586d700620e5c8978c590342045c1b2865d09be31d21cbcc7b072e0f8455b4667807631ac0a583e30cce44bc17b8c5903420d9c63c466780760f8c635814b00620194000803f0c22184c6318c450136195c32c874b0e7e19cc334866718e21a4c2329131213e31da333c03b18d6052c0188065067618c462c913103420494091836506c2032c067812718ea31bc5ec844101e118d6308907c88cb000430884db08ca113c843458b80021a4a1cbc33b0b8e173c29c861118d6311463d8c7705a3188c28f8b5a8343019401f803b22d6026c32c873f0d9e195c3a58673039200c400086110c2644c44018125019600440698343183e2f9208bcc6b043631ea027cc93141a415201dc03100021844115804f009644bc01d83cf022e2f5417b81a11912032405788810b1221d20d0d15300620004308861310e20acc18e88050c69045e1e7833b03064424850403b809e0004168804f225e012c11580310002185c30886130076))))) (q (q (q (ReplayFast.packedGroup 6 0x318c08d421b98c6310c021821a80ff00043098bad172a2e3c2ad82b321ed01ce62c864918f5015e002807300da184c0f1816f0036173c2e3807f014202b42ce83b900ae0e6a1dcc01b0002173c2e38057172d01fe30a806d0c26077c0f1816f042a006c03f9047073700048688b9280ff00045cb80bf20c501ce0028073189e438c639407380fe02b42ce80a1015200142e985cf0b8e0bc40898157053a01cc159839b00af015c29a439b8002184c5c98b97171e2e2c175828114bd0e4e60b8a0b1779074e30a821100022e541c98b9680ff00140e98c61056600045d0804718e60bc461182eb073202fc02e83ef00b2173c2e3837b080e01fa02ec6110c262a9455680011742011c30b8ca7098a2a8c02e84e28733318463986150c26309a0e9c0050002184430982f103a62e4c6218c45182e011c06382b305d62aa4552838f07462a820e9c00505e20f8c63186110226136c227811b03a60acc1cc803107350e8e1fd80588737137c00086110c262e3c5d290b505d62aa4552838f07222a8411783c307f62e2c5cd8a9f21220d745cf4399800a318c178811b046f00040188b9683a700040188b948237010c0a580650c2e185430982110272086c159816b046e046c1cc8bb903d202dc50881d30722439a1ccc3930566046c30b86150c260bac554838f15420dfc1e643938002184c5c78a0b170508de00090cf172d086e0a580650c2231645df8c19025602dc175816113be277434083911255045e32d809a8227001417880890062185c30a8613042204e408982b3022e046c24e8c2514162f2a08dc6110c262a9450782eb03d22ee208bc6110c26306c5e08c77025612744ea41138c2231645df8c1918ca04ac175849d13b9022600086110c262e545cb8b8f14660acc11b407f8a6a164a018c047208d00163098031014a04fc0028c05181a2ffc0348043044a442c8a68c13225a07f40ef83d517fa2edc0f2803700fe014405a8bfa80ff00045c683ab06fe301a002c07f006200045cc8005014202a41bd800100b22e6203fc07f000a000486f8ba080ff442c64980050062029430b85d30b9e171c309807f053a022489681fd03c604e4014811300ca00043088b9317162eb45c78b911706010c14083d5006e04ac05a89cb214e0e3c4e34089806201fc88585d30b8e0a748868088822714c47e8407fa2160014018815700fe0dec05080a900b101fe0008617175a28cc5d38b8f04362e540fe813915562e0a039c0a10152000402a8b94800b00c40028001221a2e62002c5c7006202b400285cf0a7202942e9861300e6313c65590b1072602b40028cab2162171c2e785390c2e18440ab8ca70c46443c5ad82b3023231844fc81fd027101ce01880ad000a171c2e785392132019405286170ba6184c039829d0732045c0e4912d03fa077c0f1813903ca059c08d839b189a2f8460b811318560be4069812b006e02d400a807f00f50e6e1408bdf036e2fd208dc11b189242ec08dc6110c26299c54481191391045e2e385cf0a72184c08b811b189a310c62a82b30ab630521ccc5c70b9e14e430b86110c26315c5fb8ca3050232cc28e8a67151244f408c81fd027227221c9c29d17e20a045338a93152e0acc164857918c229cc3438a9482370a041dc82b317c5045e309811701330acc509408980022e54159839a80e700c40568005014a184c0ab8089013201cc1cc8c64806300c40008393173100c6309803100da078c00d811b072f03241ef80ae872700c4036861300e701cc0f1438b8c562d8208dc613006201b40f1801b02360bde06482d187c202ba08dd10b0c2600c403681e3011201ce06280728113171c2e78539000218445c98bad173e28cc1688ba680ff1614328407380360152028d0a500fd00c62e785c70c2601cc018914d029605240288c81188e316c6448be72122156c29c8c7f0112147c08d8ac880630e2c602814f00620bdc5ed438b829605240288be705ef424417b4073a0fe00041c5910b229a0e5c232804d00e62e6405dc0c500ad01ce2e985c7053a02ec3088613056601cc6278bf11956010c0b580d3050229ac53486230b06329c0d383eb09b61a2c22787090cda0402039c5d30b8e0a7405d833b05660e6c062807307460a043248bf680e70acc30886130fd61fb45328a69072212740d0855b0726034c62b8cb1207205ac26d844f045e040433586690e5e1cfc31e86950cea00540e9811f00e60794093903e88cb00042328ff5173111962e3910b0b9e14e41cb914d0ba60e2c14e8613056611946278bf1195642c41408a6688cb0e5c885914d0566174c2e3838b053a02641cd83e1018a011c30885c70ba2136c236805d891601721ffc9c3059627421dcc61305022fbc5fb81a10c390e8e3248c56873700043098b9317162ac45d64397a216174c2e3838b053a00045ca8c5b18862f8c02380c50502015c08bcc690b9e171c62f8539022e187c54b438b872e442c8a6838b0735026615986130132156c5668623146102662e385cf0a72328c658849d0c22184c159821b01322afa1cdc0010c22173c2e3861317262e645d08bad0566156c5608a33212214e430e8b9e873331a42e785c718be14e408b90d6872f00045ca838b818a0c760248054817702ec110821f188d02ee05d8c5a85ef0fbc00242d3807e0b4c04d42d5879e) (ReplayFast.packedGroup 6 0x75a05dc5dd017519b63a2871e8cd71d1437a46698e8a1c4a2c0c73f0b01199639f86f88cbb1cfc332465b8e9245e232cc6c70d7d195e36386b08cab1b1c35146518d8e1a3a324c70d0e05191e38686f08c7b1c34373463b8e1a19e231cc7350e5118de39a87208c6b1cd437246338e6a1c522c2c74f0b09187e3a787228c3b1d3c38d460f8d8a1cca2e0c6c50e1516f638487308b471cbc38345938e5e1bea2c7c72f0d01162e39e85bc8b131cec2de45858e6e16f200ac63d0029160631c80148a2b034c02090568a2701b4802439f80de0e7a048c06b01210236035808c8a1f177c287427b8bc609ea0d5c04b03550e8603783a0874b01bc1d241af809606ba0d6c04b035906c602581b083c701b40f141dd80da07720f0c06d03c10af630982bc888f178422344a98c2212a2255c611095512b630884ac894f18442534353809a0d4a083c049020d0436024810c821f0124087408b80d6022a047c06b011d042e024810a82130124084450d8bbe1432288c5df0a29123e2ef851088cb177c289444d8bc21132224c5e1089111162f084448897178422542bf8c260afa15dc61305750d56026835486af01341ab4351809a0d4201bc387006d015e036805687df000486243b98bf240321d1c3071fc90e6e0008bac873300045d3439380022e921c8c00117410d660008b9e85db00045cd42eb80022e5a16ac00117290b460008b92858f00045c8423780022e3a117c0011715086e0008b8683fb00045c141df80022e320ecc0011731074e0008baa834333940968cca833f012451541838d5a056e39a869e823715b430d40bb891e17ec307409b813604ac0948db6813737840968e3880b3019c0a582b300b2047a04cc04d06b101660ec911b0ced015636286de806f3fd401b80050c260bbc17181590002184451980ba806f0264002861305de0b8c0ac80a101524504859806900b244b40fe905103ca01540008b8d171e28cc5c88b8301a600dc09580b500f6048432687490ce101667fa800100b10266002861305de0b8c0ac91410c222f6c0ad809b013202ee3448ade813700148a0861305de0b8c0ac8bdb02b62f7430b861103fa04e45d9812b13ba18a44fa4099a2160682044c063016e07b401b807a80ff033407d4059972a442c2ad8bac80af184c0f140138082010c5f04005800a00048678b8c800b0014897907f00960004009807f1732320462d80571912156c0638059191231ac0008b990b9e171c30a837b0b5e321c2978c7f0b462dc202bcc6b183a02f40a08001173244bc0c1805705aa31fc02282f90136196439f86cf07c6167428b8c87068a0d7c1bf8c7c80ff0014000807f01122e8203fc00500260bc403f80898096433203fd12f000218443098b95172e2e3c04481d3056601fc17583ef00ae2aa45528599173e0e3c5508bab07fa0f0c54f835f1735004e002912f009600042e085cf0b8e185488580131732320462d8c890ab602ec63f852f190e06b428c816d06fe30cc2878c7d09f62d92009d10b000a44bc02580010b82173c2e386150c26004c5d08c6119560acc05d8c970a5e32a40d6851902da0dfc61d850f191a13ec5624013a2160014009809882270d2c2364099a25e00045d686491729015e1f691668027031483a4005800a004c5ff8c0303763042009c013000a015c6234073808e016202ec3ef0b31015e63581bb190d004e02b800518c6052c03285d30b8e184c1788013014a01746278c731956308c02182eb017a01cc6538157053a2fc4880828114be29dc15985890af2318453886a480bb004c052800505e2015c309805d02ae02640ef821b0402044c60b90cb1835044e0f285d30b8e0a740cf8c630296019408982eb017a44041c8811b045e2f8402085a50d4908be88080430d4a15e40d98a7705022f7a08dcc5703663102089c5d30b8e0a746228c7b22920bb411740998ba6171c14e82f118c6184c089811b182e30646148bdd0502026208dc19f0296019417580bd22020e440d080410136196c39786c30236156c1d18c428237052c62b8c6905023f62089c613058e44c48a1405d800a015c089839318f6046c63b4013800a0bc402b8c630296019400080131742313c6398cab1846010c17580bd00ba01b411b807107361a04397865b204e026a11bcc73184602f40328617179204e409589e113be16248294073984632ac0a580650c22184c8a9862301362b945568655023218ca02ecc7318460bac0008ba1008e0bc46308399056601ac05f82d100b9004e002805700e608dc1c9821b002600040188b8e87470a04117c61f14ed004e0368c630296019400082eb017a004c62b8b9321860e6c340872f0cb6026c020909921222f82009c0bd05d601b40a580650086004c1ea809b0caa1d2433d839b0296019405e804307aa026c32c873f0d9e000430883e109b6113c1178b8b212242545cf4013808602f4175806d029601940008611175a0f8426d844f073619fc340873f0e5e19a432d809b07a243840698012873702fc0238161024e0e8c0454393800a0bc402b821b006200043088bad171e28cc5d382eb0c462b9211bc237043701b430a861320d2077a08dc611093a188c4cb4073800a0bc402b8073022601fc023811b00d602fc168411b800a015c17880730c2e185430982110272086c1c9800505e2)) (q (ReplayFast.packedGroup 6 0x6cc6ab47ef97c61fbc3cc4889830e170e27484fe82631cbc3b6878b17961af42e18131173621e40e6888891470b9c1784889814a0b9c4518b9290f301b45d28879025604b47184879974a01ac0368dad025237623f7c06b00da379c0958ef08b8701bc03680210c36170c2f18b950e9a12b444487ef0fb221e443a488980421d342f1806d0f2e1eac43cc185039a30b23f7c06b02322ed45e8812f17f11af6052806f05ce0012098cbcf17aa02747ee802103ca43a40d5806b02621e643f8811910f21fbc03c86bd1b8521e601081ab03ca02742b685690fe609245f24131979e2f5404e8fdd00420794874813117ca079404e8615172a1eb63918248826300840f290e9013a3f745e78bd51112037c037806d02620bbc1248567108a21bc5e688848263222417882c300d604c40e687ab10922e7c03c8bbd0d7b37140da8cb88263094c15a86bd0c7604c42b3862b0f5904c63d3813110dd1eb63d68879026301b408c813117822ef2444c1e5013a15b42b4824917ca18ac4444be580da061c5de8b9f039a3c4c69881b91e092e7e5cf87aa8edb0a94399876c97c73c5474a82811e092f862a584fe97bf0e3c24f4bdd89122f6e2fd900c97ab01bc5ddc4b117751db65ea875a8eb31d5c3ac80e10ed92f563ab8bd50eb92f667068da30256383a5eac01f054a03bc05282e70f260b345c94bcf803e03c25e6c1cd071e2f347b74bcb89762f2a5e6cea305023cda5e5c06b02712f1e2168bc584da2f0e32b86f28e6701ac00f873302692f060f68ee2977b01ac0368dc31d9a07a47674bbb882e12b25dcc61902712ede5d982811c1a39fc0978dc08e5f02943974bb380d63aec70d812f1b892eb62b58210975718cc27e4ba7830e2ad25d2c06b00da371c75e812f1c39228e3fb82cd11452e8604e8248973f046443a4b9380d62e465c98b911c6604b46ed4b9b8c4a1eca5c9cb931d7d2e661038248972f178c30d4b95803e178c2f080f48ce7014c89286729727387c0978dc8972304a40958db0971f04b46f14a2982ea06b207dd163145203ea0bdc17b02fa176a5c6c06907a6196a5c5cedd07563b625c3cfcf09c212a25c1c1fb15ef05bc0f04af58c56189458e4af395ea2bdc313862915e52bde5c0862f15ed2bd631586250c5a2bd25aec04916b9205625d8485082a2052420c4e90a0520be82182c0905320bc4148319108120be18d8315105d2dc61568b658bf612348064b5d809a11a208fc14901a6047a5adcfcf1b6d2d6606680d31b492d5e1e38a768d9701043654b4382d207ac88f4adf89e62b3630085da95930fac1ab4ac5890a122c1984ac384122b06060808c957f097415d4abb89822ade043813c956b139c27f4ab18a422ab630e870e955712dc30d4aa9896e1112552c41d09512a862ee900d0b8e186a194c41706512a5626883a09527105c2224a8f8b8e4032545c6690e4d2a26278818f0a1d29de061808c87770eec53ac301066129c680685c90a1d29ae32b826a94d3175c2324a658b92403252fc4b1082e111a519c257058128c6375871109fa16dc2154a2b882e112a509c19304f5284620a8448941f0cb42264a0d8dda10aa505c5d50a1a0c0c19849df882a111a4eec61f0d352756197846493a315e42b149cb865a40024e4c4f10055271e03280691016104437fc6ff0dda10b24e1c4f109de00aa4dec0ed04f526e60708130935319540fb492b847e0bc2492c6350e01220612882b890ff01a4033887090e70f8420580ae90e313a42b2481581da111a405c4110945200e03483d50cb51fae17f837506a1054e13c81988297052c0a487ea8297052c74281511dd1052e0a7814b02a63a2a3f5c14d02963ab23a7c04108ae19e47f4810080ff00d402080b50e9e01fc82c864c8e9f04bc03d474d8bc6177c0cc4093897604f2019c03306c20d1404980528e971d2c7bf836b1ef11d2e1b083651ef5165e2d583e30b2d1d2605185988e8b107425784cf094d0e0e1c180728e7f13dc2ed473d897e186a39dc30b0612176a39bc69106611cd61ef83528e6703cc398c4bf02711afe10486be8e5f007c083472982ae041a390c72105c51c8e2d6861a8e430b9438fc25d05811c6e2b582128e2b0b64057471382b23f7a386c487082a0ca2385c1550092418a384c15f00fa193c33e47078d220cd2381c12b02bd1bee0ac84da8d27431c32e908d0d26014a37cc3330deb00a40cc46f187be0d4200ac0fd1fce0052373c0c302660f1404546e585fe0cc236fc02906651b5e0b981968d9f177430d466181fa416433046c984fa42fa363c2b105bd1b1625e861a8d87161435346c187be026235fc3c701191ac61f680ae8d470bfc199469f81860f0c046469585fe0cd2349c0e308ea03f2348c3050606176a1e5c20b07960232347c20b0c351a2e13582850d661a9a02cc12d019e0162169c04b05a50146031805080b3088402c468980ce4482343c0690d811a0602290d48cf30f4c8494677809a407203fc14300fd0e5e02683968ce7018c6174671800228ca029c03f00a5047e032811e83ab019c0ea412180ca0482092c06502490d16022834480f7018c03d4343808a0d0a1a4c04506910d1e02283468247019409141a78086069a080c041020103f602080fc81ff010407f40fb808203ea1cac069072901f6031807c8103018c04041d780ce) (ReplayFast.packedGroup 6 0x1dea62ec56717d51dee5628741009a3e623a0cac506c20d9c3a0804d00963d4c0dc8f7d0b5614cc3bd8fa28e832b141b0836705060d7462e84570ede12343a0878898bb01247574ac586ba0a0c1ad8049003a325462e8331088231bc1b38e1708ae2b143b74c6f808e0d6c00e8331088201246698ceb08ae2b14249855910d131761ae835b003a0064646844118de0cd407982790a1e173c62e4c8d86b631c4023821b0972323264cccd306ce385a433c48510cd325e02680490baa17242384c9586ba0d6c270804d008e0d646388c8c91531bcc2e0c65704e5132e33785c109951d06312862b11510d763a0835b003a006425c84bb096e0cc41ae80f119290d7600c80f1009a011c1ae8ce306d639921aec36506ba338264ac04d008e339c73683611ccd32461ac861a990b0d8c1b48d7e85f70bec6734c8186ce0d9473d47418e820a0a17ec2fd1f2a0dbc7cc42fd86d60bf2634c36106ce0d947cf47418986138a141c35b05061d046348c8506c20d946488c8109ba3e72648c74118d232446424c93973e1412648c35b06c20d946488c8f98e2323a648c36506ce0d84000835b0c36322c7cf4c858e8231a4642800106b6013426e8c9119323eac1b68c8d1f293246634836f06d61d0464284dd00020d6c0268f99193e323630d8c8b8156027c1e08c550819321e1e0861a990b01347d4836f1f59320600e844318ef12e4198477b8a3e1dea634c74118d20d6c055809f009a011c63b840d190232141b183691afe315463a8047009a2e747eb4c859902321463a835b18e2027c055840d18aa3f5a642c04d008e320e6c7835d1b0d320604f835b0156103463a84dd008e2e8c0268d8b06b6186c6cd8c5506be360a63fca7718f715ac30d4c778e8231dc026804718f631f66328d8a98f701340238c791afe0da46c74c79808e0d741b18d8698ef1d046348c7506b60f046388fd698eb02ac054804d009217442e3861108da136a42ac04710aa0baa639c14302c531c600e85e10bbe0cd2634c047009a36346cc83631b3d1d06141835b009a011c00e8c6909be0e646c68d9f06be1d0262ec44118b91d063a08d8498bb31bc62e4af195e20b52637c44118d521560558047003a314441dc037072120a6414883b062e2152634cc6906c20db402684df1f5931a614184df18d131ae00e83350ada0cc23a0c4410e8131a6026804b003231a47cb8f59088203cc13c81b51e5931a61ad836718d211047d04c699f42000400e874098cf177c2b68fca98cb360c1af8d9a8e830cd4198856d18b90bf61b68faa85070a0c023804d19c639bc738836f09be39b2141c28306ce0d9473d84df1cf90a0e0238ce9008e0a0c17dc36319d50a0e02384df19cd09fe28f8227213a426c1a4801105fa0bec85f828304fe182c2c2874080171b4484d8fe7213a002c07e4c6389da143a62fc5d50b9211b2618cc311aa5317600c80f301e2316e2f18fca98b31e2429bc6250f1d14ce29b85c90a65315e62b8ec3025a377a62bc12f0252373262ac01d0ad2159c1994c53a1160e52622c0ab003a3112627c18921f131366248cd7196a04ac66a4c49989232ec0968d06989304bc0948cb8988f062c2824c458ad20e82621c5670a1912ce2598b96988315bc30d4c3f88aa3a4a019c2f5006530f678481bf1e791b0e361826a987706cc0da8d6c9873166429b4c3398663d8c7ac85191ec930ce6198fad0a363eba619c51d0a3e3eea618c1b31add307e60f8334985f147466d47778ef6307c3bb4c2d837634ca615cd1f0376348a614c1bd038a3bd2613c4b50c35309672f8cdd037a393a611c77b0ec20d043b74c218ade144260fc04d009630762768534983703cc0778c19897e111260bcefb03723be260ac0cf025a0482608d0190355049624e81248203052406981008d33035c12c80ee8c1f027c04e85bd860200aa2c6c0bf00e508ce034855b02d608cc0ea86992152183c89982390b1908ce11a82330b7a1632607c48b16ba3f0a380c6390e01301e30f86a6980b23ec46280e112e5300e7228e4708aa38425fec04b035a00840574bfb8c26186a5fcc41517ef180c2ed46c18d820e125fac31908661bbc37986330cae140c2dc826e97e70c645e3c4e909f916ce2d985b5178d2fc618b854d09f926de2ca89b697df1864046813897d713b42864be78c7a1c5a53aca750a192f96301846697c7096c075827a97a315dc275855e979f15c404382109783150c44b4bbd8b3214c2535c4e909fe29ac38c4bb780d601b42b7819304252e960c38504915b00840d545898b121f3e323842a8edb159c30d41318eda1e2c09888ad0c4a1f3a456c62b11592e4e43c8b9305662e92456cb950c4a22b25dac49108892eb627f8b9f8c661ab25cac06b00da08fc5d647f7849e09b2098c76d0f1604c43fb41138bfe044a3fbc625102d1fbe25b848513bd16f62de91028f3338b40958da882631cbc5e58131004207943cc90e910f21d5a3ccc799004206ac0368f050fde3c4c0dd8f1a8fdf01b4766802103560bbc3f74799804206ac03687f717361e646a281c31e751e66035806d036a2e546798cc105de3564690828102561e625cdc09d1fb91fde0368ed3036e3b92098c1310e5e2f2c01081ab039a2e7c17787f70f562e6c5d284b7179d2e960358bb717252e7e05288a2973712bc5cf4b95836a))) (q (q (ReplayFast.packedGroup 6 0x1a6c30f89d1111d1f6e03180670fb61f743f0856911361f1c4d4c87f031626a439647e18fba018c03387bb0316211c0fb89dd10fd1f762b5857110951f6e3ed87e10ae21f7442347db80c6019c0c581f70d3a1aac3ed8ab18b7209aa3edc06700c6062c0fb87db0d391f863e187dd90fe13a439387db8cd21f560c48be089f713ec55887e08f6b121c22244fb8fba159c3ed887f0e5618f403480630ad21f541d8856b0f6a019c3968655158a13ec0fb4ac58ad61ed42b387db0fba21fc393866911112ac631387e6937f14fc5d349bb851606ba4dac16d035d21a62eb853490cf22fc45d847b11991c263848b8f1d8d219625b844690c717cc2f485ef16f1217e4cd8969063625e241ec829162a15dc58c48298afa15e458748038c0213b429747898aae1554585477b88be40823bbc0bf01151dbe0b781968ed312bc20b84a88ecb176c348875389ea00aa3a6c2ff0de11d2e16082e68e8305d40ee4233987a06e411946938d2626d40c489ba8d2706140c389be8aa709142b5824a8a6f12ec63d415f81aa0a34083403d89ce2ad42be8ab08073012401e803902be14dc1b283671d6d14de024804719fe0d8c681415f807200f41ad815f06c20d9c29b84e10092011c117861b19163aba29bc04918e22fa20afc049008e00e4117803d17120edc1ad8c8b1731027e25e844a807300e429b803d06ce0d843498553019a0d6c02584df09c23bf405c87411ea206e404f815e8e8300f42a984570ede123462c45378d26154c01e80470a6e1e24246876f09be115c6c2835f1b3d10ae208842a8d27154c01e835b003a3164306848d0926307c611427f806a09fa141c19508c9057e0a180cd0d26423433f815f025e382204fc1430172000404f82830d26423433f815f02c606d409382e90116428c200824b18da1a3c78f469380a23e82330c06300d237e22a9c553007a0d9c1b083651f3e00f42a986610d260d6c1b28361191e00046458fd68e1304bc0948dd08d2700f41b383651f711986261845716ba1dba2a9c553007a11541ad804d00921dbc2348c7518f20a0e63882828aa7011c5d18393007a0d6c632828399160a0c30d43b789c2186a028c15108ae03f201ec051007a0eda2a0c4bb0c350ede025804d1dee06f477f403d807a050c024804d028e3ac45f68039008e0d6406f835b1fae13741db8863027a1d4a214c21d100508ce0da8f20807b014401c84290cfe150411980b9005e0134023835906b6012c02485531d42312c0668693007a3d5a2a9c233009a011c1ac80df06b602ac04f81b9036a154c01e87530cc212ec42f4661813e013455d8401078609243a5403d89c200f22a9c04d00361d3461b45418072037c04983b70ea510a602880b902be0ede026803918ae08ce0948127013e022c25c804d008e0d641ad8c0900790146026804706b200e41ad8049173a33ec0668233076e362c693814301fa423433f84e1085202d4028442989c2011c026804919f6050c5ce835902be04bc02843b7876e011c02685531a210ede1db8427009a011c2148d7f06b6007419884c118d601340238b9d19210ede023804d076e33245ce8359013e150404590a30ae20f1430d4553808e013469381290ea5150623980df0ed21dbc25f89de876f011c026804919f6033468881490cc20d7601a812d01c50a0e00e84b718ed09fe0978708846700e406f8233008e01346c785370f121834249827f08021e142a085490eed09fe3b4835b009a011c00e876506620c546bf4233808e01340248cfb1b16114c23c84751b1a1e243b484dd201a172c223411b8baa112a01cc741158a013402380391a4e011c692804706be34b201cc77b0e822b141ae8283009a011c13f84e1023635fc6c7804d008e0d641ad803900a3332401ec8630c3500e6023804d06b2051c1ad80b50072186c0268047007a006c02885ad0ad6169c6228d6903ba36446c482191aba0f6c28d823280a302ac04f804d008e00f400d840d075215c41db81dd1b1235741e9821f00a207a41248d6882370d74562874109c20a0c3bd804d009620f44148493090a046c5cc851d08ae219443485330aa6169c433411b86b60d743a0827f09c20a0c326883d10c6051c02480471a06334405a811a90c702ac04f83c710bf31fc2064829958a1d04023882919c20d7c67548298ef61d045628047003203cc13c882906be06dc69b4829958a1d040238d8706ba006407884e1107a20a4429c3c7027120a61ad80ab013e10342b38828907b0a0c326874104fe186a414c35b1051193626180ab009a0124023801d0ba2171c308822f18a211c422b867110bd09fe02380190bc617840798b848237018c1ae8ac50e820a0c22b811b07ae1dec2398047007a2ea467581d318de186c326848510d209fc6d085a70c56219a326c0471b0e00e4261835b0032126407980f1192e09e4093848f1052027c023803d075210042b883b700fa09246cb864d1ade08645c6411b808e00642ee848d092633ac6c381d310a603c418c83150976218c08d883c973301240238cf906be340a3bdc741158a013402580471a9a352c1af8d528e83013402587410ef60db47ad877b06da1d041ae8b9909c200040268c9f0c3531be00c843f097603c25ccc77b06da1d0404f804d037206d47c08f2f0b5a2e623bdc04d158a1d040258f4d037a) (ReplayFast.packedGroup 6 0x2fe41608025005210940bd4ca7863610ac652c9bb0a09328e0128c9c8be717cc20785888a27184c2894ca194ee04e264fc3e71959327607981369937093c61b4c9785ca0af264ac16d0a6932461f383a0991f0c547ff4c8d89da123a63fc56718c531e62b3851098ef18d43774c7580520cc2566c5df09da2b32638cff308cd1d860528c22807300e43b047d380721f4a15fc017057d31be00d80ae98db256c312895898d700845fc42bf857a0afc0368c6498d301b415f4c6584c60994015413b80d604ea62cc0a30491296e7f98cad14b611c2625c985071e257a56ccad90799144e15d85130bb51db62ef876c988b0cbc61ec301074130de0c2826a985314d429883ed06a1308e0ac900a983f097415e4c178c2600ac131876498270c041d2489b87ba226c1d04c0b973e2ad2604c02701dd2ffe30084f50bb52fe60ee82c097e717842b484bd17f52fb67e4860a8e4f17fc2ed466d8e4e19b429042838ace0a0a5e3c633137d1f3e3e78bc697d30c645f987cf8f9e1c5a5f0c31b16692f163098fca976b0f745da4a31863628c25dac40119592c462008b110f7d2ea631a83ae90e307244384ba7978a10ca59ac0e1166a21025d1c18106261f1a59cc4eb049e17d42c249c99392143a042c08516712e761d88be70a052e6624b900c971f1aac1354b8d849e09aa141c02905052e2627585830abd2e1603c83b096bb097416b82bc967303cc09d4283861e0c041414b37973e09c259ac7170e32195c32382710b7610c258bc0c301152c4620083dd07420c34577c4af09512bb60c48ab495c70c6c7fe4adb8c26097456f43e5860e0f941d049c781c2271a56cc3dd074d1d06037802b01de1d0256bc0ad05c919a63938669178d20de01c8836958b2b14314862515c52b16572862d16c5297652e86270c4a2cd252ecb370c562ce23e1ca5d0c521f0a52ecadb0c5a2ce252dc0ad020d292e577862921d91afe525862d0d7d292e52e86291495293601380f29493107c0154a0d89721b3a4ddc6470e2d226e18783010a1905f60be816f0a1d221e2ea85c908cd220e3a186a90dd609b42dd842c910313b442c48778192092a42cc5f90a5d21562bc85831621214607088ce909710842ed48478b7e186a421c23d042920d641a8adb0c4e2b5a41ac6290c5e2cda414c3191ffd1fae3f5862921fd203e4148b168fd7444c57647e18fc2189c3128b7a8fc343ec5bf47db8c4a18ac52d47818f02189c3158a5c8f8f22a421947c38c4a2b623ddc17503c51e0652d862514b11d3e2078a0d0e4d1ba631289048d9317942f58a488d7f1894526453b897604e201ec53b007909fe05a827e8d7b30a460b46a182a21d3a1aec0cf06b90bf663482fc824b053409246898bc22fe2343c2210d111a061e886868cf3088c340464d808a19e2320c4b71769169625a84aa82ef05dc4dd4539896a2a92055c0c30d7d0126032861100d230347f98c0b00ce30048978bff0c82304c2e785c70a710076309801b03c602a483f8049008e08bc0ef80d3009a0d6400e861101560e9c1c883d110aa012c16882190c9a0e6426d844f0292001485a86c905cd159612b82ba8ac7184c35e44fb80ca01a403187db1b9e1f6c27d85a50ac61eec1d486190f0215943e386e90d76198440786a10f861efe1ee8cac8e830c0422546a180ca018c3a086a107d20f940ee802902fa0e942548dc51ba637342e585388d4332b41d0830d095115962b287db00c6019c27d85a50f02159c0cd87bf1bcd159627d85a50f021a843dd83a900d2018c03387410b4e0f741d783a10dc20c1c299861f0efa13ac2b247db89f6169406187bb07521e0404647cd87ba0e823e1c6190952176416047bf831206143df47818d421eec03480630ade15ac44387db10fd1a863dd806900c6019c44d87c30ace220c0c586a103ed198603280671101158e3c084fb0b4a130c3dd87cd0ac6159c3f08661033601a403380631bfa1eec1d48ac300ce01a478b80631bfa1eec26187cd07523da441a80bf0fd520d6031806700d202346fe47eb837e357a330c7e109f616943dd84c30f9a01a40318741106a07740b787eb0182382c33081b71bd51fae0348063108602fc3f5483589f61eec2d284c30f9a1f8441a806500c601a46e748439bd619840d98e02906b1eec1d4808c8fd701a43f588351a7606e47914835836606d46b547eb9e163cfc0df8d4e8fc313ec2d287bb09861f341d4806500c6019c1f383a10052077453b8dc68a73147c29c877c8ac71eec26187cd07521f1c2b185728dd3018c033815b030a07da2b1c06900c6019c3f088a5106a1b84374861f0caa158c2b281f70aea139427581810efa17e4806848f0a5e116e1f5845b0fd520d60348063075d1f8631288aa8f9b1864032806900c615bc2b5888710fe1cac31e864907621284189831b062e21dc42c8835082e2ed23e1c89b0ad61f0a2d2c4fb0b4a189c45045a58f76169403480670fc221fc4e887cd0ade223a3f0c7bb0b4a1c9c33486270f9a15bc44784e90fa91696034806300ce16942b187db8fb61caa2d2c06300ce1f842d281f48fc301a403186a18d421f6e31e83ae8f7701a403387db0ade159c2b6884710961eec3f089d110a11f8603180670fbb1cb432a87e08fb71f6c0318067108615c42b487bf110e220c3ee87e1846a07d23eec06900ce)) (q (ReplayFast.packedGroup 6 0xc9c54c4b0184be2c0254eca9d0c352d2e05683529497292c1dd83dd18892c06130802a95cb340c22b8d8e9497177c2b38a4b040a15042d78a9da036001254cc0ed14c5292e0438a4a94c72f8c13d82590055292e2b385df0a1e173c277873d06612906301842104c2176a51ac4bf1f7e00ac0748446945f0b241658a6294470b144984a1b89761b3a4a1c0d701b2176a41bc083027120d605780830a751f6e2f38b4a8ec325f44ad84751315100e49b893308ea24e21f8c97d0c4e25e200dc4bb010a11cc271876107e2100c00d85c514811f4e31389b28d871b0c317862913611b0e4a18627128d097612e897a8d7f236c23d88d6873b11ec4b7438b91ba11e446b401b97f2006c160426d92ae189c4ad425d92b211d44c440858976184c04285e10d7e097430d87d3071615cc1ce8b5d04d9183e31288ea873b184c25d85e10c362f2c20a8485080e138c22283f908161d8462a80ae84db09b43748c5b092218941ce8b29153228fc58c8317049e062c2a683bd992609aa1cec4e9073a29f45428a2314f10e7627485eb049e0ef451a8837145e0e7438743bd849e17ac274818b19ae1b0c2a68b0108262c12136c6130976178430d841717e612b409b8bef027209341318265070e183c06f80710c821ba431288eb04da0ef43568b29163218cc2a68a1a877b335c136854d0d5a2ea457e438b810a178412e8bc507160b5c178840304910e2e25d80850c26178430d83bd106a12145e287d30d7e1f6c30387e109d218941c5901f149618ac54d4a4b831617ac361862b08262d423edcbc50fb50ef620b83bc8fa7097430984bb010a178430d87d3149615cc2058bee94972d7441a84931356124c24885e1178a1f0c5728a4517022a742a48a4a8fa7184c25d80850bc2186c35f8bed0ae62fc45e584bb09c6101c1fc840b0ec21f4c0574bf1810a1afc249890297db2fb441ac6130976178430d84e307821d842228417082a20d25f6c5e1178a124c3c04b2d88da1ca4233425d84ba2cae312862d128d288e2f4854d17da2fc250dc317188d20de5118bf11435097635f883704ba0a9a41bc613010a17845958bc518de12ec5968415088a3284635840709c620dc3b08872994302ec2fd8caa98df02142f08b2b178a2fcc5968c5b8976138c3b083f909b52cae5958af297e7105c5fc802918b520d641a8ad28037006c8214b2b810a12ec30986cf0ae617845954b2d965a2fcc12e82bd17f20b7400d882e98b712ec611c769152b2a542564bf397e61afc399900a97e7021430984bb0bc22cb430d8bc517de2d8e05082e4965b02142498af2965712ec520c61314812b4e25d84e2905f0fe4205882e942b13a42af46bf810a178425d861301da2e5c09e86bf142a15ca35fcbf3097629dc09e40858d7e02145698ca0963f1d0c3054ad38bc62f146114085810a2b463158ac58c4a26c252cc411081e2d02525c24f19ad290650a813894430c6c6c640858d7e021250ac4bb124b0f1c30d48718b9a403235fc25704ca14e625d8c9c877b0ef4256439d88261612042c39d16ca26ac35f839d010a2d94492853910e2288457d8319030e10aa29cc39d16ca14e44ca4925873a02145b285390d7e101c5968ad110e2189c59546bf873a2d944bd4539899e14e2042c39d16ca26ac492808518de285420083fb0d7e10443e183190f9e10ac520818b14b128562008a5c924b12ec309885390a62e5a3e1cb1f0c4e2c6a35fcad116c502165258085142a18a45224085810a1f0c57985690c26316c56286bf0316101c2158319163e18a4569442b924a10aa596cb6310e22cb21cec39d1845328625d8ca317f1308e25d8ca096ef17f45cc439d873a2d7e2008ae993662b9631389ae95a3189c5af41f999ba07e23f5c5f917310e7669287eb073920d61f884da8fd712ec1528c9c873b184c25d8d070fd60e7430984bb1a0e20d42088c230bf20fec5728b770c522b446b78ae896ef2c746b78b769847126c2ee8ca895cb18bc3138ad50f9f0c642a487ce906b184c25d8d0710690e7630984bb1a0e2b941ce8c229b83028c26d4c239326307e3138996873b0af416c839c95cb184c25d8d0715ca307c16e839d15c12b9625d86130d9e308c6838ae195c218a43178b6095c32b942d2c62715c10e766358bf92006006c057839d09a21692611cd250976308c64e4d8d86322bea6c5c3190aa22e926b7c3190a7a1f3a6a9c40307e202ba20ec4bf088d0216309841d1aa602145fc82c10c06178c0bd4d279a4e09aa59bc18b166e210252dcc9f14b535b62ff85db0ea713cc3a94d6b97fe00aa26cc33309af00a40cb40859a4a107429c84b517f212b426c84d7003600a41d08085105d354e6a9853898df31ac6378bf89aa7136464b4d4b890e277a637c029057a0b6425a8539083a135c2568c6f20060e82334c66919c11b0e12786c2978b15a45e24a0583162812693cb9f108124964dd8840875b24941d644c7822e168c2634d25804a2fe22c4c3190b1128160c48a049a431304683c5690d9d3386274856099bb195438c4c23896a095c6358c97184612ac1dec3bd0271335e0c58a6a999313ac2fa85771977068c2904cb3804a03ca380c7010abd1ac602686b0884b00a42124cb1871e0eb2657c18b171932b624483b890e30e3c18d842b0dde18e443882c099571a441994ca98c26) (q (ReplayFast.packedGroup 6 0xf842c782e9226e398c0a181630cfe423407f874d0ca62bec688465395f63b9c32981b920e23b6a07fc159089e42ac07f4e639d1233b41b78e8c9a330dfc241835b096e3464271848508821d347434e6199be39841b38e629d0f04ac0978e8599aa3a0e71183671c5534662f084b709060d6c1bf812b03be0f842c782f097b330241994afb95f60d941b18d1895f734541b38eec8ca7344476881bf1dcd164e6768e8906ca3a1a2c7c61b07823af2241c12b06fe0ba425b85e1084e2bec22084e307c23ac430a83c1090603ac2c782f1053e3af41b98729016a2f642c98ced1d0a38740a286528b1f120c2c78c731d053af63918ea181921032741c2a512b131ce312895a8b1f2bec220848301d60dfc21383730256412c1748bd90b260bbc2c74593816a31ca2c7cced1d1a0714741448395f6110409580b506fe109c75e858f05e244dc6768e891c3a192c2c984830c123a322c7c0b506fe2bec75e812b024e3afc70e864b05d2163c0b1814505de3a8275fcff119d93af657d844106fe0ba42138ebc88ff115423f4ebd828603e409580b517b2058c33f90c70cca387423f844f08aa344475bc3730e993ac625b812b06fe17840ef861a98e731cc33f90c70cca387423f84551a213a867f88e849c3b00b40294bd9816a3454744802d028638740b14afb825e0dfc25b85e10436186c5ec886509220f0457d8ea10ad62bd2751c0a1015a1032750c94900f2235a5ecc0b506fe1fbc097812b00e20ba420d8cd5005a014c325858f18e6058c5ec813f02112bee3f7812f025612dc57d84930546138c223810d06061bc47118e0d1c4e11544a64c3d87ba30f257dc7c30ad615a450c807915f53a5603c88e8821b055c0864e7f819a39fa749c0270665099e014802704cd3a2e466862b119539fe0a1812f006a198e331816284cf099c3484383818e0e0a0bac175035539b60e18cda99230c046484e678ad6083a732c0d50215397e0aa810c89a313441ee84a69c8f06a40ca4e4589e60d3429a430f8baa12a4256830f192138e62ec85cd08d52a962f18aa49c673efc2224c71884211b2259c6110965118e7f18c7081030be41e8804500d2052432f913300aa42a43278395223e0464040445f88c6117c0bd4e31a03206ba375c3d105f20d0a36ac6eb0da9387e3688fe701f9057605c815d1c3b43240294e118ad608fc2d74e0f8bc2176c21b827a9c0b14ac0d6403d8bda00f24eac56d13a9133e25784ce951315bc5444a9389622a4a701cff3000937fe0209088801701040054ded9ff603c26f3c49109c5210e04188429bc702b42cc43cd80d601bc1e64c7d85fa31f26f0c10308da1a142354d999f723ea41b38d98857f01b40528721057d02fe05f808c9bbf13bc193850c87770eec28848278c4a18b441345298a52176a6edc4110861376616489069ba705641714dd18c0214d2431c3a5000905f6109817d180d1f6e43187da9b9b3cc46cd81b51ec1301e0f18212954b095456f41f1839a07c2267c4cf154915860e68bf3180e1582331c66301c53726308854097af0bac5eb81fc9b830c9c20c844a909717fc42545bd80de16f26c6cd8d1ed638140f58f249b1b36340f381ed1bfd36366f681e91e3135be175800515e20b1a66ec09d04890a0e14183a098df159c2874009801214ea5ebd05117ae07a416a417182e20652635c025032904ce2eb850e80870e94277830108c9007611f821480130024021813318d612ec00e8193153931ae2b385df097e03b430d85d10ba6112c13d832f18d504ce02185670bbe095c5fd8bc5026609ec635c19314ed069e7a78d8303723dea021cc6f001216342b385df18d612fc30d85cf0c22010c631846513aa1efc00282c705de0bac578820f21ca3f4c318404398d633742c680090bbe159c25f861b046e44d416a80670b9e171c2e882e9024e0bbc83882eb05a2418485a804302d635bc89b82ab216609f487281610cfe19ec869865b034e0f3c8b74d6f8ace112c3f78327185234962d783f90b3933762ef8567097e186c826800499af177c30d8cab8b9e143a635c0090ace31ac00e84c118f20eee19884ef0a1d013e11f81e3041d00762b38c6305d21634035859f024e177c30d85cf003a0b1c23283bb000a0bbc1758237216a04dc0ef9137028208bc06981610cfa1a0c8398643024219c457881e50106083c11d87131452013a578d04f15e131ae00482e90b1a159c2cf85df226a12ec2a08c6b046e0b5462e813700ce077c0a080f3004a03540ca822f03ca08fc02082eb05e2085c85a90e50d4a0f3c2ce41d58ab60752635cc6b0d3d32a6628800499470c341cf400998de002454e4ca18baa12b25fbc0a11b812a762008a768d0b0fac1a946799b363e0c0dc8f60831f09545fb4009831e31742c685670bbe07940438ca1097615042e7861108ca0e941008205153a0e4400282d505d60e6c1708009042e1cd42ad827d05a20d640b586790d0a075254ac4b508462a5425a84a89943063c2b384ef08ca064c1574c6f8ace177c525c6130a81063e03585670bbe292c63184bb0d3e063c3478c6b003a0c9c01580e9026d31ae04381931ff6327262dc6011602176a62ac2c914c12c562a28b14988b06140e34bf3830a43e2525ca4b0d3d2fc6301884a97db143c2eb84ef09e209ec073802a9753096412d802a9533) (ReplayFast.packedGroup 6 0xecc5f385049287240431389048f6b0e143d9c0c30786022a34ac5df0bc21a523b2c4d3181d1d36481818b13391cf647b88c101c225ba394c251039a0ae2382c5f519751a363468c448df3178439e44a58312093c535430d861a12941d3468383b60b0214cc299035519f61478c108cf700a40d546638ade064c631465d8ade143a32dc65b1862350232dc65b037206d4793465b9e1e06fc7a14653866e1244199464f829205040a68e8e808300fc02045938c2a083c6b742178446087c10b8f44808301040228cfa84cb0b0413b826501e516062f086110962186a2bdc6190421132625f8e3289070b3412982b48903104c5ef447f8ada144222fc4bf089510a620a87b4871b04bc0948dc487132bac55382cd14e50d761ef8356867b0c5c27e42fb89264032167c2cf1eba3e9428f8fb6859f0b3c7aa85191ebd0b3e28e851b1f4d08b6116812d02523772116cdcb025e3b020b5c16b1b69059e0b38daa83af36e4713812b1c7505ae71b812b1c45059e70d812b1c5d054e71e8dbd025638aa0a1c15302850596097812d1d9101660b5805882bb05745238185140d05760c481871405054e2a2854f0aaa2d9a0a1c14316de150c5b441438a7e152c5ba40ff8aa22dba07ec8ad015d035e0dc8dfa811309e47f7404d98d603ba01ac1b1035a0a5c80c4001809a0dfc01a815d000212dc22085e10c360e4c1ac836303a50136000815d02a6039417480ff016a059433e864f20e6034425b80350882138c1f0843b06fe178430a83c10b1e0bc402682b105ae035c07e80890286047c0eb41439d4e33d41b28ea481fb0ac430a9073087611042f081d7023e3a6c67783651d31035e13c850b0df101f60118332809b12dc22084e30bc20f8430a858f05e2056464583c1087612b402685670666008c439404d87820f84026840c80f735041b28f2e809b05645fb82e7052611b2001c0710271000625b807102721784001800102a60bfc25b80350882138c1f08feb08763f4c05a80ff05d2059433e864f005a01f41d4833309da176c4a1804d01de1d5c5d44003806a11040a9874d089e0ba407f80b502ca19fc332908d01a20dfc213800317961ecc0b386250901000e25b80350882138c0a9874d089e3f4c17f83e11fd6057417480ff016a059433e864f0cfe199484680d108760dfc03885e1084e04e40b384810006032c06b807b028603f203dc22f0bb613b4681854d1189000e03881390e9a0bfc1f08feb009a02d4015807b0286000a03dc2ff009a00ac7e983e11fd608bc34c87648007113c07e800301a601ec0ef845f02e6342c0f58d0882cf33fc68a814301a603f20aec0ff02a601c425b81391175054e17480ff016a059433f90c701a200d4220837f00e20d6c19683731c3a109c17481650cfe19941ad8153096e101c09c88c50a96232a0a9cd031b3611fc6c740e5876a30f2071c17302a5034625b80350882138c03880d50e520a7c09c80ee819f05ec0f04035816a0dfc07f80710126057401a842705d239fc0b380cf0fde23040b288cd0cfe19f432e864f01c60d74072807b01a208b42488161117508b625b84e3099233b2067c7ef05d212dc21384930546138c0868ced0282033c3314167884e0ba405a815d1cfe00d41bf807101261fbc07f84b71182059433f867d218e19743278e1d01c60d74072807b06b603440b088cd09260a8c271874d021a164a0b0c4790bd215643059015186d05761bf8071012603fc0b382cf005a05740b08141028e38a20b0c0b506fe03fc038809302ce0b3c25b802d02ba138c248849313d21fbc4f1843505d200fc10d80630bc2058433e867b0c9e01f403d862b13ce0fe43b48b8713ca0bec73a858f07123974116865a85f713144f5415d85d20bec2648e0d0282057217dc14302b90b3e3f782cf09be132419e8ce306e622ea167c4b709c633a4248843519aa1da45c3865313c9072e2bd8e1682cf1fbc1ad874d016a0dfc038809301fe018c17484b7085205040b0867f0cfa19ec839864f0e0a0b3c671802d00fa01ec0b384e30ed239bc2498fcf1cd60f4c241416783ca0ea401f8141096e137c1f084c9088e297c7098ca3023e034c73588c305620e341c485810cb6059c0e581e11cb50b3e16780ff096e01c404982fb09c6124c321c8cd0c4a233a17dc7ef09be0f840ac8a5f09b50b3e17480b501fe0dfc3f784290282058433e9073059e0bea19ecce719a6115446042fb9932034c090849b1f9e190c26f8c8105f50b3e02282e9016a03fc1bf87ef085205040b0867d20e619ec1ad874d00e2024c03184c90ed23f3c730864313e2048c19e865b059e27d2321c64306ce33a4329c49d19c9190e73e849d1ced13263f784b709be055c223841b0211120e24e89f30c4a1322214c35b0e9a3a1207fc42909060d6c07f87ef0e9a04ac0978e828af739f422b8e70885303fc1bf812b025e335207fcd1906fe04ac0ef848306b60ba425b85e1088210ec27183e10b1e03fc1588bfb05ae075a11dc36f06ca3aca0ebd13706b6322c1e0815907c202d473180410286058c33e86830cf642a432181d70ca60bfc7f58fd30666304428385671779075e1e083e11a1a075c685806d10e630f42cc8d130852346a0ebc06303d2085c0eb865b047615ec2cf85991a3503fe25b844109c61784241835b016a0dfc09581df1a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3124617807682d704b46eb4123822e225c44f8021035a015404e806d16ba2e5440987cb039a3f740914133813a092c15180b6822f0154007809d1006045c099824b05461e2a099c00f00aa200c08b81218b56200a08bcb9b00d601b408b856718fe08440368021032a0a84519889f10261f2c0e68d5704620a7c4114117814e166202ac055001e045c09041239aba14746a24121813a01b40108249048a159c0988a3305820654099411780aa045c09882ef18d1045e0078bb7054d02de5e088a680ab2e6c02a407798ae05aa02ac07700aa02da087c06b00da048a05bc0a502620b7a02aca33016e003c053806b0b3a0a6450180550e6606ec3d48cc31a1a04ac69140b780ee00840d580a500da043c3a5408195d6020465e81e7198502060f481eb1a6501de037806b00c201b46188b9b068e1d443fd889f104631a4397881305c60b146878d59198a35d46b38cf7039e07340e880b707a20be40a480d30102045c31f838f210601dc0904347801e2e6c6188349068e0a6440f4349801e2e6c05383470b3a0a641a485670b5d0a66053859d004206bc14c8a468693029c2ce889511321fd44498579059635f21a3c0a7110206842b3859885c701b46ae8b6f1a210a6628e8054834313b42fc8535205e318a0a6c7a90a8e1e7a091c56f0421025604a8822821f1734434410180de172c07cc4af0959003e5cd800e812b18a4458400f812a003c05280f90202225c44c880905460b8c40f82c900420a840d681991a9206dc69a410181f2025400787f30a3a14fc0528021111a224440382a305c6207416481ad1a9103e604a80d180da1c7a04bcc2d1a5d025600787f300aa14743bf4055814e167402a405d85661ff43f682cb102d015601081af00de353c03680551aaa146444940559a8a156c6aa400f814a01b400780550b9a18043a5405580aa0174007802105322d9a02ec0a71871015602e809700aa03e400787f3014a01b404a85d50bae11c43a580d105460b0417140d180de21f444f886d08ae36541c78401109d025600780210a6a0a6429a8b67001d0176007806f095e12b42e585d50bb22d9c29a40558a2e1fcc037806b0046015404a8cb719fa025c24d8bd5095e12b42e585d50a5e034467c8335080e0172068c2f907a20d7c1d58c530689025e04a80a7014a136c08f85ff012e137c446814d0245025e20a848508d9025600785170fe60294035802300da0404227846108ba133c08f888d10fa043c0a68123084e1114199835b012a333469580d10e410256037806b08fa1bdc33290650cfe0d1c3758097012a344c66587031a51053620088a70a920fec41c412390ba22343f98023066e213c1c2831b10720d8c6c1410f897212dc553889e8203029c052806f003e043c26d829b095e32846e8405580aa003c052801f0522041a02ac5170fe601bc035802319da32dc6808cfd093a0f5c0a682f900aa0e5436c86db2136420c1a48345182a11441ad835f19a633fc67c807588820cd202acd0100de33f4676849d00aa2e1c43e40558bf201bc67e806b196e008c1d483ab19f20ccc80b8336801f1fcc022806f00d60184011806d177a1f443978c37181e052c0808ced196e33cc6808cfd093a0f5c17c800f0d020e5468283a90756281c3298cf8801f088424e82b30dba1b6c02a86972106197c092812300ea003c343411f814e02945b284da820317e43e8872f186e145c035801f00da04046678d171ac60acc11081a10d9a42a48398b43023e34fc093812d1fc233a20d0c06f1b2a0be41e88023068a0d6c1af84cd1b0904062fc851700de008c03683d708ae04046898d5f056608840d08349068e0bd41ad8d81099b0bec19a41a180de344c0368d5f00d6332c36690a920e62d0c08f8d3b024e02240d041018a2e01ac32686cd20e604044568cb90566034c09241018c9a1b442d18fe708ae0f5c0a7806d1a16034c24e810117ce0b3426648ad8a2e193484d83d7029e0114053806104422afc84e80b71a1a22b48848532986f145c0378d751a1e303c67b8abf1af1303e2fc8afb89be403255fc14901a6115c70f864c8fa301b455f82a305422bec61b87d1100e15443f587fe8fa300840cc806d0592207460787d0986f00840cc806d1122205c3f48c0f8312303a57dc021033201b40358d35013a07046b38afb048930c66348130981f34241598d30977b22345de8551080e20e2519c06d14652f9e0368d0b19e6358c01dc64d007604925dec54b114d2e1e03784ab895e12aa575ccc11a6207b46ab4aa790ba22340378023109e0cdc18d838f1b011fce3f98aa715d52dbe1598d7296cf0294036828f0e952bae44f806d1aba01bc6c4855b1b22223405385990802101c4278a7310720c5c6bf4aa780d602740368021154e0a8c15081991a722bac1068afb8aa6084a575ccdd038235a2553c5f900da00840d585350bae2a9c1608130954f00840d58d4d1a2201b46ae80a5003e0b0408382df19f635cc15990808fe71dfc553853f004206b46a681b7034634e43f982a103312a9e29f888c94e7008c4278337071e2f5443e4a479b22146c6a64a07814e0ee42ce4a0380da35740378d891b22156c44f8881112527262b689c893eb15b4286411b897a0cbc08d89d493e7084c4f5c0c1011527a631489b293cf23b448780e1116927960b68e0493c7) (ReplayFast.packedGroup 6 0x126e6d4847d838236ba186cb1107ce0c32230c1bb1b79117605e8da6884f020c09e44038ad22fba1e6c1c5037e3cc21c4c38915960b1454b43ab87120b2c1648a66872b0be4511894685f30be448d42c1858225f21b1c1050693180c235434791b622cc07088d080c3104c03040118d96002c008834281af035c1a38cc3037632fa1a3c1bd038a37ca06bce0701ae334217ccdd912110b8e35e8c2b1a590b06428890485530e0c04b4299836e06f46a1413b82763bbc0de8d1c8277070c0db8d1e8223104437f849e80bb309402e8ceb0372396202ec05d0376336a04bc65b0276044404b41f19172075e31488ce83a31d843148402829b0b2c62a414b957a2a141628adc8277196c0e081c3036e351a09ac95b026718a4499412394ea0ce2087c029066902ce1b9850c813703b425f813a801f003c087406f8ada04ca007cbcb00de048c00786250fd101be007806f016618b40e7879d10f228cc3fe809b176e20840e687b8813728cc3fe814d02960734410406f801e1004037809b146618b40a6814b039e04d43ce41cf853e034209ac8211036206409a87fc829b003c5ca854f1039052e007854f0f8104d60e681ce81371004091801f013501be2008123003e01bc04dc0ef029501be04d856708022edc0a681d10f421eac1c7806d00de2edc3ca87ab14661e6c0e68c610ace04d20e8ca3300de074446c87c50f6e0e3c08c8c0d02690746519806f00d607440eb807903e220341c78bc9026907c608c81cd21e604d20ebc801039a21220e8ca3300da073c4008119180204d20e7c06f00d601b403c8dfd1b8e0e3c08c880c829b28cc035806d0f4a20fc3de807905c62efc09ac4b7172d026e200801f01e21d5c09a809a82971f643cb87d70fbe0e3c04d41278e12075a091c10f04d2003c00f814b17aa048c09380ef013604d42b4813307fa1de42a68762826b1dd43b3838f0f05026e037806b01360534762812f1b9d048e0a5800f00d6073c0e88135024615643cf41d1829609a4035801f0e6203ba0e7c14b00d61cc40e8800e829709a4007806b003e03cc09a814b039e07462a787a6839f003c304826900d6007c07981350eb2075c0a5810f04d2007c079806b026a1d640a681cf001e181c20084071066126441584cf071e20b20e7c00f0c0e0d6c2a68499110a10042678845071e21ba0a5c14b0c12003a0a5c00f0a8a052a0a6c06f00d6026c712414b84d201ac00f80f3026a1d64087809d1fba053400782690042052c42b8c7f032a2e54413414b801e09a403580210296073c316881f02ce2e540db81bd032a33620e7c021029606b20a6c7a90f46052e62e8ba318fd04ce25e832f079904b61968428824712dc2488a0e823f01ac036871a822f1244432410f801e15543c340d1946604c2059cbd500d6007c07884b5027101861c78701093d01760de81c51c9d01561508563013a154c367400f801e029c011878b16ca0d443f58098802f15c47e5400f801e0274035801f00da008402a810f002e06f402e82a1012a154c10981990e6603bc03080b30eb2059c3ab40b3837a005c2fe810f013a017415080950e66007c0778553201a0084036806b0426066403080b301a230740998bd5092a053403b811906ce20b2059cbb30ead018604e824b004204840d6405d802e043c150809d048a070c0e2803f00de01ac030806d0042065402e8f231d9e3c846f48f13035a0a5414783d105f20d9c05985171d2e3c741a281490442191208ac7991c3104066ea8eb9025a38b207ec4bb0275017604e802100b9005e052810f05ca31a400b405d848a045200bc017023e040457d401780de12ac0878017014a029c04e80fd037a045c172806f00da01747698f371e6a1274402881b058a1fc202ec10f002e0294053809d01fa06f408b872f05ca052c01f806f00d6018402e8edd1db637147408ed707a60d9c059845704421914375405d8e5e043c05282e5037a005c053809d01fa01bc02e8f491d3e3d1c24e845706ce20b405d8860822f0294172806d1e723d2c02e8ede821f0a8c0988017014a029c04e82a301fa00845198c6905de043c08ac195022306f40e281c31e0d043e519809580d601b4010820d021e066202acbcb00aa204c068800f037a070c02a881314660aa451987e516ba31a43fd82c31162093c2f8868a80ab227c00781c3038a06f40108055035a06ac5de8803012a04443e581f10d3a1aac87c829f0fc904460538b950b3102de5f9818303e1015615887b1001e00fc052806b00c2044408a83d105f2045c0e781d1016e1fec09882df10460b146fa8ed7016600b402a411780d6007c0368ed31be23c140968fe11c990456037806b003e3c2c6fc8edd025a3f8472a411180d6007c6fb8edb1e1204b47f08e52816f003c15880a500d60d9c05b8df31b8a0acc5468df4816f0be41e8855b03a207340e7803f00c202cc01680551dc23b54765867300de0ea45c58a730a1237442cb40558222045431f400f801e045c09180550ace0b0202ac117004206b402a806b003e02dc2fe8b9b17320bec15080f3068e04d414c814c868f22542ab883085c720140e688748583029c2ce85ae8247045c02a81230bfa2e6c15087330efe007c0778021035a0a645cc814c826720242a38b990ffd048e007809d00aa045c0998123048a2edc157429980d6)) (q (ReplayFast.packedGroup 6 0x2bc21cec5e50fb509761ce825c89e7097c5ff44db85fe0c2422544cf81d21d4a266c48902ad12d62b586f8874f15ac11f83a7003910a625f8428895706a40bf4467869617fc20a8466893715c45fd4483896e124c271447d863611f457144818bc22aaa23ecbab0ddd11de2a381a31eb510ce070843288c313fc5cf818288bb2d8408c89fe8847108c5ba858316f5108e2bc857d16e5100e5bc8b810aee2dfa1fbc40709310e761fb847907390fde4a5847712990f6625e844487ab13b439343d188da035459643bd8a863322182c4411ff603ca0c1c25104e1057e273818282af10544ef84450666009c182830105fe119c23681572096041c0af80050d110eb60c587110d522ac427f43a7833606642b59138872f24cc3178956872b16a430d4345a00e03ba1a1c251077905261f38148861b1cec1a84307804a03c217cc025005231d44e4833485ef039c3a942f5918e25d407088fc85bb03843e342d3858a0b3456a40d981b22922165c4d307be11a2158c255154a35aa14dc56b0b010a6639d83548197064c30c80cb14d209ea140c5e3175232a42ed4245945e29ba113c5bf0b8e3f6a0b6c18902da09ca111c56b08050876012819683f307e427f41ef9386123a0f6c4bd1a0d07a62b48fc483cf079c7b38f33036a36820f3c2991aaa070c78841d5891e175c13d4183863613f20b6cb9f0a0105a60c48a6a82930c041d34047808e381c6f781e71c0104460708110824b177c620411d971213ac33640fb8ad615c420640db871e0eb424040cb864e110c53140c783de060c13540c58ade1192058c1cd090502b606190a280970be41ca82cb059a2472023c0471eda07ac793404783da07a478d403ba05e05b4122829f0329001e0238cb5000e0492019c25704f5001e0648dbd000e011c0e28cb4800f36bc0038dbc803310340588fda800f001c0078019006636ac02580c507be36d428c803b1b7d00ce00c800f000e146c28e8dbf0d6236d200cc047196a006402580ac8033003c0238cb50032001c5d88baf037a070c6d58da913a640bc0b68297079e0a2c169849f1b660f7c0198db4808f031c6de80cb1b7e003c023800720c5032e6de80cb0a32437c6da40cb819636ac23082dc8197036c5148a3d0195036e86f8dbd0aea003c02380190a66036c0b6802b09e614bc300902e81b736f46d48ff508f9032e6de837f1b52016c86f8db507b236cc1af82f5068a1b3485480c7001e001c6d6849b02d2274c1ee83f71b6e09240f281d4818b001c4eb40b18972103201dc0c920c500666d2821d1b56089c00c801f000e047401d83e31b7d00ee07d8db5043a36ac28f80c51b46032c00c801f000e036c0a480b108ba088c0578daf05020f841ee8db11b7636dc17786c70075052610e8dab0292089e2308dae829303146d1821d1b5605241408db101b60c1a0a4c0fb1b6a0f6411340db81f636d41ec821d1b56147c0628da30292019406d80cb04fa37fc111c0fb1b6a03146d180cb0032007c00380b1015e0f841ee8dbb0d4236da10ec21d01f636d40628019003e00940038223035609f413080dd0846108411383cf07ae02bc5fb8dba844f03146d1814900ca036c0658dfe8447145c07d8db5018a368c0658019003e009400380b1015e0f841ee81ab1b7636dc13e86a081f7088c07d805b1969088e1bd8cb501f703ec092c4b51b5d03ee00f8007072d031600f80fb024a03146d540fb814604946d580fb1fba32d2062cdbd000e06ec0de8daf018a32d2092c2950249087e293852d0bb5087601281ac824b00940d540db843e00940d5821f01b636fc1118dad0f7608a46d88da5004e007c00c8c650562032c003829b01ba108c10e8db50ef63fcc6dd8db7024a19d484684aa843b009c00f8019043e036c6df82231b5a1eec63282291b620a6c06e842305ae08746d782271b6e0e9c1869078844f009c00f8019043e036c6df82231b5a1eec63282291b620a6c06e84210846368c13e8da5043a36bc0658007044e0bdc6dd4227893a115c3508587167d036e1f1821f0032007c0128007015e036c0f18dad044236c426690711b51036e00f8019043e009c0128bb1175e319406d81ad0a4a14a206dc0270562087c065800701b6108c2108da3074e36946db859d0a2e14ac6da803b09b636ea10fcdab0032089c6df800707c6087a183c00705de0b920eac22303a9002e005834281f706f46de400781f632d400382dd9fea36ba003cdbd000e06ec6d540fb81f636f2169c0b91b4d07ee0bd81e281f7001c056c1bd1b55001e8868dbd196a070c6d4902f052a368c0038da6815312dc2254007996a02e409f80a9014a2ec45d780ad1b7e070c6d4816d205e28f44f28297051609f428b85251b6a176c1b38da516b2145407d866f1fce36cc369864b093e014c2118007068a0f445ad40ad996a02e40568da481a707ec12440ad85ba32d40568db507b2034c16940ad996a02b4069c16d099d02b606982dd196a0b4c1ea8db7099e0c1c09f80ad0152003c65a8bb1175e40bc13e80fb1b663f4c1b985bd1602149c5f8835085a7034c032813f05a50b7665a8223045208746d68db11b5e0b74267c1c31b510b7681782dd1705133626680c7196913360e18dbc896b07146de40c5808e031405744ab84fa0a6c28a8da2843f086410f8daf186a36b224fc6910055) (ReplayFast.packedGroup 6 0x1e0a213c0ed0d9a1fc422f43cb892212fc07686c710ca196c04985d10fa22e5c21383ca8e23081456044d180520c24388441b8216399420d886486532a4c194841709a22eec18f83a088cf121c23348178c5615645624813849e1ff2332c48714210eae2b587c487130eac1c4438d8b8a19920b5c46b06ea11c20b3c167071a05ac75d480d81da352a404c41117bd1a2e0148027032e1a2a403c5d904b62cb2402c15902aa11a23c1c2590f05200e64a87108ab3101c2ac480198ee0ec23ffc62513f11fee2b787fa8ffb03845d347fb8d020eea3fac71505e115662ac8c728fe7184c24047f183221c6a3f6c4bf01da3704363844708361c7a325c5710c95117622e8ace8f2f17843cb47e98a4e0bc23f2c7ef0b460d341e847dfa10a138a259c56d09651f6e6f182e68fb303dc00347d18d3e024a3e5ceb70a651f0e2ef85090f950c9619289f48f7b13b460e82ff1851155607481ee860710843eb41a9864e06a2090c1210aaa2b12140c4ef09e21e92124c0c9049106a627687b08243101c3de81210352100430380090816022c3e183f90816159c0078a890e36377c3a08acd015e41bc18185ab06a2200a0d4c4010c0e1ef4004809102421f0c1fc840b0ace377c007860118ba31fc276837f015e0c0c1a88c29100606a42d5871b032a1ec4293828086071054242836285630a3439b41218c0e1ef400482b108021f0c3de856714162a242ef8c5d09da1f4456d81e302421ecc10841218f7a317417f81208563181c3de80090f86177c007860118ba31fc3ec8027064a0c0c17f83012052024460e82b1219e001483d85268fb313b420087d08faf180c6f047d18662310a3e5c4350bb51f160458210898f180c20a87ba880b13bc26343f3880a0fcc05747c38c4a156458a47038c261c0a3e0c8c512c601e44704767863e1d9a2a7c4af0c350f9e3b483e7177515162a785590a891ef6312854f133d1eee2f085db0c2e111a3dcc5e10c22105c2ed47b79076149a3d8c5e10e361dea3d5c199041d1ea624285a38666168a3d3c3df06191e96075802a8f47035409347a185b602ba2bbc40f01c215dc216441f883e1dfa3cec4b70f391e7e24285a28f3b121427145bf810e130409c42d389721be2162caf50f8505360a68a6d029a0b4c54f414d8b7e0b140a68a788dd709ac35686390dd638423cdc56b090115162a28b068f331c3c30f8ce08f2f10543bf479584ea127a3c7c44b0d2e106c20c818d00551e26125820c833f2d2c0cf478583463962380c70111751e0e183827a8183030404740398072404a267c039099d032e01c80ca83df00e40f742f980720be206cc03901b11d4e01c87528eff00e46b642f780720bda140c03905010ac601c82b0893f00e424f477b8072316a3bac0391385132601c84c88edf00e45f645bd807216f238ac0390e291d9e01c8a348ec700e45d4476180722a623acc0391aa51d4601c882e8e9700e4531474180722c0239dc03910691cce01c8c648e6300e460b472f80721d02393c0392085090601c82408e4b00e4439471380721c4a390c03920111c7e01c8fcc815f00e4057471d80723f0a015c03900551c6e01c8fbe8e2300e47e047098e4a1c72381c53701091c0607088f08dff0c6c4a446f98ae22e5a00dc49b00351bde1488e5e8dd715d450a46dd94622c7a36dc5710d9d1b662b8808704251096012842487b30c8c1ec46d58ada1b4e25c8b968da315a432546978d2e09ea366c0ed137a176422f46c781da26f42ec84468d8b15a45cb46bd8d7a09ea345c0f104f500e601c84070d151af62ec88648d6303b422f46ab896228aa350c1b51d391a7617d84930b96219209dc13b1de634b40da8ef8825f0b8c09780d68d2f1764225468b8f0a189c3c7468781da1252329c6531d591a060438571042919d62b58b968ce706fc6a8466f8ca63aaa336c66d16d21544589466d8a8e14fc58546658bae17342e985d9182214d232fc32b13e917a680685c9091d125625f844c822b17242e58495139503fe07f811482033bf477581291cd103fe080812f0252370a03fc09d00e50046008854f0f1215645844011802203fc58d40118a961e22006ce091dfa01fc757400b8022003400545498bd2152232dc491096e1132329c65308ae114c7c446539f1611547c7464d888203da1ffcae51b3d0b261ff82c913b5192e2f086c48c8b3e8c7b8855b1f35131e2638e7882a3051c0a88e908c7f232c0708900884718944c544038846100a0fcc231030e07e2304c45108a63aa22f5c5cd0bae14c22f2c189189e14fc605437188ea3ffc36a8370867b14f4273833c8b7f0534559436389aa0d8a2d7c06b0419131e3428c5e87ff0b241ff449d80ca12741e984c685930b242d789e081eb3fec07a45af859a27122d4c97101c223e22d1c4151551164e4bd88cd01c2240a164c2c9058a273a0b4c25102d1161e1068a29012d0df61be8fd318bd15de5e182708a9b17342e285d30bb207ea22cc413098a11622a4c5eb0bca2a1202ac2a500a914a6309859289a312bc268401b89f2006a042c4f90109089e25c8226840308043b74527a0de2f5a292c23f1ccd147e2ff8e44857f008c15f439d8c0e0e7200ec56b00390fb62e385cf0b2a14d41f68598809f15ac027451b8ad6301a28ac269140914063098d6e831f178c0c744fd8c26))) (q (q (ReplayFast.packedGroup 6 0xec42484470ba21064368876d0665020618886e7053e00ec2f18081088209ec25b85d31d6e1c8c1c682a88103059c01d83110dce178c25b82a5053e1ecc072801d0f961db42c78c6d003a025c0ba84230ab20dbc04088e882cf00ec35e86e70bc612dc14f8311039e0a941c986d10e3e120433a80910f4a0bfc1c9876d0b1e0fcc0b381750ab2363450c855114710fce1c985a70e4614cc2a2816686231b9c0e782a5053e00ec188827904ea1aac25b886d089611343c788030ba210647fc86d10eda2e5c1d28af718da15142d384df10c2153441143118dce073c152803b09e20c4423984b71552172c2e885d508322e5c63684730b4e1bc4297854510e90c461528c6d0dce10041f98311162e00721f9c03b10921a5c42b843709be12a2188c5e30dce00ec15288570802073c278884901220a7c5da87cb172e0c442d386f109be1c8c3e787f5209e15141f947f58a6605d441983f39046011c1f988610c4a28fa3e7c3f908161c8c3fa43118dce178c424803b10ae2ed414f83110f9e0aa2188cbe30bc61a5c3e5843704ee073c3a98311043e178c3e7809690af00ec42482a5088a10643024849896e00ea407c5d108321b44199465b982600148379033011513c6278865a8f971404177800488470c4c368842311d22674466896b030e01e44f1471f8da200a436f885d08861db2278c56709e2119232dc56708ca175c277865a82cf3e0c1e68d9a81ff03fc0da81668dcf2b4442b465b8f4a09ea321c76d064e074c007871e87e728b452242439312265426289b2832f2124407404f824e366446088c3098a233a01dc05b00760a9424c825d07261e0c14f81970356013c12b803304861f2c04b4243803a1b9c33a404f832e00ec152849904ba0a7c3c181ab009e223432d81e10726090c19c86430d89090e0cb803b054a126412e829f0f0606ac027888d0cb60bc46368c7d07e609dc17380a12146090a32dc2a50cb6065a446c03b054a126412e8393032e159c2888c6f09de1b54198465b84ba126463683930bc616ac391865b18fa0f7c1ab85eb07e5217e6e688338aa215644ce47cb85de077415d46738ce630ec69e81b91e4919ce7a086731e19190e3d983bf1b1a37b409388b28077016c01d43f38de20f7c1ab8c5d0d1500ee0cb8279039e0a9424c825d00760bc483883f3080229dc12143f385e20e4c0c9818d0ad619d470883e307e6078c10883c5162d0fce16c871507e6030c446460598da1bc463e4243824e190a01dc197047e090c01d82a5093209741c98275053e178c39187cb06ba181442f8c7d18d91f2e2d585e30a6620cc3e586f10b92310c345488d8672069a442c8c9116a22dc45988bd179a230a42fc3bf0e6d20ce2d587a70a651f3e20085ad076e18443df883a8e730e8c41d465b877e0ce231fc0b5208915760d58dcc832f065c419454d930a44644c8454992ee26644c88ca712cd0f2626b8334832f016c0cb865b10ae181c12e881709320e4c2f18549053e153436a8ded04f600cc2e685d7079218fa2a6cc8d035e37322a4c19710ae181c12e84990726064c14f86d504923a8c17882751ff20b9a0cbc8570c0e126412e8393032e0ce41e086d2832f215c303825d0932205c0cb829f0a922bd463e83a31f660d7437884d1004e03c413d8033049a153407c860b1eea1d0c2ae862b0e7229644bc419790ae181c24c825d0726065c19c833505a6135a0cbc8570c0e126440b825d1f3e0e4c57a8c7d0de200a40cb82d310421f3c42f4881804e03c23e7c9730f9e26021e4c0c50ade0f2430d487d8c561894521463f84923a8c45143c9980e0f244f5863f0e6d069e09381a7117622fc18a88bc90f30edc3ac857290c321e4322836110c100b6017802d000d156e6b08d9d0ab6364a424c83d109107ae6ad81eb1a6d21e66cb8d650ab6368243ac2fd1905163e2c7887387c2138a154c1b10551200e2ea85cb100521be171800101ad21b613c844b09b6172c2ea835510d340bc61448659f763ddc2ad8fb490c33ec47d2855b1ee5217614f874b006604c242bc2a50fa60a944d747cf881e1f3c42ac627133d213e313897c9093215458e458989d21622422c319194a20a2419c2a50fc1203e4078b1886e30c541b847638c221d8a3bac7750e821a22256c41710660c04256477b95be1d4c3bd483f83f61b622dbc5b7086120e6036806b04251c1627585830e0920d60d18b528ec715bc2ef8c268197032c5db8a131b821d8a131c2630d0520ce20b8c22903320644ab483192be11e44a4482f918211e445d482d83122e323f2c26b0b6a182a336c82b193918fe2a6820e8bff18fc4bc45ef8bfe105424287e485032edc2b7876e8237178c2a0406f93aa01bc140811a880b13b4202401b8982006a2a2c5450cd911662f7845885f3008417c47618ec2109e04d84268fdb026c3f646c7897e1b1a415c0271529209e30b8138864b13bc19244cd8bf6133208ec5830239032e5db80ca8ec3026c3b048239f423eb41b08d9e87cf3e346bd83611f0d0e865dd83e70741208618c831712b9207e2ff834b082a121c596443b8bb61a4421d8330822f045c320481d88f625f240dc47913151dfe2f184150fde03ac3bf442388f2108a40cc47b12f11cc62f18a330e61203600281499fe605242384117863e1e9438d81168fe312fc406465b8322) (ReplayFast.packedGroup 6 0x1e1a0bac403136d00d602d803482cb07ec106403f890a1e7c17f85a280770d341c64035853e00d401f803b0802054417780050c2e413409c41518c260bc417587db21c905060a081de80b300440e9403b807e073c14f803b0c2217442e38059000a0bbc1758613217240cc0a885c70ba2137c872859d0e16074c23881bb0a560b420a8c61709c61c4c872403f806a0c3401f408183260a0201fc5e3006a00fc04085408203138c064872300fb0f84206403f806a0a7c01d85e3007e01f440a854118ea06ac285809680fb00d403e80e7897604da03ec035007e073c07381ee807f00d401d803f020201f201fc03f0bc600d41db816505e205442b9829f0a76030c85c801882a3059475185e3006a00fc01d8151076e073c43c803502ea024c105803282eb0a7c13c843503b609920b2c5e3006a00fc1db840b0445054620a86b0807f00d40e784bb05e2138c1f0831102b21c9201ac2a5053e00ec01a82ef007e17442e38611000a016400286111fe631b41da835902470bb41af81d281ff3fcc596802708c5016652d8027074900fe01f82d3006a03242f187ad097200fe01f80ff024604ac02c813f9426064c2eb865c825711046f6412381fe01640c98c2081ff00ec01f80ff0203121419c40ff806a032401f82a50bc6016411f801900220f741ef83e3076e07fc63688610fc1016601a803f0bc609242708722807f040407f803505de073c152829f0076113c2f187b30b1e18640b2827504f240bc0c881930a1204ac1248fd30b561fbc26e83f902461c840ee813f18da00fc4338c4d06ca01da01fc12700b2366401f855902a100fe01f8eed1eea3c0c7c88fb3044202e424e41658a1e318c0ba41018bc600ec0e7829f01fe040413a81910256064c01a82490eda310c1fc84dd09de0d4c4434101891e32340ba40ff807603fc13c8165054a31b407f803501920a7c81781cf034e0f7c206823f0b56087426b8feb0e6a1d4c29840ff806a0a9414f803b020209ec2e68259100e06ac07f81658fde0ce207fcc6d142203241ef840d047e024407f885e820300d42f181010672110c2c7410184ee00d4152829f00762c5c064810107be10343cf823f0b5a2e5c2d587830d1612bc0d5839f03ba31b442f843d02ca0dbc1b481eb198d04060d38c6c81ff219c02ec0ff189901662ad8058806b0a7c01a805d03a60bac81781bb05a1017602e803504f20a9414f85e3205e07a436983c7020101666738d151aa2358466680591aed069e63e82fd190a21d20b2c339084626744d5897b1442191202ec03500ba064c2f1803b054a09d413c829f205e02443f481cf032204ac08085671a4905462a389f680bb0a940e782f100ba00d40c6822d053e09e48178b17020304bc745405d806a09e401d829f05e240bc0c082a50bc6087426b80911fee412c3f4810100ba15cc1db405d8fd20edc23987ef09be1f342d3874518da017406b85510f8101762a4886502a2017406b82e302ca1f0413f88bf194e230a080c03501220a7c817827900761fbc152833918da069c4338c4d06d60dbc080412f825e0172116c40b07f20eac38a81e2825713b40a4406f80ee31341b0822d000e01bc0958e208293212c20f802a80df38d41b08e36806b00ec2f1825b006a12e436a856d00de12cc5fd85d10b8e173c2e9878308ca09ec07880d50292078c2944035853e00ec01a87ef095100d612d803b006a12146f68c8d091e17542e484ef05e244dc39a803b09be11c201ac03b04b609dc0e785e305e244dc202848f0a1e37b430a84150efe00d404b425b854a0fcc00881d304b60a7c25486d300760f043cf425b8076096c242843684b70a7c01d825b053e0b9c254c78308690b9e13b82a507e600440e981cf053e00ec5f1879f0f2e0f3212dc27b0066096c178904b1c721354173443d8d7e23a21f9c3f3086f1e0c14f84358356025a211c62510390fce200803b0f3e0a7c2f783cd8dbe067e0d7809682eb17542eb85c909de101413d819f07a1037601383348077016c01d409b90aa266a01dc2a5007502065618bb8807703741528081013605d401d827915761f42040c03b0d8e09740ba82f9053e026c04081cf079a00442ae43cd8ada1dba04dc1750076178c03e87ed04ba0e4c04d850b0a81026e01d817500fa0a0425d869f027101f604d833900fa1b7c076871b088d05d60ba803b0d0e09741c98c670076020456983e106231034061853a83df09e40f7417580761a1c12e839302ea0c36260885282eb00ec343825d01022b4c1f0840d0022030c0648d9b012609e41e68f828103020415280dc82cf171c50d40dd8076126407684bf026d02061528080813712fc26083388103026c01d808100120374076880f088d037601d80090136097419c83930d89026e06e8081054a00ec24c809b01da024c3c78a9c81bb00ec04082a50012037413c849504ba0e4c33a84d70c09037614f803b01020a942f186cd04ba0e4c5cb8c6d18fa037413d85d90b9a175c1ae85a7182214c206ec03b054a1b3412e85e301020e4c6368c7d04ee2b4c1f08ac90e460c342968672810312ec01dc05b00761b9c188808104f209d40b3843d086a05d42b3832f0c861db42c08c13000a1bdc06e417580760c440b3843d01021b9c3d98eb708021364708823f0ad619d4318821082cf0c4404082790dce)) (q (ReplayFast.packedGroup 6 0xf7624383dc88bb11d42f9444d881e11d45f441ff82f607fa223c3411e5d10e616086270bfd01b6036806b042110c62e985c50a81104603685ae87bb1d9c26443a1893a0e821ecc3fb00690eee1e083c3104e15021d6c4fd05d50eae2e38846873b021c09c429ba26e04da0edc19b00bd02a6054840115a102a627c8b2b15a20da440b81db01520c0c0c0829b049e18945358b288537189453e41db8152189452840a9902e2cac312839d0606076c054862b0c0e2a6c25287e08153066c11f829b0ad612042e8865b1fde02a20edc3030302076c53f84a516650e7631283030302181c0cd839d11fe170c31987470f0208fc364856b0536182c24084730ba2196c554439d8c0e1e043648a550dba101c527847b14a90e2e18d84308713061c0fb430380be2caa16bc96312e60c544a8422d904208b203cc18b00f10b162238bd908890a5e25b8de6852712c42564283804e0c0a124c41907b1045608a9016847b18447f980050c260bbc6e941fd8c220fec3df800507ea1bea0bec23f075504762f6811c82431894160405f82fa09a402f860702422b420edc2690636141438c865703b503e620b80f9052d05f624e805f0c0e1e04090c23f003a24ac018859d055503d681882f080bf18944b6862502fa07f428a852b053e03d4090823d11d60eb43a1862b00be1c6432b826b04e616d406f860b08e61f4424a423d8a560a7c0be862501ea12dc0fe8515024223ac1d687430c5608f438b87190c7a195c13582730b6a037c3058473089a297c1898249080e27fc5b08b85071e2df2124c7ef02c108f6090805f8b86141427f83130b621e7c305805f080e26c20fec6250a560a7c48240f592da241428a812111d60eb43a180f50e32195c13585b50c1612cc26b41db858209ca07acba5111203d20d4cb9f188d05f63128043133d03d618d8b3280f301e46f740bf86360c5c57f407d8362025a02fc625169e11e458c404380862caa023cbcb0e39010e259804308e602fc0238607001201f45694047817e017c11e856f0116177c07a8aab0c26011a07ac043017e017c11f851a81830c9c3ba405f80be02fc124846f095214ac25b80c1008611cc2ef856718fe083c417838b106201e40fe861a817f017c05f82d7052502fe29580bf008612a4295805f0ae603d431281619036256a07ac7ef0f3e1574077801f0589017e2778042808f15bc0be40438086017c25f852d008d017e02184a9008e15bc2888ffb0a71011e0238607008600241244043808e14ac07a8161047a022c02f83890ade084c03684ed018a18042ef832703b61d0460387b9008620ec0bd84390c3505861c4852b01ea13b40238b5d209e0a0c63f84a916ba2e8423781610f3e12141c981a880fb032403e4389902e12a407a8c7f0a9d03d6568804701ea0bbc2c040f581ea15bc1dd40f5808e092463c8c75095203d4023805b018206b42ad42c580b60c9c30084ed0e821ee460985010352413c14141db8c26076c3d8429787121aaa0b0c6070c4a18ac3c0887d058a2d44567825102c1011e0238c7f15a10a0e12f84aa808f011c141829705af15bc25f8cd6852f0a0c02382938a5612fc5e582f105120b5c149828f209e335c14b848f0baa155422f42978c2a177c2838410850714ac05f8817095214ac023855d073a182c3a186b70506181c1ee82970c1e18ac31287e10f022b3c22e8728852f14ac02384b719ae12a41c48bd5082e3704225850700b61d043dc8297012d0f762b9852a841f105410789de8507159c2548047096e177c141840b00e6140430d428387ba0a0a2c0c567090216042c7c043000915763f78415090a083e60487d701dd02fe2b780bf041d033e16b81e2817f2d7454481e2808f011c3fd852b05e20a3c29d80bf012d011e295855d0b1e15cc24785c90bbe18542b785d5019e159c02390ef05e216761478096808f205c023458f8a2215762548ffb0a7231d4295855d0ade163a2aec55d012231d429588170ae60784023c04710f9163e10781e30ae70b5c178455d98ea102c02f81ad012d156e312805d119d153e303862b0f0229742ff854e8ab312ec336454f8b66220c30545498ade318a296c56f19560492295c4a90743181c155438998120e820a5c14b029a0d041c445298c06176c23682910009146e315881889e300d457944ef8c4a135e40e895a8967101c56844a996561276315862506d226c2238ce5119be06d472044379366189c20389ae814f029404e80a717fa10da21ec691073d108e035851b084510de7ee8096882310442ed4427880e016a211c06d00d602743c4441f8042008c27b441182fe1c6a1f9c995071e25aa1f3c2331a9a06cc6b443e3964a2d541c78b6a87971e642e1439f82e61cfa1c6c3cb00690dae3b087ed084e09d43e14311862227b420989ee86d3101c01a435397a21c241de43118822103c4f8430d88123f7217ec34108ed0b9e5f1881e84431d4c70740f9844203e2140c75b0eae2e4c3ae40d986ba069a06ac02b01b20354235427f8d462aa2132c4410445096e4ce831912f509161f382451ae20d9c7c2424586da0d7c6b9422d92961bfc4a8422391020cd2110cc1319221da210ec339034d08360a681971f25052e0a58245059a28bc55141ff93e6083a0fdc62711d507be308854e83d727a44a241dda0560af20e7c7930c4e) (q (ReplayFast.packedGroup 6 0x82c7eb405d80ba022405181b307ce115467840a39a7211546774089846606fc0dc8c3e80bb145422a8e970d4233d202ac98b0c4e261a025c6090ca500ce01a82ad00ba17e401986130b9e0b8400283a310b214d41f4867b18a100ce01a82ad00ba17e402a803300960dac27680a3014d012e01a82ad00ba022401980a3009617542fc85e30a6e1b5a044c033006a0ab402e805500b609ec12c85d90bf2178c04480a5182202fe02d8096814b41e40d585990bd5022613d84bb04b217642fc85e30112304404b408983560e542f54033806a0ab402a805d0066028c276869d0111028e13a85f9205e0292044c03304ea00d4156805d0bf2178c383803304ea00d4156805d0bf2178c3d3805d006a0ab42fc8089006609d405185e3100602fc81785331bc60b942b2851304060eda05fc0d9072d028e40180bf01463fe205fc5e303d2176c0c0803501b202fc257830e81b3016c01a8190817f11cc4998629161a2c6457f80bf08562c12019c055011200cc025c0350d8500ce05185e303d200cc01a809105c2012c5c881f0814f17e40ea87bd05f206aa051c4e10ce9015601a82ad00ba09dc13c805500b6178c2fc80a3014e286c3d388590b4e199a053c5e30baa3042051c035014a0bdc0518096814b178c2ed84d11851015602d827900ba00d415680a50042007c07881ab077210fc02a8096814b09e413b8035055a01742fc8089014a2f8c11040a580b61e0c0528435006a21da052c8810f06178c1db86f10b4e06ac2994089806a0ab41dc805d806a017402d861305c200141c381d902960fba02ec03500ba022407e8279014e028e04e8cdd023e092a044c05d014a28cc01a82df003e042c01081af050200d4156805d146600840d7808904f2028c21f8055014d028e02e8035146600840d7808917aa029425b87de8113029416f801f021603c4140405d8112049c01a82ad00ba09e42f18537023501762f1812704ea00d4156805d0c1a0a6413c805b136a02240f480a3162e1384391812a80bb049c01a82ad011201742f180d9027e07b407284d8827f07a419c40d980b600d406c8134824f016c044840100ba028c0938035055a124c1ae81a70dbe06bc25b85e3027b1c8c04b412f91be23641c788e4824f01740448127006a0ab4690833900b6028c50d80d90b5a0aa2093c05b006a0ab4044812f0f0606bc27081270d9d04be051808900ba10041ae821c824f16b404b40e5896e19d205fcb0d017e2bf2051c035026902260448035055a028c13c8a1b01ca046e50d8b570125039625d820b0279028e01a805b036204ba044c05d0bc6028c072827501120ce41e487070ae20efc1d5408981ca0174044811a81cb0174051805b006a039408d833905f206bc04b82d3048d046e01a869d0559039601a82ad0446099422187b301ca016c2f1864b0202161a072c2230886091c02d86cf07820f32051c05d006a0ab42f180e50c1a028c0448275053209b42f1805b076e13844da80350322046c34782070255046e02d89b5006a091c08d8565040204aa08dc24715ae2d8c20683c70255028e072838301ca046c09f8033006a0ab430685e304da028c093817705320642051c033006a178c169827b0bb206441ab80a30496022c0b2419185c2012c122413f806a016c18381af025f21dc04b4127806a091c04b411b806a0ab424980e580b603641cb40cb832e079a056caa90103172c17d405d8102159c08d8035055a020405685e301961834093849300ba09d40f4873680bb04fc2b381b100b600d417c850f006610042ea81e10f66039426f84e11ff6129c08582e100ba2212065c035055a02042b380ad14e209e4065412b825e0bf445a40cb8ace1b3c5388193032240342e681b1006a178c3d980e5077e12c47fd8bf915ee0b8408581ef00962e444424081815a016c01a82ad019604ac306808118ce0dac1238c751ff606bc28380968257112406580ad006a0ab4095850b143504ae438827a819702b40658127027e02b40658035055a18342f18493025609d428d8736825700d40cf41278bc6146c09540cb815a11240938a13032615bc065878304ae1ecc6034127889202b401a82ad048e1a7424789b504ea07447fc820d0f66016c09386790aae232a106c2e10b2a0832247c035055a02b4224869d033f091c02d82f9033d074601a81d0889300d41568279089215bc538444984f200d4123805b00f90b262b68a70815b123c073848f006a0ab42f184490c1a016c0ea8275015a03162b383b6815b178c14c81d50322031401a8397015a2fe4170806f059209121cbc035072d112601a82ad08922994621444980b603642ca8035091e03142978191089209d40cb8ff905c21442224c71b089114be24781d48a2305340e88f92891f09e402d8035055a178c297860d0a22123c63c856f0baa091c71880968a5f09e401a85e90559146e2b68fc4818b284c0c985d7018914561f38f2085fb231c17e88c08a0f178c3ca44fd92b6269c1a0898a89df1d3447444db8bfe0b042be82f48993050c0e944b38bc607ba258c567090112b645e895f12ba15dc47941218242164a255c765015d12763008c5d18fe391c3de43ad875a0b1a24ac6670a5d11ee19c8f2a88f318a4477444d889a23fa1e5c5790795117e0c3818911a1084660484da82df084410a816f019d) (ReplayFast.packedGroup 6 0x46c0d684070012013c0c7842716ca100460985df005e0144030811b002a03c44a683670376260c28e8d4e80c3037c30b8671026e049c2d489f0805f3fec5b28109005e0554002405181e2109c0c780a5002a03c4200804f18260c4c0048427080e046c0288367068226844c7896501b60e3c22b8cfc80a3101c004804f0236100400a80f1062601160478953129e252c4aa894909d61464030855f08a21d3a00ac0f1067610040278c13062600245b28427080e063c2ef81d30236054c34e833105e605240b8802f002a014404780451f6901461a089a1131e259406d838f008b115c75a4015802a2532017cffb16ca042c2fe82b0802b01140dd8983130a1dc47da8f011b2e3ad419f8147005e02e406686cb00a204740d2801482e33fec0e98c131cee183439b8171051a042a0a4c04f0802101c004842703a6046c0a9869d1ff603c419d8c1316ca063c271900d0976049c2fe810b029239dc0b8c1cb037505260a482f506821cf2078c401009e304c0048b65084e101c0c780f103a6046c1ae81531f4a1a747fd808f037605c48068fab0bfa042c10e41718802013c60980f100122d942b38407018a109c0e9811b06ba3e9477f81531ce2363c0dd808f0d3a0cc405c818f1f5a051c1e98069024e31bc0c083130bbe11cc3068737049a05c41338a4b05ea441425684eb071e11744b8417184fa0a34144828b1d663e347ad80cd044a37fa08dcb650802159c2ef83b90bf2124c3de873705160682078c567018a00246378401009e304c5b284070bbe003c07883b90bf2124c3de8a0b03423fec838828b000a1dea078c00916ca101c0c781530d3a046c093817109c612ec078417180122d94203856706ba109c1ac81530236100434e8127141603142ef860d0bb610c407841538012013c5b28407031e1004093830509c612ec25b80f68237109c0048b65080e0d74200804f0d3a338c63a81ad037a394a078c1490a8e0bd2062c0090bbe173c2e480c52019033e5a48b3d071e2c82047c94f12aa0e3c4a4406f926e18a44be404f8ace177c004850d0b92403401dc5cf076d002620380090076100402685670802226c01d81eb084e063c027806f0f3a03dc2c98ce480df159c200889b007607ac203806f0b260974047406f884e159c200889b0722064a027c401031e101c0f5803b00de013a047c0f7093239ca037c959135625ac4ca88cd120626cc1b6836706de32c437186ed0cd610cc22c897b0f3a2622027c0f10ace100444d806f009e102c01d81eb0556023c544892b019e05f2047c08f0406382a078c1eb055d01be200803b0099013e21381d30ace177c2a0404d87e626aa01dc4010bbe109c40b81d3007614dc2b381eb165624ac11f82ab162e05ba01dc03b080e03c201dc4070012109c40b81d30802010c0f585670bbe01342768c5d093a2904077803a809b101c00481eb0ace10040218427031e046c02682210ace282c02180090122205c0e981810bbe40a40b88735009e180c2ed8509044601bc0a481528447205c3ff85e70c161d0c3548625058209cc4e0404f893239ec02781488443109c40b822080771fbc01d411b88e6138c25b811b141609747e98be483d707ac2038035165508860e984b083d7101c01a81ea836b06dc65f41b39bde37ec0da8cd08327177c555418f89ba10040c78c9f210a0564002876c831f102c200822303662d942038009011e327c2b385df032500ee27685df0662282c63a9029031e00ea0d9c40b16ca134c26a8241036610042b382208447100464f85670bbe01ac04e8407032701cc0c98fd68417082c814873484431c9c3e2411b8c4a046a10ec3ff04760d942298fac84171cd47e9820a841b0e3c72a420b86161192101c96b1d2a2332100c2d905e107c62ef83d4837f117c0df41ed8c52267a0f0c035096e12448128b9683b3164c3ec41d587c21bea07dc139018603ea0e8c58d027107367248e57036a33a20d0cbeb0dca06820e2cbeb06ea06820dfc8e1030a23ea07dc3c701f629da028c0cd08ae132c02841bb989625fa0d9c4070011067e3409067179d03660cb80d8833b392c67581b51cb1065e2e7856f0a1a0cac1e1819708de41b20cbc3b503271edc00241918bbe021c413801682ef140c0b0c6470b6d052e0808161029505367f68c9c82931c044a5405d80ba19ca025c04b0cdd048e29b8ea280af2f2c389403780ae016c0138029029220ec01b85bd02460fba0a4c05b0cf60bac86d82d080af016c014805712ae173c2e381ab07da0e6c298883c80af059402d8613005206ac168805702ee052202bc05b005205940d582d10c22173c2e386130322441c02b883b006e076416a8ff307de053415985350a3a08fc48b81cd142d06460b2805b03760baa0bbc5cf0b8e06740dd851f0a6a1ce4175416580b6074a0a4ca6103462aba01dc023007605220b0c4bb0bba2b4c08083e105e21c54061813882970bc4818840c827f13a407082710d4e16142078b65129904ae27685f910d1049e1508032823f150c11a81a30d1a326a05bc231030a02da08dc1610f3e135a029c2a70bfa0aba016c02d00a503f607e811b1b1e06ec6a6411b838a06e47ad40fd9f0235a40de8f3c81e30ab401a82aa81cb28940c28a5281b3177c28d40a78316094469340a58732115c11740a38a7e139c291408994ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c005844f0972043403c83fb15a6016c20085dd07760ee4005844f054606c4564805d034e165c065410d821a138a067c2c900f30a9403c819a81770e4c117845506b101e62b684b91541015661982f51c29005e0d48cae80170ee402a82a5002e066c09580bb019e0d6c15183a70015005e02a8133025602ec0678017054a0a8c1ad80211182260c4af8981001614fc00e807911b9015600480bb00a904ce1fd80ce8257033c00b8031025640343da85c90cbe02442b780b28257005c58b80bb0546033c1ad82a507fa002e4c189810a7e008448889831302002c4c340bb8176033a093c189030a2872067cbdb019d047e061808b078a1b3a067c2a500420a8c48880cf0fee1ab431b8983129a151c4c587051309033e00b88c101be0a9401080e10d3a25ba00bc3b9002e2f6c4c1403d83120c6c13786ad0d5e18cc0bb4017825600f406782a30bba40342e3801709762f2c439814a819f2f6c15181270256033a01ec03d0256049c15180bb019f261c488811f11b9028e52686c1066e2ee4287400b8346093c2fa84e703121f5438787190d6618743288285050e148405181c7029e08a42bf8239001500f60958127054602ec099856f007a2d445428b47169e139c3ea8aad077900f60678911007a2602067ca83168a2d3429f8189019d04ce0b3900c825f1bd419b86c08257101c5ed8517026604ac28b835c8257016c1518029035e04ac097894d054a177409a876d0dea04f209ac05b097e069c00483388267145c095894d025e0d5425d876d00b60ccc0d3412f8546184401b83a500b606ec1c8412b951e3482093c2a50041044602d82d0819f1c1455685c2807b06240d1803c817308441a840b1806e32a2052c0b1014a24743148930814b24c4313892d080e02e449380a5125214fc01a802103122ad438c8657105a0a8c48340a58172249c15287eb0042029401d8b65031224842a888451245029605289270173002449686271261029605280b1925e189449840a5804224c4314891d09260a8c1dc89071252139c41681890a7e2eb2030c00d03f6239a006c00d014a2394274803b0ad2236418b806109f209a40cd845f0aa213fc38b864701620f9405c88dd099a1d1419c812f1e5102e646c803b089e323c46d849304fe0ee418483548163003405288e509d200ec2a8826908be13fc38b864709f2066c2b488d916ca237464788db09260ee422388e2814b00ec0068b6511ba0294471835d0a7a0d0427c82690312066c79740a5801a1774134803b0bf20ee417d847311b60c6422f855117ea0d0c1a38a4b11a5018613484b9097612dc257882111b222cc1a388db11be376c3778633067a238c1dc8b6508e623ac09788dd098a0442006c5dd09f209a400684b70926100403085370ba21114199805b0dea06241634061896e13e4200849304d20202006c5dd001a14dc20084f90076208419c805b05d9003627c803b00c2029419c88210ad609a4006846f05da014c36784e12019003601d855109f201840528339104209a407b8f7d1cd22c5c02d82a71b0e09f40dc800d052a3d4a052c5510bba12e424d8189014a0944535897703120c641a140a5924222dc18c80a480c309a407b856b0bba00ec02d81890aa2018450684b90936086c1519105094a29ac128890680c300ec2a881890bba15ac0f7882100c2029446488bd1186170c38b863d196101864ae80610546243a052c0e1011f0624139816d02c21aba01dc95504da31b42ee808f014a15ac4ad858312a60ee401d808f0aea02942b58c6d12b6160c4a98e11077217e42ee88590a620edc308906b1c05029606788d7011e31b427c818712b6160c4a985f9026a00d415180211216093c6938b8f0d7202c448f8613024d023e4ad8133014a15ac004895b12a231b42ee803500420624047891f0c260a8c5258481121622ec4a5824f0be204fa047cc6d0bba02942b581ef0012254401a8021031209443758401011d0296004895109d2256c63688d7014a04d401a80210ac2247c30982a31216093c05c8d2712a617e4093c5dd03d20bec116408181020b1208ecb65024d046e25d81248213018c31f40f18c2200dc43140db82560c94814856f1bbe0682067c00912a1033620a87ef090a2b4c7f8846a818b154442240b98a7e26fc5568704814b25440c388d6812b41e47504061862e15440c48c93105901462a080ab05e1013e454842e808b231c59c88b4805f099c19940219286100401088f5120a23cc00488fb008a23f401788f7009e101c478404f905226ec19e4021880223cc20388f1120a0ea400484b711f6011437488fd120617b4273833d0a7a133438788f7004218741a082a30a46068c47640458dd2240c1dc8045092623d2022c8fb0dd2240c1dc85f9091a2e6447b88f10aa21132017c8fb0dd2240c05d88f1067a1c3c30e853d0c5223bc15188ed0e0a23fa010c479120900262ef856703de002200ac021012a0652004c407031e1004004804f1826031463780f1067600bc2418014805f17e408d8c1d20e2001200ac009009e101c2008c75035a01442ef8c13005e0054078831316ca109c0c7815300c201140528367161e2c0c57c81bd04190296674845719a501161a0804480c325341b38ce519b6147406740518bbe10042038009009e304c0178c7516ca109c0c7805100c2) (ReplayFast.packedGroup 6 0x108a012c6030c26184460980051ba60a440b5401f80821c34028802d0c0610542f08689004a011200ac4870e1a01440168603082a17846a5801f0cca131c20e86190c2e005441c87970089011e02e84870e1a01440168603082a178402380750d1201dc6a5801f083a1864022407780ea011c028802d0d12017414f834508520df42f080750c0601740168415008e0144344841f053e0d141ee817b0a4a05e425f8041106e0c74386805f00d901d614f805d090e1c340168603082a18542e786110c2e20e43dd84451826012c002884305b612aa023c05d090e1c3401684150bc20d2c23380470b9e184464f8528808f017424384150226040c01685e115be13cc03a805d090e1054089810502060a7c02380ee80eb352c30c8839005501763f78051005a180c20a85e100ba18543448075203201dc27b86910f3d01d603a807780ba15c40288415005a18542f08adf0f5101d605f805d008215c42b5805b00da017c04a406d8b2a100c0f3405d80ba1e7c41c8051005a180c20a844108da0d2417f83eb0d0a0ccc0308ca902b21d62030c4150bc21a243bd84cf0015017641c8051005a180c20a85e102061e7c22080550d220ccc015817b0db21ecc10940558c220154180846280ab412c0024051896e04942428617025a173c0cb86110ade00b420a85e1088a0c9c609800500a214a4148834f069208f40ac806d20de1cec58b4051882a178400285cf0a520a4433b404b801603ba022c4f7073e07fa020c4890c064032016c79f04be0984016806b00560c7c19185d30182180c24284b702ad00b613082550fde14ec07740258ad62bca00fc31f0cc9005624581030c06007a005c1030c06002c00a801f86e631c200ac48b0017002c00a844104f203da00ac00b0842040c1308027003e00943018c7101aa0a0c34a8015047a00b200ac00b0506180c013801f004a03540818c7107d61a540208279002a3fb4635850b0f6605ba020c42104c2009c3018ca9005b07c4071401580160a0c13c83b9055d002e0818027003e0094301805b00160cd4749807501d631c406a83eb002a184c30a823d18a2078c3d58500802b03ac081860304c217846388421097a083c10f829d00b6025c1778cad055d002e2ef805b02060984013801f004a180c00580f70c9a0cbc63880d5080a0f9421d865d047a1402005c2a1001213c2000c02d002a12dc000805b0016113c151841b00c20a9443980b90176010409280808083005425b800110e601842ee800b089e0a8c20d805b005a0a9405c80bb02020ee40d8805d18d63f8434e402d802a12dc00080610016113c2ee8ad310e604e407d80c3011a372420681d51255005600a84bb026e000401d800b089e016c03082a5149a0cc437881a6802b0ee4000800b089e0d74152800100c2002c151801505ea008401d8965122a25d4127831508ea2e9a00ac00100c2002c151803b005a0d042a38c75002a06bc23b402d8002016c0d3803a802b24341b8890e800f1c5415e4001861a000426e8015000212dc25d87eb0546101c1fa8409000e0bbc03e4007854a03dc03082a305d206c42cd813b016a136c0458471039a001c3118229028a0f6c3c68108802b0a94005806100021374151801505e212bc22780c90e2212dc25d86190fd6101c1fa80d30b3604bc3f589b5030240342e685c9057602cc2868313005a03dc01080a521f21a9c37e8041186625944ba89a11012263a020c44f021615340208311008901063d1845100ed00b607b844f00aa012c01080a50a9a43e435686350c4225b46588996802b1fac15189b503020a9400084b7097603dc30b86190016113c17482c305de1bdc00a802109ba101c1fa8409023e1c542cd80a521f20adc12886a70c9e1ad415a81c9042e15ec814809905c603f406b805500820f5c08440018fd60184005844f054a026c1868001025e138c005844f01360a94000819b03fa1b3c10382f102b242143f582a3136a17740308089061a21bc5494001861a026c03c802d0812002c22784e303fa0a8c08687eb00c2177436080a30362017400082ef00a2022a000c13b000206cc0658cbd037a3792065c1c30369028e0308336813710247ee800b089e138c0fe80790fd61774360809b0a16186a04dc0610812002c22784e303fa04943f5808d201a172408a802d080e0a8c08682a50b2a02d404d80a301ed026e00582a50126136c04d8e711cf6115470b40b58362079a04dc5a1134501e601684091fba01e4190838480f310247ee82a30fd600a40d7802d09c6002c22781fd080e043415285dd0dea017430d80ab01360c7c5268078815b06dc736409b88123f74016838480f3024c00582a500f210e460140798042062404d402d8016113c27181fd10e6101c15187eb06b60a942ee82e900f206c41bd8eb7004e0c243208c1b015a1bd404b813b05de186c2cd80ab03ce024c26d800708e2067405a814502c619fc863802d19b606dc66c40ad8016113c75b807909c607f41528125205217a203cc7eb0016113c1fa809880c30a940108061044e4032030c3fb080204ac06580cf00f20a8c005844f0972043415280ad01ee06fc601803b13ce17fc602824f0aae0182056c05b025602b400582a3089e12e408680bb0bba321a095c00b089e0ee41ae406184d61ab4319803b00c229ac6c589768197)) (q (ReplayFast.packedGroup 6 0x1e00386a480570a84254800480530c6c0c4803d0b7216ec28189bb0715009e2b781970b1d00960c480c4804718a44cb401d849e2cda00ac4970001003e2498000801727f44fd8579140100160078b5f00060074101800501220762002c015001e2d7c0018005096e009400e8203009a002c27780911bd500765af8005009a265400188cd00160074011856b15d100961d28029004e10643974023896e17842408bfb014a04640ef8c0d0eee0e940148c06803b007400a899c803b25ec001800f16be25ac46689ab004206245f04005801e00843e989af001226740c487d3135e00244ce800f0042000c4668b5f12d626ac5f080f912f5000e00a8b5f12d6267401580050006105c5af829315de137c60c4005800626ac4ce84e909762d7c4b5800f132a013409c8071173a0ec427786e1000a1bf44c482431f79000e25d800301ce2d7c007899d12d625ec18d80df003a20ac079401d92d6265402688011bb5002e00780250016037c01185711576164c01685e1003a0292016c00f0042094401280231f8e002c06f89ab002a26740c08593013e0c4c69340238302003c010802d0e32195c011800b004a003c30980390b261e6c5744039801600be06f80e6801706040078021001600b4008c5c10e31002e00880a50c2600944d58015133a060400780210c9625ec00588cd166a096c1fd8958801712e40058aba80230604007802103061ab4319802d0802003c0108181135600544ce84e908c2060c3568633005a0fec008402d802a26744d58181108225ac015c317086e2562012c015001e066a011d0f901490076309800f17f6150425b8592803314fc576401580122ba2007c9b30c4e26bc31483691289002e325839d01ed001e003862d000e007400a8007102e002c00786251141002e003800b0742002c0038625053e00640c487e6803b002400e4019803a002400c401d800e189431588aa8033001c00ac625111d003e2e18a8b10fd002e00386251049001e00580070ebd002e3148790800f001c0008497006a003c024800a801f001c0008497006a003c0108001092e00d423985dd09f607bc3aa89c70ee5003e003800109261daa005c4fb1435001e005888b0bbe003c032806903de21ec00a8649000e128c250885b0826130c25b81e110d60eac06640158016222c00488a5113a01a4033872b0031002e007889d10fe1cb439586590016001c40887f310b5003e30c8615113a01a40318067115e003c445812500121f2445287dd13a1003e457889d10fe1cb432a800f0f9215ac00a400f80c6019c1c4400b80ca019c33082b90fc6094c14f87f8800f001c3d7806500d2018c31d86491372202c3f184b310f5001e44e801d0fc6003c00584bb000e222c43f872d0cb21984408861305b222bc31388a518f617143a840078012001c452401d80d2018c2f1838d07b222bc42d884d113a007437083ae801f22bc00a889d0f92003c1b487e2803b019403480670dfa187c40589d110fe21ec452888b0ace07ba007c06300ce0614007869b03ed003e007888b0012229403480670c3e00664e888ae801f018c03389a880170bc4115800b0f922274457800f1116002400ac6271149003e0318067030e21fc4ee81f28017002c3f1829f0ff20e3442d88af00d2018c033892b07b22294426889d13a20d4c395877d0c7a198c1d8831b1115002e25d8067115e002c4088613001e24ac09288a51116152c0c483cb1139003e005881105e208ac03180670f920614063824d0579002e178822b00c6019c33086bb02b6002c0fa87c88017198435d863900ce22bc034892b114a274444e40078c4e22ba002c7ef003a121400a84bf000a03a400585e1106e001c12481230032041c1654007801612140038bcb097e105460c800501da03a400a85e1001e00e441f8125005d003e00284bf002a049411387a8800f10542428c1901d212fc0058025106e001c5e5800e800f105460c80e900460bfc59685cd03ba001c2698468804b0afc00782ff165a173415e8805192d007625a8005802a002c20a84850ac618442e383d101fe0014819902b00e611ac11e871321ca0baa00ac01d002a002c155401fa272085200ec015090e002c00082a6802b1e7c196800b0fe200545b2878b01521de200ac015031a105408b40158f3e0c7c005801d0e96002c00e879f063e00543d2401d813a104441c80d10aa500563f8870d001600544f5808b04c62dc400580f4802b002c1738be30fe21e7c19684870e1a1054194869906060c4c609801506ee2f6c0d882ad003a01b200ac1b106062cb42e485fb02fe0ab44d281c9003a050c2ca84030fc20b3c33483e2801f00ac39986828017105400784870f3e002c00f86032046180c00a401f8c06044c00ac10300a9002e00585e1005a0144007879f0c0610540b98487087a044c081849f080e073a007c5e1082a180c01680510016003c0208015087a1e7a00ac54502c9003e25b800f0bc2180c005841500a20054071844a802b003c2f08603001610540b98051033200b456f86f90665003e00784150f3e18442e786030a6a0a3c14a880c801f0d343cf8015001e01fc0e9401580a20ccc20a848506c61d62005c05d00161fc40238041055d002e02e8015008e121c386802d0c06105425b8445063e002c02580250d12007c03084f50e62) (ReplayFast.packedGroup 6 0x336401b8d40803b001400182a3008e0004239803d02ba00cc409869280070014005801d000600540008b65004a0a8c0238473005a246447389b1130e093c3fb81850be2103c32b804f0b160c4c003804b09ca25a44fa899a805b001400a805b0006002c5b28023054600f400780091a420ce40cd81bf005a390c7958d37149a011402f81bd0de206ac784401d800a000c011801500160a8c023800f00d20024690802d121e25cc4bb801d11b501a6012800f12f10096012800f109d00ce023803d001e00ca012c0050002008c023803d0c4e0094031800b0c4e23ac00286270002011c239818504e61abc323842d081e2d944c54067800a0a8c00781a1000a0a8c0e28000805329ec0148a9080ab00142b480231419011e01e8020808b00f40078cb280870674020c0ad008500de02380570bfe00246024023800a000424b8005054a184c151804103a600dc001802306b20144176869f104d00de00780f7006e086c0048066808311bc07a8072806f003c034821a804700142e7861505460a94011850d067600dc001805b03360fbc1ef83871952441c2804023800a0cec011800100b6116c1f783870ce100f61528004806b2d940024031823a0012017c2fb000900b602282d6801701d4016801f005a0024017800f0016015419c8035033606fc6028057008a3caa016c00f006a00bc21c400b805e003c309806b001600d4090806708de01cc17880a1201d002e00a806b006200bc309800f01be048414f813117a601b4020803d005a002c7ee82cd0e923222035c06b00eb0054002406b801200bc007842700d100c6017800f00620024203858d00d300d4602805703a500c6034803100d601b601781df002a08dc094800b0736378c38e4069805e003c2c68067806a17fc02381d2801f003c00240658c52269a01dc3610075017e1b3803a80b3151c01d40578aa200ea028c35f007501261b6803a808f155c01d40238c22008a022c4f90459010e66c81bd1c7d007e2b58003172a08fc20083f9081602bc100801e8017012400540418092276201ec049140100b602489cc800b01240024027814a43e4010401396da28ec5638ae7016e295a003c3150075000e25d800300120494003853b008a1634009820505d6199c8724013897614b4001400780061d8c0c884bb024a00242b78015000e318c0218175004d001e00184bb024a04e401882050059000e8678007002a004c5e582f108120fd43d082ab097616fc09b8279000500b617880150a4e0bac04190e500ae2b4c14b848b07ee199a009c007002a08fc00985c70b9e13240168379092900b65e58ad30e3a13540fe4013800e12ec0208207002a16fc00140078b7e12ec29d80070546004c104803d0d9d004e25d8035000e003c0a6805b00260bac0e981c1058d004e1788007000212ec02d85bf001e00d40a6848d054618342ac80970356109402840078976016c01a853b01062f2c0f282e9055600b4178912b05361e841e78007008e025a003c059046e050417582d10026167c05e8006805b14ec02d823f04120164016400380be000a031c5710972010201fc03b0aa2062418b803f1e560dfc6a0403f80c6062401d8551062e141438c86570c661d1c01f83650fca0ea427c8f2b0672124c0024063807600fc1b281890aa23cc201fc03b0312154418b803f1e5e3adc795403f831200ec2a8831709f200fc01d855103120c5c79581890076154418b85050c661d1c38c8657075213e41bf8062807f0ea4795803f0671018e01d806300f61f94002406397ba11ea012c063004a00244d84025892e00ec246899f004a262a031c4970076018c18a896c80c7125c01d848d092611cc4b6898b0aae323c1b886ef09fa18d41d9807100c6037c04982c080c7023c3e3899f030206142a488ea805b00b42a04061805a1c0a02ec02d0a6d015601681e880a300b433e404d805a292a023c02d0d1d0106016861a807318bc4d8403383120392011c03900820ea4026800108e6008c01a8047006600ec25d848d09260744489802112e225fc12785f7191e103c37986571936237c4c88589131a0024092803d02a101064b0802d009a0004249804700822f140284041809a011c011803300aa12ec0e8804100c20172020c001092612ec01a86db0ae2021c020803715b1018601684bb05de04e40a8892480bb00b425d82f118b214ec05880ab0c35015625d81d118ce06440a882ef18b202c2028c023006a0134004804700661304690805b03a601542c880b1220e01440a683ac80ab00240198023007606c42a88111106a2a1a019c04d054600e2011c04d092e00044cb84070045006e016801a805700ac0194051847e067a023c0470071012e18c803a808f01341518047000a012c0108c1f000212342498015007611cc0288a8113e22cbc5a0824f00121ff418c8b3a80a3307c000801508e6014446189131326093c0048577131a062c00640518002124c4b8404b809a012c24b800115c2101c025404d808e0012025c035007300e44cb402380461692023c625132d00b602385dd005a0012024c02d0a55011e2ee85e30555011606c876302360bc438880268083037419c80f3156d00f688380f0807318a449d401f8f8a078c045801e800f0864003402d96562b440168b9508160fe43d0892a805b002414f840103b5))) (q (q (ReplayFast.packedGroup 4 0x44a3401d800224fa00bc001054d005600088d480272ddc002400f8fd60012005c3b90009001e0008013004223ac05280a71359000e0378001800a00540058001003e01a2000c00b003e002c00e80d9000a0074000800b0ade016c00b803d001e000c01285ff01ee0a8c023847300ce06c4021818105ba001c53d8b2700b21e1200ec005002e0094023800108e60074011824f0ffa001c0258b228047001401e800f000600942ff82a30052011a00ec00b0046018a00bc003004a232a005c003004a002c004801700d2232c00280250546011c00084730ffa0b7412781851411005e012800b0012003c4bc8313007a003c0018025001600242ff80f7000e005c01d804912d239c42b68beb0415005e0028001007a003c0018025001600242ff801701ee0a8c5b28383005a33ac81480db00a20d5467140178626002c0048025008e003c0c0818508fe289c0038a1e801700940238017001606240198185000e28dc02a81268017001400b803d0336003c00180f70002002c01b804907063362005c03d0336003c00180f70016392a00bc005007a066c007800301ee0a8c0008047003a01141c0810f0082392c4f38c05002e0d1a020c005007a003c00180f7054600dc0d58040808b00f4007800301ee390c01b8f2a805b00f4007800301ee) (ReplayFast.packedGroup 3 0xac014800d805e004c010801101be214400a88eb0bca0034052856b0099005600f853f09ce07e403880928027005c01084f9003200940cd8015003618a40168013007d005601280210312009c31486ad178e0052012c0190022037c55d8021031214fc01280270c521ab4016863302bd009600c861300ba00f200cc0210022038431480248023008400c80210312004201cc00107e100be0018001805e0004203803c8057002401e4001807600ac000400d8072007a002c00d000900060008052807b0004361403b8bf6001201bc001127100ce0008936805b000449a4029800224f2012c0011171008e0008940803f)) (q (ReplayFast.packedGroup 2 0x2ae2001c001001e0084006801300060384025803d0012002c23987c703160012004c00900c9004e0eb800c80230014010400f83da00360068401007900360068009001e0072006c009001a11cc005801c801b00a4016800d09d2008a006c001006600d401b805708f900260068011007a00244cf40118c52) (q (ReplayFast.packedGroup 1 0x214000804b000d000601c8009000600840058473002a004c000805702d2018400240098012003200ac629001900060008b328027000459840058002) (ReplayFast.packedGroup 0 0xf420380310056003c00081e5002200f2000c00d0c52002400584730006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31143 : (runProg 6 (evenMask 217) (s31143,get4 s31143 0) p31143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h66 h76 h77 h80 h84 h87 h92 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z5056 u127 127),Z1108,Z1108⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6248 u77 77),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z3059 121),(R Z6980 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z271,(R Z4648 u127 127),Z271,Z271⟩,⟨Z1358,Z5473,Z1358,Z1358⟩,⟨(R (R Z2265 u12 12) u48 48),Z6580,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3472,(R Z7175 u77 77),Z3472,Z3472⟩⟩,⟨⟨Z519,(R (R Z4796 u12 12) u76 76),Z519,Z519⟩,⟨(R u65 Z1692 65),(R Z5679 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z6761,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3738,(R (R Z7477 u80 80) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z864,(R (R Z4870 u12 12) u76 76),Z864,Z864⟩,⟨Z1859,(R Z5872 u127 127),Z1859,Z1859⟩,⟨Z2833,Z6857,Z2833,Z2833⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7716 u116 116),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4456 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6324 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3221 64),(R Z7060 u77 77),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1424 92),Z5510,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6648 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3533,Z7220,Z3533,Z3533⟩⟩,⟨⟨Z621,(R (R Z4816 u12 12) u76 76),Z621,Z621⟩,⟨Z1741,Z5720,Z1741,Z1741⟩,⟨Z2635,(R Z6781 u80 80),Z2635,Z2635⟩,⟨Z3789,Z7515,Z3789,Z3789⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1920 u117 117),Z6008,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2883 64),(R Z6883 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z4080,(R Z7815 u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4530,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2177,Z6400,Z2177,Z2177⟩,⟨Z3325,Z7086,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4742 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5562 u117 117),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u126 Z2394 126),Z6719,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3609,(R (R Z7299 u77 77) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z5793,Z1773,Z1773⟩,⟨Z2672,(R Z6804 u116 116),Z2672,Z2672⟩,⟨Z3858,Z7584,Z3858,Z3858⟩⟩,⟨⟨(R u20 Z983 20),(R Z4951 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1962 104),Z6060,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),(R Z6901 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4232⟩⟩,⟨⟨⟨Z194,Z4592,Z194,Z194⟩,⟨(R u121 Z1277 121),Z5419,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6472,Z2228,Z2228⟩,⟨Z3412,Z7138,Z3412,Z3412⟩⟩,⟨⟨Z459,(R (R Z4778 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1601 u87 87) u127 127),Z5629,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6740,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3671,(R Z7331 u77 77),Z3671,Z3671⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4851 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1822,(R Z5836 u127 127),Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z6825,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7628 u116 116),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4990 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6184,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6940 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4404,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,Z5219,Z1118,Z1118⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6266 u77 77),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u64 Z3088 64),(R Z7014 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z294 u66 66),Z4684,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u92 Z1368 92),Z5483,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2271,Z6600,Z2271,Z2271⟩,⟨Z3503,(R Z7184 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4800 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1700 65),Z5695,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,(R Z6765 u77 77),Z2596,Z2596⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4874 u12 12) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1873,Z5962,Z1873,Z1873⟩,⟨Z2839,Z6863,Z2839,Z2839⟩,⟨(R (R Z4042 u12 12) u76 76),Z7778,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5277,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z6348 u80 80),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7065 u77 77),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4726 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5517 u117 117),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R Z2344 u77 77),(R Z6668 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3564,Z7258,Z3564,Z3564⟩⟩,⟨⟨Z653,(R (R Z4821 u12 12) u76 76),Z653,Z653⟩,⟨Z1749,(R (R Z5749 u117 117) u127 127),Z1749,Z1749⟩,⟨Z2657,(R Z6787 u80 80),Z2657,Z2657⟩,⟨Z3806,Z7540,Z3806,Z3806⟩⟩,⟨⟨Z958,(R (R (R Z4898 u12 12) u76 76) u117 117),Z958,Z958⟩,⟨Z1924,(R Z6022 u116 116),Z1924,Z1924⟩,⟨Z2908,Z6887,Z2908,Z2908⟩,⟨Z4104,Z7827,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5326 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2186,Z6420,Z2186,Z2186⟩,⟨Z3353,Z7092,Z3353,Z3353⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1557,(R Z5577 u117 117),Z1557,Z1557⟩,⟨(R Z2425 u48 48),Z6724,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3632,(R (R (R Z7305 u77 77) u80 80) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4838 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5807 u117 117),Z1791,Z1791⟩,⟨Z2678,Z6809,Z2678,Z2678⟩,⟨Z3866,Z7599,Z3866,Z3866⟩⟩,⟨⟨Z1023,Z4961,Z1023,Z1023⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R Z6923 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4614,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,(R Z5427 u117 117),Z1288,Z1288⟩,⟨Z2237,Z6492,Z2237,Z2237⟩,⟨Z3425,(R Z7150 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z473,(R (R Z4782 u12 12) u76 76),Z473,Z473⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3679,(R Z7367 u77 77),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4856 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R u126 Z2812 126),Z6832,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7637,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨Z1079,Z5000,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6202,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6948,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u94 94),(R Z5231 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z6288 u77 77) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7039,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4692 u127 127),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u92 Z1373 92),Z5496,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u112 Z2279 112),Z6616,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3519,(R (R Z7200 u80 80) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z602,(R (R Z4804 u12 12) u76 76),Z602,Z602⟩,⟨Z1706,Z5699,Z1706,Z1706⟩,⟨(R Z2610 u116 116),(R Z6772 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3776,Z7500,Z3776,Z3776⟩⟩,⟨⟨Z899,(R (R (R Z4879 u12 12) u76 76) u117 117),Z899,Z899⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨Z2857,Z6868,Z2857,Z2857⟩,⟨(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7792 u116 116),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1193 20),(R Z5288 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6360,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z7070 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z4732 u127 127),Z334,Z334⟩,⟨Z1447,Z5529,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6708,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,Z7275,Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4825 u12 12) u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1760 u66 66),(R Z5778 u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2661 u116 116),Z6794,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3824,(R Z7562 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z4902 u12 12) u76 76) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6032,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4116,(R Z7832 u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4551 u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u57 Z1242 57),(R Z5372 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6436,Z2194,Z2194⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4768 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1574,Z5595,Z1574,Z1574⟩,⟨(R u112 Z2429 112),(R Z6729 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3647,(R Z7313 u77 77),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4843 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,(R Z5815 u127 127),Z1813,Z1813⟩,⟨(R u20 Z2682 20),Z6814,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3966,Z7609,Z3966,Z3966⟩⟩,⟨⟨Z1041,Z4966,Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R Z6106 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6928 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4264⟩⟩,⟨⟨⟨Z247,Z4630,Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z5435,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2241,Z6508,Z2241,Z2241⟩,⟨Z3441,(R Z7156 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4787 u12 12) u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5649 u117 117) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7399 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4860 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u40 40),(R Z5863 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2818 126),Z6848,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4015 u12 12) u76 76),(R Z7665 u116 116),(R (R Z4015 u12 12) u76 76),(R (R Z4015 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5021,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6212,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z3031 57),Z6959,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6304 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7054 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4708 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1378,(R (R Z5505 u117 117) u127 127),Z1378,Z1378⟩,⟨(R Z2292 u76 76),Z6638,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3525,Z7208,Z3525,Z3525⟩⟩,⟨⟨Z609,(R (R Z4810 u12 12) u76 76),Z609,Z609⟩,⟨Z1726,(R (R Z5704 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2619,(R (R Z6777 u77 77) u116 116),Z2619,Z2619⟩,⟨Z3783,Z7508,Z3783,Z3783⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1895,Z5996,Z1895,Z1895⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6878,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4064,(R Z7801 u116 116),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1201 20),Z5301,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2167,Z6376,Z2167,Z2167⟩,⟨Z3321,(R Z7076 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4738 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6715 u77 77),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3593,(R (R Z7293 u77 77) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),(R (R Z4829 u12 12) u76 76),(R (R (R Z702 u77 77) u80 80) u94 94),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨(R Z1764 u66 66),(R Z5788 u127 127),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2665,Z6799,Z2665,Z2665⟩,⟨Z3835,Z7575,Z3835,Z3835⟩⟩,⟨⟨(R u20 Z976 20),Z4929,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1954 104),(R Z6044 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4204,(R Z7849 u116 116),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4579,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u121 Z1270 121),Z5415,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6452,Z2210,Z2210⟩,⟨Z3385,(R Z7105 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4773 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,Z5615,Z1582,Z1582⟩,⟨Z2440,Z6734,Z2440,Z2440⟩,⟨Z3665,(R Z7324 u77 77),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4847 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,Z5829,Z1817,Z1817⟩,⟨(R u20 Z2686 20),Z6820,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7615,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z1049,Z4977,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6128,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6934 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4284⟩⟩,⟨⟨⟨Z267,Z4640,Z267,Z267⟩,⟨(R u92 Z1328 92),(R Z5453 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2250,(R Z6528 u116 116),Z2250,Z2250⟩,⟨Z3456,Z7167,Z3456,Z3456⟩⟩,⟨⟨Z493,(R (R Z4791 u12 12) u76 76),Z493,Z493⟩,⟨(R u1 Z1672 1),Z5658,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3727,(R (R Z7421 u80 80) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4865 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1849 104),(R Z5868 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2827,Z6853,Z2827,Z2827⟩,⟨(R (R Z4028 u12 12) u76 76),Z7705,(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5050 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6234 u77 77) u80 80),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u121 Z3046 121),Z6965,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z5193,Z1109,Z1109⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6252 u77 77),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 Z3060 121),Z6986,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z287,(R Z4679 u117 117),Z287,Z287⟩,⟨Z1361,Z5478,Z1361,Z1361⟩,⟨(R (R Z2268 u12 12) u48 48),Z6588,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3473,(R Z7177 u77 77),Z3473,Z3473⟩⟩,⟨⟨Z535,(R (R Z4797 u12 12) u76 76),Z535,Z535⟩,⟨(R u65 Z1694 65),Z5682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3739,(R (R Z7484 u80 80) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4871 u12 12) u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u104 Z1862 104),Z5956,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2836,Z6859,Z2836,Z2836⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7728 u116 116),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R Z5267 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z6328 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7061 u77 77),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4720 u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1427 92),Z5512,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6652,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z7232,Z3534,Z3534⟩⟩,⟨⟨Z623,(R (R Z4817 u12 12) u76 76),Z623,Z623⟩,⟨Z1743,Z5740,Z1743,Z1743⟩,⟨Z2637,(R Z6782 u80 80),Z2637,Z2637⟩,⟨Z3801,Z7516,Z3801,Z3801⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4895 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1921 u117 117),Z6014,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2885,Z6884,Z2885,Z2885⟩,⟨Z4084,(R Z7817 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1228,(R Z5311 u127 127),Z1228,Z1228⟩,⟨Z2180,Z6404,Z2180,Z2180⟩,⟨Z3326,Z7087,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4743 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1553,(R Z5565 u127 127),Z1553,Z1553⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3610,(R (R Z7300 u77 77) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4835 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5795 u127 127),Z1787,Z1787⟩,⟨(R u20 Z2673 20),Z6805,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3859,(R Z7586 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u20 Z986 20),Z4952,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2952 121),(R Z6918 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4598,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),Z5422,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6480,Z2232,Z2232⟩,⟨Z3413,(R Z7143 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4779 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5630,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6741,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3674,(R Z7332 u77 77),Z3674,Z3674⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4853 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1826,(R Z5837 u127 127),Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),Z6826,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4004 u12 12) u76 76),(R Z7630 u116 116),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z4993,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6188,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4406 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1121,Z5222,Z1121,Z1121⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6268 u77 77),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7025 u116 116),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R Z295 u66 66),Z4687,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u92 Z1369 92),(R Z5484 u117 117),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u112 Z2273 112),Z6604,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3505,(R Z7185 u77 77),Z3505,Z3505⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4801 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,(R Z6767 u77 77),Z2605,Z2605⟩,⟨Z3757,Z7495,Z3757,Z3757⟩⟩,⟨⟨Z882,(R (R (R Z4875 u12 12) u76 76) u127 127),Z882,Z882⟩,⟨Z1874,Z5964,Z1874,Z1874⟩,⟨Z2840,Z6865,Z2840,Z2840⟩,⟨(R (R Z4044 u12 12) u76 76),Z7779,(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4472,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z6352,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7066 u77 77) u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4727 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z5518,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨(R Z2345 u77 77),Z6672,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3566,Z7261,Z3566,Z3566⟩⟩,⟨⟨Z654,(R (R (R Z4822 u12 12) u76 76) u117 117),Z654,Z654⟩,⟨Z1750,Z5750,Z1750,Z1750⟩,⟨Z2658,(R Z6789 u80 80),Z2658,Z2658⟩,⟨Z3808,(R Z7544 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,(R Z6024 u116 116),Z1931,Z1931⟩,⟨(R u104 Z2914 104),Z6888,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4108 u117 117),(R Z7828 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4543,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5350,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,⟨Z3355,(R Z7093 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z387,(R (R Z4748 u12 12) u76 76),Z387,Z387⟩,⟨Z1560,(R Z5580 u127 127),Z1560,Z1560⟩,⟨(R Z2426 u48 48),Z6725,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3642,(R Z7307 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4839 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1799,(R Z5810 u127 127),Z1799,Z1799⟩,⟨(R u20 Z2679 20),Z6810,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3868,Z7602,Z3868,Z3868⟩⟩,⟨⟨Z1024,(R Z4962 u117 117),Z1024,Z1024⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R Z6924 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4615,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5430 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨Z3427,Z7152,Z3427,Z3427⟩⟩,⟨⟨Z476,(R (R (R Z4783 u12 12) u76 76) u127 127),Z476,Z476⟩,⟨Z1614,(R Z5646 u127 127),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z6746 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R (R Z7375 u77 77) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4857 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5858 u117 117),Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z6833,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4011 u12 12) u76 76),Z7639,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨Z1082,(R Z5001 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6204,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6953,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4416,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u94 94),(R Z5234 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6292 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7046,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4696 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 Z1374 92),(R Z5499 u117 117),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u112 Z2280 112),Z6620,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3521,Z7202,Z3521,Z3521⟩⟩,⟨⟨Z603,(R (R Z4805 u12 12) u76 76),Z603,Z603⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨Z2611,(R Z6773 u77 77),Z2611,Z2611⟩,⟨Z3778,Z7501,Z3778,Z3778⟩⟩,⟨⟨Z908,(R (R Z4880 u12 12) u76 76),Z908,Z908⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u127 127),Z6870,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),Z7793,(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1194 20),Z5290,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6368,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,(R Z7073 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4734 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R Z5531 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z6712 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,(R Z7276 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R Z4826 u12 12) u76 76),Z696,Z696⟩,⟨(R Z1761 u66 66),(R (R Z5785 u117 117) u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2662 u116 116),Z6795,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3825,(R Z7566 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6036,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4120 u127 127),(R Z7838 u116 116),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4554,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1248 57),Z5376,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6440,Z2196,Z2196⟩,⟨Z3376,Z7100,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4770 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1577,Z5596,Z1577,Z1577⟩,⟨(R u112 Z2432 112),Z6731,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3651,(R Z7320 u77 77),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4844 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z5823,Z1814,Z1814⟩,⟨Z2683,(R Z6816 u116 116),Z2683,Z2683⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7610 u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z1044,Z4967,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z6108 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6931 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4266⟩⟩,⟨⟨⟨Z259,Z4632,Z259,Z259⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,⟨Z3443,Z7159,Z3443,Z3443⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4788 u12 12) u76 76),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1659,Z5650,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R (R Z7409 u80 80) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4862 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1845 104),(R Z5864 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2821 u117 117),Z6849,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7671 u116 116),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨(R Z1099 u54 54),Z5034,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z2059 104),Z6224,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3032 57),Z6960,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4440,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R Z5257 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6308 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7055 u77 77),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4711 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z5507 u127 127),Z1384,Z1384⟩,⟨Z2295,Z6640,Z2295,Z2295⟩,⟨Z3527,Z7211,Z3527,Z3527⟩⟩,⟨⟨Z615,(R (R (R Z4812 u12 12) u76 76) u127 127),Z615,Z615⟩,⟨Z1729,Z5705,Z1729,Z1729⟩,⟨Z2620,(R Z6778 u77 77),Z2620,Z2620⟩,⟨Z3784,(R Z7510 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z4891 u12 12) u76 76),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1897,Z6000,Z1897,Z1897⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6879 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4068,(R Z7806 u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4514,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R Z5302 u127 127),Z1206,Z1206⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨Z3322,(R Z7078 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4739 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1495 u94 94),(R Z5555 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6716 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3594,(R (R Z7294 u77 77) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z4830 u12 12) u76 76),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨Z2667,Z6800,Z2667,Z2667⟩,⟨Z3840,(R Z7576 u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u20 Z977 20),Z4931,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4211,(R Z7852 u116 116),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4583,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u121 Z1271 121),(R Z5416 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6460,Z2220,Z2220⟩,⟨Z3386,Z7111,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,(R Z5616 u127 127),Z1585,Z1585⟩,⟨(R Z2453 u127 127),Z6735,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3666,(R Z7325 u77 77),Z3666,Z3666⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1818,(R Z5831 u127 127),Z1818,Z1818⟩,⟨Z2735,Z6821,Z2735,Z2735⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7616 u116 116),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨Z1054,(R Z4978 u127 127),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z6172 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6937 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4291⟩⟩,⟨⟨⟨Z268,Z4643,Z268,Z268⟩,⟨(R Z1339 u94 94),Z5461,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨Z3469,(R Z7168 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4793 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1674 1),Z5661,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,⟨Z3729,(R (R Z7442 u80 80) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4866 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1851 104),(R Z5869 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2828,(R Z6854 u116 116),Z2828,Z2828⟩,⟨(R (R Z4030 u12 12) u76 76),Z7708,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨Z1103,(R Z5052 u117 117),Z1103,Z1103⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R Z6236 u77 77) u80 80),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u121 Z3047 121),(R Z6969 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4392,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5207 u127 127),Z1114,Z1114⟩,⟨(R u104 Z2072 104),(R Z6260 u77 77),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3069 u127 127),Z6988,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z288,(R Z4680 u117 117),Z288,Z288⟩,⟨(R Z1363 u28 28),(R Z5480 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2269 112),Z6592,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3500,(R Z7179 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z538,(R (R (R Z4798 u12 12) u76 76) u127 127),Z538,Z538⟩,⟨(R u65 Z1695 65),(R Z5686 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6763,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3750,Z7489,Z3750,Z3750⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1868 u116 116),Z5958,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2837,Z6860,Z2837,Z2837⟩,⟨(R (R Z4038 u12 12) u76 76),Z7769,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4467 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R Z6340 u80 80),Z2131,Z2131⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7062 u77 77),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4723,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1433 92),Z5513,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2332,Z6660,Z2332,Z2332⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩,⟨⟨Z625,(R (R Z4818 u12 12) u76 76),Z625,Z625⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨Z2652,(R Z6785 u80 80),Z2652,Z2652⟩,⟨Z3803,Z7518,Z3803,Z3803⟩⟩,⟨⟨Z930,(R (R Z4896 u12 12) u76 76),Z930,Z930⟩,⟨(R Z1922 u117 117),Z6016,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u64 Z2887 64),(R Z6885 u77 77),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z4092,(R Z7821 u116 116),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4532,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5312 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2183,Z6408,Z2183,Z2183⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4745 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,Z5572,Z1554,Z1554⟩,⟨Z2413,Z6722,Z2413,Z2413⟩,⟨Z3613,(R (R Z7301 u77 77) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4836 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z5804,Z1788,Z1788⟩,⟨(R u20 Z2675 20),Z6806,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3861,Z7587,Z3861,Z3861⟩⟩,⟨⟨(R u20 Z989 20),Z4953,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1965 104),Z6072,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2953 121),(R Z6919 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4602,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,⟨Z3415,Z7145,Z3415,Z3415⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5631 u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2507,Z6742,Z2507,Z2507⟩,⟨Z3675,(R (R Z7341 u77 77) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4854 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1827,(R Z5853 u117 117),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6827 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4006 u12 12) u76 76),Z7631,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨Z1076,Z4994,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6946,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4408 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),Z5223,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2079 104),(R Z6272 u77 77),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u92 Z3107 92),(R Z7037 u77 77),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z296 u66 66),Z4688,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u92 Z1370 92),Z5485,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u112 Z2274 112),Z6608,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3512,(R (R Z7186 u77 77) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4802 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5697 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),(R Z6768 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3763,Z7497,Z3763,Z3763⟩⟩,⟨⟨Z895,(R (R Z4877 u12 12) u76 76),Z895,Z895⟩,⟨Z1876,(R Z5968 u77 77),Z1876,Z1876⟩,⟨Z2848,Z6866,Z2848,Z2848⟩,⟨(R (R (R Z4045 u12 12) u76 76) u127 127),(R Z7780 u116 116),(R (R (R Z4045 u12 12) u76 76) u127 127),(R (R (R Z4045 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4484,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1183 20),Z5283,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6354,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7068 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4728 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5520 u127 127),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R Z2346 u77 77),Z6700,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R Z4823 u12 12) u76 76),Z657,Z657⟩,⟨Z1752,(R Z5752 u127 127),Z1752,Z1752⟩,⟨Z2659,(R (R Z6791 u80 80) u116 116),Z2659,Z2659⟩,⟨Z3809,Z7549,Z3809,Z3809⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6028,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2920 104),Z6889,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4112,(R Z7830 u116 116),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4547,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R Z5351 u127 127),Z1235,Z1235⟩,⟨Z2188,Z6424,Z2188,Z2188⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R (R Z5583 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2427,Z6727,Z2427,Z2427⟩,⟨Z3644,(R Z7308 u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4840 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z5811 u117 117),Z1805,Z1805⟩,⟨Z2680,Z6811,Z2680,Z2680⟩,⟨Z3875,Z7605,Z3875,Z3875⟩⟩,⟨⟨Z1032,Z4964,Z1032,Z1032⟩,⟨Z1975,(R Z6096 u116 116),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z6925 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4616,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,⟨Z3428,Z7154,Z3428,Z3428⟩⟩,⟨⟨Z485,(R (R Z4784 u12 12) u76 76),Z485,Z485⟩,⟨(R u64 Z1616 64),(R Z5647 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2535 121),(R Z6748 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,(R (R Z7393 u77 77) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R (R Z5859 u117 117) u127 127),Z1834,Z1834⟩,⟨(R u126 Z2815 126),Z6835,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7641 u116 116),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨Z1088,Z5012,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6206,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z6955,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4418 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u94 94),Z5245,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6296 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z7050,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4700,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 Z1375 92),Z5500,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2282,Z6628,Z2282,Z2282⟩,⟨Z3522,Z7203,Z3522,Z3522⟩⟩,⟨⟨Z605,(R (R Z4808 u12 12) u76 76),Z605,Z605⟩,⟨Z1723,(R Z5701 u127 127),Z1723,Z1723⟩,⟨(R Z2612 u116 116),(R Z6775 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3780,Z7503,Z3780,Z3780⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z4881 u12 12) u76 76),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1893,Z5984,Z1893,Z1893⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6871,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4056,Z7799,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4503,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1195 20),(R Z5291 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2164,Z6372,Z2164,Z2164⟩,⟨Z3319,(R Z7074 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4736 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5534,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6713,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3589,(R Z7281 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R (R Z4827 u12 12) u76 76),(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨(R Z1762 u66 66),Z5786,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2663 u116 116),Z6797,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3830,Z7569,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z973 20),Z4921,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1951 104),(R Z6038 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4191,(R Z7840 u116 116),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4566,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u121 Z1265 121),(R Z5381 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R Z6444 u116 116),Z2198,Z2198⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4771 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1578,(R Z5597 u127 127),Z1578,Z1578⟩,⟨(R u112 Z2434 112),(R Z6732 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3653,(R Z7321 u77 77),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,Z5826,Z1815,Z1815⟩,⟨(R u20 Z2684 20),Z6817,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R (R Z3975 u12 12) u76 76),Z7612,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨Z1046,Z4971,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z6112 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6932 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4271⟩⟩,⟨⟨⟨Z261,(R Z4636 u117 117),Z261,Z261⟩,⟨(R u92 Z1316 92),(R Z5439 u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2244,Z6520,Z2244,Z2244⟩,⟨Z3445,Z7160,Z3445,Z3445⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4789 u12 12) u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u1 Z1663 1),(R Z5651 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7412 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4863 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,Z5866,Z1846,Z1846⟩,⟨Z2825,Z6850,Z2825,Z2825⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7683 u116 116),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5035 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6228 u116 116),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z3033 57),Z6962,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4448,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z6316 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3219 64),(R Z7056 u77 77),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4715 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R Z5508 u127 127),Z1393,Z1393⟩,⟨Z2310,Z6644,Z2310,Z2310⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩,⟨⟨Z618,(R (R Z4813 u12 12) u76 76),Z618,Z618⟩,⟨Z1735,(R Z5706 u127 127),Z1735,Z1735⟩,⟨Z2623,(R Z6779 u80 80),Z2623,Z2623⟩,⟨Z3786,Z7513,Z3786,Z3786⟩⟩,⟨⟨Z917,(R (R Z4892 u12 12) u76 76),Z917,Z917⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6880,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4072,Z7812,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨Z2173,Z6392,Z2173,Z2173⟩,⟨Z3323,(R (R Z7080 u80 80) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4740 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5558 u127 127),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u126 Z2391 126),Z6717,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3595,(R (R Z7295 u77 77) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4832 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1770,Z5791,Z1770,Z1770⟩,⟨Z2669,Z6802,Z2669,Z2669⟩,⟨Z3841,Z7581,Z3841,Z3841⟩⟩,⟨⟨(R u20 Z980 20),Z4934,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6899 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4224⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4584,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R Z5417 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z6464,Z2222,Z2222⟩,⟨Z3388,Z7125,Z3388,Z3388⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4775 u12 12) u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1591,(R Z5624 u127 127),Z1591,Z1591⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6737,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3668,(R Z7326 u77 77),Z3668,Z3668⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4849 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,(R (R Z5834 u117 117) u127 127),Z1820,Z1820⟩,⟨Z2738,Z6822,Z2738,Z2738⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7621 u116 116),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z4983,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6176 u80 80),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6938 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z269,Z4644,Z269,Z269⟩,⟨Z1341,(R Z5463 u127 127),Z1341,Z1341⟩,⟨(R Z2263 u48 48),Z6572,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3470,(R Z7170 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4794 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5662 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6758,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3733,(R (R Z7466 u80 80) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1855 104),(R (R Z5870 u117 117) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2830,Z6855,Z2830,Z2830⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7710 u116 116),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨Z1105,Z5054,Z1105,Z1105⟩,⟨(R u104 Z2068 104),(R Z6240 u77 77),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4400,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,Z5216,Z1115,Z1115⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6264 u77 77),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3071,(R Z6990 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z293,Z4683,Z293,Z293⟩,⟨(R Z1365 u28 28),Z5482,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2270,(R Z6596 u116 116),Z2270,Z2270⟩,⟨Z3501,(R Z7181 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4799 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2592,(R (R Z6764 u77 77) u80 80),Z2592,Z2592⟩,⟨Z3754,Z7490,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4873 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨Z2838,(R Z6861 u116 116),Z2838,Z2838⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7774 u116 116),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4468 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z5274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z6344 u80 80) u116 116),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7064 u77 77),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4724,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),Z5516,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨Z2342,Z6664,Z2342,Z2342⟩,⟨Z3563,Z7244,Z3563,Z3563⟩⟩,⟨⟨Z652,(R (R Z4820 u12 12) u76 76),Z652,Z652⟩,⟨Z1746,Z5744,Z1746,Z1746⟩,⟨Z2655,(R Z6786 u80 80),Z2655,Z2655⟩,⟨Z3805,(R Z7520 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z943,(R (R (R Z4897 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨(R Z1923 u117 117),Z6020,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u104 Z2907 104),(R Z6886 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4100,Z7822,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5321,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2185,Z6416,Z2185,Z2185⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4746 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1555,(R Z5576 u127 127),Z1555,Z1555⟩,⟨(R Z2423 u48 48),Z6723,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3620,(R (R Z7303 u77 77) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5806 u127 127),Z1790,Z1790⟩,⟨(R u20 Z2676 20),Z6807,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3862,Z7598,Z3862,Z3862⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z4958,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z1966 104),Z6076,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2954 121),(R Z6920 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4610,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨Z2236,(R Z6488 u116 116),Z2236,Z2236⟩,⟨Z3422,Z7148,Z3422,Z3422⟩⟩,⟨⟨Z472,(R (R Z4781 u12 12) u76 76),Z472,Z472⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5642 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),Z6744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R Z7346 u77 77),Z3677,Z3677⟩⟩,⟨⟨Z811,(R (R (R Z4855 u12 12) u76 76) u117 117),Z811,Z811⟩,⟨Z1828,Z5854,Z1828,Z1828⟩,⟨(R u126 Z2809 126),Z6830,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7632 u116 116),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨Z1077,Z4999,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6947,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4411,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),Z5227,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6284 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7038 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R Z4691 u127 127),Z297,Z297⟩,⟨(R u92 Z1372 92),(R Z5487 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2276,Z6614,Z2276,Z2276⟩,⟨Z3515,(R Z7199 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z545,(R (R Z4803 u12 12) u76 76),Z545,Z545⟩,⟨(R u65 Z1704 65),(R Z5698 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),(R Z6770 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3775,(R Z7499 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z897,(R (R Z4878 u12 12) u76 76),Z897,Z897⟩,⟨Z1879,(R Z5972 u80 80),Z1879,Z1879⟩,⟨Z2850,(R Z6867 u116 116),Z2850,Z2850⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),Z7791,(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4490,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1187 20),(R Z5284 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2160 u58 58),Z6356,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7069 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4731 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),Z5527,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6704 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3569,(R Z7270 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z663,(R (R Z4824 u12 12) u76 76),Z663,Z663⟩,⟨Z1755,Z5753,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6793,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,(R Z7550 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4901 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6030,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6890,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4115,Z7831,Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5362 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1568,(R Z5585 u127 127),Z1568,Z1568⟩,⟨(R u112 Z2428 112),Z6728,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3645,(R Z7309 u77 77),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4841 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R (R Z5813 u117 117) u127 127),Z1808,Z1808⟩,⟨(R u20 Z2681 20),Z6812,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3881,Z7608,Z3881,Z3881⟩⟩,⟨⟨Z1038,(R Z4965 u127 127),Z1038,Z1038⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6926 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4628,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5434,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2240,Z6504,Z2240,Z2240⟩,⟨Z3430,Z7155,Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4786 u12 12) u76 76),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u92 Z1637 92),(R Z5648 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7398 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z5860,Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6837 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4014 u12 12) u76 76),Z7654,(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨(R Z1097 u30 30),Z5013,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z6208,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R Z6957 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4420 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z5253,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6300 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R Z7051 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4704,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 Z1376 92),(R Z5502 u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u112 Z2285 112),Z6632,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3524,Z7204,Z3524,Z3524⟩⟩,⟨⟨Z606,(R (R (R Z4809 u12 12) u76 76) u117 117),Z606,Z606⟩,⟨Z1724,(R Z5702 u117 117),Z1724,Z1724⟩,⟨Z2613,(R Z6776 u77 77),Z2613,Z2613⟩,⟨Z3782,Z7506,Z3782,Z3782⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1894,Z5988,Z1894,Z1894⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6872 u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4060,Z7800,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5300,Z1197,Z1197⟩,⟨Z2166,Z6374,Z2166,Z2166⟩,⟨Z3320,(R Z7075 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4737 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5538 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6714,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3591,(R Z7288 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),(R (R Z4828 u12 12) u76 76),(R (R (R Z701 u77 77) u80 80) u94 94),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨(R Z1763 u66 66),(R Z5787 u127 127),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2664 u116 116),Z6798,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3833,Z7572,Z3833,Z3833⟩⟩,⟨⟨(R u20 Z974 20),Z4928,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1953 104),(R Z6040 u77 77),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4200,(R Z7842 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4572,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R u121 Z1268 121),(R Z5407 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,⟨Z3384,Z7104,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1580,Z5614,Z1580,Z1580⟩,⟨Z2438,(R Z6733 u80 80),Z2438,Z2438⟩,⟨Z3663,(R Z7323 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4846 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,(R Z5828 u117 117),Z1816,Z1816⟩,⟨(R u20 Z2685 20),Z6818,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7614,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z1047,(R Z4975 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6933 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4272⟩⟩,⟨⟨⟨Z265,Z4639,Z265,Z265⟩,⟨(R u92 Z1317 92),(R Z5442 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,⟨Z3446,(R Z7161 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4790 u12 12) u76 76),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R u1 Z1666 1),(R Z5652 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6755,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7416 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5867 u127 127),Z1848,Z1848⟩,⟨Z2826,Z6852,Z2826,Z2826⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7685 u116 116),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5049,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2062 104),Z6232,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z3034 57),Z6964,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z5265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z6320 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3220 64),(R Z7059 u77 77),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4716 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1421 92),Z5509,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6646 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,Z7218,Z3531,Z3531⟩⟩,⟨⟨Z620,(R (R Z4814 u12 12) u76 76),Z620,Z620⟩,⟨Z1740,(R Z5707 u127 127),Z1740,Z1740⟩,⟨Z2632,(R Z6780 u80 80),Z2632,Z2632⟩,⟨Z3787,Z7514,Z3787,Z3787⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1919,Z6004,Z1919,Z1919⟩,⟨Z2878,(R Z6881 u116 116),Z2878,Z2878⟩,⟨Z4076,(R Z7813 u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1223,(R (R Z5309 u117 117) u127 127),Z1223,Z1223⟩,⟨Z2175,(R Z6396 u116 116),Z2175,Z2175⟩,⟨Z3324,Z7082,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4741 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5561,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u126 Z2393 126),Z6718,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3596,(R (R Z7298 u77 77) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R Z4833 u12 12) u76 76),Z705,Z705⟩,⟨Z1771,(R Z5792 u117 117),Z1771,Z1771⟩,⟨(R u20 Z2670 20),Z6803,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3854,Z7582,Z3854,Z3854⟩⟩,⟨⟨(R u20 Z982 20),Z4946,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1961 104),Z6056,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4231⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4590,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5418,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6468,Z2226,Z2226⟩,⟨Z3390,(R Z7126 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R Z4776 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1600 u87 87),(R Z5628 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6739,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3670,(R Z7329 u77 77),Z3670,Z3670⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4850 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1821,Z5835,Z1821,Z1821⟩,⟨(R (R Z2740 u54 54) u61 61),Z6823,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z3999 u12 12) u76 76),Z7622,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z4987 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6180,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z4646 u127 127),Z270,Z270⟩,⟨Z1355,(R Z5472 u127 127),Z1355,Z1355⟩,⟨(R (R Z2264 u12 12) u48 48),Z6576,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3471,(R (R Z7173 u77 77) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5671 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6760,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3737,(R (R Z7472 u80 80) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z859,(R (R Z4868 u12 12) u76 76),Z859,Z859⟩,⟨(R u104 Z1857 104),(R (R Z5871 u117 117) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2831,Z6856,Z2831,Z2831⟩,⟨(R (R Z4032 u12 12) u76 76),Z7714,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨Z1106,(R Z5055 u127 127),Z1106,Z1106⟩,⟨(R u104 Z2069 104),(R Z6244 u77 77),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z3058 121),Z6978,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31143 ok31143)
