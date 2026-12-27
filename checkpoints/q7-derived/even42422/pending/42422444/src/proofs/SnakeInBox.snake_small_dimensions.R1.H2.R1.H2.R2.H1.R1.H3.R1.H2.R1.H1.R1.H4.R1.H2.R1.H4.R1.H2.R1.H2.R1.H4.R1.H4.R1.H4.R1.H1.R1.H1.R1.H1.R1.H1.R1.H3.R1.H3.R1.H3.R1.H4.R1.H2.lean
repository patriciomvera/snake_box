import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s40590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 8781388850795878055956) (lf 90117)) (node (lf 1035923583015338118) (lf 136347898544152) (lf 1071984267011932264) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 1035953265466703944) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 1130531061228175402) (lf 2007267) (lf 2007267))) (node (node (lf 79791760533807327459983364) (lf 119856096297012) (lf 7305793441184017317910) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 1035922479141093420) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 8634112174264247173210) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 6493884492663606050824) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 136348770959446) (lf 828755800930730020) (lf 1237015)) (node (lf 9076653869361651925142) (lf 128649974775860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967062686) (lf 1130488178260787212) (lf 14967062686) (lf 14967062686)) (node (lf 3522857) (lf 8560027915313891016712) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 116553870114840) (lf 8191327237512327004198) (lf 10671579287)) (node (lf 5033730115) (lf 1053947873035092032) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 1130493677161185312) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 8559955859918876213260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138823) (lf 9060401176) (lf 909828289731313684) (lf 1138823)) (node (lf 1333122666856742920) (lf 819749695953223724) (lf 8560289168072744091736) (lf 1333122666856742920)) (node (lf 6375989319) (lf 8634058127770183745620) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 134703463465030) (lf 958549) (lf 958549))) (node (node (lf 9887652990688889487364) (lf 9329164340) (lf 7453250302382673575962) (lf 9887652990688889487364)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 9150621013826612281444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 8559955857719852957704) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 119855223881739) (lf 999900283352629284) (lf 18143619768329)) (node (lf 172627486720026) (lf 864791190456238134) (lf 172627486720026) (lf 172627486720026)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7305676339897124077576) (lf 3506485) (lf 3506485))) (node (node (lf 10625756967207516225552) (lf 981890277923356696) (lf 8191327239711350259754) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1116998268757917760) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084331) (lf 1103475378200330276) (lf 61030211084331) (lf 61030211084331)) (node (lf 3228003) (lf 7010510422517748121612) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409392645) (lf 94562832187399) (lf 7969714098252183502870) (lf 1409392645)) (node (lf 1053936882281627786) (lf 9150449846254446313516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 1053958869493825620) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 1130531062570352702) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 1116998268757737483) (lf 828753601639006240) (lf 1433735)) (node (lf 3557187603) (lf 105561572507700) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 1103463281693196296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 8781325793804024987656) (lf 3326223) (lf 3326223))) (node (node (lf 14698111123) (lf 125353654730852) (lf 8781695104366632828964) (lf 14698111123)) (node (lf 8523341879) (lf 8043735279319965663286) (lf 8523341879) (lf 8523341879)) (node (lf 107598678058756990325784612) (lf 1130493676490096662) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 999900281473581064) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 116554675683352) (lf 7969885249331675054128) (lf 11476983971)) (node (lf 1026937276495052932) (lf 8634112159970596012096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742821) (lf 1130531060825522212) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 909828289194442764) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 1116987274648551468) (lf 8191102048734865047574) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 8634031084182186917932) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098997070630109380) (lf 125352782102614) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121530463204868280) (lf 1130525565817438282) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094675) (lf 8456306699) (lf 8560172043696106668064) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 116556688949300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 1103489669972656136) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 7231844327605877866504) (lf 3244315) (lf 3244315))) (node (node (lf 103364831641740) (lf 94561490010136) (lf 1044936279760633894) (lf 103364831641740)) (node (lf 106115691421873) (lf 1053942375477149750) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214755541699262988326) (lf 1130491477735243802) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408201) (lf 7969885227341442498568) (lf 3408201) (lf 3408201))) (node (node (lf 94569074278532) (lf 1117012562409111576) (lf 891820490707484740) (lf 94569074278532)) (node (lf 48933166964805) (lf 125351037157448) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 1103509463195516966) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 828744804740546580) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286727) (lf 94560952975367) (lf 7231871355800711905300) (lf 286727)) (node (lf 3288653861) (lf 954857684640104492) (lf 8560262132181328658494) (lf 3288653861)) (node (lf 14698504387) (lf 1053968763756265544) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 1103489672657010736) (lf 2023651) (lf 2023651))) (node (node (lf 9195012228) (lf 9328918580) (lf 8560199059796312801302) (lf 9195012228)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 1053962168028708954) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 7969624018563054534664) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 1026940568519524363) (lf 8560054952304818077732) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 1053967664244621364) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690051161) (lf 1130496974353940492) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260715) (lf 828753600028393480) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 125351036878872) (lf 8781695105466144456742) (lf 14966579351)) (node (lf 5570617411) (lf 8043735284817523802176) (lf 5570617411) (lf 5570617411)) (node (lf 7047274569) (lf 134702523744288) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 7010456379322219577356) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 9328918552) (lf 7969885233938512265236) (lf 1204363)) (node (lf 58827026571307) (lf 8486322023603420708908) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 1035944469373648980) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 134704671424600) (lf 2007253) (lf 2007253))) (node (node (lf 11610988677) (lf 1035927976698888203) (lf 909828290133966874) (lf 11610988677)) (node (lf 3288702993) (lf 1026920777309929524) (lf 3288702993) (lf 3288702993)) (node (lf 66526426767385) (lf 1117018060370149476) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 6051207670890045292552) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 126452897726560) (lf 7969849213937586257956) (lf 48930482233365)) (node (lf 1581245) (lf 9150449851752004452406) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 1130493676355878932) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 828759097586614280) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1116998268757737496) (lf 891813893100847152) (lf 1335331)) (node (lf 55531042054213) (lf 8634058116775067467840) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 134702523777060) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 8560036924712169029644) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 954857688331354156) (lf 6493992586751244533782) (lf 4630683653)) (node (lf 26941055131661) (lf 981879282807144492) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 1035947767908483158) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164312) (lf 1103500669115629636) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 9060401224) (lf 8191102054232423186464) (lf 2214731789)) (node (lf 12282388643) (lf 6443040820) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 1130488177992351752) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277077) (lf 6493947543058389352456) (lf 3277077) (lf 3277077))) (node (node (lf 12684894363) (lf 1117019159478976523) (lf 7453250308979743342630) (lf 12684894363)) (node (lf 106115691372703) (lf 9150539923744552026166) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 134702523662358) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 7453340364479616499720) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 1117009263874179096) (lf 8560199074089963962416) (lf 15235113123)) (node (lf 47834058006599) (lf 1053947874377547840) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 1130500274633703462) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 8191210129628363997196) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 94566456066059) (lf 7453277321781414592534) (lf 319495)) (node (lf 103915460010125) (lf 94564443144236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070629994644) (lf 1117021358502264918) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 893021) (lf 1103509466550960216) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 8191327234213792120864) (lf 14161207443)) (node (lf 101717107957911) (lf 126450683002932) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 909801899371872264) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 8191075019440519381000) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 954857684640038936) (lf 7305793449980110340134) (lf 4228128799)) (node (lf 106115691323553) (lf 8634103147273783115830) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 1130500273828397082) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 7969903241739952013320) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642884) (lf 128649974775832) (lf 1071964475802632260) (lf 125355869642884)) (node (lf 48933166964745) (lf 8456421448) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958065) (lf 1130500274902138922) (lf 1958065) (lf 1958065)) (node (lf 3391869) (lf 8191029990041315360788) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 3489857547) (lf 8781397857995132813332) (lf 548883)) (node (lf 7046832167) (lf 1026915279751774252) (lf 8781623064364780814404) (lf 7046832167)) (node (lf 1663173) (lf 128651317035080) (lf 1663173) (lf 1663173)) (node (lf 2056403) (lf 1103492971191943216) (lf 2056403) (lf 2056403))) (node (node (lf 221195) (lf 126450682724363) (lf 7453205266386399789082) (lf 221195)) (node (lf 16040468655) (lf 8634112148975479734316) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 1117018059967332448) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 6124985639985762959368) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 1035947770391609434) (lf 7453277329477995986980) (lf 819742003734659206)) (node (lf 16644513974) (lf 1117019159478976564) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600517664) (lf 1130511268005314572) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 7453232278088559411208) (lf 3440941) (lf 3440941))) (node (node (lf 35736342749209) (lf 8456142872) (lf 7453277332776530870314) (lf 35736342749209)) (node (lf 13356277955) (lf 8634031095177303195712) (lf 13356277955) (lf 13356277955)) (node (lf 8121032777) (lf 1130512368859136032) (lf 8121032777) (lf 8121032777)) (node (lf 3277151) (lf 828752500785184780) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 126453166161944) (lf 8191327227616722354196) (lf 1597587)) (node (lf 7181033515) (lf 864785691287486508) (lf 7181033515) (lf 7181033515)) (node (lf 5839151171) (lf 8486529211176512684116) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 134705745166440) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 1116992772475125814) (lf 8560199061995336056858) (lf 385041)) (node (lf 106114751783085) (lf 954868679756480564) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644776148) (lf 137997837049864) (lf 16644776148) (lf 16644776148)) (node (lf 3260685) (lf 828744803935240200) (lf 3260685) (lf 3260685))) (node (node (lf 10330573015638421454856) (lf 136347495694347) (lf 7969885242734605287460) (lf 10330573015638421454856)) (node (lf 4362592303) (lf 981884780365283382) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 138001058529300) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7453277314084833198088) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 119852807815192) (lf 1044936280431722544) (lf 3422871587)) (node (lf 97926681115941660810297348) (lf 1035933474257371200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355929156955920744490) (lf 1130511269615927332) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 7453250294686092181516) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074084997) (lf 94567328907308) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 59926403964941) (lf 1053936877918814252) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 125351037239382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456473) (lf 1130514570432561222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288604689) (lf 9328918600) (lf 882806692772347936) (lf 3288604689)) (node (lf 1387172460461703188) (lf 8456306740) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 1130494775062216712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 10805747853) (lf 126453166358630) (lf 7969786164642314584102) (lf 10805747853)) (node (lf 105565935485086) (lf 1053942375477067830) (lf 105565935485086) (lf 105565935485086)) (node (lf 1099005867796758692) (lf 1130511268676403222) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260741) (lf 8781505937789120135176) (lf 3260741) (lf 3260741))) (node (node (lf 55528894275619) (lf 125351037157400) (lf 8781623053369664536624) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 116554675683400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 1130511269750145062) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539315) (lf 8781541968785162420236) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 4832264203) (lf 891813891356016662) (lf 1368199)) (node (lf 846771849111306380) (lf 94566456410156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 1035947767908532314) (lf 48934106488855) (lf 48934106488855)) (node (lf 16779215036) (lf 1103512766159634536) (lf 16779215036) (lf 16779215036))) (node (node (lf 1220629) (lf 9060483158) (lf 828753601907441700) (lf 1220629)) (node (lf 135802102669479) (lf 119853210615860) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 1103500665089097736) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293473) (lf 6493992579054663139336) (lf 3293473) (lf 3293473))) (node (node (lf 6375596059) (lf 1026915279751708696) (lf 7453376409769309945894) (lf 6375596059)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 1130511268944838682) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 8191327221019652587528) (lf 3342667) (lf 3342667))) (node (node (lf 3691372583) (lf 1053967664244621336) (lf 1044943977549987910) (lf 3691372583)) (node (lf 57729259970569) (lf 1053962166686400584) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 1103489672254357546) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 7453205263087864905748) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 4832034823) (lf 7305703368091958116372) (lf 1138821)) (node (lf 7046733833) (lf 94566456131628) (lf 8560262136579375169606) (lf 7046733833)) (node (lf 13557596300) (lf 1035944469373567060) (lf 13557596300) (lf 13557596300)) (node (lf 1728691) (lf 1103509463866605616) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 136347495333899) (lf 8560027925209495666714) (lf 1269899)) (node (lf 12819226791) (lf 1053936879261270060) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 126452293746784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 1117012562409111563) (lf 882806693040783396) (lf 819742003734659206)) (node (lf 4228276251) (lf 136347898544180) (lf 4228276251) (lf 4228276251)) (node (lf 1859683) (lf 1130522263121756172) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8781397851398063046664) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293657) (lf 1053942375476805656) (lf 972878685991010346) (lf 53330676293657)) (node (lf 13624729795) (lf 105559559422016) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 1130531060557086752) (lf 16712016101) (lf 16712016101)) (node (lf 3408225) (lf 7969732107153134878732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 136348770959384) (lf 7453178242589612261398) (lf 872488965)) (node (lf 129204227498147) (lf 864785692898099244) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 8634112170965712289876) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 1130512370872401982) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 7305649331493499338784) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 1026926274868150324) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 138000118751274) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7453160220494521352200) (lf 3211535) (lf 3211535))) (node (node (lf 6107127827) (lf 1035953265466703883) (lf 8191327236412815376420) (lf 6107127827)) (node (lf 69823350956087) (lf 1053942375476953142) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139264581) (lf 1130525562193559572) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522875) (lf 882806691161735176) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 128649974579224) (lf 7453367408067613327408) (lf 11208532131)) (node (lf 15369674949) (lf 8486529200181396406336) (lf 15369674949) (lf 15369674949)) (node (lf 1126030764498763946) (lf 1130514568150859812) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3441003) (lf 7305703363693911605260) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 7231871356900223533078) (lf 13221601413)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 8456503382) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933528) (lf 1130531063107223622) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812127763) (lf 128651921014856) (lf 999900283084193824) (lf 1812127763)) (node (lf 30239992635415) (lf 1026937269984591924) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 1130500272620437512) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424537) (lf 6051252706886319079432) (lf 3424537) (lf 3424537))) (node (node (lf 87971266199692) (lf 128651317035019) (lf 891813892429758502) (lf 87971266199692)) (node (lf 175926223028272) (lf 8486484158687564480566) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 1130522263792844822) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 8191237149027105013768) (lf 3227975) (lf 3227975))) (node (node (lf 55528894341157) (lf 8456421400) (lf 909831590682116158) (lf 55528894341157)) (node (lf 126457193447558) (lf 1117009263874179144) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503584176538181550126) (lf 1103492970520854566) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424633) (lf 8560262104693537964044) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4899020805) (lf 9060401204) (lf 1044936278686892054) (lf 4899020805)) (node (lf 3288719399) (lf 8634058105779951190060) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8486529214475047567450) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 5682227753418909384712) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10182981044251920580612) (lf 126452897726550) (lf 8191102056431446442020) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 1117012562409111604) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1130531058946473992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375401) (lf 7305649318299359805448) (lf 3375401) (lf 3375401))) (node (node (lf 10805829787) (lf 94566456066072) (lf 7969903258232626429990) (lf 10805829787)) (node (lf 869299194036617376) (lf 981890277923422272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266164902) (lf 1130522264061280282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 8781650052977196253192) (lf 3490133) (lf 3490133))) (node (node (lf 100617059360931) (lf 1117019159478976536) (lf 999917876880851032) (lf 100617059360931)) (node (lf 12101532535098123534344) (lf 126450683084872) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 679987) (lf 1103492970789290026) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 7305649324896429572116) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 6272640663966070390804) (lf 155653)) (node (lf 1035927981061849222) (lf 819749693805723692) (lf 8191246185913173721150) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 1053967664244621384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 1130534359763107882) (lf 2007251) (lf 2007251))) (node (node (lf 9195012228) (lf 6442876935) (lf 8560172038198548529174) (lf 9195012228)) (node (lf 7449468971) (lf 1053936877919010860) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 9150621008329054142554) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 828739306377019400) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 9060728918) (lf 7305676355290286866468) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 136347495694388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062686) (lf 1130491476795719692) (lf 14967062686) (lf 14967062686)) (node (lf 3162411) (lf 8781388844198808289288) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 5771788312) (lf 8560262118987189125158) (lf 12819095707)) (node (lf 5570601027) (lf 1116998268757803072) (lf 5570601027) (lf 5570601027)) (node (lf 7047274597) (lf 1130494776672829472) (lf 7047274597) (lf 7047274597)) (node (lf 3490135) (lf 7010438364923710062604) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 119855827861528) (lf 972878684514615316) (lf 1204359)) (node (lf 1333122667527831560) (lf 8043600165833586163756) (lf 8781695132953935151192) (lf 1333122667527831560)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 138001998348358) (lf 958517) (lf 958517))) (node (node (lf 1206973497100812292) (lf 100064618528822) (lf 7453277323980437848090) (lf 1206973497100812292)) (node (lf 35737416622125) (lf 100061329932340) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1035953267077333092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 8781316786604770230280) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 119856096591962) (lf 1044936279626416164) (lf 48930482233367)) (node (lf 172627486654490) (lf 8412580088802280210486) (lf 172627486654490) (lf 172627486654490)) (node (lf 106993846205060452603936802) (lf 1130485979774369812) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522869) (lf 7453250292487068925960) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919787536) (lf 105559559241752) (lf 8560262121186212380714) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 981890278326222912) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 1130496975964553252) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 7305658327697637818380) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 94567060275244) (lf 8191075027137100775446) (lf 2483134469)) (node (lf 1053937981793255562) (lf 864785694911365164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981901281160872082) (lf 1117009264277127252) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130743) (lf 1130534361105285182) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 1116998270033264704) (lf 7305658338692754096160) (lf 1433759)) (node (lf 450611) (lf 116553870278708) (lf 450611) (lf 450611)) (node (lf 52232909840411) (lf 1130484879457419272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 6051225685288554807304) (lf 3178773) (lf 3178773))) (node (node (lf 981871590588432522) (lf 1053968763756265483) (lf 6494019617145101828134) (lf 981871590588432522)) (node (lf 8523341871) (lf 954863183003811894) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 1130494776001740822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 1044936277747367944) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 1026937269984591896) (lf 8191246178216592326704) (lf 12013854883)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 1103512761596231716) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 1044936278015803404) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 8560036930209727168534) (lf 1105927)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070630109332) (lf 1053968763756265558) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056427) (lf 1130531063375659082) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 116557292945492) (lf 7969885240535582031904) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 119852807929908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 1130511267736879112) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 7305631303900850290696) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 819749693805658136) (lf 1071957877524906022) (lf 1302559)) (node (lf 106115691421857) (lf 1116992771199860790) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643239) (lf 1130493676758532122) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 8191246156226359771144) (lf 3457353) (lf 3457353))) (node (node (lf 125355869642914) (lf 119855223881752) (lf 909834889216999492) (lf 125355869642914)) (node (lf 57729259987013) (lf 126450683002952) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 1130531060959739942) (lf 131407344877742) (lf 131407344877742)) (node (lf 3187075) (lf 7010438369321756573716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 94567060045848) (lf 7305658332095684329492) (lf 548871)) (node (lf 2617548809) (lf 94563771777068) (lf 7969885260326791331908) (lf 2617548809)) (node (lf 15772246211) (lf 1117019159478976584) (lf 15772246211) (lf 15772246211)) (node (lf 2023635) (lf 1130511270421233712) (lf 2023635) (lf 2023635))) (node (node (lf 1122438) (lf 125351036878859) (lf 8191327228716233981974) (lf 1122438)) (node (lf 11879702699) (lf 8634103141776224976940) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 1117012562812010586) (lf 53332287348809) (lf 53332287348809)) (node (lf 3252619) (lf 8559919828922833928200) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 1026940571136852058) (lf 828759099465662500) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 1117018059967332404) (lf 12886417590) (lf 12886417590)) (node (lf 53332690051105) (lf 1130500272888872972) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 7010510420318724866056) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 126450682724376) (lf 828759099868315690) (lf 14966841503)) (node (lf 6644359235) (lf 954868680561950784) (lf 6644359235) (lf 6644359235)) (node (lf 66527500738633) (lf 138001058627616) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 7453178237092054122508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 125353386082328) (lf 8191246162823429537812) (lf 1335435)) (node (lf 3020251171) (lf 8633895976193365557292) (lf 3020251171) (lf 3020251171)) (node (lf 6107603027) (lf 1053958868151566420) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 138003206307928) (lf 2023543) (lf 2023543))) (node (node (lf 1155205) (lf 1035927979182309430) (lf 7453340374375221149722) (lf 1155205)) (node (lf 35737416605713) (lf 1053942375476805684) (lf 35737416605713) (lf 35737416605713)) (node (lf 103971162662587912732344344) (lf 9150639029324633423974) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 6124994647185017716744) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 126450683084811) (lf 7305793448880598712356) (lf 48929945329673)) (node (lf 1548461) (lf 864791192469504054) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 1130494775867523092) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 7010555456314998652936) (lf 3473719) (lf 3473719))) (node (node (lf 2617548835) (lf 105561572507672) (lf 909828291610361904) (lf 2617548835)) (node (lf 55530236715013) (lf 9150566950839874437184) (lf 55530236715013) (lf 55530236715013)) (node (lf 13355938164705535475786) (lf 138001058660388) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 6494019602851450667020) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 981879282806915079) (lf 828752501456273430) (lf 4630814725)) (node (lf 59926672416811) (lf 94564443029548) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 1053962166686400598) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988264583272) (lf 1130525565414785092) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 9328836680) (lf 7453250305681208459296) (lf 3288473613)) (node (lf 12282388627) (lf 125351037042740) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 1130491476527284232) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326229) (lf 828747002958528520) (lf 3326229) (lf 3326229))) (node (node (lf 10403094669) (lf 1117019160754192486) (lf 828759099599880230) (lf 10403094669)) (node (lf 864796144030826654) (lf 954863185017077814) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099005867797004484) (lf 138001058545686) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3547567) (lf 7969849198544423469064) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 116556688949272) (lf 8781560002974881234992) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1116998269160849472) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 134702523793446) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391859) (lf 7969885229540465754124) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 100059182432267) (lf 8191147084731138834454) (lf 581639)) (node (lf 846773498580123812) (lf 1026915279752052780) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106587159) (lf 128651317035094) (lf 48934106587159) (lf 48934106587159)) (node (lf 208914994790492) (lf 1130534362850115672) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013756563) (lf 1035944469373550603) (lf 8781623044573571514400) (lf 12013756563)) (node (lf 105015777091751) (lf 128649974693940) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1103492968507588616) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 8560009900915381501960) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 94563771711512) (lf 7453367402570055188518) (lf 6375612447)) (node (lf 106115557171377) (lf 1026920779055136822) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 134702523695130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 8191264170624869285896) (lf 3244363) (lf 3244363))) (node (node (lf 1368103) (lf 136347495694360) (lf 909835988728627270) (lf 1368103)) (node (lf 57729259986953) (lf 119853210615880) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908913) (lf 134702523826218) (lf 1908913) (lf 1908913)) (node (lf 3416479) (lf 8559964871516177481748) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 9328558104) (lf 6494019607249497178132) (lf 548899)) (node (lf 7046750217) (lf 1035922479140732972) (lf 7969903275824812474438) (lf 7046750217)) (node (lf 1663117) (lf 136347898544200) (lf 1663117) (lf 1663117)) (node (lf 2056371) (lf 1130514568956166192) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 128651921014836) (lf 6493992588950267789338) (lf 352267)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 125352782102624) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 6493920521460625080328) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 1053962166686400523) (lf 7969786163542802956324) (lf 86871553228934)) (node (lf 136352328261814) (lf 126452293746740) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348640) (lf 1130512367516958732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 7969741112153366380552) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293663) (lf 100060390408216) (lf 7969786166841337839658) (lf 53330676293663)) (node (lf 13624713411) (lf 9150539929242110165056) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1130514567882424352) (lf 15638257893) (lf 15638257893)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 128651921014808) (lf 8560262109091584475156) (lf 1597603)) (node (lf 7181000739) (lf 7822284272944942678060) (lf 7181000739) (lf 7181000739)) (node (lf 5839151123) (lf 8634103163766457532500) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 138004280049768) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 105562176553024) (lf 8781559990880253329434) (lf 647185)) (node (lf 11879702701) (lf 105558888153140) (lf 11879702701) (lf 11879702701)) (node (lf 16644776148) (lf 137998776573974) (lf 16644776148) (lf 16644776148)) (node (lf 3293453) (lf 7010438362724686807048) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421438472) (lf 136348770959456) (lf 8191246171619522560036) (lf 10330573015638421438472)) (node (lf 4362592287) (lf 100062001168438) (lf 4362592287) (lf 4362592287)) (node (lf 15772442819) (lf 1130507970007253012) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 7969786148149640167432) (lf 3440955) (lf 3440955))) (node (node (lf 6644097059) (lf 6443040792) (lf 1071957878195994672) (lf 6644097059)) (node (lf 14295802051) (lf 1053947873035288640) (lf 14295802051) (lf 14295802051)) (node (lf 131407411765419) (lf 1103490771363348516) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 7969759128750899150860) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 1026915279751708679) (lf 6494001593950499291158) (lf 13221568645)) (node (lf 26941055082509) (lf 1116987273641525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 126450683084886) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775456441) (lf 1103500669249847366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 125351037042695) (lf 891813892027105312) (lf 1204243)) (node (lf 11363716796102272647188) (lf 116554004594740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 1103475376321282056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7969687068957837836296) (lf 3277079) (lf 3277079))) (node (node (lf 12684894357) (lf 1117021358502264843) (lf 8560081975002093977638) (lf 12684894357)) (node (lf 105015575691422) (lf 100064014549046) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1103490770423824406) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 7305793433487435923464) (lf 3342661) (lf 3342661))) (node (node (lf 3557138469) (lf 126450683002904) (lf 8781650074967428808752) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 1026937269984591944) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 1103490771497566246) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 9328721972) (lf 909828289865531414) (lf 1630343)) (node (lf 846773498580074636) (lf 981879283209945132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641470535) (lf 1053962166686449754) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975227967) (lf 1130534363923857512) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29138736029715) (lf 6443155467) (lf 7305658340891777351716) (lf 29138736029715)) (node (lf 135802102669463) (lf 1026940568519524404) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 1130522262853320712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 828752500516749320) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1035922479140667416) (lf 7969885243834116915238) (lf 4228112407)) (node (lf 869299194305118384) (lf 1053942376819408950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266394278) (lf 1130512368456482842) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 8560262102494514708488) (lf 3391829) (lf 3391829))) (node (node (lf 6912663591) (lf 1117018059967332376) (lf 1071965575314260038) (lf 6912663591)) (node (lf 57730333745161) (lf 1117012562409111624) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 1130511270018580522) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 7969714097152671875092) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 9060286488) (lf 7453277320681902964756) (lf 1204357)) (node (lf 7046832137) (lf 7084369473998944649260) (lf 8560289158177139441734) (lf 7046832137)) (node (lf 5302214727) (lf 1117009263874195540) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1130531061630828592) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 136348770959412) (lf 828753601236353050) (lf 1400971)) (node (lf 16040452263) (lf 1116987274044571692) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1117021358502264928) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 7453151213295266594824) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 1117012563684425818) (lf 891813892295540772) (lf 18143619768341)) (node (lf 4228210715) (lf 864791188845625398) (lf 4228210715) (lf 4228210715)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 6494019600652427411464) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293649) (lf 105557948629016) (lf 1044936280029069354) (lf 53330676293649)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 1130534359092019232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440993) (lf 8560027917512914272268) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 9060728856) (lf 6051252714582900473878) (lf 1409359877)) (node (lf 783720904639398026) (lf 8412580083304722071596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130514569895690302) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 1026926277485690944) (lf 7453223284083444187168) (lf 1302667)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 52233044189259) (lf 138001460928574) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 7969669054559328321544) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 1117018060974129252) (lf 8560262117887677497380) (lf 10404368998033136959498)) (node (lf 69823350956079) (lf 1116992771199664182) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731139018789) (lf 1130534358286712852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 891813890416492552) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 136347495497752) (lf 7969876242132420296752) (lf 11476967587)) (node (lf 14295801989) (lf 8634103152771341254720) (lf 14295801989) (lf 14295801989)) (node (lf 1126030764498567338) (lf 1103500666968145956) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457387) (lf 7453277316283856453644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 1053936879865249836) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 97318390292621) (lf 954857685445673004) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 1035953265466703958) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521933496) (lf 1103512763877933126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570224147) (lf 136348502523976) (lf 1044936279357980704) (lf 5570224147)) (node (lf 34638307581975) (lf 1035944469373550644) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868826) (lf 134702523547656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 6125039683181291503624) (lf 3490073) (lf 3490073))) (node (node (lf 103364831690900) (lf 128652189614186) (lf 909828290939273254) (lf 103364831690900)) (node (lf 175926223028256) (lf 8634058111277509328950) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 1130525562327777302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 8560172030501967134728) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275589) (lf 119853210615832) (lf 972881985465417790) (lf 55528894275589)) (node (lf 126457193447558) (lf 116556688949320) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361574202983892762670) (lf 1130514568285077542) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3449251) (lf 8781623033578455236620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1677860873) (lf 5771788299) (lf 7305766419586253045782) (lf 1677860873)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 8634103167064992415834) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640382) (lf 6051162634893771505672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295408787) (lf 126450683002891) (lf 8560036937906308562980) (lf 14295408787)) (node (lf 135802505322663) (lf 119855223881780) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 1130534357481406472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408169) (lf 7453223270889304653832) (lf 3408169) (lf 3408169))) (node (node (lf 10805829783) (lf 100059182432280) (lf 8191264187117543702566) (lf 10805829783)) (node (lf 869298094524989600) (lf 105559559307328) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870067985174806694) (lf 1130525562596212762) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8781695088973470040072) (lf 3539285) (lf 3539285))) (node (node (lf 127005875298467) (lf 126452293746712) (lf 1044953873154637912) (lf 127005875298467)) (node (lf 12101532535098123517960) (lf 128649974775880) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13651122103079349665842) (lf 1130514568553513002) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3441023) (lf 7969732111551181389844) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 9060401163) (lf 6494001592850987663380) (lf 286725)) (node (lf 1035927981531652230) (lf 864785690750517292) (lf 8560199081786545356862) (lf 1035927981531652230)) (node (lf 12175328519692063694858) (lf 1117018059967332424) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007219) (lf 138001058758704) (lf 2007219) (lf 2007219))) (node (node (lf 9195012228) (lf 9060483124) (lf 7969885235038023893014) (lf 9195012228)) (node (lf 4228243495) (lf 1116987273641721900) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 1035947769519194202) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 8456421387) (lf 7453250307880231714852) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8456503348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826974) (lf 1130493675819008012) (lf 1826974) (lf 1826974)) (node (lf 3195179) (lf 6272640657369000624136) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 119852807651352) (lf 8560289140584953397286) (lf 14966579355)) (node (lf 6644342851) (lf 105561572573248) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755017) (lf 1130496975696117792) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 7453160222693544607756) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 119852807421963) (lf 7453340371076686266388) (lf 1335431)) (node (lf 1400875) (lf 819749696624312364) (lf 8781695136252470034526) (lf 1400875)) (node (lf 7449862223) (lf 981901275455766612) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 134703731900490) (lf 2040053) (lf 2040053))) (node (node (lf 9887652990688889487364) (lf 100061329932299) (lf 882806692369694746) (lf 9887652990688889487364)) (node (lf 4362477615) (lf 981884780365135924) (lf 4362477615) (lf 4362477615)) (node (lf 53332287234073) (lf 9150639028225121796196) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 5682272789415183171592) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 125353386082400) (lf 1071957877390688292) (lf 48929945346057)) (node (lf 172626681348122) (lf 8486367065097252634678) (lf 172626681348122) (lf 172626681348122)) (node (lf 15504023779) (lf 1130488178797658132) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7969759126551875895304) (lf 3359031) (lf 3359031))) (node (node (lf 12953329823) (lf 1026926274868150296) (lf 8781623050071129653290) (lf 12953329823)) (node (lf 46734143692867) (lf 8412697187890150195264) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076801099) (lf 1103478676735262756) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 94567328710700) (lf 8560009908611962896406) (lf 4630618117)) (node (lf 1417261) (lf 954857684640268332) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 119853210615894) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1103490773510832196) (lf 16577781943) (lf 16577781943))) (node (node (lf 95668115947654) (lf 116557292929096) (lf 7453232291282698944544) (lf 95668115947654)) (node (lf 417827) (lf 5771952180) (lf 417827) (lf 417827)) (node (lf 50033349713947) (lf 1103464381204840456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 6125012661583527231496) (lf 3195157) (lf 3195157))) (node (node (lf 10805797013) (lf 1053968765970890854) (lf 828755801064947750) (lf 10805797013)) (node (lf 8523341855) (lf 8412670160794827784246) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 1130496975025029142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 1071957875511640072) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 1035944469373550616) (lf 8560181059691454447664) (lf 15235080355)) (node (lf 43435608825923) (lf 1035933475868033088) (lf 43435608825923) (lf 43435608825923)) (node (lf 7315693613) (lf 1130534359360454692) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 7305766414088694906892) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 7231916392896497319958) (lf 73735)) (node (lf 97318390243469) (lf 954857687458938924) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 1117019159478976598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 1130534361910591562) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 981901273039798283) (lf 8560181050895361425440) (lf 10403111059)) (node (lf 105015777091763) (lf 6443155508) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321749) (lf 1103490769484300296) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 7453205256490795139080) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 864785690750451736) (lf 7305766428382346068006) (lf 2214846491)) (node (lf 106115691389105) (lf 100064014630966) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 1130494776270176282) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490121) (lf 8560181037701221892104) (lf 3490121) (lf 3490121))) (node (node (lf 1026915284114751620) (lf 125351037239320) (lf 999906881764573252) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 128649974693960) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958121) (lf 1103512761730449446) (lf 1958121) (lf 1958121)) (node (lf 3219847) (lf 7453160227091591118868) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 7453232284685629177876) (lf 155659)) (node (lf 7046750245) (lf 981879282806980652) (lf 8560181070686570725444) (lf 7046750245)) (node (lf 15772377291) (lf 126452293746760) (lf 15772377291) (lf 15772377291)) (node (lf 2023603) (lf 1103490772168654896) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 125353654517812) (lf 8560262110191096102934) (lf 1138699)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 1035953265466703968) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 5534689829625983565832) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 1035947770123173978) (lf 7010555471708161441828) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 125352782102580) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 138001058463756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326251) (lf 7231871349203642138632) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627843104918) (lf 128649974415384) (lf 7010555475006696325162) (lf 8191210140627843104918)) (node (lf 5570650179) (lf 8412670166292385923136) (lf 5570650179) (lf 5570650179)) (node (lf 8121032805) (lf 1130507970812559392) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 8191048000041778364428) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 126452897726488) (lf 8560181044298291658772) (lf 1597579)) (node (lf 7181017131) (lf 9150404810258172526636) (lf 7181017131) (lf 7181017131)) (node (lf 5704933443) (lf 1117009263874277460) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 134705074077790) (lf 8523817079) (lf 8523817079))) (node (node (lf 1417357) (lf 1053942377423388726) (lf 7453376403172240179226) (lf 1417357)) (node (lf 4362477585) (lf 100064014286900) (lf 4362477585) (lf 4362477585)) (node (lf 16644776148) (lf 1117019159881777254) (lf 16644776148) (lf 16644776148)) (node (lf 3195149) (lf 6272568599774962565128) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 136347495694343) (lf 7969876235535350530084) (lf 48930482233353)) (node (lf 1564735) (lf 954863182198407222) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 1130496974890811412) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 7231916385199915925512) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 116553870278680) (lf 972878686393663536) (lf 2885984291)) (node (lf 11953868501719538221060) (lf 981890280339488832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13355938164705535475754) (lf 1130507971080994852) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539301) (lf 828755799320117260) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 94564442800135) (lf 7231862349700968775702) (lf 9463472261)) (node (lf 24741897609229) (lf 1026915279751938092) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1117012562409111638) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 1103509465208782916) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 119856096297032) (lf 7305703374689027883040) (lf 2214731785)) (node (lf 29140480991253) (lf 126450682888244) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765561280206010400794) (lf 1103472077786349576) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162391) (lf 7010456377123196321800) (lf 3162391) (lf 3162391))) (node (node (lf 12684845205) (lf 126452897923174) (lf 7305703377987562766374) (lf 12684845205)) (node (lf 105565935550638) (lf 100062001283126) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099005867797004452) (lf 1130507970141470742) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178821) (lf 8191210127429340741640) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 119852807929880) (lf 8191327243009885143088) (lf 1351717)) (node (lf 47834057990211) (lf 116554004594760) (lf 47834057990211) (lf 47834057990211)) (node (lf 69826438324303) (lf 138001058676774) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424627) (lf 8191246158425383026700) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 105557411659787) (lf 8560081966206000955414) (lf 1122439)) (node (lf 792728653582860428) (lf 1035922479141011500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 136347898544214) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 1130531064717836382) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 119855827861590) (lf 8560289137286418513952) (lf 14161240211)) (node (lf 105015777091735) (lf 136347495612468) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1130514566271811592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 6125057697579801018376) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 981879282806915096) (lf 7969876236634862157862) (lf 2080595991)) (node (lf 106115557171361) (lf 8634112154473037873206) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941351) (lf 138001058578458) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260747) (lf 8560199052099731406856) (lf 3260747) (lf 3260747))) (node (node (lf 3154436131) (lf 8456503320) (lf 972886383511928902) (lf 3154436131)) (node (lf 57730333745221) (lf 1026940568519524424) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973810352) (lf 138001058709546) (lf 15973810352) (lf 15973810352)) (node (lf 3441021) (lf 7453178241490100633620) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266648) (lf 8560054943508725055508) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1053936877918650412) (lf 8781560015069509140550) (lf 3288637449)) (node (lf 13624713357) (lf 116554675699796) (lf 13624713357) (lf 13624713357)) (node (lf 1859795) (lf 1103500667773452336) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 128652189450292) (lf 828752501724708890) (lf 614411)) (node (lf 12819226795) (lf 1035922480751755308) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 1053968763756265568) (lf 66526426882073) (lf 66526426882073)) (node (lf 3416479) (lf 828743704423596040) (lf 3416479) (lf 3416479))) (node (node (lf 100065692762246) (lf 1053962168901124186) (lf 8560081973902582349860) (lf 100065692762246)) (node (lf 16644571321) (lf 1117021358502264884) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315872) (lf 1130514566540247052) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 8191102041038283653128) (lf 3522861) (lf 3522861))) (node (node (lf 35736342700049) (lf 100062001020952) (lf 8560081977201117233194) (lf 35736342700049)) (node (lf 14161584323) (lf 954868682575216704) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 1130522264463933472) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 7305649320498383061004) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 128649974185995) (lf 8560289130689348747284) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 864785692227010604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 9150611997831264501844) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 138004682702958) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 105562176667712) (lf 828752502127362080) (lf 253963)) (node (lf 12953460911) (lf 981890277923356724) (lf 12953460911) (lf 12953460911)) (node (lf 2031833) (lf 137999045009434) (lf 2031833) (lf 2031833)) (node (lf 3326221) (lf 7231799291609604079624) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 9060728928) (lf 8560181053094384680996) (lf 1269787)) (node (lf 8523358271) (lf 1026920777310076982) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 1103489670777962516) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 8560081958509419560968) (lf 3473723) (lf 3473723))) (node (node (lf 3422904355) (lf 125351037042712) (lf 7453340386469849055280) (lf 3422904355)) (node (lf 15369543875) (lf 1116998268757999680) (lf 15369543875) (lf 15369543875)) (node (lf 129207851638955) (lf 1130512369127571492) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 8560054939110678544396) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 1026915282100977708) (lf 828753600967917590) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 94566456295468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 128649974775894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775325369) (lf 1130525565549002822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 126452897726536) (lf 909828290536620064) (lf 1543675923)) (node (lf 1387172460461588500) (lf 981901273039798324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 1130496974085505032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 8191047997842755108872) (lf 3326231) (lf 3326231))) (node (node (lf 12684894349) (lf 1117021359777448042) (lf 855785095410728998) (lf 12684894349)) (node (lf 1581121) (lf 981884780768084022) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 1130512368188047382) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 7453367386077380771848) (lf 3162439) (lf 3162439))) (node (node (lf 6778363941) (lf 128649974693912) (lf 882809992917844030) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 1035944469373550664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 1130512369261789222) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 8560199054298754662412) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 116557292929076) (lf 972878684648833046) (lf 1122313)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1117012562409160794) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975096895) (lf 5460866824533992112136) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 46732801155093) (lf 125353386082390) (lf 7453232293481722200100) (lf 46732801155093)) (node (lf 105015642841255) (lf 1035947767908483124) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 1130525561388253192) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 7010501413119470108680) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1053936877918584856) (lf 8191246172719034187814) (lf 6375596055)) (node (lf 869299194305118368) (lf 954868679756546112) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8781695141208057757862) (lf 1103492969715548186) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 8781623031379431981064) (lf 3424597) (lf 3424597))) (node (node (lf 30239724199971) (lf 125352782102552) (lf 972888582535184458) (lf 30239724199971)) (node (lf 12101532535098123534404) (lf 119855223881800) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811091) (lf 1103490771766001706) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 8560009907512451268628) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 9328721944) (lf 8560081965106489327636) (lf 1335429)) (node (lf 1333091880531165192) (lf 819749695013699628) (lf 8781650087062056714310) (lf 1333091880531165192)) (node (lf 6375989323) (lf 981901273442500692) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 1130534360165761072) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 8456142855) (lf 7010510430214329516058) (lf 1663115)) (node (lf 16040583343) (lf 864791188308672564) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 128651317035104) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 7969660047360073564168) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 119855223881735) (lf 909828290805055524) (lf 13745439023113)) (node (lf 3422904347) (lf 7822284278442500816950) (lf 3422904347) (lf 3422904347)) (node (lf 7181475939) (lf 1103509461450686476) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 828755799051681800) (lf 3424565) (lf 3424565))) (node (node (lf 10625612834976808763408) (lf 954868679756480536) (lf 8560181056392919564330) (lf 10625612834976808763408)) (node (lf 15235342531) (lf 1035933474257289280) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 1103473179177041956) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 6494001588452941152268) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 864785690750451719) (lf 828750302432985110) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 8486367059599694495788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1035944470984310868) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1130522266477199422) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 1035933474257109003) (lf 7969732118148251156512) (lf 1433739)) (node (lf 3691421747) (lf 1053947873035026484) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 138004682154094) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 8191029983444245594120) (lf 3260687) (lf 3260687))) (node (node (lf 10671579283) (lf 1117018059967332363) (lf 8781623046772594769956) (lf 10671579283)) (node (lf 69823350956063) (lf 100064014434358) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280644) (lf 1130488178931875862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 909828288926007304) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 8456306712) (lf 8560172052492199690288) (lf 12013838499)) (node (lf 15369543813) (lf 9150611986836148224064) (lf 15369543813) (lf 15369543813)) (node (lf 1126029114627145898) (lf 1130525563267301412) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3539307) (lf 7969786150348663422988) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 1053936877918584843) (lf 7453232285785140805654) (lf 13221666949)) (node (lf 103915460059301) (lf 8412670155297269645356) (lf 103915460059301) (lf 103915460059301)) (node (lf 117112149942421) (lf 1053967664244621398) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 1130534361642156102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570256915) (lf 136348770959432) (lf 7453340377673756033056) (lf 5570256915)) (node (lf 65424633159703) (lf 1053958868151468084) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 138001058430984) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 6493974564656153624584) (lf 3162395) (lf 3162395))) (node (node (lf 103364831690892) (lf 136347898544139) (lf 972878685722574886) (lf 103364831690892)) (node (lf 175926222913568) (lf 981884782781349942) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 1130531059885998102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 8781532959386884407304) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 1026940568519524376) (lf 999903583229689918) (lf 125905692565667)) (node (lf 15436669062) (lf 119852807929928) (lf 15436669062) (lf 15436669062)) (node (lf 16040943847) (lf 1103500667102363686) (lf 16040943847) (lf 16040943847)) (node (lf 3473785) (lf 8781650055176219508748) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4899086345) (lf 119855827861556) (lf 7453340372176197894166) (lf 4899086345)) (node (lf 7449485359) (lf 981879285223211052) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 9150612001129799385178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563509310) (lf 6124949611188743929864) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295408773) (lf 126453166162006) (lf 8781397866791225835556) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 125351037239348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 1130484879725854732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424553) (lf 7969732104954111623176) (lf 3424553) (lf 3424553))) (node (node (lf 12819112095) (lf 105557411659800) (lf 8560199068592405823526) (lf 12819112095)) (node (lf 1597507) (lf 1026926274868215872) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1130531060154433562) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 6124985642184786214924) (lf 3359063) (lf 3359063))) (node (node (lf 127005875364007) (lf 1117021358502264856) (lf 1071975470918910040) (lf 127005875364007)) (node (lf 1663051) (lf 136347495694408) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1130525563669954602) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 8191093040436098662420) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155655) (lf 126452897726475) (lf 828753600833699860) (lf 155655)) (node (lf 8486322024707295297670) (lf 94562832252972) (lf 8191327250706466537534) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 125352782102600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 9195012228) (lf 6442876939) (lf 8560181045397803286550) (lf 9195012228)) (node (lf 7449468967) (lf 94566456492076) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 9150639022727563657306) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 7453115184498247565320) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 119853210615819) (lf 7969759141945038684196) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1035953265466703924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062686) (lf 1130494775330652172) (lf 14967062686) (lf 14967062686)) (node (lf 3244331) (lf 6494001586253917896712) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 6442876952) (lf 8781650069469870669862) (lf 12819095703)) (node (lf 5033746499) (lf 954868679890862144) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 1130500274231050272) (lf 8121032807) (lf 8121032807)) (node (lf 3359067) (lf 8781325796003048243212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 9060483096) (lf 7969849205141493235732) (lf 1597575)) (node (lf 3154485291) (lf 8412535047308448284716) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 1026937269984690260) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 138002266783818) (lf 2007269) (lf 2007269))) (node (node (lf 1206988890464952330) (lf 1026920777309929483) (lf 891813891624452122) (lf 1206988890464952330)) (node (lf 4362477613) (lf 100062001020980) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769369) (lf 1053967665586847844) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 5903633718300100444168) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 125353654517856) (lf 7453340379872779288612) (lf 18143619751945)) (node (lf 12953559213) (lf 8633941017687197483062) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 1130491477332590612) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 8191120055436793167880) (lf 3408183) (lf 3408183))) (node (node (lf 12886220958) (lf 1053947873035026456) (lf 882806693846089776) (lf 12886220958)) (node (lf 55531042021443) (lf 8486484164185122619456) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076604459) (lf 1130500274499485732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 8191102043237306908684) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 954857684640038919) (lf 6125057705276382412822) (lf 2483200005)) (node (lf 26941055131685) (lf 94563771940908) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 1026940568519524438) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1130512371275055172) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 5771952135) (lf 7969741125347505913888) (lf 1140957193)) (node (lf 417811) (lf 119852807815220) (lf 417811) (lf 417811)) (node (lf 12765570287955625001034) (lf 1130485978969063432) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227925) (lf 6272586614173472079880) (lf 3227925) (lf 3227925))) (node (node (lf 10805797005) (lf 1117019160485757030) (lf 7010528451209908797478) (lf 10805797005)) (node (lf 96114251527134608588390430) (lf 8634031089679745056822) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108474425541) (lf 1130500273559961622) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 7305766411889671651336) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 1053958868151468056) (lf 7969903263730184568880) (lf 12013887651)) (node (lf 47833655337027) (lf 9150639008433912496192) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7453340366678639755276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 94567060717612) (lf 7305703369191469744150) (lf 188423)) (node (lf 103915728511117) (lf 981879282807259180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098995421161226388) (lf 126452293746774) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958557) (lf 1103503968992739416) (lf 958557) (lf 958557))) (node (node (lf 12013723795) (lf 116557293027412) (lf 8560199065293870940192) (lf 12013723795)) (node (lf 101717107957927) (lf 125351037157428) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7969714090555602108424) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 94562832187416) (lf 7453340380972290916390) (lf 2214846487)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 1130496975293464602) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 8781541966586139164680) (lf 3162443) (lf 3162443))) (node (node (lf 125355399856260) (lf 126450683084824) (lf 1044942878038360132) (lf 125355399856260)) (node (lf 57730333745223) (lf 136347495612488) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927409) (lf 1130534359494672422) (lf 16040927409) (lf 16040927409)) (node (lf 3375485) (lf 7969669061156398088212) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 9060122648) (lf 8560036929110215540756) (lf 286739)) (node (lf 3288653833) (lf 94564442865708) (lf 8560262135479863541828) (lf 3288653833)) (node (lf 1053962173196812426) (lf 1117021358502264904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056419) (lf 1130512369932877872) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 126452897726516) (lf 8560289131788860375062) (lf 106507)) (node (lf 12819243183) (lf 1026915281496997932) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 1053967664244621408) (lf 53332287348761) (lf 53332287348761)) (node (lf 3285391) (lf 5682263782215928414216) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 1035947767908483083) (lf 7305703376888051138596) (lf 100615985488019)) (node (lf 136352328261814) (lf 1053968763756265524) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 1130507969470382092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 7305658325498614562824) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 136347495333912) (lf 7305703380186586021930) (lf 1318945)) (node (lf 6644392003) (lf 8486457142587358347328) (lf 6644392003) (lf 6644392003)) (node (lf 7047258185) (lf 1130511269347491872) (lf 7047258185) (lf 7047258185)) (node (lf 3539291) (lf 8781343810401557757964) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 126450682494987) (lf 8560199058696801173524) (lf 1335443)) (node (lf 3154468899) (lf 819749698637578284) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 116556689047636) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1053942377691824182) (lf 8191264180520473935898) (lf 253969)) (node (lf 11215908654132681342992) (lf 105557948629044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777876) (lf 1117021358905032810) (lf 1777876) (lf 1777876)) (node (lf 3244301) (lf 6493929528659879837704) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 136348502524000) (lf 8191237164420267802660) (lf 10330573015638421454868)) (node (lf 4362592311) (lf 100061330079798) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 7305703361494888349704) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 5771952152) (lf 999900284157935664) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 1026926274868412480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13355938164705535279146) (lf 1103489671851704356) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359079) (lf 7305676342096147333132) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 94564442800139) (lf 7969732112650693017622) (lf 10000343173)) (node (lf 59926403964965) (lf 1035922479140896812) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 119855223881814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 1130534361507938372) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473609) (lf 9060483144) (lf 7453277327278972731424) (lf 3288473609)) (node (lf 1387172460461703204) (lf 136347495497780) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765570287405265141786) (lf 1130493675550572552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7305604282303086018568) (lf 3211543) (lf 3211543))) (node (node (lf 12684845197) (lf 126452293746699) (lf 7453277330577507614758) (lf 12684845197)) (node (lf 105565935550622) (lf 1035927976699150390) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099004218327990436) (lf 1103489670912180246) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 8560145008904202862600) (lf 3195205) (lf 3195205))) (node (node (lf 3557072931) (lf 6443155480) (lf 8560262124484747264048) (lf 3557072931)) (node (lf 98530627489893313900199942) (lf 981901273039798344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324271) (lf 1130507971215212582) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506547) (lf 8560181039900245147660) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 105562444922932) (lf 882806692101259286) (lf 1237127)) (node (lf 846773498580123788) (lf 1116987273641639980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 1026940568519573594) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 1130534363252768862) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 119852807929867) (lf 6494001601647080685604) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8456421428) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 972852294155173896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 6272631650169745866760) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 94564442800152) (lf 8560172046994641551398) (lf 4228112411)) (node (lf 106115557105825) (lf 1035927978309894198) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 1130507970409906202) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 8781559980984648679432) (lf 3293515) (lf 3293515))) (node (node (lf 3691307043) (lf 1035953265466703896) (lf 999907981276201030) (lf 3691307043)) (node (lf 48933166948361) (lf 1035947767908483144) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 828750302298767380) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 105562176487448) (lf 7231916391796985692180) (lf 1106053)) (node (lf 7046832165) (lf 1116987273641361452) (lf 8191327255104513048646) (lf 7046832165)) (node (lf 1613965) (lf 1026937269984608340) (lf 1613965) (lf 1613965)) (node (lf 1859763) (lf 1130525564072607792) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 136348502523956) (lf 7453223280784909303834) (lf 1155211)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 1117019159478976608) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 7010429355525432049672) (lf 3449251) (lf 3449251))) (node (node (lf 100066162565254) (lf 1117012562409111559) (lf 855785095276511268) (lf 100066162565254)) (node (lf 4228276267) (lf 128651317035060) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401323098144) (lf 1103500665357533196) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309873) (lf 8560036922513145774088) (lf 3309873) (lf 3309873))) (node (node (lf 53328528744465) (lf 1026920777309929496) (lf 909828291207708714) (lf 53328528744465)) (node (lf 15235326147) (lf 981890277923536960) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 1130525562998865952) (lf 16712016103) (lf 16712016103)) (node (lf 3375457) (lf 7453223273088327909388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 8781695095570539806740) (lf 1089541)) (node (lf 129204361732267) (lf 8043645201829859950636) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107586579) (lf 1026937271729553492) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 1130511271360757822) (lf 8523800663) (lf 8523800663))) (node (node (lf 647179) (lf 105558888153099) (lf 7231862355198526914592) (lf 647179)) (node (lf 12953460909) (lf 105559559241780) (lf 12953460909) (lf 12953460909)) (node (lf 16644776148) (lf 137999850315814) (lf 16644776148) (lf 16644776148)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383))) (node (node (lf 6107160603) (lf 8456503307) (lf 8560199067492894195748) (lf 6107160603)) (node (lf 35738356211759) (lf 1035927976699035702) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 1130514567077117972) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 855785093397463048) (lf 3506491) (lf 3506491))) (node (node (lf 6644129827) (lf 126450682888216) (lf 7305793455477668479024) (lf 6644129827)) (node (lf 125908377182403) (lf 105561572769856) (lf 125908377182403) (lf 125908377182403)) (node (lf 1126030764498763978) (lf 1103492970386636836) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391851) (lf 828759097855049740) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 7010510428015306260502) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 954857684774584364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 136347495694422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136904835801273) (lf 1103509465343000646) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 126450682888203) (lf 972878685319921696) (lf 1812111379)) (node (lf 1499191) (lf 116554675683380) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1103478674856214536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 8559982879317617229832) (lf 3408153) (lf 3408153))) (node (node (lf 12684796045) (lf 128651921178730) (lf 882806693175001126) (lf 12684796045)) (node (lf 35738356162593) (lf 8412697182392592056374) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 1130514567211335702) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 7969876220142187741192) (lf 3211591) (lf 3211591))) (node (node (lf 6778429477) (lf 136347495612440) (lf 891817192172601406) (lf 6778429477)) (node (lf 13356253318) (lf 1053958868151468104) (lf 13356253318) (lf 13356253318)) (node (lf 13503584176538449985582) (lf 909818392046288934) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408249) (lf 8191327223218675843084) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1677795333) (lf 116553870114827) (lf 999900282413105174) (lf 1677795333)) (node (lf 3288719403) (lf 8486484153190006341676) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907527) (lf 119855223930970) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826438225983) (lf 5534653800828964536328) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 125353654517846) (lf 7969741127546529169444) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 1053962166686400564) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418591) (lf 1103509461182251016) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 7231862342004387381256) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1116987273641295896) (lf 8560181054193896308774) (lf 6375858207)) (node (lf 869299194305052832) (lf 105558888218688) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076843046387410583718) (lf 1130514567479771162) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 8560289124092278980616) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 1053968763756265496) (lf 1044946176573243466) (lf 88859811120685952352403462)) (node (lf 99135754527523827993837576) (lf 125351037239368) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 811059) (lf 1130512369530224682) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 828752501322055700) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 116553869885447) (lf 8781442893991406600212) (lf 1597573)) (node (lf 1333122667527847972) (lf 7822239236948668891180) (lf 8560262138778398425162) (lf 1333122667527847972)) (node (lf 7449731147) (lf 8412697198885266473044) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 138001461477438) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 8456142859) (lf 7453232287984164061210) (lf 1155085)) (node (lf 8781505959783715651750) (lf 100060390408244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 136347898544224) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 8191020976244990836744) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 119855828156506) (lf 972878685588357156) (lf 48929945346069)) (node (lf 172627486720042) (lf 8043645207327418089526) (lf 172627486720042) (lf 172627486720042)) (node (lf 6778806307) (lf 1130531059214909452) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7010528434717234380808) (lf 3473717) (lf 3473717))) (node (node (lf 10625756950164884619280) (lf 105558888153112) (lf 8560199070791429079082) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 1053947873035206720) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084363) (lf 1130494776941264932) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 864785690750451723) (lf 7453205264187376533526) (lf 4630585349)) (node (lf 1053937981860438154) (lf 8633941012189639344172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569923) (lf 9150639019429028773972) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1130525565012131902) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 8560027928508030550048) (lf 1302663)) (node (lf 434227) (lf 1116998268757737524) (lf 434227) (lf 434227)) (node (lf 51133398212635) (lf 1130480481410842632) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 8559964864919107715080) (lf 3293455) (lf 3293455))) (node (node (lf 14698143899) (lf 1117018061242564708) (lf 8560289139485441769508) (lf 14698143899)) (node (lf 4228309039) (lf 954863182332723254) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 1130491477466808342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 116554004594712) (lf 7453376415266868084784) (lf 15235063971)) (node (lf 125908377182341) (lf 1026926276613275712) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444022773874507946) (lf 1103509463061299236) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3244399) (lf 8560081960708442816524) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 7969741119849947774998) (lf 13221798021)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1117018059967332438) (lf 119311307415701) (lf 119311307415701)) (node (lf 9187586568371679461560) (lf 1103500669518282826) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10134659219) (lf 9060728904) (lf 7305793446681575456800) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1117009263874179124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 1130507969201946632) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 828750301493461000) (lf 3195163) (lf 3195163))) (node (node (lf 103364428988556) (lf 136348771008632) (lf 999900283486847014) (lf 103364428988556)) (node (lf 106115691421881) (lf 1026920777310273590) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798886) (lf 1130534358420930582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 1053962166686400536) (lf 1044939579503476798) (lf 125905692565637)) (node (lf 126457193447558) (lf 6443155528) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 1130525563401519142) (lf 16040943791) (lf 16040943791)) (node (lf 3506553) (lf 6051207677487115059220) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4899151881) (lf 119852807651339) (lf 7969849206241004863510) (lf 4899151881)) (node (lf 3154468903) (lf 1026915279752134700) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1026940570264436826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884026638398) (lf 6272523563778688778248) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 116558232961156) (lf 136348502523990) (lf 6494019616045590200356) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 126450683084852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827034) (lf 1130485979237498892) (lf 1827034) (lf 1827034)) (node (lf 3457321) (lf 8191093033839028895752) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 4832264216) (lf 8781559997477323096102) (lf 14966595743)) (node (lf 4765294659) (lf 1035933474257174592) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1130534358689366042) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 7453151215494289850380) (lf 3408215) (lf 3408215))) (node (node (lf 819750800901554310) (lf 128651317035032) (lf 1071978769453793374) (lf 819750800901554310)) (node (lf 58829979639883) (lf 8456503368) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 1103509463463952426) (lf 2056437) (lf 2056437)) (node (lf 3506559) (lf 8560027921910960783380) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p40590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c200531582fa4c4e147836906a102260448e34a6231b8c3e0876ca61f1ba40cf530781b2019c983530d81724b84374530b8cda0d341a9828f06f54bc6309860700de01c41818e6a81134bd4701808900da02fc0608cfb06a24c141b28d9b25ca3872044d2f1260a022470e836505714c160be836706a1022697a8e030112091c6e282491a424bc46cd930119f64b9603280d125ca09dc04993050316061c0c18e6f1abe35fc96f81212613036405c93078d6e1ae435d86830d0e1a2c37486df0da2067c09d84e902114c161a982eb2607083c6f3530180ae020a97fc18325954bc697a8e0301120a3c70e82471b8a092469082991bce015c94fc20f010633ea727c6d30f821bd2362c7e50d8902269788e3506ca3874727808903c637141048de7253e4bde1758352a5e3393c94f83509c9f393c97892f6a53f022414c828f1bce387410481e31b89393e332929f0cc6062c0c3818302fa39bc6af8d7f01b2393c73292771cba11e453352fd9b360d9c71a52fb8fee1f2297bc6650cc6062c0c381831cde357c6bf84c31cca49dc97b8e5ca5f30d9471a52f788f229c297ac66325d3026c97452f38d221bda978c18b1cde13cc2768a68a5df013404152ed8ff21ede3f587b6a5d70bb408852e38cca4b8a974c295047d4a7e9728d9b253e35fc0b68d5f25ce38d20f1c1e3003a07a2973c2ed06ce0d3294fd2e51b36058c05a80af01124a7c3328099028605140a3801b005e034c0728d3b1a42357c02080a10d5e1a2c36381e51b8a075c07b811d25b14b960b1866502ca059c6bf8d5f0d2f026497140898d2e39ac04452e381ca050a970c7e30d6d393e6bf92df012219b4261813b02ba1b8c347876d08020e0420b8e4ea5bf19943318421083a397493b8e649cd702fc0608352811339ac14c828f1bce022470e52dd8afa17b2044c20f011233ea735c697069a022467d8e3506ca387410782151bce3714433c1b903fd1a661078e1c8d2f1a5c67d806d01111a5e34b86070bfe1a64739865b05d6084c6f3472d88be03fa34cc6970e5a195c71a46979cd61a6454d8663152e0cb44338cfb0b262a4c290863525ba1ec434b87fb0cf54b762be92dd0abd219e43080898d3e022234cc57d0e5a120419692db0d3218c4538469f8c1e17fc02880530a9d1a66196872d090215f496d8a550cc62a6443386490faa1f7434f86990f5e1d8c2c98a950a42157c96e8cfb0c1e17fc1fd83a3010e01442a752dd841e17ac70e52db8c5a19ec968d23b0c9139ae39684810cca183c2ff832d0a9a152c9688e6b14922954316867b0fea0ee434f8a4514961e5c27184ed0a1d39ae02f92d91ce6183c30383eb1cba39ac93052d18c1e39cc3038a530b122a4c735d2c90ae51cb630786070bfe39ac39692d10a9a152c32c8e7300be294c1f992d9a4ba33ea968c72d0cc616649688a96a5af007c96ac03303c14b462be872d1cd6294c54d8593152618d429092d10ff61a5c3d8855d07d20f8467d8e4f25a7014c92e52d195360cb433d52cf8c6a4b3633d92c78fea1a7c3f3c7e70cd51cb6963872ca597199465ec09902851cb69648e6b0c1e181c1968d5f197a39cc2b98665259611bc39652cb8b0e29b265eccbd0afa48fc52a8e6b092229c291fc62d247d4b261758e34a58f0bb471a529f8cca29d45478a7f09da1cb6737834f8316140a1a6c34f01860d3234ec69d0e591a56190872f0e621a7c34a87190faa1c9c167864b041a0b7a0e2d29f0e5d070e0e181c50c351a6e34d87dea58b0ca4961c6290ce14b0631785850c914afe316867ca5274a4c39752bd8fae4aee3f5871aa5731f6434b874506b14ade31d83cb08f94ad60c58504a567190c31283090cb94a463129290a5631a7c3a052af8c7219f2956c19906b54aae34f874106b54aa61ad82e10e821c963fb8724a54f143c3b987eb0f314a961ad92a3833225c238ec71d06b61a5c3a252a18fea4a7e3fb8718a53b0b44935c66b24d61c72326c61d0c994a6e3128670a53304141705297857a07cc16f47cd8f9a17ea3bac7db0ee91b6e34d86da8f0f1fdc3c352958f0e4a4e3fb87d4a523165c32c528f8d2e1ca4170477d8fee1df2946c7db0e394a2e15a80c4a51318fc247810508fd4a1e307860124a54a1614a823aa507143c940c7d90fb61e6a93fc6270a9549f631c833905bd49ee31084850852113a93cc1bb04ba08ea93bc09d0732103a93ac1890a0149ce1938670a4e31d6c937c7c10da549b633587a724d71f6c3f641bf837a06fc30d526980e60f5a815c09d0cc6103a221c657096d038e07184429fd340c47f484712055197e320865ea4cf13b428952658972497c93146618c4a1982931cced098633d2930c07307220f6292fc17f0a0549760368084a4b719ac1ac87e90fd61d0a92cc6110c06495e1958670a4ab18443019253865219c2928c4c70cd61e1c927c7f70fcd493614b823ea497070411d52498c3a192c29f92478fae1e963f587a4a48b180c33852438c32182c0c08183060113d627a84cf083e19e2920c4e1099148fe325923d8cf648ee3ea92398fee1fd291bc61d0c62125432652358c3a1644251864ea4671874319864ca46310ec21e8034a45f0b0c197831ea45b07041498206a45713842749229885e131a5a6d229165e128c5a65229891a1244599522783e6087a324c61d0c91) (q (ReplayFast.packedGroup 6 0x4e36034866501721ae410786871992141c36f926302754cce6a29311271a4cca9dfc09502fa01a413e93bb01721ae435d86870d161c1436893c11a8a4c449998145277d4f0604a827d035e169c1078235049232fa9dfcd451a5a33549dec11d020d4eee06780cb197d4ee6104820f199d4ede12982491b454ed603693b102fa4ece041936f00364b2a9d8c06d010619b400d804d25fe05729d7c18705da4eaa352c7d30d494eae0378116a75301a413e86b70172107c211820f274319943318ced24ee339a9aed35d00de061c17692e702224b8c33680df02b54d76686935d273a19946a193a902ce05d49d08d82a6bb198c0468091012635946e3818326b94e760678cd100da4e729d4cd0d1a86019c04493a504fa02e435b86bb0d061a2c37486d12752371c9d58d83275b05f41b381a6a7574eac090811b19a24e1469553aba726019c3328663020e042416b834d06aa068c27f8ddf08f213a42778dd5191249dc2d38ddaa753198c04d82950486007401281bb1b3e08540418cd0a74f04840ce53a58cca198c20f84232747376c93b8dd4a743497c6ef539f80ce02e49a4810ca73b033c0658cd125de341a9c9c0d301b24e4a9cdc66508f2141c6ef5399859e071419053978fee1cba9cac0cf0196104c65f5393a5fe3592689c6650cc649dc2098d12a72303440678ccaa71f188c16792bd0c954cce04a86652666359c05c86b90d0e1b7c09d84c30a0e37f29c6d2f5019e032c66a92c91a114e2e0b3816d1ac14e2633285031c5d4e1e1238d04a70b013c92e53838c26181c0be930506060d4a9c0cddb0ab639429bfc7e50d594df633286631aca35dc2ad92771ae5493e2fd866b249e1f22963d2c70cf949969328ccaa6f714fc97dc5fb25f61e8a9bcc7e50e094dde0b293758172028c9b9c6b70fc61aaa9b8c06f010b02149b7c66d009a013c0af536d883e108c72846938ebe02e434986c0a6d71a2c9b4c6bb01714d9e05c83d10d761d763e987588def1bdc3c9875ca6cb01a40358dd4a6c719b4309860706060dec1a65361870e11e41ea535f8cca141a9aed2cb052a4d6e0178242a6b30a541215357828e361a9aac6650cc6107c211934f9c2649dc70752f98b4e0e1c2618406a5c70264971529fa4ee3952686d29f263e4bd497c8d0d1bd94d1e3688106a68b1994212925f1bf94c4606980d925fe359a686c089253e4be414c80710cda024c9a38d0d06f60d341a882d705f2058c0c581831a96362c98893450236020c0278d309a1b4d1c044929f25f24c7c14c817d269e34329a9c05124b94d3e038934ea6a3020c02780511a514d3e12480c50cc6027442f85a71c4d4d1e94f92f91c094d060278082a64b027406252f9853219b41759305264a0d4a94fc29900e24a7c0dc92f9253e0a64044866d2682058c0c58187030605f41bd834d05ae4d1a9a6d34901714d0e9a180b8a6971f4c3685347812e38d4702934700ae4cda988c27d1a96362c6b6806701b20344083931126931b443e986baa68f4cec6a5934599ba019c13e80cf1b1635b4988812101b24d0e35e926f020d38ce7198cdca6830a6404b8071018938ce10d8e32a67f02e435f82af0e2f1a4438b533da67a35ec0ba8d3ca67b05b40b88d5aa67702440498d66a5b306e402b81e0a53f4a7c96c53398b92284a999cd6702da3512998c7e30d994b6614c835305d64ccc0269330a53f4a7c14c80971c6a01c404481630316061c0c1817d25b2024c141933903fe0bac977932ea67301c46d38d411ac636046de80d1084a4c2408d81211a52333c02a8082a613019c984533780e2020a970c0b925c21a8299ac47902194c466a58e2f00ce109405c52f985d607fa96cc29900e207fc1758deca53f0a6404b8e3501121994331801d005e00cc97f933302c6062c0be840f253e061c96c529f805e4bfc0d4801d0cda0a6471a826b00e2024c14192f900ce4a7c99a8d691c2e384c06c84250986169c202931102751b8e3e086e2a66b08541239335010633b299ac28301261994331841f0b4e29e411a87050d0e1ae405c80d11ac2130c6cb529f9b4e358c6c08dbd1b720364068929ea6670a64038835305d6020c998cdab265f381410a8cdca5f319b414c8e3504d64be41a982eb05f2352a97cc02f25fe00cc33286630316061c2078d471a8234f46ab8d5b048e169c2618a78a5b34b646a24db19b62333c1f28db4a5b336146f48d671bfa37ec068827d0122036494fc4250986002a71ac663265d0226336866301124be404b929f25b20a6471a826b265f07041214e35a5b24ca471a532d8aa60f52995c35503394ca61b2932785d60d3296cd29f1b8a4be46f3820b19f64b26026925ca53f4be4044826500ae387496c80bf25924a7c6f3530186aa4bf616b834ca59301c414c81b9259207fa972c16d020d4b6697c808904ca38749728cfb25b20d4414c9302a5b34b6497e52e5a5f2015c92e52d9a5b2030498092e519f54c0697c808925b20a646f382650d314b9698092f8a5b3063c97c808904ca387412f8e0300ae19b41a8837b25ca4b6297cc089263e4c5433692f9264b060c0ae52f981124c7c14792f906a14c8e3f286dea6430364261813aa63f19b4331931d84de09cc04d829526314c6e13993198376090a98bc7e30ea91a3e3f286b8801704ec36f86e30d0e1a3c35c876d0172) (ReplayFast.packedGroup 6 0x26433686650cc60a841bb81790286051c017802300360784041826f19be090c10782931b9d505e1328160a81f4d746e44c698ff21a563f587888223044431c82c30d2a503c31183210e5e1ccc39c87f70fb61d2c38c872910020b3c16f81d703e6505c634867ca82f4abc2ff860f2832505c3328663190213cc63154198cca198c63d84f318b9505e2ca854ca81f04449f092af281e1fe29f0c6650cc62bdc2798aea8d2b18e430e869527c2192c3eb940f8fd61cc49e653e18bfe183c331857d0b1a153458446958c3a0b0c34a41118586198c9f08caf0c3a18cc34a8b168207503c08e805119bd02ce971866d06ce0d940c192ff06a6006c0b0829d0106027c0888103279602cc66c41119a7e0444a08c127198d4f861618663162e188c33183210e5e1fdc38c93e11c3e35b40c1835305320a3c58b8dcd1c0a082416753e18bfe183c3318611162e27fc16782d1039a075c07880f5194e31042a6865708c52c3e2ff860f0cc60d541a68cbb28220b0c190872f0e661ce43fb87db0e961c643a087d50e522004a0b9419161e2c5c16781cd03ae329c2cc854c961f0b0c19087330fb61ca439787f70e3232ec33193e124fa082410881f3059e39042cb8b0ea833198c65792af18d3198c6578665190e13cc63454178c66192c16f821106b15056332866313fe277ca09c4f313a950461aa834d1ade02649ff86650cc62664a068e3f030a050c00d80e11a66503e08e925d19bd5036332866328172d6c5b9940989e62d42a03c2a10afa50162e385eca5574aac39754038fb61f62a00c6bf01714ffe6b792e31a994ff698a931e82234fec0c392e305da044406f8d24a7f734f49d88d22a7f3352c9fbd2e31ad91e0e3c1879f0ffd1dce3f58772a7eb188c08d82d0a7e7188c9f8c2bf05a14fbe1218deea7db0d549f153eb8cc62a6419a8a3ea7cb198c9f253e99ade184c303830727c54f9e1b28d6ca7cb2a641a08a2aa7c7198c9f1832f06822f229f1c66316e60cd459353e1a79a4f7e1ac92b1a5621cba9eec63709de19f29edc2bf059d4f6671d841f1c854f5604c866327a94f5e0c18352a7ab090411f802f01864b2a9e9c22506e2051c1ec8d0b049a369a9e8c57f24914b8e0c092e2a79f00e401d8d0f029634ca9e6c2c306820c829e5c121023a349c0a38cfca78f1fdc3fa92bea70f359c2d38d76816b0a849c38d0d016a4f1a9c3c0b5270e4f1e6e68209041e36ac9a98cdca4c7498c6645387853a4e1c05a92f10cc6178c2b38e33278703149d4c01924b94e76332925ea70f0a7405a92f5054219b433181630306061c0c5817d0bc64cec1bd93630ade0d3416b93871c4638bc21082a5055a352c6b6847901b24e7a9c3c665148628dc51a84f31c5d4cd613b82791b8d4c460338dfd1bee4c440ba9334816b0a8405a935d053a4f2498285c7065a4f1c9e1939d05d632dc6a18d83270a334410a821b0242367c6f1805b03c200bc9c3539d816a0a849ae93c7053a4c149e4938b25ea4cec33286631cd60d341a983550316178c9d48d431b8e4e746ef806704ee4cfc9d1c421083a4e8a9d4c1ff0ace00740dc925d275233e410a8dc0a7870a749e153c9830e0bb41a953c785424d7414e818325fe0d4c017801b05d6497466881e1278b08546cf53c3a60a19b40ad53b181c24bfa9d4c2170436334466781b903c107a631193a8816b07a405a829d260a4ec29e0cd29023635020f4c0b5053a4c1433681e900364bfc9dc805702b94bae037818725d507a605a829d041e08449dc8cf903d2164c9d9c6630bc54e1e33685ff0c2225e491f89770cae056c07f81e90a92118205ad38702c602d403693b2a76f364c0b38d56a6df4dbc92e53a9857e4e6205ad387016a058c13c806925ea199433193a914f2083c10893b9026e335467c8cc9035e4b2c11a802f003600c406980e10e0e07948158cc30fa61524676868919c60e040248014a7534e1c0b193a9276e4e2c965802f003607849dc538ba71634f40b28d3ea76f4e1c9d481630cca4b8c9db817102ca141c6cb53b7841e33229dac1631b0a05940b38d6725c635129d4d38701124bd49739305017a4ea41078cd4a753169c10781630cca198c6638ced02da103c664803125954e1e15080b28e07041c06c80d51a491a4603486bd0dea02e42e881f68d1708d405c868f0e091a1e3f1870287b34edc9c38d08816702cc045c06d011502ce044935d041e02cc20f8423274102ce044935d0166083c068806904fa4ea466a809301721ae435f86870d221da43e1868b04920f6465f468b80d2022413e809301721aec34586f30d721a1c38281af046a169c9d0855b03ee0b5c99f835506990f66049827d082633b42d385d50aa6156c673807307b20df420153a98cc6026c14a823f263e097c9dc468383160312154c6650cc637ec93b8df681674d7404493b50166083c66540b3a76a02cc15480ad263d02ce33280b3016e107c212842327424ea434186ab277e497c73053bf9a264e3601c80a285530d9c1a682d7260a0a5405e806904fa199433182a907fa103c9ca803125fe4cec05c86bb0d161bcc1078cd527424cce0d7855b03ed0aa6154820f19d949963e986f285530d9c1a682d7260a0a540be93af00d209f404a93bf028e4ccc2d382a9041e331c66480d927190aa63328663019e332493282a914f1))) (q (ReplayFast.packedGroup 6 0x349f3800d0e06349465a80b30c26181c33180131a7a0c04183830906e2358409089ff13fa263415f82d10e461d2c3f081030432358c02d81b9056e0782009c5db1aca084ca08400d81664f9400680130bb6184c30382ff1aca084c6be8c6b8cae0c522edc0b305de35b2009c00d283e01ec6b780651a7a4fa4090828d1ac20ae412281a71a7a05cc33180bb02fe38d46bd8d6726760a040098d7308f22e7c19a8c6a802701c405982d70cca198c93b8d77083a02e435c86bb0d7e1f943e987930e0a1da436887c3046a06a4009800f0402101c08685530ade13cc2ed8d7e801b508403280b305ae19943319315051e35841a8940b019a058c0c3818b1a7a35ec09080810d421f8c36687670216041c23c800d002235cc93b8d77083a101c27989fea84301fca0f828f06a2062ca0a8d7aa83f35bc4fbc66313ed5066039839107ad4f969f294118bd635f2a06c70b0f261acaa05c039007a3404a04cd6327f3099415c53e58bfe181c2be8659062a35b29e0c7c10e1208d29a0d3151ad11c0e6b6870328312d46a0187448e072d4438180b30cc62c5c55e898d066a04746b782ed1a792d466b6941916a21c0c059831516c204740958d3d1af20bbc32b8d65042635f25b0c66313fe269c5adc33503d12d4638180b30cc635b49b78cc9042a082c6b48d6526520bbc6b78d3d023a27de4ff8335134d1c0e38194189333070414982428e0702cc6b6830901e232d43318b5113fe20d44c689fd0e061fac3eb81030b0e086c10c821313ee35a46b18d6503f60adc4cc81e08e070afc0328cb501660b5c38d8731059e0c8419281cf03a6082c1a18345046a359438382ef0fa634f4368870296a304740938d3d1ac20bbc1b88b479aca083c6b4499981e219b434fc05702bd0cfe1f28d70816719b419f869f031e056c05988ad8cca13fa059c0b3067e1a7c5a388ad0cc62d4469c811b13312d46332866316b62dcc2798b50968f198c4568b730cca2d6c971818f168e2d840c294091ab52d8633693e3065a063ca0d8376968f198c971866d27c60cb41bb8d411556074c15b8a2a915b4b8c33693e3065a063c1bb88ad0cc60d045a393411a8632ec5b08d40a6834b8c5a38d230cda063c4568161268235049e0820b009a331a9a0d2e300ae22b49a0808328214f066a0820b010e331a986c28d03fd34c63258cfd8cd61f5c3f587e8968f4b8c16d866306822d1c695811b13fd2d1e1a0866d27c60cb40c78377115a198c65d8b17168e4f940e993c113fd2d1e15b93e28dff1f1c37f469f816622b49f1832d0cda198c34f8341168e0ddc6b092e31a7e0b6c6c18cbb1b022d8658b81d3056e2a625a3c33f016622b49f1866d168e349497181792596051c691802f19fa0b6c6988d2b06e207fc1498d2f16c234b25a3c0b3068222b49f18b4725c605e49658147005e006c0419341261a0dc466e811d27f14c36331930d198e01fc608530d8cda047416d8cbf19b233440ff829319aa2d86137824927c92d1e059934116a22d1c082817b1a792d1e0599341115a045c5a881051a791a7e98686630cca2d6c5b9833f0d3e34940bc8b6109da140c69c469f81664d0434f88ad023a2d1c69e817b022d2d1e331866516b62dcc971817916c213b42818d5a8d3f1a7c3318b730cca2d6c5b084ed09fe33d234fc33f016622b42ff86630c224d04041805100a61a7c2338b6915562d1c0eb80f51a514c3619f80b3115a19b46b08d2725c634fc9868ccb01064e260268160a61b198c08e8998867f02cc45686650cc64e2404c92e30296038496581450186058c0c2934126160cfc98681211b2e502c3318341020a31aa986c66d27c60cb41bb8cbf261a0b6c6688cbb1c6a333c66a8271049a4f92986d40d19e90cfe67f8d3f1ab6331c04780c900ca0cfc5a8c66316a20d04635433fa7da1994331833f16e613cc5ad433f8cca198c19f8341191213a4278930d0341505e3e086bc9ab3356469f812d198d356609281231995255e6ac8d95024233ca456c66312ae0d04456538981664f8c71e8d3d26824e249ccd38519914e2609081251ada35846bc83711ad2086c6be93518cae0c429a0c66313320d044ff530b817e4d0271ec06f01be045234dc69b0ef132ee146886696e34a042884b27842a358a587c66d018605e4a0b82b882230d941a640b38cc602cc08881cd03d22aaa088c111161e02cc5b88cbb03060d4c14a8663164e0d94336826b155628ac31182bf03a64e6265dc663164e0d9465d8299053a5074a074cbb8cca198c5ad8b7306a6062ca048d7a96e304440598d6d030650349c441119c3e198c0598aab19764ffc33180b316e617fc30782bf06421cbc3fb87190faa0b3c16881cd03ae2da42a6857d02062dc432b8999023e38f2081c62d0c9502ce5878663058604440e680b3069a32ec9cc8abc816704440598e1f020635b498a92ff028e00bc00d931f03c1040e98581831ad902ce088860f0c0e198c0818e6b06ca4d441a98299053a503c0f9941d27624bfc017801b03ce0c4405989f70b2a15caa0ecd69041e50669b78cc8a6a3040c7358367022207340c181870316358469e8d7b282a046c09093511991040e08893ff1ade506470383711b1a040ca0dc0990cca506c0a14103839a02fc0c28e3f282a040c090935119bd506e336802f00360384a0b81e0a833) (q (ReplayFast.packedGroup 6 0x5e469f80cd02c60194061943701721adc3f186e90296348c093820b161d50de049808f1a8a4f9467f54358cca198c20e84211aae49dc6aa5433830605e46c68121019a061471f816300ca199433194331a66035408484791c7249dc71d8095083a02e2a19c18302f2363406681851c7e058c032814b1a1e023c05c841d08424efc71d532b9c0e0b6c6a34b0f82f24b8c0b18d411a7e4cac587543182c6030c33682711b024cac15c46f584fe06bc04986630d7a1bd405c81f70aa6172c2f192df1cdd50be14793d6a85b4d2c370468f802a02e43478684a6331e4c3854da78cc6369c6f4809b263150ae1768110a85336341b28314a84f037ca105425a83e35fa6acc1bb1ab1508e33b85e71b8904560378114a84301bc0c48112a83f0c6c701541b881e384a9f8c06f01be4fc2a0ac1e303ce504e0dd826ea8170a2c6e353fb81be4baa9f8c17b02254fa636083d30ebf1cfc3af53e5812e198c12d823ea6e74dcc05c53e180ae097c9e9c1bb03c14f2e35c80b8a78303340638d83028e341a9ccc0d701aa35949718d42a65f37a471ac31b1c0d35e604d84349ab3198c04d8259048117fe08e85fe9a530a6c2f64b61856e09ba4ccc22d12e1255e6ac895692b3036442ec121196920d632383108feb019406380a101021a9435747d981b2041a3d0c4e1085e13a4264478989d2324a39ec183068b0a3c1a840db815a09c2009c0b3001a036c00992e3013219b4309860702f24b2c0a3802327fa0d12081c61d02051cc614682b88de34b2c070816081b71bc406d8dab001a4b8c06d86f11a82004c0a28d29023a00349ea8da30cc626344ba93d316c11bc600680b3086e078497186130c0e00bc0dc92ff060d13d6153835c886f026433686650036016c02b814302f205821a2c307086a09bc1a1c28d0189036e00680990cc6073406d801302f24b2c0a3802f0d9a2c5c0e98a9881b7036c00941a1866a0d6206dc21901b6187408187d90fb61d1410a81cd001a4b8c04c80b300ea198c0c78179086e4b2c0a3802f0d9a4f540d081d306ba2af49e983711bd106860068099039a05e40a392cb005e1b34332821901b6187408187d50fee1fd43eb87eb0f121cc4316803d00ca198c50a8a7910ba073c15f8321064a0d141a18235034201ec4ba40db842a073400692e3013202cc03a86630026063c0bc92cb028e00bc21b84f503a61b3454c8a9701b60c2451f46cd8cda198c13982710a970a2c12144f58166198c58b8b1527c20c2455e835d066a1d0c3a487eb0e961cc440083210be619f221bc6130c0e0c0498a932e81b70cd406d44358cc626620d0c7070e0a1f4c3f286890d7202e427a8435086e005206dc2bf03d20c8410a93de8027019400692e3013202cc16b86650c26181c331801306aa1b340618163030606141838e3501b601ec2a58c8912b21e8409093ff1ab6351414083470e7a1e4c35f86f1017213ac0d047a180ca36346cb8d8505020d1c39e87930d7e1acc05c841d08424efc6c9454b8cda060c1bb81850a9636346cb86770e5f17a46cd454ba5c619b40c18377030a04849ff8d5b0cee148e2f48d5e81b70034366818502c602cc009854b06120d5497186650cc627fc4ef898d13fa1cbc06d94131ab5036e066866313fe18b415f8623106a004400780db01aa4fc4391819d0e961bb43f087d10fa6040c2fd87a10b1a161c291483581660b5c65a472f8cca198c4ef89ff2826365a366c0b30026152c184835500ca01d400692e301320b5c33286130c0e198c96580d301c21c0c4ff883513be26344fe82bf0e5e32d46938d79020e1b4c36687c101624e443848d8706ca506c1838d81051a073c0e98e35046a36126bcc17502e64afc1908d258ff21c6e3f587308d9b00ec15f862300ca1b3436987e30f821a843618709010203e42c884e302061f5c3f587e90e361cc433582cf06420c9412781cf068608d265ac065019a059c0ce810718d74d2c376472f8026152c331800d0e06263441a89ff25c619b469f80cd0e5e351c1bb8215065a07a2397c00d25c634fc04c80b306aa184c303836528360c1c9ff8d41051a05a41a181cf03a638d40ce8d4527821bba381c66d259603840b0809f25c61c0a2a5c013001a4b8c059866d0c26181c1bd83012762060ca0d8161013e152c381d3cb1a4617fe0938d3e8a97184c303800d25c602cc18092f1051e0c0c97f802f040217fc196866313fe263415f83210e5e1fdc3ea854b13fa165c32d454b8c46040c10c8daa8027003497180b30c26181c00983010606060c14c8350802700340598663002627dc4d3854b06b208545b0898c8a97198c4ff87430e921fac3a5873110020c842f994150cf9004e03a92e3013219b42ff86130c1e181c6ac89570e0631ac09381211a464fec6a3814b01c20c1c1468e35057209c40dc805b0026079c07f857d0a9531ae97180751ab2255c04c866d0bfe184c30786071b0e34fc08e8d272762052c070830700e20a3471a82b904e206e402d820103ce03fc2c9854b88be152a381c0751ab2255c10d801318d63662009c12118d63572006c7031a4a4e640068d69043635f46b680130bb7195c25a4013801a35a410a8d63043635f43818d2500b6083c6b281b91ada079c2a480b305de34f42ff86630c2235e42308125138e275424189e8801b1c0c69293851992) (ReplayFast.packedGroup 6 0x9dc70342298fea060c0b1806504521cbca1880b905020a0c2f48e42a86302dc291817902c6019433286b70d761af43f187d30f821ba43688107021603546939445033e13bc4f14d279a06052c693472f826a004c0bc80cd1a06104c3978d92845335e409a801302f2058c032809f018e34e41228229049a02e435b87e30dd250c4725c1b9086e078269cc0c70fea02dc291818302c602fc03280a10d5e1ab43e987e50da21ae408580b908f20a041418e391c8615bc1ee47f59af202dc2918179030a060c0b180c300ca38fc6cb8dfd019a048404982810fea02e435b86bb0fc61f4c35586e90da25104083835506ae000c06a8e171a720ae40a582450142346a3facd79030a37f4049852302f2365c09080bb0cca198c9d18e6124ee103c72a83930846392c737803f07ca104c68d85e90fea092470b53a38186198c20d841f1caa39bc6cfc56f0bc502de05b818505ae1bd46ef88671b7a35e46fe81350026030c05f80bb0cca198c10c81ff1cda00cc65d840f1cde169c73040b78a461bd40bc818302c6030c05d80650cca198c05b93c11b9e360c09087551b8236d46e393d50486091401981bb081e367c6ed809527461f9435680a11a0e4f9410a8dc8a7471ae437580b9066f0cdc0ce4db58dea1d5429181831b9e4f0409a801302c6030c032866301260a0405c86bb0fa61d646da8ddb0b4e379c2f1855326c237542b28de3043617a46e44dc1807200ec683814b1a5536d637a87550a4602ec03286650cc649dc2078dd506fa0e4c23c83cf07ca37423aac6650cc64e8a05bc52302f2030c3318d790eaa02dc20e842508424b7c15485e30ade32ec7288e591b22344c09084110bd200e47238e0f07e209243fa47559af2148c0c18db50eaa1d643ad87e30fa61f0435586bb0da650d46e08def28660a0c7218219197639026e0d4351b6a1d643e986bb1af205e40b18065286e361406682191b82380404a8cbb017250fe1448e02a86f36d43ac87d30d7604d4009817902c6019403a8093050202e406693911b0e3704397c5a70e5d50d66da87590fa61aec16b81790306058c0328867271a36b46c080930502033405c538d9af2219c6d14db59b6a3702996c0c3017e02ec33286631c7649dc2078e3900660df423c932d040d37066bc82d70a4605e40c18163018602fc05d80650cca198c0ff8033081e364c71d8dfb019a0484049828101721adc3f186e9065e06726dacd7905ae148c09a8013018602fc0328db50b4e219c6d18219040a38042a9856926c237da433c0c3017e219a6dac2d70a46030c05f806503fe08140dc855326c236d472e8dc50ad208647394db58ade32ec6da82191cb12c3e10a821b1b81148e37a8135002605e40c2818325c6058c0328d431a7e35346ad8d79019a50d46a28093050202e435d87d30eb2148c16b938d1aae169c6af8cbb1aba2c3c10d8d46a71b030c05f80bb00ca19943319277081e3554019837d0726081c6a885531a830f941e84cff8aa60802291d2e3030a356ca1a81831a9a1bd46a18d791a8a0a040bc8d3f019a058c032809301721af43e0873b0a46351c1ab821b068e357433b8cbb1abd148e97181851ab650d40c18d4d0dea350c6bc8d45050205e469f80cd02c6019404980b90d7e1e4c3e180c3017e33fc6a081b90402154c29186770bb133fe97181851ab650d40c18d4d0dea350c6bc8d45050205e469f80cd02c6019404980b90d7a1f0439d80c30cda073410c8d5d1976357c33b834706aa036c15c4cbb8186198c2b385e2961f4b8c37a8d431af2351409a8013018602fc05d86650cc632ec98682051a8200cc10c840f1aba355c2b385a71abd1bd609a801302f206140c192e302c6030c03286f51a7e35346ad80cd050a50d49c69437161e02e467f86b700721f8c355820b1a8235646a2822d01414e3697186f5041e351a37ac17900ea4e3437a8d23819a4e446c346f5a71a348c97181830c26181c0f58307026a004c0bc818502c6030c032820f0416381c70b8d871b4e1bd43e086ef288a5144a205423884a4b7a9c6c18304264e34a1180c302f2082c10994471a464b8c0c186130c0e07ac1838135002606140b18065287e1bd43e09451289a05e40c29443288a39bc2f38e6ca887510c6cc54518cca0cd45ae544d80ca05e41058213288e04d400980c302c60614691943f0dea1f040d780930b4e5134a27c5eb1cd951361428d2325c6060c309860703d60c1c0bc816300ca199433184250cee02e45ae86bb0fa61bcc0fb855b288a512e6c992771b21511637786d302c60194090810b09d2067aa1fd44b0bd63702a11d44d02f2082c10994471a464b8c0c186130c0e07ac1838185165650fca22944b1b7a508c6e0544d82f2082c109944706aa50fca22944b1b460adc9ea544b9ab217ac70054499b0a35646c05447819a17ac6cc5445850a348c09a801302f206140b180c300ca1bd43e086ef0e760d1ca208d971b3219dca21c5e71b3551060b193a6a87f348c09a801302f206140c18163018601946c68dad019a04846ac8def287b1bd43e086ef0339348e0c18d2305b650ee10782132873381c9c6c5eb1c81348e0c192e31a46083c9954d23a5c606146ad94350306353414281791a7e03340b180c300ca50dc05c86b70fc61aac587938d19fd2c3e97181851ab650d40c18d4d050a)))) (q (q (ReplayFast.packedGroup 6 0x58c05d80650cca198c65b80131aca341499d8d67270e02e42d39277081e1aec9be8d7306fa0e4c3e98d710eb23502682c0b71ab2082c6b14cb7800205ec6888cb71b06082ca244cb79a2232dc000817b017e183c3038d051bee4d8e1ee85eb0ae5341605b80c30cda4f940ae4cb7884a36540b18065012202e435d87d30eb234446c786bd0f821e4435c87e50ed200040c386650c1e181c1e1857b1a0a32dc6e78ddb0cee130c1c3840709fa13ec64285210b3e0c6423b84730a16493a682c42502c6019404880b90d6e1f8c35580c30176198c2ad934d047e4f946ac82450416148c682534d8cca37bc6fd8677098632126c7c0c301760194332866307fa103c019837d0726090c6f98dc726ba0aa2688c4251b2a058c032809101721aec3e987590d721f943b486b70fc61aac000817b030e02ec3328663269a49dc207837d0726104c6c793631a224efa9b1c0911ba2341c01f80a29a230244032855b07a201e41f293771a21363e0328d831b22363c9aec55b1a814d360488425063638ec983c4c3080b169c2024db5863636326cac00102f6061c05b80c3019a033c0638d611b1a361c68193e51a4f0c6c6c241a9831200060008d43041e351c10985eb1ab9042e06180bb0cc606a40d782431a8900063098607020200040858db51b2a0cb41838d269c8f1994331841f0846512a693c0b7041e084c693820b041e391c6c3831b2891391e105820f05b605fc72380c30636369c98383710dea2cac2768b20a60f37b46ac8daa9b2b042c6ca943a9c97169c6f74d958186040400093471c96042c9c180b71ac203640488163041e082c1098d8b1b0e51246cc8d95022136d60008101016e030c6da9347260e35bc9c18d60a68f05fc0c58d8ca60f03640488db506aa042c000810102c6030c725820f0416084ca1c9383069a362c6c394491b32365616b944704fe510c212939f08de365432b9428a5ab1fac3e585fa9c9738fc9c18d969b6b042c08086130c0e0cb41838db5115a391e1078213289e385a6f1cd7b02fe35826dac2db28a20cd45b284e916a5042e0008101016e030c05d86650c26181c3318d651b064e0c0bf83071b9e377c0858d810986376c2078033048636c618d8dc69b030cbca28410b8002360c0bf8ddf0eaa030c08093831b9e184c3038307016e359404881630176019433286630216371c121823f006609142078ddb09861bd415b8dc9019e09ec99f46f58cca2c7c1a08bac821700046c180c302024e0c6e780b706363592000c10b0dea00046c08db105ae04446e64db182161bd4000939310b9360637a810b0002063c0808dc926c64d7469cc5e50007086c6f140018316033405b81630176019433286631a7236046d886ed0dde1f4c3e086890da21af4000820f03e207bc6b48e170122036405c8015083a0df4a0d4001824203340b180650002000c01c8109041e07c470b80b908f210746898e129b63058c06693a69b0334e416b818b022238bc6c0820b1b55360605b8d6d01220484066816300ca35646f6819d260e09fc37780b90f82107421086b1277e389a69cc18b0242033405b81630186019410789590026082c6b48d631ab250f46b34d27a82235a2691c2b706ed32d606186630b2e178a397c2450a451bd60c78101016e1bd2085c3550e5e042a3fac0c30176198c0d481af27dd1cbe0c780b705ae0d3408086f5915a0632291c039014108a67018d591b89042e1aa818f016e19b40ae82290a460244336818f016e0574032812102c6148c3ec820b041e1b443e986e101b2030c085813b09861bd46d38e17044a062c99746f581864f949fc8dbd1b46062c18d8dac8a4702dc061820f04161cba085c121016e058c03286650cc6148c3e086d30fb2042c6bb927709fe35cc23c8d7a8a47063c09080cd0d4e1bd4291472fa81235a237ac66d031e02dc0ae8413007a030c6dc820f0de9148e33680b702ba056c061806500ea0204107820b0a4636e437ad3f91c25148e02a80bb0cca198c93b840f082a36c405692d4845319b40c780b702ba0484066810102c601946b2809101b21f6436986d10f821f4c35e86e1027608a42098dda845302440b186130c0e130c6ef818b060e373c9f6833107fe02e205bc163018602ec33286130c0e198c9718183030a05e437a8523016e08a418393c11b9e377c6c18dc11b6a371c9ea8243048a00cc2078ddb012a1cbc1ab94511b9251149f287c11a0e1ac4050472f824237049e0819d196a1bbc9cc87c11a561ac40a580a11a0d08a60bc8183018619b43318d790fea1cbc114841d084a108496f82a90bc632ec2b78e591b2238e472885e91a26104c208837704de383c723835704920fc4518472f8126023c04a8d090bff104c6fd42299af202dc29181790306058c03282291bde361406681210e5e02e435d85ff0fa6000c9a3472f9af20a2413d8e030bd237a22ffc52302f235e46c28121019a060c6f787f501861adc3f186ab0dd251041aa83571bd20ae4a188245014108a6291817903064b8c0b180650e5e08a42ff81211b1a349c140803901721adc3f186ab014209141268e4b1b0108a639780b70a46060c0b180650452000c9e7810705024d32397c17900ea03349c880c70e5e361a114c17900ea08a46918183045250cc3fa81350026058c03280b9286208b469c54338502) (q (ReplayFast.packedGroup 6 0x4e46a880b9260250260c593ed9bde0a0c7215301800235e405b8163017601943328663031a02241418d851a8a37f423c84c308ee37ec369840f0f820df41c9875b079e0f946f94d518cca13fc35d87d30da21adc3f186e925f20cfc00080b702c601940c693291b1635443ecc121033a4c043ec4d51a5f2366400080c3017e02ec33286631ab6130c6ab840f19fe0e4c6a852f981ba36646ca80b7000235e499d816300ca04040c38dbd1bde390c14180b90d721f943b493e925f238ea9f4c0b7000235e499d8d9902c6019406e8d951c8637bc14180b9018602fc05d86650cc6103c67f83931c6d4f3e1418d451bfa11e462585cf189d4f06a12831b1a8a37f433b847909f94e366cc8d95000202dc06180bf017619943319347081e33fc1c98d709cdb117c25b4e47823a042223bc0650242042206ec0b7000235e499d8d9902c601946ca8e5901721af43e087910d721f943b486df1c8e4d1c9c68e03197237ec1c38e6d1b0a22b46fe86770986101c27d813b09fa16942cf850b0632037423b924ea71b3654723831b268f00046bc80b7268b004c996d3871afd4c862d38406a5bf0c649274e6d82c605ec0bf8d451bfa11e433b84c309f93966140943e9c8f36646ca80b7000235e499d8163018602fc05d80650cca198c20784111c8e380c6f9828919fe02e2723cd99016e00046bc933b02c6030c05f8065050202e467f831b1ae133fe35d87d30eb20df4019806507ca33fc1e84de38cda05726cfc2d703fd36666ca8423084222b47374d958bd20cfa6aec40f1bf5352e9a38e3f02fa365a65dd3291c5d2c3e9948d4a867f000405b816301860194331833f1ad22c3c703817d030e062c6868d871a8e385c2f18cbb164e048406c85531c36383c1f5842108f2042493883d2964f198c6cf4b0f816e0cfc6b480011af2219e18d8de8867f02dc0008d792676058c06180bb00ca19943318b0f067e178c65d85530ade2c9c13d8d9502f605fc43380b90d761f4c3ac8d99043639b46ae936108f2398c1ea837d081d366610d8e5890cf00046bc80b710ce35cc18d8df690cf00046bc80b70842219a6cac33f000232ec587821b1b312c9e19f80010186198c2f1856f0aa632ec58780b71af24cec0b18065268e2c9c6c28d8d1b3236446cb8277030e0fac2108d3f017211e49f44b27961e4d1c19f80010186198c2f1856f0aa632ec05b8d792676058c032817b02fa35349c98e411c7238fc1f5847908421a4c1e9433f961e02dc0008d792676058c0328d0d272636540008d79161e02dc96f8b27067e349c6b04b27883e391a19fc17f161e00046bc92df016e0cfc33b88679b06378a19fc0b7000235e499d8d0d2726058c03280b90d7a1f0439d833f068e0b5c43382152719219e05b80010636219c59352df816e00046bc9424867f00046bc8d0d27262c3c05b806525be509403280b700022c3c6868d7927264b7c99d81630176199433193c12642169c72380b90d761f4c3ac831b1ac2378c6bb817b24ee103c69e8d7306fa0e4c23c833f079d391e33286631c8e10949965321a676058c6c28d67268a05ec0bf80b91a8a37f435c86bb01b21f943e986df0da24c841548479065e04329e0d33b02c61994331800d27da0b5c18d8d85268a05ec0bf8d451bfa03649cf867708f2322426182a8a65b108c0bf8d40a60f49dc73052df9af24cec0b18d95a68e36346b78e431bde38fc0bd8d111a9a02e406c86b90fca1da498381631a2202e435d87d30eb219943318e3b265a49dc16b8e3908f24e7a587c0b7000235e499d8163018602fc032866d25be2c3c68685ed27263654122826b04de06e4209820103fe15a416b92d901724cfc35d83570fa635bc6de86d126db04843ec52d9a6da397420d8e649b7b38fc0c48d4c9b2b085400088ad018602fc9e08dbc9a3f1adc05c4b0f9b2a4f3c1248245000232ec10d8b0f25b2347a9f7c4131c754f3e0008cbb1af24e9a6cac001197635e46ca93a7843638026cac0010cda35e49e7826f0826030c33185e30ade063c05b933b02c6019413b8d9503164e9c9f783571ae635dc20d933ea7df0c6c9d353cf800232ec6bc80b7016a4e9c10d8d7d063638029d3c00119764e6610d8e40a5bf063c00080b7018619b43319399084a107421092df0bc615bc728841302b94e66273818f016e00046bc933b02c6030c05f8065274e34342f6818d272608549cc8357267e09149e08d630636368a9e0c1b90402164c0f15399a73236b29d3c4e7031e36560008cbb1b294e6670f82ef10cd4e4ea19827b1bdd365600080b700ea2c3c719886705de0bac0c64001800236549c98d391b914e4e2f48000a53f386c2b28e0e9b2b000410782130bd2179470d4d8f9ad2179c6be4d118cca198c20e84211c7606a693b8e38800300040c381a9196f32dc14382891b9d32de6f382851c8506a60008187018602ec33181a91bce390c65b8e03048606ec1058dc4996f02dc18d8d7e835300040c381a9016e32dc6ef8e3f1af634446c1c31b1bf9350694f8e609a23030c05d8663048634160dd820b1b7932de6ca800102f6061c0b180650cda19942128cb706ee3414688809101721aec3e987591b1e4e4c6c18dcf1bb6372433b8d40a727030c107820b1b4d35061ab84c31759344605b8b469a0b32dc05b8d11168d32de2128d95016e) (ReplayFast.packedGroup 6 0x9d42078033003e0df41c986991af20a345878df31bd200fc1f280cf0bfe02e404f86b704de1f8c355874d014a0ebc1ec853703c91a6606e809d0cca198c01e840f006609d467f828b04821a649b6c4131a151a6612280b701ba508c0b886990cee104c048806501721adc3f186ab014e4efc683855b1b251a6634c8de699ff02dc701936d018e17fa01ec0dd013a02dca11817101220194332866327da00f40388d79161e396405c84111be633fc20753ed813a000433180c7045e17fa01ec0b7065a32dc331866501ba0274a1181710122019405c86b70fc61aac01e936d27d3090c019840ea6db19dc05b9423012205c41968cb700ca02e435f87930f862c3c6e3855b0bb100f604e80910cc6380c11f8243048a06ec6e28413007a029469040dd898603749f684c327de02dca11809102e2037413a806509860a2c70980cf017a10d473282951c7619dc0608d930aa60f749c04d9381721afc3c987c30bb1037605b84c31cca508c0b880910002019406e8dfb05064fbc71d835305ae357405c86bb0fa61b449b693e89abb03340678d5d1b254fbe18d8dfaa6db4db468640dd898603729f6ce3b05320a3c9a3536d85f24c54980936d1b254fa60008ddb063638ec9f4835081bb198c06e53e9841e389c1b28e12a79f083c6ef4e0b86ca38ba682c663086a34126e8c06508424dac6e84d0b819e031c6854dd180ca1d641e883e51ba2083c70553a39bd24e361078dc6a68f4be470953298cca198c72052f9841e376a6aed3151c25344e98a815c9a23198c04d822f8486009409cc09b018904de6ea820f1c1d037604d843501b902de09c822f016e04dc14e8d131c7d04de6ad80011a2638fc1a9835105ae0d5442e8d97260a38ba05bc1370122019405b8d5d04ea0a4414e82970fb237bc6888e07018e00e41248e63a6e602826aec0010cca198c6ae8e41813a38062078027018936d612380b49abb02dc261822f027200049808e3b053a0d4c1a882d706aa21746c993051c4d02de26186650cc60c6c05b80250042009c06082431ab908be1178d131c7e0a749e48e2e9a27198c18d8dfd013610d414b8d05848634146ef422f80de00043328663098602dc1178d99053a0d4c17c8db50bca49dc73182131bb508be03780b7098604e409b8091000201943328663078610846898db50fb238ec0638039013a103c1be80a30d5e1ab43e987e50d121ae400a822f017136d630786070cc60a742f283530bc60be42bb4d1380de000419f8dfb1bde027436fc29d018902de261866306361b7c587809b086a0a5c12181bb016e22b604d8663052e090c0198665081d02de05b8dda8dbf0c6c26181370122000403283c308420cfc6fd85ff013a031c01c80c5014609d49b9433f8c1e181c331809b086a0a5c2f185e50aed03761218ddb037602de1058db8800302dc06e80cf018e00046b48d01082617a49a34001867e05f4061800101ba033c36f8d511b6a0c6c72180c71a2638ec2d38d0f1af24cbc45686650cc62fc420b85eb1c6e0fc47204db58186000406e80cf0dbe3544456833f02fe05f46bc80bf0cca37bc6fb8dfd1c0619dc5fa83d707ba0e442b48df307e238026a8cb270bd2383a36fc33f02fe05f40bd80dd018e00046bc86df115a364418d8d509b2b39bc23c8d5e9aa319943318e3f1a9a390c6878479082635446254d918cca37bc6a28dfd1c0611e433b8c4e915b0cfc0bf817d01ba031c0008d790bfe0c6c3ecce3f1a1e130c9f745ff9bfa342426185fe8dbf0cfc0be80dd019e00046bc85e9265d0cfe06e80cf019a00046c3833f2652362a19fc0dd019a00046bc8db51b09037600080b70186199433180dd067e35cc93b8b27268d0cfe45680011af21b7c6ca80c301ba36440448283067e4ca46f646df9b2a000419f80dd25f21f6405b8d792676058c03280b90dbe4ca404493a3271a198c3329277016e00046bc933b02c6019405c86b90fca1da43ec93cf2642389a9e7c0bf06fa0f5a9d1c0dd1c454e360008d791bd91b7e35c87e50ed21b7c99d81630cca198c09d8011271a0c6c71c8e4324ee4c8471d538d8d721f943b4840105514c1e93b84051c751b0636080b88fb303740008d790fb205f40bf8d9906362c3a980cd5b0986355a6c8cd9105020a0c71c8b271c8536466bc8def1bee2c9c72c47d9915a1f626aace5927d91f6606e833f016e00046bc933b02c6019458792f9260206349838089050602e435b86bb0fc61f4c37486d11aaa356c3ec8d969aab00046bc80dd161e02dc980818d260e0224141833f25f24cec0b186650cc6130c6aa92771b264e346ab4d5581ba02dc0008d792676058c6c88d55271b04849845307867e000405b818d265203740618b271c454c0600080dd1af22c3c0c3831b1b314be633286630bd2508c72a93a3260d366633286631c7238fc93b84c31c752c3e15484c31bf9037605b80011af24cec0b180651b2a366406e8d7f1ace4e3414180b881bb03745874d518b4e38ea06ed2f901ba36540008d790cca198c0c7817d1a9637bc72193e91a9a11e471d85a70986312a587d2f901ba36646ca80b7000235e499d816300ca354458780b928121994331818d279e0222587d2f901ba0cfc05b80011af24cec0b186b90fca1b7c09d80d9161e35326a8d2f901ba36646ca80b7000235e499d816300ca))) (q (ReplayFast.packedGroup 6 0x312c18d85e30ace4e62625c29b1af2198c2f18567274d277e4918c4b1b4e2444048806513be32dc05c86bf0f261f0c6a88de71baa02dc0398d8b1bbd369e4918c4b007a277c303860f078615ec488809100ca32dc05c86bd0f821e443328d511bce02dc9ae8dde9aa3083c49149df9246277c71a8922922305bc0b28e431221277e107831b1b9d248e06e803d0002199433189231aa238746d38e4b1a2237a42d38bf100fe277a688c2951a21369e6868dc91c3a19b4332860f0c0e198c1e1855b0af632041058da7044a169c1168e1314ee104c1374da79bd20a546d34d51924603742f2829d1c3638146a882131b913816000829d0cc6178c1a985e50c1e181c1e1857705d63812491c0dd01220194703816f266a387414480b90d7e1e4c3e189231c1e01cc7038e1d051202dc70b8d8b8cee17642a983dc9247037499a803d124602dc6c549239af2248a99ac0dd10cf381c000872f10cd248e4918de89c971994331934e8d33083c34c4e37a6be385a71ad38d00021cba6c5c3c30c0e183c2bd86651c0e372470e8e171aab19dc2ad8c849897083c6e7492381ba38d248ace1708f2351a0d4d33504fe372206ec03d0002199433182a1035201c46bc828d01ba312c6a88d55075e031449185cd12293556a1193e498970a341e193290bd24b6206ec1a9051a000406e816f1c6e4c549ce891081bb06a41468071026a000433680dd262a031404b815c81bb03740d4828d1af201c4150803d000235446aa93e90636312a6aac3af2652392c0624c4b8cca380c6f786771246031206ec1a9051a00f400086651aaa0d4c16b85e90112362c625850701b9362e6aa81a900020a341a982f91af200f404880651a8a4ca41418d5701724c849b586b898970244332866301b211e46258c4f0b9e4e7a6aac1a9051a35e401e8091000201942f48d5501721ae43f2876927da024403281a91af217a46aa80b90636362a9f6cdef075e4ca49908e3a9b171ae43f2876903520a346bc803d012200049948d8b1bf54c4605c93110d71392e7258e3aa7d335e49f2c0010cca141c6c15321870e4c82983ce39260e0eba6c5c387080124460b781711c7d06a60d4828f00020d441b292f1007a19943318911265217a40628ddb0112026c48a85a71b8d24460d4803d0bd20224147800106a20d9497886650cc6244471192771c4e031404d89150b4e37b2488c1a9051e00041a8836525e200f4332860f0c0e0f0c68280890af6156c48880c4880b0004147835106ca4c546c5422998e6172463841a9807a00043328663045210142f493d927ca06a2202c2290002199420285071c7d1016114803d0122000403286650cc605c42f48cb7075e02e435c87e50ed24f9471c807324ee38ec72580c505161012725c6650cc6026c7258914a7cb0ebc6e786650c1e181c33183c30ab615ec4868911190203141458def056608b453b4cbb8cca04d43368cbb25b108a605b8228a6c70adc11f4229807a000433285e90452377c6f38677123e248c062831b281508a62f4822900e617a4307860726c508a601e80010cca183c303857b1caa08a42ad890d190a0c6c9e4c677277f04e46fe4229863608a29aec67726ba32141e58bf4a6db1d5c9b5c7e50ed139563328e551cba19dc48f831b1bee04e61458138880b10146f7535d8cee13f29a4cdc70fb2341a988c7e50ed2100294fcd0f0fb237ba815c0b926920422721c6651b1b497c6c64e37826a05949c58d8d05f20d4a705c6652055380604e840e9be74bc4062434380e20d0a6e8c66524be361a681c66524be36143ec8d029b33380c3ec8d209a0b183c30386631a092c9e14d8b269a37083c109929e814b05bc04880a49a0b0a442f185e70aed33fe33281350cda32ee209925f02b900f605b803c8453380c04d84351bce082c114433f8786106c19f8dfa92b309ec1428dc88e5f0a5c68840b78cca000428340a581b20b6c9cf403d816e00f4052831b1c7e03763978958814b00f40528dfd013a10d46ef80dd013a0a2c68240a5807a029406680cf018e365c70b8d1b262a38fc6c187d985164f92052c0b7007a39840528e3f0fb225666ef8cbb1a191f6601e872f81ba00041478e0b06a1029601e80a51af2360a052c03d1b0600f46ef80b71cde107c048816f00ca0a2405c80a501bb083c70b40a581361adc3f186ab007a0244331828b27ca08fc3978d1a807b000406e803d014a0c6c4ac80c70fb20a649944959807a02dc052831b075e0a0ca1181710122019405c86b70fc61aac4ac8d0d1c0e04dc3ec495981ba0294000828d265104de1248522814b00f406e80a5063604dc06387d9051e4db209bc0b701ba00f4052831b075e02743328663081e0e4c1be827524ee508c0b8809100ca02e435d87d30eb2256414781371ba2156c34c4959816e0ebc0328d991b9e4d7471b4699a81e3732052c0dd0cc6199404e80011c0100f605b8001007a02946bc8def05320d4c1a88d0d05ae0be41aa93151a8a25646c240a5807a029434c82950516373c3a6c20f1c0d1a6605280dd0cca198c2ffc09d27d10ebe0448e42814b00f4331866501ba49dc05b942302e202440328e031b8e37bc14383af27da4dac05243af807a37bc14793a2814b1b44000835305ae4c446a293c91bd900f606e809d016e508c0b8809100ca19b43328663007a) (q (ReplayFast.packedGroup 6 0x1c472e821b1ce615a41ed40b7807a00043328d03026e101405b92f91c9502de0018cb7026e244405b82250da61a6420f84348da74f5412280950cca0264000814301c2034c68092e300ca02e435b86bb0fc61f4c35586d10da6083c6e080a11a0e097c9e246d380ca351c6978c4b1b9102de36980b7129910160018137007a004c2028d791a424b8c6808cbb0cca000472c8503121933fe1ab819c921b348433280990002050c07080d325c60f0c96c803d0026019467f809501721aec3e986d1190224342d38d951c8e34ea486c0651a5a24346fe4c819902357a67fc0651bf6355c69b8e610126047423c902a922b384c6f485a71c39101668586650002141c0018cb7026e244404c92e31a021994000814301a603841e192d900ca245405c86bb0fa61b4467f8003026e32dc48892e30cca0264000814301a634041e192d9041e101248ac6070786183c2bd80951cca355c730938108f223ea202ce132656351c48a8095273d000e01e8001080a000c038829b164e35cc4efc0990189000e09b84051222026400086650286008c01889df1b9237541ef85650005277e09b84051222026400086650286008c018820f026e383c68d83de922300f45a344c1898212ec92744058002199448880990286008c202829b018910164888d0b026e3404202829713be4d1a685c03d00021994681c50701b9340606680cf26ae342a4efc387083602544ac8665013200040a180e101a64b8c03280b90d721aec3f287d30d0a1b449d189df19ff350c695939b1c8d277e33280990002050c07080d300ca06bc00a803b041e34ba202c665013200042024911826e00f46b4803d043617946be4139a8664e4c6f44137807a004c00086650cc617a409c8d6f075e02640a18031026e169c397c40f1c7504de09c8137051637ba09cc5e9000204e46bc828d0eaa343a09cc03d0002199433189110272027493b82a9881e35cc0188142827324442f48cb700021994309860702724b8c3aa83070a0e0a2c971803d002603744a686d305521cbc6ed8d570cee0b6c11682b3145d1b4e33280990002050c07080d325c600f40098065012a107c2d38dc71a5a351408e82db020e1b4c3e086bd017203340638d85028e34224a6c03d01ba199404c80010286038406992e300ca380c7378cff0126508c36987c10d7a277c05c4139807a00046b98d2100e604e2488c0010cca141c30385e90c1e0f0c2bd8cb7007a000403286650cc6037448883fd013a103c018837d07264b2c6b88d7f1af64df41f284230cee0f444a787590fa61aec05c80c708263402488c6070bd2183c1e1857b196e00f400980010c264b644a692e30eaa0c1c1458911012634e42d393811cc2355c33b8d029a73199404c80010286034c971803d01ba357c6ca8de705b64e7c4efc0cd018e277a4a6c6070c1e0f0c2bd803d000235fc6b28d7b1a4219dc2ad809b0516253406247558cca1d52690c03d268934466a2885d1b09343e01e8013000235fc99493869a0711e463349118c0e183c1e1857b1bfa248c4884cff80ca357c69d8c4b1bcd32ee0b98d5f1aae32062d38d4498970b6c9de49df9b36051c69049239c06156c6e349119c06371c6a2867705b62dba486c4791c8d1d5604c84058286008c062433fa62e1a8209bc03d000219943318d6f1bde02649ad814281bb05cc0bb8d5b25c635ea01ec0010cca198c01e80dd019a033c09b833f1a16361c04b84131aba10140448d111bd2169c4864405853a4c146f9433f826e03740668404826f1d5419f8137075e00f406e80c71a1e104c71d85a70cca198c486c07d17e1219e6e783af0cca183c30386630af638e42ad8c808eab0c6c19fc0dd019e04dc066833f1ba2381c70e88671c2d0cfe01e80dd018e04dc06686651b32340c94f833f1af237f433b8754867f03740639349019a340c09b8d99000200f419f8e5500e64efc433c67701ba00f4332875580fa2fd219fc6650c1e181c1e1855b0af624349e48c84826f17a406e80cf10cd037606e8137067e1d540448d0d0d321da610793a48eab0cfc09b80dd000201d43368665053a0d441a985e526521d54175837b24be38cc3b44755816e1da410787551bbd1da6709841d1c2d0cfe19f831b026e1da4a1186650cc64f6471f927719751da619f813700021da4593829b26520c6c71c841b1c751da6000935f12224f3c3b44911826e1da410787548ed3037409b80010ed2392c20e8e368deb360437a4769826e037421080b71c2d0cfe09b80dd00020cfca118699086a108c20f935f0e5f19943318d40886b380c04d843526051a669aa8e1c867f04dc000872f067e0aa420e80b71bf90cfe210833f19fe37f209bc0dd124604dc3b48d0d0d311da609b8923000201d414e83530bca1da41758e328ed3248c6a88d38826f248c06e803d0122019433286631222277c6bc939301721ae43f287691896362c09b831b260d04de6c58c4b12220244032892301ba277c6bc939301721ae43f287690d6e1f8c355803d1b4e0ebc9908e3b082604dc6874da78636362e62580dd13be35e46f68d8b1bee17b46c8c0710ad20f726c5c9df1af237bc62589110122019449180dd272602e435e87c10f2201c401e8135000219b43328d8b1b021bd41bb925f022e4f026c5cd790cca0bbc2838d909897248c4ef86630536) (ReplayFast.packedGroup 6 0xc5e00e804d0d9a090214fc00124ba3362044c085034a0292042c1370c26181c0428089060e4b240d44089810a025c09b803d053e01bc0624085810a0c6c04440a58982101406180bb007a04dc33183170312029411f80ad07b10ffe6f382091b8902963098607060e19b41bb8959265e349c37a84bf098a0d5c06893e307fe3204a0f85a70b4a167c65c8dc705b60294595863725bd0c5e336803d06ee04dc2078dc91b0e1a6470e8e1700d20c5a202c405098300049b78cec880b00f409b840526be103e336803d06ee04dc6f192c90002199467d8ccb24c633d41ab86771759101633683771b92361c34c8e1d00d20c5c71b43d9813619b4331931b047d0c5e4ac816f012219942618677175a278c0cc819509f602e4a0b8790826f00f4331813701360a5c1218025003a0f6404182970cc6026c12181bb062d0f66000808319b10f5e1048db8862f00049dc8cd0810b00f418d866d04de184c30383070002199466a8de91b8e37f46a284c305b602145114137863600049b78cd4816f1af405c4085a6a60f6201ec0010cc602dc05d80c3007a3324042840f001902161508d8f1aca0004664820d26a6358a01ec137010a00f209bc0b7018602ec0008663026e33b418d840f1bf504de2f48cb7016e030c05d8663026e05fc18b8d590fb2090c1eb80910002334467d8ccb199e32fc034841f00860ebe0649376862f02dc09b817f017e15a49778de2826f184c3038137060e17a401e83c3016e030c05d8663062e090c1eb81a9800219946688cc719f6498c67a82db03510c5e18d8e031b8e351416d8316826f02dc0bd9371000219b418d840519a900f604880b702c64d9468292d9196e00f471d8dcf075e38e43fa83870ab604dc6a680d90982169c6f7929f1ab236b402180150d0a1f9435c875701724d840648d4a898334140008cdf0cda219c2618e3f02fe4c2c0ad41379a0a0ebc336810102f636f426188670b4e10146f7403d8c0e02dc682860f0af6030c05d86130cc600f46ed8e65270219d4336817b063610146fd403d816e3414303866d0c261304183803d02fe101409b86731b6110163ec815c807b02dc68280c3017e02ec331831b080a00f418c82428ceb0c1c6ab82db16de0c6c19a8dfb26c62c92339c2db0636351209bc31b026d15a6000831b19a9130605b8d05018602ec3318189080a0c6c207803d807a37f221ac6630516103e1eb8242816f02dc331822f81360a2c11744058c0e183c2bd80010cca334467d8ce724c6355467a43d7804a0c6600e8082810b000466f8073010902de00080b726de337a05bc5e9016e0c6c00640b78bd200343098607016e0c1c3328def1bf6371c6a28e0305b604dc1e18507062f19946fe8b0f035319dc5ae41379c0632e4332860f0c0e198c6fb857b12462d645b78b6d0632131425f86730b4a167c92740d38cea0c5c26040b7811217a40069371016d0036996800c816f000418d8cde811300049b88cd4807b380c30786071bee15ec491934c802701340378086800703140148112800300f40018013000210d201ec003080a004e00086650cc6004c04e83d68027000c00086650cc604dc04c8143005e4d643328137013200040a1801b005e4b8c05b8003007a004c0698089122a06a40a3931f016a07841ec42a98f821b220d4c1a9007a004c9da85a7276d034e001800125c6199414e835106a64e0c1aa82d70a0e199404c80010286034c97181a9055221740ba8d96855334fc0b58d5a835306a42b4800100060aa40d4c1a9013a0004332866307af0f5c09b41a9800606a4000829900e2277c20745698002000c21ac2990ea9103e00181a9080b0004154c29906a60bac01e8d6c8353000c309860703520aa49718d0107b71cf4a17836506050aa606780cd000600f49a08d608353000c00086650c26181c33182a904ea0d441a9835505ae0f6c04c92e302864e0c181802f01a60d9412181a91a210f6e001800104ea0d4401e8d6504f24f9c6b442a9800600043328663026e02640a1802f26b20aa405b8003007a004c1ed80890ed224521edc665026e0264000814300461b7c00142a9807a004c05b8003026e0aa414a829d122a02249d185a725f10aa633280990002050c069802f25c6000c032866306a20d4c9c1824306aa0b5c3818d11012602e435b86bb0fc61f4c37486d1033a041c69f4137922202de001803d0002184c303828f06a20d4c1b293f70605000e01e80010cca198c0018d6f0132050c018872f007a000c9ff8d6f0cca0264000814301c234cc08e80d3004600bc09b8d010026025405b8dcf1af237bc09c85a7075e0a6c1ed82a902ea059c6c68e3e8553019415480b887b7106c5938e388553019435d87d30da2367c08340b7826e1d34001c137007a00043328003016e01c46bc813907b6340c331866524ee027401e80010552198c332809d000210141eb803d000201943328d691a7a4cec6bf80cf084602e435d87d30eb2382c1be83931ae20f941e784790a0e35ea202c0011c1600c408943db80e20a6c99240b7826e02dc00143d7828600c420740b7807a0004705803125962d1a001c003016e35e46908665013200040a18031080a0f6c728807107ad0f6e00180b71af2348433280990002050c0188137007a004c48a8405007a004c6bc807107b6169c1eb8df687b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1634280148d031a0400a470581b2019c972470380e24c3237ac62327b51bce04d92848cbf189432f46dd813649e22a6c6270a9907fe03881fe8b73198c2dc420780e2081a101c071040508060388200840b01c410242438136090a11dc09b047508f604d823c847f026c11f46d38136492a120c09b04811966312865888c718a423144db8cca136a2dec6630b79137633284dc89bf199426f44d98cca136208cc06f0231044e03781128aa3189c2a8454f8c4e153a234c62908d11196314846488c318a423044678c52119a2ddc6630b7516fe33185be8b6f198c2db465b8c4a196a32ec6250cb90f7603983dc807b0ff401e43ff81360ffa06ec16f01b91b4600093a08d9b190494846c9873249a235fc07124591af60008cfa8d77000467a46b9800233ca35bc00119d91ab60008ce68d330004671467580023362339c00119a9175e0008cd08b53000466745a38002332a2b4c001198d152e0008cc289f7000465f44c18002332221ac00119bd103e0008cf8835306a48a444058a6600d21efc71f07b71f1c389438f841e3b4218cc32704d5065612482471f2d04e609c819522ce0c648da438d806e497218cc20903474d4c89341958346065485141a383460c641a3c20926a6441218cc31b04120c5e92e8051212d02e638387050fa61f9436886b9017204220d1d1490636427a09cc13903450a7e03983de8353083c79140b989e202e20d1d167236a083c7a441398272427c768820f214504e60858139032b0c6c8c8414382fe141209cc20f026f0c6c791410b86364522069d1ab010f083c79e403d801a184c303803d25c60f6a01ec00d007a04441eb80d3009a39ac04340d38cda344c006405389de299a01ec053001a00f498a866d02ba003497892ee814b1cfc3b8405387ae00f616b800d262a0a3c04a836528560d449c580bb031600f4052800d051e0d941a880bf01a64bbc006828f06ca014c15c40d3801a0a3c1b29315000233446f1800127f2333c10685eb19f102966ac87d925ea0ffc122801d24ba00046648ccb24c6333c65f80d900860324050813b0d56020e3f186dc80a719b49a98270807b0034147836506a2062ca1580530542025419686650cc6350c69e8cb30216356c980841d057209140418d45007a09fc5d4823519121c1c385831d06b21f4c3c987430de61dbc3f581f7080e1f2c31a838d071e17ea041c001001a50ac663828f06ca0d4405d8434807b17a4640400d8106389c00680831c3d0036006803d014a04dc0a392d30831029604180a507ad020e01e800d0132000433280d302f2050c011801b010633b466f8137812a05140a392e30002199466c8cc7277632fc661827b00ce05cc020813701421ab43f286b90172107492f8cf4826f0004122824927aa3352069c001035200040ca803d026e35e409c866d06ee0034052809525c6000466c9391198e332c033817306ae034c66180d502360a7c0c28cf5083a02e435b86bb0fc61f4c37486d10346041c08482d709d21bd214fc00125c6331c03380950cca067437787c10d7a02e420e850719e9034e0008cd519b232c433686650296038465f826f259609249f58a37030a290c2d185a901a633d20cac0a519d904de00692e30c26181c183866d007a0ddc185408981aa046c083403d807a0a34006808902f21d52044c03d0112000466f8137266d0226006803d00e20224986813501660c6401e8d79053d022601e807101120b5c01e828d1af201c400692e30002198c6768ccb198e335404a816900ce0a042f48cfb083e169c1a38cf50cee0c5c3988bc9048a175c3df87c30f8a1f4c3c9873f0da21afc38680b9046a06540078106862f169c20f828100024b8c6638067199605a404a8663062e27fc05c811b0192330c0a58cbe868f02640c280c4862f1af43e0873b05020004665816905ae0d541a3867719ea06149af403d801a0264332803d02f2050c017831707ff198c2a54317801a00f497186130c0e0c1c332809902f2050c00d8023026a0c5c05943d78002337218bc083053f00046768cd50b4e17a467d403d807a00040d4c0a519bd04de027866d271100f600692e30c26181c183803d014b01b4044c66d01064bbc027816080a7019c0348d42807b04d4059800119a233b46658069050a02540b485e919f6107c2d38cd527aa35643ec8245199e32fc06480431cc5003601e8d7900a60034044800119924d4c6b4829b1ac64ecc10b85671af90226029803d1af217a4006405380a600f4000808919bd014e18d803d1af201c40008cd500a6020a044d33700a701340298418810b026c926403d807a0214a0e8d64810b00f40428dcf1c0e000466f806d0412021c0288dac810b1994052925f0002021467681a927dd021604480a50002021409b8cf5035301b404d866326a60c5c04141378c26181c26186f5060e045e0bd81a6810b360c05280890c26181c26186f5010a05ec1834089807a00040448ced1bb6384c9a983d6811300f41aa81370002199404483ff035233446ef806d098619dc48e92ef022d06a61ff829f06aa01a408b92c927c24ee208bc41f053e026c4ac816f012219b433183d90182030c08b935304e60c641204117800233d49dd867701721af43e0873b068e0b5c08b81a887ff0a7c0008cfb26a60ffa14fc09b0002198c66c9353053e) (q (ReplayFast.packedGroup 6 0x6bc13c83cd1d0e1f249d78f848f9309e40d783cd02364e147bf446b835e09e410487f308d60e34488446b80d209e40d7820901a21f24235894d8492248e11a93190d66029a3f9c3cd0fe524467438eb900824fec74d47c981b202440688e870492065411a43cd81a206a20dbc18f02b106a612487d0806f002413c80d3006e42847c5824901960e3c9a98043212d00de00480370f91002684f80092291034e09c832d012e4b2435b80d3229e428c8c88f3100d206bc13f8091036e433c0b280cd10ba082c10991c9122206a4834806f030e4fec80d80d7063a1b0c3b3868106fa031414e91cb084624720d4c0d910ba03340b280910352020435093310ece1a04084837d079a247693491be835303640d487f1238d1b0e36186e901ee067448ac2cf25761d0c1ac41a987de06a2488c03f03512176093812120364fec83443859c9e07da0dbce11060906a620b91b881a74b240d492c90d6e04e442e8069035e0824107821119d63b447b68037036e1f04069426984d219c2069ce9b01a609dc7688e9b01ae034477d8093070a3ae41768195046a09140ad8329061a16640f1438584ee059406b831d01a233a40498195046a0a9c0ce84170dda3d54363934b0092042438286890c7e0e12486c2d70619219e286846f033e31ac084485d8012427a216c767261d0e161c2842c8fef113407c47f599d61adc3e04687821250b409d419582ca1c249bc86e30dde4f2c09d819f097213ac1a78f6a81a7046c9d78eb8806f002409c8209041e1a1c01b8ee526a642ea01bc211041e08240d78277006e4e140698f6d1d0e0d9c0ca93fb01960c2c18a82351d720b5c32b8707263205b406c8f6926964994359810d03ee02842388553008a3d7c9308f54806f09dc0ca823526321acc01b80cb0fe73a1c235d3531f2d00de235925d26a600dc0508f96832b09240ca93531d0d1a1e1078687036f083c0db47e3804a07823e1c2d7069510b607b80f90dea10b43dfc68d0e311a9616b830a8d0f4b24772446b9d0e3a6c1d2c041014108ae194815a836f4b240aa8ceb0d6e19c2004c1390f8643143438f1122b60024093846a80131a1c788821b22fa456c0688dd704ee0cb41158fa50012092401c93fb0142417435581b70fc508ae3438f11043645f410a90f501a2376c6ec827700ae1efc153822b0f824032115c06502ca024c06b803b033a08ac37686e90d021a94363837d010203e41d2844522d61fbe2a483c08f7f456c19687bf201a4fec82e80d90fde45e43f8c65706220c5416b835510b91fbe6eb81b70d421fc4040803f0fdd1fc61f787ef882e45aa3dfd15b0f7e4ebc82e47ed830e4eaa3dfc32d0f7e00ec8ad8dd7065a02043509331036e1f949a891788f7f456c6eb87bf0fc7176c8bc47bf8076035c0b281b70d861ba407c8497033d06de99881b70f7d1a1e13b80d125923e9412487e28bf703640b286af0d624d2c3778107033a0b5c1aa834a801309dc0688fa50492010c0b28093201a035c02080a10d5e1aac35886c701061a1c37780f901ee04ec11a819f0856138c37a80090e321d9c3c384eb098d11ae806812127f641720dbc0d926621a1c23b82350c7e11ac18e81b705be1a742fd47eb87220f023f4c32b04dd010e02181ad0fa30284a0682348f8709dc09c87d11f4a092406587e31e22086c8ad917d06ce3e9401c87e927f64174185831505ae195c8bc81250e0a1f0c36747e986ce3e9401c900d01421abc9a5830b0fcb0b5c176905d023a1c123f1d385201a010405086ab0d0e08d40d687dba6a643d23ecc66b0e920d6a1cbc397072a186a3e9c1710ecd1f466ed8dd906091f3e39287188f9b054c33847cb8e761e4c28747c98412083c88293531e451f1e06f81128f8b1a8c9bf80a28f874dfc05047c182ae19c23dfc1210e091eee6fc830582aa19c217ec2fd0c1a0c1237bc6f707a1042e84f810b22cd02e60ba80b88f6b05c4984400b812a002a3d9c08f1cc51a4614386908f6301ac99947af883a4d82044c167011111de0b384768a47023c29147a98002498a3d3c05b03c1020603280808a83187c2a045438c3e150a11ac093046904ee048813a87a301ac1e840a1811e0282201c09508050f3e03583ce87ab01ac1ea43d380d60f4a0fbc06903ed0436033810c8213019c084410780ce041a200c0950801028e04780a2814f023c05342d38c460b4a168c62305a10b5631182d488a7188422944578c42115a22ac62108a911463108450859f188c1674407812a101a325c61d0c95193e30e864e889f188422745458c3e151229ec61f0a7914fe30f853e8f3f1f6c3e6479d8fb61ec23c0c7db0f011ca63ed87288dfb1f6c37e46d98fb61b623cac7db0f4d1cc63f587308e1f1fac38746898fa61a22363c7d30d8d1d9e3f18d1e8d031f8c340474b8fc61d9a3a4c74b0e911ce63a587388e471d2c39147158e961c52380c74b0e011e4e3cf879c8f1b1e7c3c647798f3e1de23b2c79f0ec91e463e387ba8ee31f1c3d947638f8e1d8a3b4c7c70f511a363fb868c8eb31fdc3da47558fee1eba39fc73f0f291d4e39f87528e9f1e4c3e1474d8f821e42377c7c10ddd1a163f286848e7b1f943a7466b8fe619aa39dc7f10cd51cc63f4866a8e5f1fbc33547138fda19aa2fdc7d10bf51c2e3e785fa8d1b1f242fd40158d1a0052344c6890029) (ReplayFast.packedGroup 6 0x2402180010346034c6ba9091024e04848548fed2072037c9fd9421215642bc0b487bb215a1084a0092f316da09fc3d88b2a81a7068c021810b002600240d4831701a61012383c1870225101620285eb0426439a202c12108090c5e004810b062e010a202c5eb042642220fbc535080906a60d48707275e0c6c0fb4707a042049c86a41f7a04a049c86e41a9835240fc0938fe4835304740908ff08347010c0008013001206a40d18fed1aea1f320d1c11d2152068c81c41a980121c1c1a380090026042c02181f70e0e09fc0d781a701860c6c0a881a91f8d1c1e1b487068fcb00e44ac470786e217ea0fbc70703ee05ec98985fb0e0f0dc41a38371034e05ec383811d063641f2383c31b204911ae06181a683ef41cc08e90208087042c004804308d63cf4768827f035e0c6c7a4828f06ca17ac7b682b9061617a412282d71ede08d42ab870724ca07da3edcb47057106567728e9b023606543f2446ba70a02e696481588087042c00480431da24c543f2404384fe4d4c021935304fe02e2021d2c9212e010c7c540b9a59202e418d8fc70086449a085c013213e042c788846b218a049c090915b201a41749fd8a228f77045493482f385d20bcc382c39d0736186a235c10b1e220024009846b161e4032235c11d22b641740d1c371022d042e9c28013213e403408590c50236456c82e831b08d6459a085c009213e4b2418d80b922cd004e009810b01163c8c06680c721963ec46fd87ba8217004c3ed80cd018e042c84889231f15042e00987db018e042c00481a304262d720d1c0130fb6033408580090e0a082c10981a30bd6439a0d1c28f06d2068a382c7050fb50c5e109831686df0dbc33847db8fb62c9e0458ed08fb7004c0858009123a1f6c62593851d0e03247728f3d27f62c9a625d2c91e7a0a3c1b293f91df6083462547db8fb6320474380c918d63b92658c32b0571320605c81588fb74b2474d8f3d18d63b941478365275e4fe475c8efb25fa1f6a635cf3d25ce2c9e5938eb8989717ac7b64b6d85ae045248ec08b0fc9004e009810b123a00241b0c21306c12476009808b1e450d862f5919e8027042c004801306c224720d4c2b9048a06a21b0c27f035e0d841098b6d0bd647da5b6c365051e0ae4122823526321acc2918b5d8bd63f525acc06f030e03121b0c28f0002082c5ac836106ca38943384b598426068e9fc81a2923b004c48e80090216084c2f590b0968f0dac33849239aea0004182491d80261c16085821300120c5e18d85eb2409068e2f591368027042c00481a300263b4418b903908d642a218bc28f0e0a01b4147827f035e024c03483170572091411a9379279624745a390af03164e144914b47884a2cae2f490b29247031404b8158923b01b4147817d27851c160b3909106d2497405c80a905710c5e1b290a8832b3ae4a158f3c8027004c0ca8eb9275e3cf20cacf3d06ca0364147827f035e024c0348b271dca065418b82b88027004c13f81af0e0a010c9a9911c8e13149c93f4705851e0d9415c8245124502e61b4828f26a62442009c01301724b24a158fc0817309fc0d7806916564b247c28fc1051e024c1b282b9048a08d4383934b0e0a0b5c05c891d1fa502e638486e301b202e409d4b2b82ca05b481f40139656004c2358fc096572c9c9648f84964f05f41b4828f04fe06bc1a582d70e0a1b3c15c9379062f091411a41a3821609fc0d18ed125920c5a3edc27f035e01a4044804701aa1b3c362937901ee074c11a43179f16010c18b41a382161f6c3f2827f00860c6c0d1494d89c21c4a42ec29105711f6e3ed87e586363d223edd2c906363f1a2fdc31b23b1042e0049149129a4524004909f0fb63c4442e8fa502161f948628b2702ca0a3c063803900ca02442f4917f057209140d480a1001e1aac04187670276109425c917b031649d42fd905c964f0d948ad47e580121f6c42e8fa502161f94587c1531bb6376433847e5a13e3c4480680c702fa0da414780390572091405086af26960d2c3f2915a92b31aac051485d8fb63c446ed8dd90012042c147895910ba43d2511c31b22cd256610c85eb22f924760c5834a8fb7427c00492c9123a43143ed8fa501924524021894d850617a48bf491da2b645241b893530636459c1478911806e0ae2341c28f0d0521769fc83610ce11fce0c586de8fe314b42de47d186fe0f3a01bc32b04e1002601b800923551b0e0c3806f0dbd1a06089803124d10f160cf80a326fe1baa004c0370012465a1c7c5270b7904e636386ae810f1b1407c4009801206bc13c8087049208d498c86b30196029a043c0371f82002401b92c9010d034e0c387c6806f04e40698037229e428c8c88fbb04fe06bc9d690cf0192010c888838f1e62217401c81a9048a0f1480d93fb20d2036410981e3239215243f891b9238e0fbc3e88080878b09fc0d7803910ba03240218165012201a419680d7063a1b0c340876706fa1f4404083c512391f4606487c4871f3eec8a7827f219e032402193532221010e1268042868f05f40d341a98072031c3e8403781a604e40048037068e0e3c13c90a11f1606bc0d493851fd906a6068804103510d1e10783468f930afc18f446ba5d60e3600d925c868f0e341a38f22879b1bd40e2831e871b11ac1e681af01a209e41c6894d1d0d1a961aa86a4879b))) (q (ReplayFast.packedGroup 6 0x83c8d44e63802e00940f34e6188524adc287877d0f2d397607a88bc9ae319bc6b84e5982da05bc9544e558c2a18640e54e518302044a727c37f07c20f3a232c01f004e00b4019923108c916fe29685be9c97035c09d4e4784fa032c9b444d389a632f23b7c4030baa1d3c3b7410d82da03640864e438742186a343c16d01b2046c3434e3b833238de635864e9c6b1d6438c4e3382260c1a001c06f0005389e3eb87a50a7938761d48e1b8a3a14f270bc5ab25da19e2709c62d0c9138462068418898f138427684c69c1f0cac056826e9c0f0ce41ad47f1813a026c3f84e05a3d23d141f291f29b5b188c6d64e039e12455c1f291589bfb1eb4380821e9bf745148ad85a722c537e63898df7a51a0b3a6eac09d013637526f9c4e50c420b0c1a08d4a9bdf094c7d64ded83aa15126f4c09d013213726f3c6410cb5378e1c3868e9bbf02f46edc02b03fd375e68d85109b2f365c9628dd68e171c2c6ecc779089d375e19480970052006404c80ff02bd375630485bc9ba317742f64dcf8fae4aec9f94dc985a2371e39187e10c99371604b8019013600ac0f382709b831da438f4b61864e2d826dec2bd05a136e61b686709b63074c6d6d26b0de9369e31386709b3f1f5c6cdd2bb0de9366628e853e9b2f02f405d809d06a600326cac49b1b1f10ac2284d8d813a02646be4d8b8c7e4a626c3c429091211426c2c2d11b071c8c3bd4d81812e02640ae4d7d8872137a6bdc019005607826bac0bb005204626b8c1a304e135be3c887349adb1cbc3b4853c9ad3006401581e69897312c2d64b61812e026c5b04d5f8c66357a6b1d28f0ff535866ae82e09aaf1c8c6ab4d5f85c219346aec69d0fc1132627684c89ab71e7c3fd4cc7998e1c4a6accce3089d355e3f0864a9aab0a4c0e082009aa30a346a34d4d8b8617249674d4b8b8608b43f39397063d071e0e381c90c35351e0dc82009a8b107c1c3855b07a9350e06c8d109a83025420e87669a7f086c8b04d3d8c6a19ea69dc17d018934e622f84ae9a6f0a2c12c81bb047534ce9e387d49a5f491c3254d2d8a3a150a695c30b0cb9349e26184009a43016c07f4d1f8b4e100a147c28f0571346e3c9873a8fef01243fb4d1981360a540624d13853207fa075c0eb19793446033902a9a1f191430d41ad84ee06b4123823499bb108c2aa83d0997f06040728118929f139428787990f361dcca01845708a20f8c2f8864892934a343a24943868248cc91d867c927302b40b0492b851e0d4a487d2390cf123ee28d853e917b10a424184509153146c9bd48578f261ffa417c6430b32196a37ec6fd10ae243c65f8949129e024404a8481127222f4194892b09c213b4265878b0f1a1a543c087ff0f3214440c788fb105e10bc9ee9289065a22a41848374927324ac4a784810122025427084ed09961a543cc8511033220ba448c43908c1215e42b86651a1d215e65f89490122025404780930656215c44882bf064a1cd41ed879119ba095c0e681d912721664683854d128614642d84cdd997e25242e185c5128624e42068d07071e337414b86dc9a1f32fc94d89489a0b0e6414f4b2b88c218443384a238cca19c237ecb2b0df923ae3ca87b891af189492b46fd91ae1bf4475892b092e288c1958cbf1292189404780ad1a09288e46b86fd11d624ac51188569a0b34643384a2389ca188465f8949011e024c682872f07b6095c0e68a2312721664685c6590c121532511c093011e1884272872f07b6288a683c59916d9341665f89490b8a170c49c89430b32149c32c927f0a9a190c1d181cd11f622a493d88910ef6340e15e8723059d338e3bc873a8dfb3354487894f08c6109c67188fb0f161e3431b84f30dfa1e043ff8d0308fe19f43058cbf129219642be81010c32182c65f8949065a20bc08288a9060e22440f5807f0442075c2cc89389a07124c4174d0189da33ee270851099ab10e42314cbf99aa1f5c4a78103197e163449c4b0f8b822c3a671c94f01220254213843919c6243a267c4f3099d32fe65f8cd50fad33e621c846699eb0cd41914cf38cc619c2676c3b908cd33ae15e833905c132fe5958cbf0902235c24e88eb077211a2674c40d09bd339e1dc854e99c7133c27988fa965703c44488b2b19bf1ccc94693f299bb17142e189391286336629385b699ab1c6c5954cd1881a1362667c7990a1d332e1d18460999314ac01a44cb89da132a663c77508a1330e2e185b0997f253c65dc62d0c9932e614a8350996f03f42334cb38a5614a401a4c8188721362595c09101262caa3e6c4e30f9931ae5a8835a98971e443974b6d8a4e15325aeccfd0c912cae4488b27857e0c92587c09501261fd2511c1d504ad256667e864c92471e843c5891da80619323fac51d0b611f3621584cc8f770a549eb45fb80360782202c16501b2130c005436180b6079a19fc17f01890c5e02080670192028404493310d5506a683683eb20cd068e31381e6832b14b42db410b807e0f941e8833f0101034e02191c107de46da021c3e507d246ea009c17305b6041a004c0090026452404583611e45004e009804300f6010c069810b1da2424403680c925de3e2a085c0d30086004c004810b270a3b940648e87270a1fd2085c08b0329034e06990a901a6002498a85fa81a72c9c0048371034e05f448e4043821609fc03480930026) (q (ReplayFast.packedGroup 6 0xc522bcd07d200615f42bc802520260fa44a3894f0c9e1f5c3ef92bb0f26143c2708ee9039a407c16a887d112221d2774c071202d251e80983e907ca400c2bc874100e2009480d89471dd24074840d017203f15241b0501d8bca484280dc071004a164c1b09017a02e082c10a85eb22a1405e87b820f0bd6444a774c74107d2427c038855b1bba19c441b8fe51dd1404e3a090b1200601cc0389173202317ac10791c0a00715e43a090032022404c7f690b120193fb61f48feca027404403880730aea1d04736901307ca45bc2f4820f2379404e03880730aea45dc2f4820f238940463a083f307d612d4806c0bf00e6141490b50038af2427c0399003201a0fcc1f890112026394c42a90e2a027427c3a080731cda391442a90dea0230fc43a0807300de404c736908102424042809c3f300e601c41099172a02320dc2c2882ca01b1d0485880730e8212d490c50038e820f941f583e9200612d4907500387d21d042bc8e6d07d63fb67f692208af3400c2bc83eb20173fb481a50098bd2083c80e5005a5760b522bcd00300e601c48058213205915d62bc86090ae9400e80180730bd64064038820f2015400e84f83e51a6a216a7bec0bf034d34d601380170c52189c1e08d3490b7179442d8071201217ac107901690b717ac20884170ce2216c195901290b701c48028f7d065601c4808900d0182009411d85bb200609242d3885aa027404c107901ea027404c107901aa027156c1438423018200941c3876f0b3a169c11e820f202543663a090b0a1ab083c8d650cfa19e0fc41f291f0a19f47841f591e6a197083c8d347ef804e005c3f74efb9dca3bea735c07300e245641098e6b0bd647c2864c5491cc5431e047803901461abc355934b0ece07c408350c58bf217cc23e50bb8c5a19e2859c40d0b6d099e13382b8a163128c24588fea15f10e428050ad8e8212b2855d36d080142a619a92bea1470e1c2004d4382da350a850c0bf004632f284fc0bf00da199449dc5030d752186430889703b224ea84bc7d721234aec167508983ae1bd26e7cdcf0c9d41f63a084b48273028c09c80f8a0e701b40378eb102da059c76581491dbd41b614382791e8a179c794506b89ca1442834c3cb1ec941860e985c31bf137b62e28deca0bf0c9c15b837a9edb01bc0368f6ca0bb138496350438c4a494a1d3c3a70d1d40fe32183090cb540f6214844ea07313942274915857a2452085c37f021540ae039807100da3c3c812d0f3042a45323dfc7bf059d40866e082ce9fdf01cc0368f750ab63d823a0cfed0e813ba6038806f00da3c4c82f8121218d206e40d8ee911e212944644ee9891e124c467481b904e206c245882091470ca451147418e823ba4451893900e24604109820f244217ac8e64ee98e82228c7748fee9fe31cf41d64fef927201bc03890610426083c84785eb20d53ba645184710e8224e4038807322ea084c107921b0bd6470a49cc07300de01b47b88ebd08e23d8a451c7411fde01b44788ff120423dc445188b5104202fc0368199034e3ba2451c06f00da3af418488211146048c49c83671dd140863a08fef1fe2408418488a303e61b3447c502191e222d48108821017e01bc0cc81a7208540863a088b511e202fc0d38821033204948744ff180de01c403691811e2a418409288209fdf01b47f68f410e823fb4037807323f247bc83b83e908e223227f6c0bf0a091d0605f85050e813db67aa8f6d1d2a01bc0368f8b82363ac27b6c06f1eaa01b476f4f559eaa04840938fe09eab3fbc08e903c921f008c00b80fe8e831d042578f6d121e01b474fc6bb2535243e32b807300da3f944878f631eee3ba474f845f1eb20f8c1948f8a921f01c40378f55121e41827b6c06d0d761d04312806f0ce23f947b69077024243627f2c0bf1fab0ca40d34f6d80da3d027aac1211ed93a7e037806d1d7a3a7c774490f80de243a74fc11b1d3d24e6037806d1d7a0b6c7a6490f8426423a42ac0bf24a6069a40ac815230a45d42aa9186902b205490d8557243920562ac855b24491d063a08657017e01c4282915f0e82205405f85050cae01cc2f291ef0ab647fa40ac7410b2e20b23cbc90f0f2d1d0606080bf10761d0440b88150a0a0d4c1a091dc902f190c32d47419076005c01286550e82073442a88150612205c0f383351d0e20b431a867d0ff24aec7aa485585ae0c2c312807100da005c01281e703c23a1c193882d03e620ce2eb86708e8320ec32a87411faa205c184836b06e220544078639057a20cc49c8678906701cc03885c70af220b40f985c910660adc68388551056160c87d49398ff24aec16882cf01e2074c49c880a9fab0a8441d807300e217a42bc882d0c6a3f4e19a8fbb0cf93f1e19c92af1f770d647d8c74910011d064078741102e0c2440a82bd0c7201b41a092af0ff21fec95d8729059e0b7c105820d1f5b082479a4741866a01cc0388fad06b21d0491c867d0cfe18d42e3857910593eb6153880b1f4b0cac05682729f2f0cac49c4f8b919e206c0cc88b29f0b4a343cd4f7f91e2066445a4f6f9d0e20aa7b6c07100da4324774821321d93d5637a880e90ab074c0eb88549e63360c9f94f23905a206c1e588209df701c40368f09229608548784ee5841e082c8854e8780e601c4739c5250aed39be105911a9cd701cc0368f3b1ccb) (ReplayFast.packedGroup 6 0x65c7868eb51eb611e42ac82111e5a17a42ba88f8832f176c6608421121e01c4037806d00c60dfc1f18ea11d7e11e442a81751dd63c5c0cb85e91e6a09e433881571d1605340478045075e3b5a0cbc07300e201b42ba886100c60a1c2ad8929105a201c1ea875d032e4da23e0c38b03660b74039807100de01b403183d719b63a5479d8f091d623ce4210836b02ea11e41bf85e50bd63814794855b07aa1d7c3e0808f04f2032c36047c18f823a0a396c2790e59330627380bf00de01b401380230cca15a470592cb08f21ea4476490f80da008c00b862901fe3302396c27f1e350e2e069807300e21cb467783f1071645642ed9176871733bc1f8872d0002034c039838b121e176c72b885521c9243e396800100e6388442a90d2871733bc1f8872d01a60b747358073121e0e2c816490f8002139c039806f0bb6363c8438121104e243c22d8671104213a4411814d09b5351612980a099df01cc0d9872d23c2034c03891690bb6084c90648758a4a49fa42dc7dd0c9d1cb603f82dd01a606cc1f283eb0e5a1d5e23c88208e5b0004037906f2106195c0378d4f10e9152e2c9807f1e4506ce0698023002e1cb40d9441580de01b40b581751d4d0e263a48358836701b42a583891b8e0e8c16e806f036611e474683eb10b63faa0d9c06d0a960b741c48dc7074606cc1f5885b03661084038806f201e3fac208841702ea40bc7c083870eae351420a4757818e0254038900f0182018c01287570eba4dac9bf93690806148c13f859d048a08f480a41b380da1084038806f00c63a3474881b30822105c0ba8e9b1cea0e1c6778ea10ab21ebc3ab936b080212e426190a11d1d33be03680711d22018c2f285eb1d463a4c6a2875d1c8d24be116922e8713034c16e84e7071210442578dc708b2136420b807300da1ab433890a11fca0562402c72305a90f9e1f483e11e710b66318864c81a70b741f380d305b11f9632592bd05a1034e03980711036034c8e0820f22e5034e3f2881b00020f94805885b01a6083c0388025210245b2069c07300e2009484080d28fcb206c03887e507d6473c10791828fcb206c039807100de018c8e0908522e63ba4067817504f2104420b92131f9635043f242d9925e0f9c16e881b00e601c4037806d1e663d8475d8f13084205d423c82d904223dca16cc80500da33bc0388f1300de3aec0398f6119e21ae4031857d0ce217940a98f751fde3b9c47c80d10d9a0b6447f501d80e6406e03686ad0ce1402606080271c164c14006492f80da206c74e43e780e601b449790091d323a741f385eb1d414026497900907d60fa42f59032a01301cc81483f30bd640b2497c2dd125e406c039807100de009480485eb0bd215d480e83eb07d2460c846922308f2156c47c501d80e601c480e83f32262082c8b9501d80e601c489a820b22ed406e039806f00da054c2f585e920363d8475b8ee308de1434478501b80e201cc2ba806f00da406c75d8f131fde11e447c501b80da11b41f388f10a1a3baa774cee924160fcc9064ee987de0fc490c492f80e624bc6e38ee90bd6404c80cce5307de3912809c3e507d60fa4907492f925e19c2808c5c503b20b54806cdc10a89402e6e38e48a013098c3d34fed8542083c8154fad9a66040a7b7c64506193ba6039806d19e233941f08ce09b8f009c00b86290c4e0f026dacdb50ce5363e01180170c5203fa497c07100da009c7058925807a1ada442c4e31b1d0fd66e393f28713117c48742dda0fa0b721b5cf4307c63ce216ec36b05ba0e241f583e907ea22147f648e78a0a24e21c4c0bf00da0e242828f7087eb0fac1f28071241e45b42f5820f00850dae1b58741125e01cc038806d07ea2494473849d215a3d848b9920b07e2404490c4925a0fa0fd405f80730712485c857846087eb0dac3a0892f07ea239c24e84ad20192216038802521010fd61b58741125e0e8c1dc89250b160e241fa87610ec64aec3ee8649110a17cc168438986d61d04497849111e10b7616e807300da3a641b583889a6b105c0ac438b8bd6083c80c42dd85ba0fac1c5900a882b402481b438b85ba0f9469a806d0a96216a1c4c07f104d0b76036874110363ba20d9c08f012a39d420a8e9a836306cc0d8868c85b3156c14393690eba0f54008838b07124e7c16e82d90c921a343ea4f5d88e220822bcc69b0c910dae03685790e8243641b58ee9896a3a721b5d09f0e8215e4039806d06d6339443a8f3a99631c7c37f822090c33dec1f18f5c86d70dac84f8741121e18a443a436b8af20dac84f806d002e009466d8ef30ce20cac0f0479b8a3a170429f462b906e1934960864f0c5620b42be858b1edd0dae2bc874106d642c428a879b28061b640999235106d0dae2bc874100e201b4430836b0bd2251c1f383e3041a32c2736c5250a9932c6038806d1e2639b4786436b80e201b42f6836b1e1208347a1436ba13e1d041b584b70c52253a1b5c06d06d619c467b83e719e10dae1b580c11961251e7d68f1690c315e484f87410bca218473684b70c5219c40a6815706520c54038806d00c63c248368f451e723b2c74184230096251a430c5790afa427c3a0890f0c5219c477483a307720cac43084a32007193c1fd8f598eca1f7a774c0bf00da118421c85011ee20f847ac494f8ce20dac18a494781220eba43ac6710652)))) (q (q (ReplayFast.packedGroup 6 0x46c07b85178eae1d021f3c015106e0f9c25940438fae138c215804287cf005424080f700e601c441083b91e4611e423d882b0aea162c2e386490faa48e433c883a878b19e491d864c86d701041e2426184c208ea18bce631db107d668d851683e3059c0688d10835707842a741758c52189425640438ee6113a00ac0d3002a047407b875700860054069811d019f1d0441b4043802a034c08e882701ee00541f480d3023a0fac06a807100c6193c3ef87930086404c8c18411082e487c7ec841b070e031c067851502ea431a021c01501ee0f941f480710bd606ac021820f22d906ae07b801507d20fac32787df0f26034c08e80f1017e01c4031841703e2335428081ab078e11e41e491811fae033c28a41f180e21fbc80b41ab81a6005408e8820810f021c367401581a6005407b811f1eb9005607b81ab002a0f244104015835601b4069801510063b9c0388f1301ee018c0f88f7307c63d5c20884171ed23a241c380ce83e3059c038806d1e26035405f85eb1e6609e40688d1108f2239a00ac06d19e21ae40098db900da03dc06981ab03e23a240478041031e33c40388f130d7203540608063004a07d47b8925f097219c40a4832b1da608ec0b68e4b1e4a1b8437181af269600541e3810883eb034c02080d501ee11e413388f1116a1b3c9bf86c5014603e406584e506ba145c3c9874683e301b467886b9060907b63058619060d06ae03680d302363b9c0368cf10d722152009c0d301e2004c7b6806d07ae01bc0d58d4910a906ae036801301a6047466d80f11eda0f5c42a419787ae19c2009c013032e06ac36a875f01ee01b479c837f06d601bc75880711e1202fc03985e51c0a108c2ad83d508f214147a041ab81ee01b4039819700260dac0d585e51c0a108c2f58f2900e23c2483680d31e72012466d83d700c60c14741808f019619c48399374835701b400980f7032e0f9c79f80d300de3ac406a8edf02ce042423c907c832f034c036806f00263ac406a80711e12336c1eb80f700c6105c741804108223cf420d8387019e3b7c0d586cf032e05b476581490ce106ae047807100da3c240608063004a4dac9bf8685121e100c0d58f1d0b3a3bcc11e824504b202840658f28832f004c036806301a601c4784806f1d62336c20b8e8301ee104479e841b070e033c76f80d5021211c423c8f3f1e821d0492f84ad0872137c0a48a22819f010404780d502ce218406486af0d564d2c344876703ea041a009c0f700e60fac00980c7019e433c20b8fc2819f004c06780c701ee0f942f591a7082e3eda009c0f707ca01cc0388013219e065c8ab4013802617ac8648efa8027371c07b83eb002610448fb401381ee0fac069807122c2083c8d8820b224601bc83c80d5007601b41eb8063012a106c1c381ed0d9e004c8ef87c321b602240b3831703e24da23e1c0c106d207be92b82b883db01bc83c807122c203040318685121e07bc0f6919b268609640b381730572436c1b491de84cf05d423c8108832f17ac86540f780e601c40cb826722b203dc86785eb1cc911de107917684cf099c07bcdc701ee01cc036882284cf03dc0cb807300da1ab423b826710a911de0cb80f700e611dc7be836d203911de314844320310d7e13187e284cf01cc6e38e5707e2391207bc19700e603dc13390cd00e601c486182130bd64392133c0f7032e01c4039820f218504e619a8fac81ef030405f807300de03dc0b3816920e241ec09c835f06a104e607b816700de01cc6a9901a81ef065c06980f70272099a18bd34b01aa02240f7868884cf03c40b0413980e6105c80e86290c4a39141f784ad1ca503de0cb80d3024e033401d80c1017e01cc038806f00c6099c41680f70bd604e482d8fa3229a21840ce86af06aa0d5c9a591650f86022209cc5eb00e601bc735820f041633947dc90670fb6398c12283270b32243418b40f7832e01cc03880f707e2206c8bb40f784ce20b40cb80d3024e033401d807300e201bc0318cef20b63e8c8bb80d510c204e40cf86af09ca1b1c9a580f708ee022410c82bd059e360c93d4cef832e206e0398e6b041e082c10987db238a098c89a47db8cde01cc03686ad0fc61f6c8874267832e19bc039806d0d5a0304735881b19ca2d1c1334ce59fda01cc672482d832e034c066803b0dd64dfc039806d0d5a19bc41680a1048a39ac3ed87e31fda339681589298416443a3f1c0170fc51f6e06087da905b01cc0388fa3041e084c7dc85eb1f9d065e036807300de3adc0698197105a3b8c0b380d502360424367937f00da01cc0378eb71dc603540388f0f01e2030403180251f2e23e4742841708263d4c7af80490702243c11d8f20921f024c0d7868491f30104430c0c9014520b6039806d19ca208e35688549037005c012826903c1201e02080c90271065e0cb80d28f8349fc278c61508cd0e2e1dc887485bb17a42ba41b38c923d641fb419780e601b440d8f61096a1d0427384af00de3adc67286ad01e22154771811b104e13a4411843909b2104423340d3818201cc038806f00da018c01282dd01a606cc1c587c1121e065c3568f531d6e3c3c74c817510aa3b8c403867102ae0cac742814d011e032402280a304763b3c3558f2101b2020c13f813b09e20eba403c06d00e61ab442a8ee324a63dfc410419780e601c4037806d0bb6) (q (ReplayFast.packedGroup 6 0x2f7a815c591155d35663108d58a05307647d1cfa3246540960c7835ca03f2c642e48b10a00b4014560501d8b1622d280dd3391431406615092dc9fcb18bc7f2501583b2390e15e82ce873f0e7c7214805900a19aa807c033003e403a809c5210b9216aa681cd030cd5403e1d083930355402e6e082d2a01308241ac50058b922aea801d2bd0c913fbe29285930a993fb60eb88fa9fcb15fc3254e858b2e3a127e7c62312b13f2e28e85c11f8749b429f4fa3857a425a7c0c41108c210ec21c8e009eff1f5c34a922a9efb03ec01a4f738c6e13cc9634f6d90ae143a7b4cf6917ee12a44f24f698946129c4da4f5d89de311a65bc3bb196d2476316891c9eb70c9c94d4ccb8902332a7acc61d0c3e2c2a7abc41108c13d4e1978d8e9e6b004c46f48db8026236a799c3391b1d236600988d89e5b18743118896921b18c44864f25806238022ffc0c30bfd3c8e0c183509e3b1a546674f0d826a2c9a77dc0f105a13ba607a82d09dbb063c0ae47f58b821fd26d4c3151b513b6e31c83390cf53b5e018801f01fd3b4e078813502bd3a46290862f25aa3a42760c1c50f913ade19a810325261f22757d2fb0a813aae9f992bd02053a9e14b85fe9d4707240dd854c9ae735cc3fd4e9ba54219ea74cc5f908a13a4e84b864e9d231f5c32548238c5a208c3dc4e8f8b2a149474248758b2a21d2671cce308a93a2632b8ede9d0f08242af4e858c8215c2660c49b19813a0e80287d69cef10ac2634e75956a2ac455b8abf1582391e21584c70c5a391a677ccef090a2b92735c4f318a5398e2768fac9cbb25241ae4e51803e079a723d2950c9538ee2fe86709c4f2c9c0e286f49c4334cc3264e1d87961572702c5990a99371e1d4927a8183030401a4db9962e4f745754d958f221ff433d4d8f98d648ca6bfc3bd1aef077c2a74d73a806040a6b3d28d05a1359630e862115bd354e39887d702050f9e2ac83e69a9f125c24c8c049a8b18b49244d2d8752218268dc45719fb360c16a48c580262312677c49709062b12672c1c10526090a662c4970932120c5f34cc1892e120c4d749438376079a49dcd250cf524a63168958921f33f4327490d891a256247ac4990936263a3b7c41f0edd23c62538e3a91d318e44a1486782d6219a00ac57f00290dae064836a8a97025c2a548e789ca397245ec4e31b2922d62e08e1c899f10bc26744cb89c2132a3d8c2830f611ebe03587ae911f187491f48618b8234b2072c0e51ca1215619c92ae9077139445e408980ce0222291c0c70a45209e04886630cca02546bb92771ae6024c6b38d791aca22b46bf860f0c0e209a2b1c0bf00da01cc3568665198224ea076c18501d9034e2b180d28da70a4c369482d8122024c593482b852e0312413c55b0af61bf212bc1d904ad208ea01864a903706e40ff480b81ea361a401c58303aa171447d47ef851a08123f1c58303aa171411088fb0fb71e9437d47c3805e006c0f347578372080a36fc6170aed1a1630c83028c5718ec31886371959134e32285250ae103b607684d28a9701b436f41e58376079228bc43909b5135e30d8397082b14c401a43e78c5a4b4433c43af8aca0a7a1afc0ed09ae32f218bd025041e24a20d4c533081616da07bc1b9040d034e30486010c1e18540e1828d0401018e244848f092a30b2013c75d079d0056317851b1c4e192a009c01500de01b4009856901ee009c1f283e70ce1009e036801300de331428b8015802603dc06980bf00e201bc0368fe503520e8c1f2804907c63aac7538ebf0bd617947578ec101a209e42118015029e104c7528eb901ae059400584c30972141c75e401580da01bc0388eab0bd63abc13c8ea701a200540318e7708320ebc0138ea5082a428426a8ebc83533f94037806d002603dc06980c100e2018c01281a91d563a9c00a8eb5082e104473b8eb90082106c1c388610d561d2c2008403097216748508ea5075e09fc1218eac83530fac18b806f07d601cc038854b20c6082c107905106be06a22a5c06f00e217ac864854b04160854829454b80e201bc823820f20910c5e0378071062d145e2b4867087cf01bc6e38d4e862f416484185eb041e4192130c20d1d51009e036806f00e23aac03185eb1d5e09e49e5937f1a8a028475482450fc50056060806f00da0094049808f1d5a098473b401381a6004c08e83168027009c00a80d3002603dc18b811b096a1fbc03686250cae21543ab83e31dc10c5e00a80f70a2e12d2013c0150902004c06983a3004e15f432b8317023620dc801831701a6005400980270cae046c41b857d090203dc410847b0c921f5c3d280010cae15f46e383a30a9620ac6f6880b24e60c5218bc0150026009c32b80d30d0a0c5c2be83a309020f9c1fd87630fba18aa1f3c0d30076034c07b8013002a009c34283170cae12041f3468580261fbc3e143e787ce4a04315451589c610ac22743e78902035441384b70a2a11140438266862f195c038806d023a3b6c2f58edd096e0ee41048316804f005400980f701a61a1401383e68f87371c42a4027823a009c3e184b48cab136c70040278fde371c013801707821f6c743865509651fbe03690090b451f6e038806d0eae1f6c2ac88551db51f6e47480f5111d1f0e6e38741198211e41dc88f50b1e1d5e03688551dd50f9e07b851707cd1a1600a84b501a6) (ReplayFast.packedGroup 6 0x2e8424489a8937f127425489be8f7f18cc3df4a5794ae12742438a4694af295c2488a44a6b326ec24289d6a6af298c537848912ed403680682cea33707648cd53558026210a9a7c225269d4d4631a8c64a69f0ff42d8534d9526076458853498a3a16aa9a3cef321e2083c8855345820a41d21c4c2a707114d063228572a6770ce41ac508789c6421a99cc30b0cb54cde00c80ff23914cd68e88fdb04a644f223fc63708fe19e28c1cfb10cf53f3e15e91831f9d243630e890c96ab138c5aa500b83b2402c43051838902460c23151118c3e44426fcc61f1bf1460e07891c68a5f460c29f44158a5e10523c1c3b308cd11fe3c1847ea667129c246896aa65b171499649598c3e2562987d30f0f41420e28e85c1210538863168e209997216c29f491da7ba24743fd47bf83b2171430f87bf084e076431982bd059e1c7c39187690fc2150c665864ca65f4084430532d8c3e076438993078f2a4a3416a82cf01e217dc9838466a637170498d4923891a248a841c58d21054cae387874298d317142e08a968993139427684c918d24aba994c4ed13c125660ec8958a64b1d2c355485b8ed2216a6cccd990c9d4c862e285c114c14c6e3248d99a48e366298cc6410b2e196a22acd8308a913e605b874d09f11efe15e87be98ef31dc6174ee9857a3ba2989c4e509c23092987c13502b54c360eb8a18a613076474cc2a704a91dd624d80f50e26471c3ba8e98900b139407a8804a60f0e8c2a147978f2e1442982c4e52199014e2768052a6072154980d2a11c85273627684ef139946fe27691be9b2b365497c52fd8b9228f297cc51d0b594bce0eb92f2983f13942708c1e95ab13942708ad4a5e7390c6e08d98a5e30764977d0211b314bae95692e792920b42972c1f30abd4b8e00e802f01fd37e60ec8df8a10f0ea484352df92e2041453552dd8e0a0a7a7e5c61f1f95361607a8d84a5b3056c0ae805501fd4b4693f805f03c14a469488bcd091e26b2949d29317be12244d9523da47a1932491c63112454b3e0cc896ca57303a408a51a7a34e48aa954c11b0a214a7e30e8928a53b1cc4823c799208d4a662c98c3aa52b06646eb5293890a127c4e75291891612944df528f895e1982944c78b0eea1452942c42f09d24a22941c0f51b0a22f2940c63517c549e639887f90cfd15e6318857924f549b6273850ea36b04d48da526581ea22f2931c19906b9496e941864ca49b10ac920458594aa161454a4d0f8c4e149468749598cd61c8c16785f312b1132621584c8a49713b451b523f8936127c5fe49cb985e129c4e5522d857a18cc16f522589ca138c63a5211a4222e2a90fc1d314b548763178b12a4330a9c1ac48f591ea2b3c581849715bd23d690c88f509462b0a90ccac9093a2b5a908c4a316e940b627284e3174533162708b5c983740b466291e900c727240318c1aa05b48648169210984713846115219982a30b42488bd0a42749a42ba4f1d89c23c72908cbfd090a315a86ad15d21aa3cfa0d5c033003e14a40d5520f962e13b457b4f1d8f4213a478e520d896a1182905d20b12fe123c562520b894a122c4c15205a40a2bec2748aeea40b13bc2768ae2a3ff47fc4c3849515c947fe253848d130547de0be815a921f187448751f192ee123c53751e9894e123425189aea3cf02ec0d38d80a397472c8ecc49509522f7a8e5c9b30922273a8e4c099012e057a8e3c6232539470e7008418a38318b46e44efb884e17e477d51bf89de2e5a8dec60b08b219627ddcfbb0cf546ee0e982cea37349a42bb4efb9df6119a8dbc135099946d60c7815aa357074c7214fcf8c663f3a610c4e509c230828d4c0151521469e3c0878a96e718b43198b72a33f18bc5ae519b8206465e92487d70bee42428c1c5f320413a0e741864ea2fb315424a89e8a2f7370447d5179891a128c5f251778b8a0052681c5c51a0545d625a8f80a22307648884f5d89da3d728b9c5970bc215d48b7c28d0bd9340e0ec8d02a2db1914298861aa2d731f42708c90a2d313cc2768c56a2a301fc09951378c2a182c89b4d678c3a359a8a7cb5f09c22d5a8a4c61d12b144de0fd857a96bb18745ae512796e21932888c71321cf4a343ca82d321ce150a882d2470c91208e2c288232025359e7e787130be6359a87ac5250b2649fa879c6c90ae941ce2e09072a1cf0e8c078846689af191426b50dd80be016c2334d038c46340a86dc33924b54366613880314b5433e2e4901325da34f25a0cb4109c22d0a866ca5909c2296a865d2b90c9543262e190c2a18f076448ac339122934be2e08d2f1c3540961509024a187404c976908ca1631da44014dd98b8a1cc245ac3a9116a37643d54f7f9efe1922857d26d1c35114607a845098e7138c2728c72a15b1e543a250a180be0f0284fc5c30e75425e3178fcea11b172431a8678a10f10ac6ac508589e63142841c1d52491420627184e515e131de27184e518ed41f624c8b5ea0f707647e550738b8628ea838c5fd0c0215c2807d00f1c01115e6c28456a0df13bc33c506d8c860c2417f44498c4216ac3dc8791251a1e7c397844905a1419e28d862f27a1419615e863d0d19418e2e085c31421416e25786cca0b314842e48e1c999315442a683bd1991414e6e082d4a0931e4c823c4ef0a1d40de3228302a0671664817c643095e1962816c487093a))) (q (ReplayFast.packedGroup 6 0x3a740908fe699db07cc61445a381aa04221b2c2b704e50d3e1a78ebb024e41021a7c11b023a3b9a004c0090c4e0ca48d286710cca4b241eb92fd06ca0d9c33a85a3272233b4260815b096a4fec35c856912ae0d3c06c88670d7533b6308814b19d94bf631383290ce2104c006520f852a090a8e9ca8503a62c0a8d6d3bd142d36d633192e91b6908d62d38234a34b002419492c90c4e19c425b8c1b0d71467e019802f25fe2cae705800c8e0f0c0c38382fe8013189c20b8009233e12d459551a1887248328cfc009082e055c63ac4b508d131368b48c4d09de31d2772caf914f64f3c643471d8e3a0b3a6b2c5c70b7118ae53c85c914ed12ee3118d64835718ac9a84009983602b420b800900ae07842958ee524fd002620b90f5015a467c459800903564b2404b854f0c2a14ac05580350282136c8d086150282136c25685050186080425d48b391664d528d0c2b9230f030c28250c9a34a19dc8d0507fa76e28c280fc13d02b605ec0774009a35a015c8cf80ad082e43d431381e10a5649fc004907f1dc93de608193d9111d3b962f581b9259212b425dc31521a908a68648063a6be39d2004d3ad0afa17942f5841300c6306c02b81e1037200bc9f092c91dca32f419681cd045200244949225069e0cb425d4ee5869e0cb40e68183045224a491284bb001300249fb901f0b924ddc1168a9292534f4453144bb89763b949e886210b3e4b04494920f160524a60f482bf0986352c643459f8712200225dc4bb27ae1bd49bb87210b4e1e4c2878c9a8977474c8c3820f1ef108a630e81031f5a223c3eb87e125761d241ad82290012172425d89290a161bd457f44bb8b86168475b901a8453040c3f0874906b6223c7d6861d0b3e24a425d850b0451167e08187e10e921f5c95d888f0b3e486437a8a1480c717ac2f2857d001a19c40aa84ad062a4e3497e931300c533ae31c8ceaa75b15f40e6849711aa2f249f6832d0bd6104c006867102aa12b418a938ca497074c9258a38a35b105c2a885eb082e467c2a780ad0a5609049648c1b095a0c548d693aca33f02b420b85270a9e467c93f4e47946628e47238a36a7ff0cd41ad519f80ae4b240f093e10b72179c8cf52a1a5421bd29fbd3ed111e4b043fc880125761d2437a9219142d4fb624b93ed0c9e2a6c58c93efa432252437a53ed8fae1f8495d874906b24fae37a82a71431467e0dc84ad062a306c86a41ab815a105c0d54bc99792290c5e58bc50b86467a411c5c3104543265209381178e43245e153e9a39a0a9c9a34357a1d2481c1ab91cca7cf0c349f2d1db23fb47e433b91fca7c7390c3e78ceaa4230d341869210a1d743ac8e88357111d4f6e32783c527b31f5c6cd8934a7af407c58a520fa41e13b42e48af4a7ab2cb459984991675409e2c38a4e9ac318b46b08cba93b7276c81353d1972630fc56f93cf845a4dda9e4c60b23714f1e32293a30c354e6e19a939aa3eb2c6468d8c42a3db1bd45605199a3fa47ec8cc91ed23ea0e1c2aa876f8b4e1dba84bcbdb182230345ff8ad109ca170c84b8c12a78b2b8428a8afaa787074c71353c1866a48649588322a62741fc98988f4a3d3188c19a82bf1a95472e8f491caa62718b408187d725760cd475b86f5048e432a90fcd59089e170c3bd8b1520731c8c796c1d30de931de19a8b9291b3193c3eb87732576223c1e288d918ee145419a8ba298ef2b5c90f86f491b313b481c8335171123569898c76918b0c0c074c0e90c3522ce4628f351e5a004c45988d5119e236427293bf866a353293dcae1160a2b4457784e524f546b68d6911f048e46629dec22d16294ede2c893b6a5fb12dc91092fca773294c9dbc589152516162c28a9aa76b16f42ef823aa767149c2de93d30a994ebe0a78670a68f4d1c1e253a385924e8a911ca65244610a453853ad862a48849d3cf3f235a085488f52fda3fa476c19a92fca68f04e497ed2fd147d247e48f9346a74b2a5c5498a17150a298c2908635057e188c982870aa4472a6c54c8a19152a0afc748c61d1d21488652b80629dcb2a142768a7a923f247c7725209a446482433b9220a7470b2c01a53a19d7e11e47b2539f8536080291ec62d24794e7633c867f0c6a0cd45e143c58c5a0f128d7d15f1e82083c8d7539b86822ca29ccc14109bd401615f8935a00a2af248fc21504123c22481c935123e13a44815393a35a086c79f51b19e8646c41079160a6b32f142c48b849ae748c401a80fb08c52eb62738d72892f125c4e5cbad13954b0633f8d3d190613b464b5211866a476a83fd21126b1125e6098c43092e327a5d6c49d09322ffa021cbcb178a2e145ca8bad00864b024edc9db20fd4e368ed91ad06ae435a9c5c335063d276e08e8f4a939b27344ed84f3139d4a466609290a713278c794c4e913b13b968a58ee51e514e1e02e80fea7070d0458e5381975613b45da537d8e521fea9bdc2cb05fd4d6e9ad914b04263ca29bccd2102bd4dde37a83351d814dc60d38158a6df189c93953639b3e040a980d3011db54d8619a8d3ca6bf1bd439187e10c96040c3178bc4a6bb110426d521d8c96040c90e535b8422086c7845273865633ca6b9cd73217548fe3319272933b267491f849f090a267a4cecb8716ea124c4ce5359a6b62e4a908d211090e4844250899ea47f266c2448b7680c7018c91f9358a6b7) (q (ReplayFast.packedGroup 6 0x30fc86792989a9b167c25d8bc90bf2487c63b8c3f1a9a4a625e4c1d3179136e625d892908921b74272921f0bf209441678bc9962a0cd46a542518e464aec335874304a20cb490c46dd96064f3c64d42518b862c549bb833504a23e4a224cbc7157e2f0c2e182bf0c6a14842e484488c5712ec5318a85142e2a4c54b84e5057e18d4290870b085229ba1abc3a3004a018c25d80dd06ae16148e9862b09da138428787990f261dcc84f8515187d18ae0e98af88b3f074c55f45859252489490f842b1dca2eaa1abca6314f610ac9d24063804a037429380631c82153493f840d039a0e8c02f93d30b7217741ab8b19188623548fa80f514010d5e2e383570b0a0cd42cf8585957e4e04950939c86af29049dc833527ed06de09a80f1036d018e293866301ba0024313806306ae179433885b923324f4c36e805b01864dc21abc5270822153a147d18b1bde440209cce2727822afa021c09d1d39009614780dd0012189c09c8025008643d47f78525076a0ef42fd81bd03c200ac0dc88b325a60d5c2c293c903c245b4256830d27251616336800d25fe4de21abcf35081e2f22021c0250272010c14780090b0a18ac911402582720a3c06e862706ae43d47f78525076a0ef42fd81bd03c2009401581b911664b4c90985c7247a0cb40068bc9095a46e47b7939297934f245e448b3882243d21abc8b306ae037465d87e10e921f5c95d902b11b30cd490c48b381ba04e4256831523f518ae25691cf1fb2094c124913b2082468a1abd3b7204d04e602180090afa164c32787d725761dcc09c83570832488c1d18f2d24f50d5e021857d0c9e1f5c95d81390f6e164c1fe8cc31e5a488a114c1cd0de907e62a784ad0a56090453b91931f7a093488941398afa08a40fc84e7027107e611480dd0afa193c3eb871b0086164c459800906ae37a497e862b0832136426e83b5077a15242f284ad026a04fc01a8db9018a07e472a822519e918ae1ab8665045203742be864f0fc21d240218593051e002431384110bca19c446c862b208212b490c90c927d219dc8e882491fb536e61a693e68c57193c3f087490a9e14ac25682410c564cd433b835914ef29dc12382531f6529de7cc8249220d236632787d524721f5c38d92bb14ee073419a86f511b248f253bc54f0c2a136c09a8149095a43ac19a8a39057e2366507901b1b7118ae89c8fd704a647321abc22901ba15f432787e10e92164c021828f0012236420c83a30bca18ac2568357031e13d21abd0eb14ee0cb433b835694ef193c1c487e08c57193c3ea92390fae1dcc9a38df314ee18ac9b04df38a2a13b452d4a39866a0c8246cc043201d208e33b9138845303742be859300860024114882308320e8c1da83bd0a92179446c84e71c8d23662be864f0fba1d8c3eb871b0fbe22cc6f492fd09ba236401a84ad147204d409f8df3018a07e40e98aaf202e0fea411c0dd008615f42c98e4709ce17944114e47a7b60f149a381d31269208e2c980dd008615f441181cd212e3de2411c0dd0086164c1fe857d0c9e1f7c2568e47104628e651c8a3523da4122723d3db1ef219dc89e482383a62af45578823157537ce72381d3157a2ac455b8df31539391e9e68a1a91b34aec256913d126a401416742298afa193c3eb87732576164c11483fd08320e8c7238e7527b63de416786770bf2236273ad24b03a64d1a723cab10a2a2ad26dac675001a36d42d44229845239d40e98e46a3db28cc2728a388087149c0218e41082249fa021c04300c7179466c404381ba15f432787e10e921f5c3b992bb0b26149c004840d20fe018c8fe80430746153c2f281cd0b7247b49e9805b02b2063c9f5835c8087010c9e293f301e205640c784f514ca145453e40638b2603742be80092412179420683fd0c9e1f843a485270b7210442a781cd27a6016c0ac818f27fe018a904d07f23fb17948ccc40d0a4e16e4208854f0bf61b740618cbca0ff198c6d3485d817a0ae2147d07f01ba002414782b904ea4b0420c92610bd6217497a9198851f0a3c8fe864d0c9e18bc2c88c0ca3fb0a3c2f592c107fa1f5c95d87b723fa073437a8cc396262c5c50c8521045a330a147c28f054232ec3f08749034147f62088550a12f12b418a91fc851f0a3c83fd0f51fde164c1da83bd03c206e42f492129793135c18684ad23f50a3e96080dd051e2edc9ac8b9509ca2f22147c0dd10ba0a3c4138cbb0fae4aec2f5902b0a0a425a815d07f1e5a40aa84bc4ad241116162c28591212d4c4e0e991eca5fb05049ae52f5851608fa8ccc4ad062a4662378c6710de20572968c50509b94b0606e85270572469614582910b713fce2938fef0bba34dc2dc459f8b3e4b02720c5270a9a4ecc02f927e9ba3164c6e848ad854e088a413c0c30571037619483550012189c33886630cca390412282b706ca4c7c13781df03ba00346bc8243115a3c9492e83fd24ee17fc9b282750d7a32f433a84350da2140c21188272776037499f4e418c4e0ca433886650cc63fcc0d2808b09f6390433a80b5201e003205ad2f5016a09243394e418cca198c15a93151c8200327f9c627065219c430785631fe6153a820c1bb04813fce194815d02c2467c3d341bd8c2e06f49684fe7830632f22fdc02f0bf5158e2b1815d02c202648cf80e1276201740068e9d872600d21a7c34f1fe6) (ReplayFast.packedGroup 6 0x3fa680e849d22093ec602e84609f530d04161831e836f14b40db4f638bba06525e2d1d70ab24552592cbc506822c9279ac29704853aa631e81f320353956917832f27bd381e7d88e069c9f393c8b8855522fd393e2ac85572429376e934801f24b9360e0e981d51615358e6b18aa903a6289a6b1c1d703aa280a6adcddb0189348e1078fa880e3348c09680709a473bf40918ea885e3081410082f1038533ee78083e92269042606c810893bf0ca40ae41c7838e08ea49ccf6309863d7a48ec4910c62164432492bd237523fe01c808091db0ff426c432185860c821bcc2f905de0de2471c7530d69237e4c3898309de264246dc5250b2a1532149c1c1052607fa1c6c38d0229233e14d82048a5f233c2f7852e919f465c32548c989d233ea44bc1fb03c121f6246891c90f318bc2e486789077356c33e48378cca4a6a410c6632535203e29685728ffb1dc43fe4741864e348a1fac63927c50f9e31c8d63255d0f4e0bc89de870b00ec06b80cd0276395404043638842393a0e4c41b070e0f3a0d8c0d702ca04ea08ec23f047607242db40cf86c619c205fc5270b7101ce8ba874280e30484827406fa7e6360c41d40238c620fd2009c013096a233c46f8740802f18dc6b193dc8027005c05f8505119e01cc038806f1e6a008c30e862d019e32ec3ea9239002613bc9ee8939242e46048458fe923260a1423a83e701aa05cc08e810703620e12009c0231e6a033c3168017017e141443c801311da3354471882100db03d41fa4013802601cc038806f00da485c8c0908b1ee240c41e28e2107ce108c1e980d502e604743ad926f0211033e8838023919e3cd401188c909de123c06740239e6a005c05f85051192233c039806f09de1d0449c908b1fd2047441b40179e6a008c00b80ff119e236c4768741101e21e447f862d01e243ac1fa480f91b623b405f8505101e02fc28289390e82233c038806f10fa20dc24791812116048487481a706e2083c8e6487d80e601bc83b91f908e247ba407c80f0c6e47d4467480f927218dc3a088cf00de225c43e848d09c2422c4078121224d236e46780bf0a0a10e426d91d30e8247c449c88db112e1234037908b028a47f440748db919e47ec46d51fd824243a246dc74111b547ee31b91f5891a03c41fa51f18e8203c443c88ff220e0afc8e051d391be233a883d107119d47467d893fea39f138428751a3866a38828ccc3fd0b6d464e038806f23020b6c84551758e36433a894c31106e9232600988c8a20f1234875c4a71041433e15f832092070b0c16f43e78ab60f9a476c8cf120613bc27688ec91bf004c46484ef11bd43262728499224d427e76d937d24f9425e08e811b1dd541d615f868ca0574aec15f8efb0d19409e784855b1e75406e161832f05bd233e00988cea02f0adc2f6500f8c8a391c30b830689e313c42a74fbd82363ef2804c0ad083140162e093489fb7170497c4ea78b663a9a70dc5c11c35152e0c5854a874b03241d24f598c463d627ecd27700193f5e03393429cb3059472c4405883a10123dac0910f693ef60b385a29a8702446a14e5d9cba4fca6ecc61f1bb1215e28788570cf93ece15880c49b0b202c15f8d849f3338a43384c6b98d6192a7c9d2e727fd3e2e8118f3f023a41d2699cd331c253e0627692ae9ef316e4369857a9edf025c04e84189eab026404e84de9dcb0afc19a871c9d3b14a41db927e9d37043c0774e7796fe17245c040c1817a0302414c8290946129c40e4829905212a44684e75a62a003272ad3230d4506ae31681aa8adb15b430d4e478c8a15da411d129104644f271ac439087a32f20cbc52b03ba153206ecea304850026004832b01ba0c54313808b032d37ce0bc8cbc9bdf05840ae80e11a4136e613882730566090a6d8d2891ced353619a8e9b0de9009611682548013009424080092396236c6a683b9083211a4230809d1f0203f430a923119ce49fc0dd85e50b7135968f88a849a9b306c0124d1b9eaa3b7c7c58e9498ef10e426f814d08cd2f261168f2d125338d42d640b58cea02d427d46dd857e28e22cfc3cb18d9161611281350645112619a835783a64fba128c24706b107e61dc90f4836f17742dc4025804a00240db83b922ea10620dec2470f9106de29380250772339c93f85e50b724f4c07e8c74827308943e44063844a3592012c0250976018c09c8caf16322a6c6218c9f0b8613946d84139804a018c06e84bb0012189c09c81f921ea3fbc29283a3077a0ed40e681bd03c224a40dc81b70b0a36e433293c922da12b490841b7950a290450b8335057e07a42728d1b036e1c720fcc139004a018c06e800903f209442a88419039a0ff4224425189760e8c1ab91d30b3e09442728bc90bf2487a1abc3a3097624a42c284491b720ff436e84e5243e109c26f84d9027e14120fcd3b906ad04e6012806301ba00242be8593027210641fe85eb06ae11240e681f8889312ec49484490dba13943158b11277e2c52315c33527dd0d5e5208a1715262a5c19a86350a42172433d87f90ff6200495d879d0e921bd4804855e8273164c012806301ba00241d1854906ae18ac63b83fd0272474c6a684e504a3074c56f4139897624a46dc86dd09ca094490f84270bf2137c1678135277a04e26dccbc7157e2ed42e186f509ca49aa63bcdb923a6353433484e518ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa400c80fe804300840169268821b13847b940bd813a026c2df408d8c1a185c2b8402b857e3e4a010c10d0002023494d82190436008432181ef017a006404d802b013215f432d832b05720784103909321fe0bac18d910c804300840f7830a840f02f400c802b0572078409b4021804202ec05e8d5b013a00a404c857d1bce196c6ea82610232141c2f1821322be41548ad909b22b2458c2aa8ec283df15f481f8d96826f084c10d821921dd02360468b61021a04dc4aa8219043607ba046c13712aa04341098065017a02ec010809d012e023404d80991186081c6ad88b11aea0d2c1979147213a3e848b3905722ca08cc11880c7007205b406c841b1bc5081e461813712aa043410d821300ca02f404e8097011a026c01582070ed60ae4432822d228646448c78fab231a08041f5841b070e031c19983310aa64d9a3b5c0010ed5081e09b8955021a086c1098001040e1dae04b8019013600ac6b89256840f02f404d82b910ca08b48a182eb231507be43285c3004a1c4494686f5113504de04d92bd127e160c0db894a821b043409b81ef040e15f405d903f0c8619640d3809700520064015809902b208743d380ff08be15423a6c5591ecd08761958d80840f252c2c488dc83df043400c802b1fde07840868fef039a04dc2be85251c8e081c15081eb03de226c10e82db9b361bea0f7cb610afa149472386450c4e02f4016865b05d62cac0f74207812e026c7f787e91af504de086857d026e4ea46cb80bd017600841a58d5b1ce61904458830d118624e44af41379b2e04349d492bd017a081c3a681370bc60b6c7af474d8afa4ce2103c30d040d1b7e95d8e42840f02f405d834b0056081c45888c312960cbc5e244dd90ba137473d82471d011376124824d1de10b6e05e810d257a178c015820725fe156416d43d18c1a1b7a130c09d0132182c26f410da752098408680bd017615f41e8894b12a240fc1a888bf066a02f400c802b0402079c785820d1de90f46130810d09ba15f42ac8583017a02ec015893f128240fc1a888bb066a08047854261821a137405d8029003200ac16d8559115620c408c81e707a2041413044bf86824b1a16dc0bd0056081c05d809b01323c14762835305b50f462ac88fc85b70c6c78541378c1202f4015820701760d4c09b82dd05b622ba16ec09d013616f216dc94512b615641a08f0a826f35d405e802b040e026c2ce85e3026e0b6c16e855911560d044a842dd9e0a169c78c42db9e3e169c7a84137817a00ac103809d1e923ae47888e4f05b622aa086c1731d9e04dc086832d09ba02f405d857d06a60b7481f835085bb027404c895f12362404238847b08f23dac76a84bf10ae24ca0b9cf211bd104de05d8505026e02ec0148112826f154c26e809d005a006404c8ea51d7a3ae4261842102e20e1c200876b0eda1d7437183d507a2392c23683e31d1a3aec75a845f0781043626e809b01323c6c4888d751d9a3c840868ea506363ab2086c57d122235d4766809b0132043476a831b1e4d043604e809b0132043409b8ed0821b154c04b8099021a0b7418d8e78821b1ebc3ad874d24de11e421081730136026476384c3021a0d0427e42dd8aa61ebc3ae842102e601ac046809905023b0c9b480cb1d92377c16e4ecd8aa6027404c8f491d9a3c847598ec31e993c8605d85049d870e1c20d84c321561eba488c57d207e244479080190056079c04d8099066a22ec761886e9e43006401581e7013602644a088a11d87075c7614911803200ac0f3809b012e3bd405e821712223caa78dc89b127e006404d802b0132079c0eb8ef51d873b0c18d8eee9cff075c77a493986723cda42ece7f1dde094c78d44dd8afa4bec42e8f3b09ba24e47aa8ecf8176141a49cc0bd0176182c30a857725ee0264767809b1e420c6c7a344dd81323b3c04e84dc90bb025c00c809b005615f449c903f03ce3be401b885d042e3cba49cc0bd005607fc787801925f1137626e893912354bfe7b385571e1d4bee05e80190056080478792f9841a079c77c4f5fa57a026c790809d1ebe3d9c2d389551d1e2512658ccb105a513c61dc84f0a5e71704979422f84e208bc1395105a20a386a973c58b1fd14b9633491078b1a441a960c3b30812106295ec09b013a0e3a6bbc3bf1aed4a8629581dd19cd460e19a918327fd034e6aa80d30b7149ee313927aa12342442fb854086870d0c2b94da58bd6369294cc6250c52306a7f8cff10d45355e3198d571c854a2657e81d5141d49f60eb81d314fd49ee13281e2a4971504911c5f7059d1e1698b8784a43f189c3148c2703ae2b5a893c5c5224d485697d853ca4274dfc47c50af8b8242ba908c6250c5223d4313935703b2353e61a8d4f192147f624e91fca4132fdc6a78bd2a3fb128c61351fb8c4e18a43f551f5931e07644f951f1894227428e9c9f901ea2c428cdc5e10bd9465e4e6938913d9464e15f822d064946060eb9362a2ff18f49725175919e1fbc2f651718c52495a1e6c2bf0799454e31488c585fe0c0c0c388c50225449e0ec852ea20f075c29750eb877211826aec3410c66161c4818d5d0205240e0f98902928f43ac4a38f00a1d743ac107820b222943ae87d821522a543a6336826b1b6942ee0dc8360a11718b42e2919aa0ef10e4674504f8c52288a818c4ed2175407659583930019) (q (ReplayFast.packedGroup 6 0x76c4b681350656145c282816302761b8440486888b4b002c31b84ef06560cd433e87f910021c6c3a487c9255a26620e3c1890a09002e277862306520cac839800b038e2e3424184e50f95071e194800b057e0cac51d90730c6e13bc31181c70b4a19e43fc871b0e62464c27081351afa2e922d2c329065641cc31b84ef1bc62e9421784e10e76493c3c685a52451071e194832b001628ec11690730c6e13bc1fe90c3177216bc2e381c70c16185421c8b7d0d9215c47428ba5091615f46628bbc8b5f19e497685ae838f32dc19482bf065628ec337866d16fa1b240f181d3123a2ef43209173134a49740e3807f1ddd002e194832b20e6002c1168329065628c415f81d70b9b163c977400b9bbe139427086f70f7a1bdc31b83fd03b20afc3cf87110e661ee412b825523263f6c04f85cd019610641d1900b0f9209ec0b780d700151e7e28e862306521e543cf8861084e0e8c87384191712053c26f47bd83b2147431b84ef0b62385c3dc87bd0b8e1e5438a8dd50f351bde28e86370c460ca4195883d107e28dc51982bf0872378c1fe85b10f721ef43cf90e70e7210c40ed81d1164e10cc18f868902de1bda6f1c4391902378626f81850a09377e31b84ef0c460ca419587310e5e1fe41ed8679208e171c2458a31045a188c0ec907b1bab406412a4dd395d62af46e1c33527b936de6098bff091a2fa23fbc1f70b7904a609487f6870b049c1c248cf857e40322b3c567119d24ce20f89328f0b017476b83c08e0b027c124828e8a1b1c1493444ab8b323a8a028c25900a10f3e210850d08da0f3c3c284aa9b530cbc1a08b849a4f1074693469f80b61a7a6b7c5ad1ade0c7a6cec327209d366e2c68c068f2f13b43cb4d61989a327a0d4c0330476090414b81a890b3075c6b082d48d27216421186929b03075c15f938e9af71664683805f0e111e9e3d391892282082c7bd47a78f4e3c6410c90fc9aeb43e41098efe9ae3177c0624d678776119a6b0cdc10a8124e649c8fbf1f36091c7da4c71989213bc6384501830a14026adcf8b1ab63f840958eb09ab7049408f8e949aa3182c30c83009a834e7c2dc4d3b856e0dca691cf711eea19dc7a54d1f8b8e02fa670d1ab15ad337693591aa9847171c80b4bc585c211bc9574b6f86820b0c08284951ac12c961168fa8945f0ce490c495f896a118a4adc40d0b79255601a92310f0525469128c231859252e05583bb0831251e14e8d3a928b494c15c4941a4a64fe249fc32906ed24e649c9195049a445249cc25304924422499c3811a3d249e2468499170d246e0e1820080a301449e949119a0a0a7c1ce85b68a9f149c2a743af87220eba47bc16b1a8115b614b88f68ad715ac2b6490b859244dc8b64901819a04b40404235850608d247bc5b3048523461cd84668adf15bc14f40e981ce03a2466ccdf219d22fe90c8949237522c619a8bbc91572c941978b6e91372dac1978bbe911b0cd41a08b2290e70cd4592485f90be286c1a08a4290bf0cd41978a2e90bb48cc5b5485986fe3372138c08b04e20adc43947b18bd637fa138c2710c4a0adc18a889a8edf10943b346f78dc204ea138c85d0bd617a430085fd0dee154c2b8862724d21b24019801f03ce36bc138825b083109c66e1866f04e2368414184131b6e0e043b746f78bd621642f486270c4a0acc37b8d51040236fc6e18033053e36cc2aa88b08def21742f588590bd20acc15b88ab27f2096442f829f111a39344328e711bc237fc72b82d706fe108c3d8855b0ded22363138625111a22c6605858d180122ae6df82131b3921762f582b7082e22ac12c885d1b7d22be056815c913717ac10c8e30911b22342ab85591cb522366f285551ba5217631282191b512166446885910ba393472283eb0116338242ec85925a6189431484ad11362172455c6270cde18a4138885f2141226e31286291836394c1f58cf090bb33dc72b83e91cd12166045888d10b25064670485990b20fcc15b885c90b32234300866f056639348fd88590bd2104400e805f0b6e090c138488d8c4a0adc18a888d07e238c2446c2b7011621ce312831519b52196312830d1c61217e019801f1ae121763128629062a12dc714485980b247ea407c5dd101d004600883ce906320c4891916104163d0a418c831042608347794831a1e208647844829905220c474082111cf920c6109821b1f3920a67df8d231d151fa69ad91b08f5f022c09b47a7841a084c781476b8a0605cc0624231846219643b584ae8b7f0db4283c17f034d04de4a385bf026e141c4a385bf026e3bc23b6cb4b065e2e523b5c50509fe061483b45bf928e085c10c820d1e0d141e1088eec86974694198c5df0bd908c630584ff0a0a061467441efa7e62b2207fc637250100a60ec93ce8047026c2e085c510be06dc42c40218462025c04c8159004600a400c80ff0042098444640218042162c4394023804608c404b809906620d2c46681ef02b10d2e27088d08663008c1188021005200642c5821d01fe07bc130892709c2242a10ec09701320562011c02110520cc413082310042025c04c8159043a03c41a5802311ed0d2e2c588450b8a359a198c231012e00a400c809901fe0562130c3b91edd08c605d81a706522d8404e809700524cdc8e492c3270a003473a80b4806f025c04d8036840f381c42a41ef9b1a) (ReplayFast.packedGroup 6 0x48ec76d4e8183aa4c3273ec18702f60dd44134e7ba4e2042273cc09304ee4da2738d1cb17fa123c4dd4e6d962a4db40e44e5ba396275c5f384a518ad393e30686170ae5329605691c298d331a454685c31949392e0eb8e39a112160c8bd4e3783ae18dc6a64e31881a0652710c5830a81385e09a80729c0f08941914de98c3e42ba6f3c32f255635f26f2c4a522a1363e80193f28d0f18bc2c3864a89d70cd46ef435b81a2018a0f8c4ed234501ce039835a833f0cbc16192331b1e357c3eb87e1023605ac06a8fbd0e361d249a5922f06420d64376809304ee1a1c06881f109d6067a6f1ce97024a3f8a6efc35b16a32d440814d9384023554146826c868b0c9c1a28d929bab16342c88b7c8d0b354414c86848fd7017c2a487ea9ba73cc44424d9581de10526c9ccb904d935f619783209ab3075c5c64d53a47234f269dcff5212e4112698c2bf198f075c55e4cc5984e170461547cb971e17245c845b58f9632ea219c32f058610cc42a42858b6a186a140c2850502451244dc1cd16b52236446889a88fb10bc279847c97d70d049ee4b7186824aba5a9c6330c5a2d4a430cc4d1915144e31a8512890b121443045af833216ba1c2c16507092c9e31b906e804b170c0124b178b1a460252cc61514b12c5620d90a2931b18044c640b5a63e02d2584c66311ad23fe06388fe86330adc18c436388da0d8a34bc1810d2d2c0671c8af78cca0034331927695d71714888470b8c421c2a56ec5c11b292af62e092ee955718849354a59887e4f222b1c66d0ac528562e192f084af171412b4365864e0d92468c2c922d9219e1c888d08a032f745fa84ef17d5135626a8500821305b408441238246219a342c60b0d0905de0bb86771b25263630486170c1e4b724adc0fd01f61052102c299040916be9ff8b510b5d215e2778856923b0cbc42042d996020b6455e898d0332247458b490387723a7493f86150a56119c65b8f7c912b18f448148938b3240fa423d4190ae912fe27784be85b32c0416c8aeb09de2c5a16cc2d915d5005e082801685b3256c16c832d108e2c0458b863710ad0b661948b0105b20dd44498309155629644c6489392b60b643a08a15108e2c5431891490b8a002458442d98652224c44a81a505b24a2c1b942d9931a063c4ad884716020b6458a8309155629660828017162d0b665b882d894a306ec79a49bf856e50541b249998c823a3c7398e6d0536206a4adcb01091e263248ecabd160247446e948e38652413a00bc3410586005a430c4e52091211e1948b0109ca138456e904f15ed21160cc849b20d5210e0fd81ca90830b0c6c5483d8c6e3f4a417cdef04e5202630e8d52900b12549a247cb96a24ffa3dec3271a751a2e00a83a31fca1f5c81587d48a7f17042e28a3e8a2714842e4855e825f12444df407ba5224a4c5e889c10926305203bc45f0f09018e049868a8017291c0058a1d140e0af4078896727e61c643928d8b06822952005c077001628c42cc8597149a293c194807a801701dc52a800b140e04bc2cc8597149a293c0eb85c10c6a4ddc52880631a9904be50380f10afa16642cb8a4d149e075c82988fa80ef29545038967207e28c40788a4b00ab0664015400b8a32190c50380f1108a210c00586cd0cb24acc2be85991462259c9c28a4d03ae216416a83a30e3e1c8495d87690ee21e4c3cd853f14a219a4299853500ee037c01a8a5500aa38445248a4b0332499a03bc743149e185c28c807106b60cb41838a5503d618d42af86770a26292a005c481140e03c403b8657001629342a883a308be29149f987210ef2114c2148a46801704bc503861501e2075c16a871f0ed2002c52785830f362944118913f14aa334452584ed1491002e50385370a5a294452a800b149504be307929a80f7281c31280f103ae160c16a871f0ed21e6c6798a5080ef281c4b393850902185c30786150c86189432d882f0b2e293418081d70202037ca108ef3224201dc03d81d70afa14640788841108a210c42c82d507461c7c39087690db61e6c0978a5102d614cc29a8035053e015488d8f91083210842f585b50f66442c13b910086030c04181829912351e7e860905502423c223bac621198d1c4631986f78c3a34c2370c6fb04411a4e16192d48d133eb4284850b1c6d011602283ad11c6028a19ec6230e5e19ac3b48723067917362e281d90f4a4aec19ed2230a7d0b364ad861519d1002e19e82cd00160cd415f832b12d606640eb871c8b4b0cd494f8cbb1c421f8428585a48b5f129c65d45a58e924ffa219c3e70ff2200495d871b0e924fcc9ff868714710cf6166800b067910c63118804867b170419482bf067a07642e68b768757367c65d433d86520cac51a42cd80160ca41668b9a867713943118774859b002c15f8335059a08b418f871b0e864ab44e842cd865629aa119c0f514b9002e19584ef0c6e002c11985c10b860cd433e88010e924a92119c00b0c6e13bc31185a50a3a08cc24184e5085235641d487310e5e4b1c6eb924f198e1dfc3fc87690f220cf419d819b218a0b3433c879b161e01ac34942338b4a002c28e863709de188c19582bf066a19f4963883b0ff21fec40084e1084e10c421987a50e361d243e4882d14724ab41168233026a16bc52c884709b614140b1813b0dc2291434481db075621822d7c32b21ce))) (q (ReplayFast.packedGroup 6 0x472c1e2408d896637542be8b4d0c32393c04682f505ce1b246cd8db79bc213fa6cdcd23190215d419a91dc969b12cc3228647096a18a432380210afa0c548e58e2b129214342b849498c2a256c23144d7896618a43238021062a12d48e589491c5615d497e843911222d3426b49498c8e0c5425a91cb23f115d66cd8d2289672cec25985c71a4648f419a8dd4896737543238c1b1a4612cc27391a2896715f43238315183612cc7148e2b0aea07f4691864527ca0bd42868647062a348c8fc93e50afa15c430a89491b3716442da45758c8a15d26afce4f0a19348e2c88d9a981f418c16c48239a4608644114c0b8c52118c5a6938507ae3ed25a6cfb108c52cee32385910b1a4822569c97f0b16262243ec62d09c221f24a4cf2309b51efe4d7858b13a1121e2438981092a2b4a243c4870942260a326c18b0189132624a8487138512fe37a89490341125e0fd8e46879b073406d4207840e07bc602861f1676304c1a0863906522ff41e6862919e6303c2e0905d209e2fca1e6cc05159e2f6427283cd14a63f4c22ac5c51b590f3615b8c130682383c7d28225039a0f32190c4e3085611549f9420783de2ff46098b8316763014567820717b20c842e085c5181e294c219c66322e10c86567861f068218e482e832117e6379c2858fc726060a840e68fa51fa5081e30f834109ca0c842e085c5181e294c19580ad040e2fcc2068f6318163dd4213842908663342103c4c909da04d476e8206864318e425f8be683df07bc24b83211b6e2d34326848d17c20ca43148cf322f214742e08341094e18b430e897f0f7e41744b38d9d136119367458bf686430ca43268cbb0faa48e470f83411abe3a2c7c08321068232ec3eb871b158e0eac81487c9039a0c3c5244e1fa09e2ccc3168b31204a21f6276925a8c9b0ca43148cf30c3a301c59e8bff182218cc2e0851d0c9a1f5c349842715a240a47e78a5509c236745fa449790fa125c70f9209162e23d270fc87d092e357c65d87d524723a2c5f58d8b962e2b126afccbb0faa2f7e91c8bf717d62f8224bcc07092e2b440eb8fa290fb07bc59e8b35165a4f545998cbb09ca1f5c43e832d1bb228743a0818f0c5a2ccc59690c909de2cba43ecd8b16790c3e112831883df2c6c1878f5310fa396c0f745b58a0213b42798bde83df0b0c91985b51c3e357c3eb811b0b5e4aec0f74f53970a26f47a9849517d13d4e16186331abe3d4c08d8dc915a121f65bd887d16ed3a2e58b8ac89c3f0b0c91988e91d1616d46af87d70fc2109438d87491f5228e40d0827720a510ce27384329b530cac457406d894201b2187cb35069a2c6c59e8da90c520c3c70f9257200936a63168a9f165a36a403689929b172ccc43e8b2e87cf0414161834107ce362a190c34124724e5c19092ae87cf1c9c1f3871b0643139c82b8320a0bb13b482e4de7840e379c2739057826a145a680cd0117ed414e06887b49e870a4c8794cd5815a33526d4cf4316592c6e8298da91635414e197833516793df67be8194a08b187c6b645759c9e14342ba468b8a3618bc30e868aa077161c6005025966613845985005953e287480281d91b3d40663d187591fb5401659d8993246e2cba6b3c22d0fe903be0778d670069335666a8463087a37ca092c071200a42f4092903aa01b074c0ea8acaa00b01c476c5003857e28526f9cdf302bd3fd67218dbd039a3f8e0788fe19f2e40947d24d999b320b627e9cfd3159d036e19580da9fa707645294fbf830647da76acdc11c413af60ea8803054e1eb43808ed48027004c75e482b802620aa21fc013087d36560098d9492b7004c4ad49038026240a3fbc0130fed105600984149ae3004c6b849478026251a4aac01312a93ed600993c69967004c659476b80261daa7d9c0131f650f4e00983d28087004c0214d73802635ca7d5c013274533260098cc889af004c26b4d198026346219fc013067d1fce00987f28d07004c3414fa180264a2a062c013018900d600980349f3b004c918480b99fa202a7c9c4af25653e2e15f88bf14993df6364857a9ef30d6411282a11c1d3dd628d90650e3242227b5c79510053d9e8448dc110053d7e19580ad2012057c1fe91b69ea314b47bc4f49865220827a3c32f06ad3b1e763879a9e87121c5974ec79d8e1eb2798c1cd063139c630d81f7802607da72dce711cb5347e1128d1e9e5712d466a4f27887233426f9cdf302c13c861d984609e3f004c0568fa505663e5c1e9815e9e3707ec9a040e981d2044a788c37f07591f9607887e48e1710a43854f07a7ea0b82128c32f04a248ba782c32b04d502be05780809e07117c9c34ef1a236156c8924eefa16618546684ce399c632842c78c0a99c716242c18c048f830ee43e04aab95560b442fc8ce287ef146c2c783f69dab160c91347cf8f9e0b8a295c52b03721532475c8eb20093b461168c8e9d9f49f49444ecda40a3ab45784ec98c52306c7344d0d9a1a2caa763c71500493b16686800c9d87091c7c84b538c622d4a75ed23108cd0ec62268049076110fe332861b088210fc01a4d958c2a365275ccd7904dd0fde3b487630ee215041fb820b0ac13ad69d08f769d6314d411c85b89057026c41547d381221f4a710c51b03ae3882756cb0509e62b92752d08519253a5e27684e917d13a569368cd09d1b367c3244e8ba466) (q (ReplayFast.packedGroup 6 0x2d842ba474d8aae1d322dad0f11f3e09348a245018b6a140474b8bfe91d723ac3cd4c5798be31f42798ca893af315c252848b13ad315e4f5849318ad3a460ea8ec69d1313fc7174e838df6088a6e4ceeb1d123b9a675c62f0c622e725aec14100692896318848d16b9287e50f84e51449332e0ea82a71d8d307e83e8b4496d3192ca018fc6955b221428a80f11e452a8e9648f08953b147469790050f35296629085c922fd112e2258c26806f00dc0624a299e7e307c2718c6e943728242728a0e9407147490a41b3a39606ca4bdc7b70b82147469790052491129e25391d8836706cc16c81b312f6378432787d72576191c844800916d125ee4bd8de10c6619243ea87250fae4aec0d982d91bc20cbc52c497b8366191c4bd8009177525ee0d98de10c6619243eb92bb05b220160eb8e42836720140d986471bc225ec004899692f72a8c4bd41b3955a20146f08ccb1436193c3eb92bb0366170c5018a9d12060ee415f85931df63a4451441b39436378448781b3153a2a8655084e5154d2a7632787e10e921f7437f8a9d054e13d40e98223024e3a0a54ed01f143d06ce6f08ccb1436193c3f087490366280c27a8199154d06ce32787d725761bd432787d50fae07340e98fef14522874317852100fe3f3c51083a3079606ca50dca9d1436378432787d725763cb2665cccb0c9e1f5c3ee87e10f4a4aec37f87491ac61e6c5138aa9054e13d416a81270445332e54e8aa316452ab61818de1100a193c3eb87b7155a2a8c6e44aad9bc22aa4556862d202532ce8028e1a954714742e081d7199529663198e432196082491640b9896a02e2497c0fd01f632ca402c647001220148148de10c6619243ea8725125e3f4c573492f900a40a46f086330c921f5439287d725760af449791bb25be33ac547492f8c6619243eb92bb0fc21d247fa4805a052378431986490faa1c943eb871b20a62014812892e900b170455140b98c8e0c4c4028a59197e38f408b80b8a0a718cc324903b8fae1e940eb879a925f247449750299bc218cc32487d70f4a4aec814903b147646ac55c503b8f3640ae0eb81d5140940a66f086330c921f54392902917362ae44d28105057a223417050299bc2409632487d70f6e404a811c22d0b923f6a80fc0f51b9d33266648b04a027170498d851d220a40160e683a31ee92a8e3db871b1bc24c6c28e9105039a0e8c7ba8aa294b320149d58e3d02f629627f4c42708c13f4e48e89889e3f04549d580e7203d3ae61cd846099c7188c83a478386563c7a115c22b19c511f631b847c8a5319b475c405b8a52016a027c43b0f05013600d866d0cca01340278df29f9f188c8154bc58c6e2f127e3c61f0e2536062c68d808f2f13843cb49998b2a2662382c2a10e093ec6705929a9f031714984490384c2240a497c92f12c13dd606d934f201122d67f485f1116901860558060888f187428e8d2f088e1a327afcc9d09ca3102639cc3709ca324a5afcb4509ca2d7a610ca7f09ca29725aacd4116aa08b46394b55845a30825a0cb4109ca2d527a9c2471fb53cfe60f8c2698433084615484186822102791c3a31ebd3c6e08f82e29cd72bfc2728ada967f39ac24c848d167d3b764fa8997067226921bccf5d06f122ae138867090e721cc4554aa385b22acc505892f15453a965d784e5171939ae4ca84a1168531c663884ed1cd53a2e31392529ce72edc2728b9482ef10940bb4a2b9ce6289c2e08a2a9ce7170c2e28b688a7f14fc8398bba9c9f170c6534e1fa64229742e18c329bcf2ce42e18a1c9bc3191c0048591011a07ba6eac52b03c1372659185af96be2dac2d789969b7b18b433d4d9b854250120f7c64703dd356e31982bd01ea12846e4411b9b7a33ac08d8f329aa30ee42a84d41a60a43342718a7280b70ed493f405780ae016c0b040e9818603a21dfc5251ce60e448dc43b7876e0efa476d01309ce23b21dfc525077e135a181c6470011043e08783029a472d340064cc9866a2ada605cd551a812cee659927e95a708049cf916e83fb19142f081fd0ae5296679f9023024e435a4a2d35325a61542411c551076a33223dfc4e9193115d680b89470f790236323800901190eae65d87e10e921f5c38d8335075606f40d044c9899247c460b408d811a08aa1b6c58d06d90f166a8891a86f33a94637436d8b0e328a1a7c1a506e908ae2c685912075072e08e85ba811b072c0468647270a3784061834904562cec25b86b9069e078c0d2893f128a33c410c8dba869f0d246cd422b811a37841a4857d0c8a302c0e5802112b6069449f88e3258a17a400692770ae1072e0468de1039605fc11541cb811a37841a48dd503c6072c59d8d2319761f5c95d8647096e022c35c857d1046171c2f483c50aea1efc1a7817b02f2356c26d836d24890d3e1a780e506f2296426d47bf8f7e2b4c277927d0de93786010857d1f42466c0624dd583962cec0468d23004215f480b85c70bc248f4062832d1b3706943a0422b830a08aa605c1b70bba203c80b86d28397191c63a808d0c8e00842be83bb0766104420b8fab1ec626fc0f181cb1f3a257a0e5c531039526fe19389be839707ec78d808503952d3649280b489af18a47ce8fb4896714b42ee90b285eb0a842f6408d811a185c30c84b30c8e008418a84b5241a0ecc605408d811a348c2e384d709ce) (ReplayFast.packedGroup 6 0x378432542598a5a16e412c81e2898f1f5c3ea86952472131a2b2c56507b90046998931708f2108400882668f130de43c44ee1854e404a759c21704363bd26f1d0df07d63b824edc9db023f378c095811f1d6509b614987ef04d94196032806b1e75018607e8060a06f28ec9518a7ea05b47d44bb48c58c16231280cd1590842457a804c08d111d3efe034827e9f4317ac707427f835e09fc031482f865620ba6b6c32b22e2413c6b64f9988224b420e2c1c505a935de30a8d771f393b1e27692a7110938ee3328f5a9c5b10347204e2b8cc6494a714c5c91609225e32290f50b263fbc1df805f112d2b0e126918e931b18843118ac2925f2634930927e8a8f151c4974e25a33e4b626f5c3b5077a3eaa309c6450c25371e40093dc9b3b0e8c7084d97a48638d261fcc3f09ca326a407c645036e1b4c4074d8f865620da6c4c43911a22d4a6b9c1d71f9535b627f86ba87ef0f2c6e383f70eed35ae0eb82d89a9307540eb8a1a99b7075c0ea8a0c878b190c31283c505f92e260ea81d712c12dce2718c82869f327c2728c4286930ca41a4834e918b185430c88c496c3102c8044b539cea35cc1dd80fd08d1257e58184e515bd24ae5c984e5176922a62e281d91ea1220636494190831167e2cf8cac90cb10e42824061877601823b5d0b319d233442ef813f0ed520d644484e111011eee30f88a88e832a1c2728a648c2740dc06f8706880b40b420245e3960a1394570458b972213945d94495a0ca3d8a189c6631ad90c360e680f10f0502a6309860524ad006e054801a8033006401683c11edd07be06185e2817b0c34195815b0366198c323853703de162c05e88650ce102f6056832b0cc617942f5859b017a3e948b88d710f861252186c53703de162c186808b0c8e056c1898537036617942f58ec70526078c48f430d82b60d343238537061a078c8ef912303aa217a14ac0ad06563e5c14a815c847308e406d4579846e383a24ac32b1a4237ca202cb8909c22e2a1bad08115aa2b5a0adcde102b50da62588c1b1c51068e7928cbc82b714dc0d1815b015a0ca415b83651b3a383c0dd801b03cd056e0d183290c8e056c9619255196e483492e83d706ce40720add07d034618a41948cf30c8e0ca40d1815b01e22d4c1ba86490fae1e941b48e1b24aa0e8c906415b82b63efc71a895e86eb191c8398495200647fa1b4cd8f05b10a56070938683470ca414a80ad06ea10141b493fd1c1e3e9492b87bb03761a7c0d14405852a191c80c4375852a02b44ef82b70e821eec707429586ea0a54202892b0652191c2bc8367106924ae3239221167e121c1618a148af306946cb86471f4215e241ac4b71c563e62202c2d916e6449c4ba806d14c10dee3038e3a86eb191c14a925506520c441ba837b25d224ac7df818b0306061c76b930b0caa4b641eb802f0ce22d846c48deb1c5a35ac6a48cdb1c4a372c13f80cd08090d4e2cd85ec852b4a1c16e83292126421414a8353034a20d41bd85e9082616da849d28705ba421414a8353034a060c4ef5085a50e0b74323857920fa06947d0507d8652191c894490f921e394a728c0331ca109a61348dee8fdb17143f6507b864e35c2818d2db1a9e34ca7e7cfc321661ce42e38fce9ae3103451186030c02136426f90b3030a35c2746c1d91d19406618887bc898f40c480c84c6a0ef10e45d6d0b319a2171c5d64219875208626a9c8fb1aa61e8a7e7c8011db535b62968fb496d318745b485ef1ad90a5606182951f9d202e07a880a908714c44214f218c5233ca73ac43b1e41051e332925f001a39d405a81470f5103be02780ee99ab0cac66a4177851205da764c6251d91215e31b8856928349ec4a0490f87ca39220b0c16101c23f9a388c711121d28965128aeea0eb18a491f5073a2f245f2837c98916de2b9a7e3cfc70ded41ae04681031bb21f5a832c6c91cb5418e67982d8944f3574513457986520c441b9449d893a15e282bc6651b1a10e47da50198b8e466218bc31720323be2497c615125e119a00dc01b01fa37ca421c2c91085414e9bd942105f940a60e99362a04b19947454f1585860c926bacd55123d33662f2841119b1086624e8514841b35d410c820d1e2939c62f6834b057135963318e70892b12546b25019862e3c3c1048f2e9efb14b47be501384aa4cac90c5005a0321e6a6cac6171b291fb60ea8f508acf1fb49d5817b0e8114ae10185670a551256999896f092a29a27fad0bf20a20484780459f8b3e304a7f5c39f08313f4e4588ca89f9f35c42dc4f3f83ee3cfc01a4fc78bde3d422afc51b0abd3f0e6be8ea1245d3c6611282cc9d43089409a82cc9a9f139c2e38eee9a7734ec78c8ea0983f341414f80331a9d1c463888c1e8a6714cc79fc1a91e7d353e2998f4298e348248fe8d4e989b31c4626476d8eda0cd49c14f518c3e3f0a7a1d3b50b6d265624589948f131e2463f4f3f881616f2282c50509b535864fc8c3b0936325a638cc71190a13a46334c4d98e23262430cc4d1ac221842748c6c9a7734ec09381211fd53c8e2c78a8c9e33425c75f4efb8bba3d8c7a181b69cb717747a845758aea417a2b3c2930ace02fa2abce5b2396275a2aac5550aae15648f94555a2b215548b1474d8e9a3c3c2aa8f189d8f06dc05f859a9d2f16e42dd809d03ed2d863818d1306ed017602e83c08aeb)))) (q (q (ReplayFast.packedGroup 6 0x31d22acc4e909c21cec6eb878d031e4c3a27dc62906520ee465085c119e632aa262c0f123a63cac61d44c1866a3b82216c6230e6109a6066842c80af1f0c02b82691c4a079a134c26903c5122624992b687ff13bc7b68b2681470e04693932501450dde2448483130d0c7622c83c0853b12e427f4235890e132489392208167078c01e8dbe80d3015c0f0403d807a360c0eb8a1680874ca4500403d9b062a3200fce4f151d000600f8031005a00cc33186650002497401e80b30bae01a4021800d0d6e24941a6920f1fce025433a83550ce61cb487481af1ca24b5c1228235053a1fcc4a38b590d764cf49c8841d267d08d612286730d7a17b411a85490e1a1a6405ac0a51265010e2eb80690cda199430786070cc6007c018803307fa49dc02186d10d320f8c209840f09f617ac2f2808f0cea02d435e857b272a10d42ad887302ee0ddc92f86ba816719946bc82031a261c0c0ff86730aa610d4006867501860a6c04983fd272a1af4368806b0a0605dc35d403d803e49741eb801f24ba00cc18e857d0982175c332860f0c0e198c262811107fe249401e84350ce649dc3688b1b063615dc2ac82b7016608b452744c5863a007c92e82110ce913063818d2903fd0c7600f925d0cca198c01880330f9e081c20785970406175c40d8b3516722cf459b85c10b9218d435e85e7196a3cd433a92cb0ce60824260831d0f7623ac2628b309037007c92e80330406175c33181f3180230249798acc8f9f00242cc8945081d18ae212827d02d60aac21641bd837a432a2f0cec127e50b4e28e81d90c3e0b4c805871907463fa4346454d8c720b7c9be92ae89a70af40f987cf235510fe96b85250b2a19048dc881b053649a47474383a5761dcc1c143d9a3a2370a013c0271589065e2e18bc881ff0d0444a402781fe2ddc0138be1032e2f8c194800911261664597917503e625142eb929a87070b442fc845085eb170c116892927e5077e1538d9881ff2fa40cb80ff057e0cd40ef8d4d0cf607343fc88010e361d249c581a1044a0a841238f05148d077e0138be1032e2f8c2e385c917ca149c05f822526ee07342a68e050afa3adc5f3402797d20afc0ef8335117e065c5f18be901fe077c19a82bf0a36188c46381d70b063b548448d4d16b64ddc25f871d157a1c7c38c85d102ca0ab43b8868d04fe39e41c180270ac1077e0cb8be901fe2ddc0ef8d8117cd077e0eb81df032e2f8c37a871f0ed2160c3cd882117c9077e0cb8be3064e3d9c523419783be065c5f48be105ea171c2ee8be507b22f9c3168de1108e223c32581cd0fae1edc7ed822506320cd45bb43d9887e2ddc562819717d22f841ec82a103ae12fa1ecc2f50bc2077c19580ad25360f64707443f83be0c9c0458e3b0a0213fc74f41df832e2fa45f082f5148e2b140ef8b2f202a1c649cb85dd164a2f92190c08d2115077e5238ac5032e2f845f481df16ee0c848458be7077f165c81f43218afa163481f8be683bf291c562819717c207643158be8832f164c56283bf0c8a149431388cb09a6291c2a6819724fe077c1d1838b1bd62f3421f8bdd064203d44d744d3877e091444b43bf965e0bd42f0859321ea3fbc0e684d3032e2b140ff83bf0c822f9c49dcde11aad134e59782f517d218e42ee8be50b8e291c592834112750bd617a8f63036e1b246a2859321e6134c1494d459b160bd448ac52d1ec61b24742484797ca14742e08d4517d10bd65f28ac5122a2f8428e85c103ae2fa46a28be70b2e211c562891517c22f9428e85c103ae2fa46a28be7207e2ddc17a84be9a8b37846a24915908e191429290f50b2650642b84847958a391c87a85931fde2fa402f81cd122a405c6ea8846922b2cbc5bb82f51229391e5f0831317ce19042cb933917c22cbc5f48ac517ca405c52390150e324e5c5924d9983a60f7e01283df1e59362e5f38be11b162fa26c6c61f0c462b2a6c4c335155d35a60ef81dd006911de18586430629086e277883c8427084c10d8f6504223c3a10dc21b08ed084e8e28f2f042645325a6c06b012a106c9b449499d9e0664485d02b1572074c51d485b8b2e3bea41aca5d03a62b6226bc64126710b7677182dd06261914011440b8a5e3662189c15b0365008e16e86290c8e008c332843911c6363465b81b30626242c7da431380463634332862905ba238c0d98d890872146420540238aa60c4c30a8519250e008c4a4840b92b6119c1d182dd0902216c70d8d6b0a81008e7b791e707460cac011840b20890c4e29b85530c8e0c4c41a890b169a026c7b783a31ad2036c26b4b4d996e18a47da80bc92170ecc9064835996e497420785e50bd620d4208920c906b00347628b4d015a078c6da43138876186430882dd0c5214dc2a9850d1c02252c1898f9d1ede0e8c22e8d690f06135e0118b690817441c41a43138c5202f448581fb0bca391a16ec0bd0a5a0b742ee8f63036e42cc20584d70da63cf43148cb70625135e29686631d620cac00d84d69e7b182c7be4ee3811a02f2765cf3d1e82130c7654789811a3f1a1bcc78906f23182198c1e30662002269bcde110110cc60f18599037608ec69b83312081378e6f183e307e23b8a6c3c48d1efd2d265a484e516c51ffe2c98efa88ff120c27784e508522c9c23f87f90ffe1dcc3c992a91b0d3b5676a9088a027076415f932e8b73) (q (ReplayFast.packedGroup 6 0x2142be90030ed630fa042c05b24aa4a1c3b5832900b6199494d8a23002a091461f822d010a17b497a80dc810b00541228c3f045a021406ec1e31b41029e64a84e51871016e1ba801503a6235402d895126c637844a8405b802a091402d83291e924a6c8208b5526a619ca02dc375002a074c194824500b625447a4929b16aa368c0d492e91655016e1ba801503a637849b188d4802b016c09f8951002a029c06e85cf145104fe14b81c5002a029c05680dd065205cc1b786050bfa0d2409f8e0f1f4a4c744178ce50f860694719413f815a0ca41b888af1bde04fc1174349815a0ca41a48fb306e74c741b9436f9146005214bc0150562029a0e2c0a7002a0a5c0e282b182e641ea14bc015014e037402d895102b628a20e2c015014e037402d81c518e6056c1a741c5814e016c00a836f02b62d2431c8c3f06820a5c2be81c5026a4f3439c8801184619ea14bc669014e0ac402d801502b62d247d48225052d0ac628e87330e6a1e543c88cb30f35071602d8b4902e6029c0568015065222bc0af80f1074e0cfc1588e0f1f4a08940e6895f038a3ea21b7c015014e037402d855116be378431684c90c921f5c38d836e874f005492a84da86df199419483411a66139c7d493cd044a04d470788af09b6180c1b7435d95fa139456c40a79a82199402d8441002a286c9728e8b1841016e02d80150c4a0ca4053405b802a3d6c056805b001a1ef418480011c15016e15b931e8097057c1128f0c802b016c00a83a70095005600a805b00960d740568447065619fc29781cd1f4a09c451185cf8cd21ada297c6690a5e173c56a467f8cd21adc19586650d6a19a429784868b9f193c923867e802b016c02583a700b6012c1ae80ad088e19a42e784051ce618b408187d70f4a1edc54e8bb3081a38447b183a3002a2ec235bd10706e91ad60e688ab1f49173e02d85cf009519fe33485451b3a102a2e7c4470bde272c2e78b048bdf0cac08184eb066a1f5c3f0818f0e361d24457867f06b10d7611c84471d4a15441ae85ef15f919fe15081351c0e383a2f7c2390992173e15f864f1b9e3a4c35b87e086bb13941ae4551986a139464844479bc20e9e495832b12be13ec1a74325a7e61c649cb82bf0656036c7d2822505420c9472e8135031e22ba025c05b088235048f68741066a18b42f784e70cfe287c804808d0b8e10940818ddf1dde1f5c3ea87e10a1605ac2a887a50e92213c4268a5b0b9e0d6415680091842111c697879b058e0b1402583a68cff0b5c0d98cd10c2a3f3a2f7c05b088218b46a091ed066a19f43fc871b0bde287c7e181b28bdf02347d6444194c6139454243bd82821104674435d84720cac7528c7309f62b62166cb1d09ca2c82109cb4b09ca2d920f0c51d0cd22b742f98d6e83373e945288e0e80b7189402d80a711ae19941ba88d70cca235420280ab866a19d2053ca231a81016e334832b1436016c2cb8599014e392c610405b8656016c61082cd0b8e286c8f68d4921121c6495d92390e861d0419a8d4d27fe19fc31b850b14d1029e54084e514bd016e166832b23da016c0e684af1a15016e1958d411c5a15442e38a1b0cd21bd438f879100b6381430a85191eaa16ac41183fd2731016e19585fb14361bd495d87430e3e1e446a08e2d0aa2016c2e384b90cd217a49a9819b10a20ef42d583fd0156078459d81b9082e49a44148213162a029435a80a7019603241ae419ba6a617a450d86f525761d0c38f87911a8238b42a885c7097219a42728849033616ac1dec5ef1a9a1d020cdc5fb00b60ff405581e1167606e420b882924d2084c58a80a50d6a029c065819b06b902ae05583bd0831154654184e514c10b3619582cd184216642f682a1143647b44138d4102e61d0425f81cd0aa2208c0a08f98859b0cac50d8d4123da1d046a487cf26ee2d6c1508225026a17b4166859710351f3e3e78a1a9037286c15f86690afa35247258abd15211f3e6a484be8f7718e41a0867b0ff21c6c7d48ea127991cb633488ed10f11bc65a888d8876b2ac42728ab684873504514840506ea2d0486388d48473189c070c32b015a1cb47cb88af01c208e492b86f10c1e158c8cf80c324fe090c7d04239876a149c6bf92bd1ad208e401a43b5876a2d82396d36f015a0cac004929b0b3220dc9fe805b1c02003206ec0dd0e07166400446bd815a0d9206ec0dd052f0adc70740dda6de037414b90168d6f07343a48fe28ceb19d407893f30e324aec9cb87431ef21f2233ac0ad06563e5c0af818f1c2d179e65684519622114437a87230bcd11462288bc3066a19d43e487390bcf179c64b4675839a19d41508225048e3c14549467588a22f0c19a83590e92188c2288bc3066a0d6425f8743039a4aec38d93f30f92433c0788225026a19d4335824f01b62a4a33ac225039a036c549934d045a328465584f1059a2dcc61d45e788a22f0c4008dc318c913ee19a80ad09f61d0c95d871b27e63b4c86744fba7fe06840c782a1115e3e9409a889a898b18845554451962213149f987210f261de415f84fb187627e41948c971ac2139493284511906471c2138a230c4e32842e08e95195513ee26284fb192e2c4415f91c709c2238c64145598c5238aa27dc62924a6198c65585c100123282262c9f9065203c458891d30c4630ec64b84c519063194247855909f6) (ReplayFast.packedGroup 6 0x219c98c84ac838b372c6e693ae82c707140b142b5897238020e2c411011607143648e02838b03a4208900701163c248ab80490389099e13384790daa1d7c3e8411d813e16d4878825322960a2c122841102390abe0b980e9200e01040e2c03903890a5e0749007008200e482a80d502ce0a5c15786c701f223e41b586ab09061d2c78e8b151bb64562157c0e9200e1abc47c429781d2401c12fcfbd24261b3a12dc8f91f3d090e0688cfe807f00fc480423ba5a6455a117d16304fa452a113cb9d0b062e6a0e2c8ff018e1f120ddc4171f3d05de4a0883082c7104c7cf40e982c603a403d915c82c703a42574109807213fc8cb915e81d303a408491592832372c6e684610c161864286415590c202f41bc410981d239d48ae810922ae22440aa410982c64304074915d088a00e4208915b070e04249698f0907d20f3c0e3915e821310448ad8163218203a48ae844520aa04241f48173a5a63c22084c471070e00e41e781c91cda457c3ad84b90a0649bc0c281092135058e0748dcd02c64b0c8ae803925a63c241f48fd502f205fc4de8517139a457a0b1d15d0072455c448925f028a4fc48af909b20aa11bc73d836281d311146e6845f01d2054c96140e9a2ae4e1478490c101d20fc47019161096a165c1ee4155a4d245641f0802708e211b482a927522bd03a6066803f00720204351873d1e220eb48ac837d24d1037e2f4914a808b17948b1403981be3e7c0458f090072031c032808f008a430407485e50bd6458c8a5827d02aa028435586b30e2e0abc1aa81a70a0e058c3b7915e82ab09141248253228a0cc48784127a8324562074c0df01d222048b191610042037c7cf808b1e12031c032808f008a43042aa87e9262a45540bb915f0a0e0ad419f40e981163c242f481c481bf011486081551b96373433840a381be3c0a042c6d702650116022806781163c22022c18f00ea049c3cf900701be021402281150c260f72022c08500ea063c096915d024e401c3cf80a300ce061c06f80751e06455c701811505fe190c258915906fe426c066844501d201147cf40e9830e4554061807502ae090c11780750376247c12d8e7c80cf01d40c78066814701d40c780e50f3d021603a818f025a4574042915f024e401c3cf80df019a372c6e6860d0c2e089c7cf803904be0bdc1648f0322ae0a5c80c80e902e600e48af816b019a028c8ad915500720194121808f047615b4122916301420a249b942978d9203948ad80a32135097e03a818f024e401c71e879e844f01d40c78127200e1e7c1138e3d0302426c0c3915501860b24117824386364512117c23b04b6097c48f42278f3e039c0894085a182021478441c59a7e452a0b9c0e52135029e1f783f307d2455c8b083af22b102163cf8127284e401a033c79f024e1f1c803405b82ca059c84d80e520a90056053805b002a019c11682a71ca9016e02d808480cf016c03382d880b7005403380a700b60714739817304272c94399928d1e59071600a8f47014d019e0538015048a019c0e2840d042631cc293838f1e861c0c75141c580ce029c02d8015080a2354514832f0c720a9c72a8d1f1f75019e02d80a705ae00541228537038a101446a832f0c720b0c1178fa91afa024c1138e5906ea090c80a81d90e3a0aac38c930307ea4c042858725084a12f403387b5123a13e2117c05b080a029c00a871b0e8628ba0e2c0a700b600542068f63042639cc0e28fc31ed61cca109c40d06821eec2e38eef0b76139c11292af1a4a3ea2053c0a7002a084c117833506ae2a82117c0a700b60b320e2cc9909ca30f20b9c05b0b15029e11780a7205e005412281c5011a0d3c14b80a7001215440b98583045a11444078c3e838b00240e28349002a016c1ae892b052e257c15f81d903d228549bb81351e3230fa1aec0150c5a040c89387d5010a48e419a84eb215236f4273850b0b8e2b5c77782d925ce2b221a4c05b002a3a942a8835d066a3aac344844b0755071600a834f18e6449c2f140a7814e00242be8389038a016c00a8f5f187e0dbc08184e50fc20d245c84389814e00242068f630b350dbe02d80151ebe30fc3788bb2838b016c00a81c51ce6332c63941c580b600540e282970c5a040c84187e11d4a0d263a488d8852f016c19a892a838b00540e2822d02e5071602d80150c5a040c84187e107123a920b9c05b002a19a4495855103aa3b82053c57d0c4a165c2cc81c500b600543348297076a3a9479682bf119e1c7c50a83a30ed20f6c4018173014d0a5e334829718e6178c72588cf187a0ea46064297802a0a9c25f88d91cd60d7411ad0ad100508be46a805b080a0054224837482e7288c708809f029e3c6412b40dd844a3e02042c3b500b70214323805b0652005412280dd011a05cc51181e3038a08d425b8dba838b00541228d491d9e139441a40dd810a056c0e2805b002a191c33283291b4e2d7c639822f0b8e38c46f080dd164a4e5c3ea8c711c2508be02d8015068202146de87bb0ff2037438d8b24838b05cc0428de1038a31cc97285e2838b495402d9287010a2eb408187d70faa4aec3db9239038a0b643968e6a838b3cb400a4173a04a016a042c08502e6257a0d4cdfd1005021602d86651d1602142a8817380b604fe332904281bb323c2728c32810b0ca402d8665253600540ec928724aa))) (q (ReplayFast.packedGroup 6 0x30a47968dc121b1010601c8c2717a2163c56b81d50b8a0b5c8d592f30e3e30ac3b4885b11f630a201ccad7008200ec5c58245009e00ec5c5804111262d0c01c8c2880a301fc4e0404f9126011621f8fee808330bc6168041011a040c3eb92bb1e5a2b5a020cc2d168601047f781cd12762b5a020cc2d168630a434387d72576338201fc62319b900ee1538ad703a612fc6174039982a18fc2698105138100c60ea8a0a802325c40e98988800f0a441a14003800603a4934839b059a4574074846300f5000e00190c1000e05ec6e58dcd2756039446285050211001e045905522b2058c8ad80e9200e00e4784803b002200c400381c88063004401f8f0920aa058c8ad915908360fac8b08003218200e46e58dcd082e19c40188f9f018e350c0a4909a802341548ac8003218211e4008403f81d2401c82a80d502c6456c8ac841b0006430401c91571c06099c008c14322bd001e3ad875f24de1aa405785a28007000c0b580e9200e00e401f800700823e7c47c836b0d5e4dfc274934b00223ef48ac905503021a02020c1c5007d001e01f816322b6001c8ab80e9200e000c20e8041038a3e7a020c38111f24c9420040118022058c8ad8003083a05ac04a806b012e4f2a01fc16322b6001c8ab8381000603a4803909b098606c437380a51a4d0046033800722ae00441f8803e8023001c03a804501d2455c001801122b249a402784ae802300e40749007009202c404086a102c6456c20e83c30216004482a8041229617a42aa803e808b3c248ab80e9200e00e48ae844d07de11a44d6404184f609dc13e9155228a458c04d86c2807f4584018c5eb0bca08ba003c00302d603a48038039000e415406a80311f7a1b3c9a586c50dda00fc0588123033a45749698f09007603e41528445229612dc2f5928e807f000c0039055006203a480380d502c6456c20e816b012a00e468880cd02e500c623c8126800f4b4c018909b000e12e434b4007800e4b4c784804122c200c484d80cd00ca058c8ad8003083a05ac04a80392832456402283cb007e09a4a0084ef0e9e17942ec9162808b4b4c018909b007e058c8ad8387000e4b4c784804122c203340328003083a05ac04a8b4d27961b043ae936b0e7e0f5420384fd0b92011201fc181013200fa020c3eb024d00c678480cd01d2401c01d806502c6456c001841d02d6025401c8dcd098606c437180830d6202dc3748275033a0d54152914b0bd60ae40bb824501423e7a003c00721360264018818102e6058c8ad800301d2401c01c80650076033404086a111ee00fe13a80c48063000c0749007007241540188f090076033404086a10022049a018c00702c6456c14b81ba800f000c0b1915b01d2401c261838502e5000e0b1915b000e106c8ac80032832455a001c00302c6456c003841b22b2107c8b1803f22ba03a480380311e1200ec48086a30e7a11341c083ac8063457c001816322b6001c20d9159083e458c01f915d01d2401ca0c9157089a01040c483dd24d2159432f803108ca45845ec808d02310106074900722ba113401c905501aa041a01fd15d2832455c1f68040800f00fc8b1800322ba001c0538f09047600fc8b1800322ba001c1f083ed22b201062b29160800f00fc8b1805b22aa000c8ae80e9200e001c784803b12021a9c377805e800f00fc8b1805b22aa000c8ae915f02c6456c0749007016a001c020827b0502452c4158051030a43c484d80d70bd64b4c8b091570a760e0409483b10ea61b2a003c00322ba03a4803800700d64564a0c9157089a062a05ac0d101bd010601f916300b645540b4816322b602543b386e90081017e0b480418072090c06f403f80b645540b4800322ba058c8ad809501d2401c144803f22ae02d47cf80410192017c0b980650359017e01f91570006457408e805f1e11047605a8f9f01d2401c064803f22ae016c8aa82890b8e05a40b1915b012a50648ac806b27964dfc9a9811d074906b69708900816b00fc20b9156807f016c8aa828902d2000c8ae816322b6025407490070072113401f8f09016a001c083c807020d062e0b1915b070203a4803804900720eb43a882a901f102d60b1915b012a000c8ae805b22aa05a4144803f1e1203a480392c91f3e032490993ca807f01941f780cd25c200fa02dc00322ba058c8ad80e9200e016c8ab8049089a0e0405a8f0907de3fc401f40b581d2401c001915d00b6455c226915f007202d48b1854b0fe63e7c04c880701ae426a05ac0e900b6457c0c58d19031e02d410e8682816b058c8ad91450b4e455c8a5935321e206b405a870c80b705cc001915d00b6017e1f4812680b7105c1578f9e8007000c0b1915b05ee456420d806b012a03a4803805f22ae380c1f1805b22c217ac2f2914b22c6034413e93cb26fe23e4083d2c91f3d017e001816322b60bdc8ac8387083603a480384171f3e23e4355874b08064b4c0b18dcb1b9a3c241f591610bd61794338891f1bf6017c2a4825d03c9000e8af80e9200e00e400181071e1200ec06680810d464dfc20b825a820f4b4c001c003012f03240668aa31f3d000e0b1915b05ee456420d838705fe1bac36780e9200e01ac04a803900b64f2c13a800320aa0354083831b012e193419b91548637058c20c40038312000a17fd36b02c6456c14e840085ef03a4166d26907ba) (q (ReplayFast.packedGroup 6 0x5bc10e8b6d00922c0c293834b008a40fc07b8aa715922bfc0f982190105087610e804515fe2b2457e858100922c0c0b78231002a2b941ee83cb24363c9c766421d808a2bfc5648afd0b02146c50785c51d9e3d42022c16f00922c0c022821d0a5a165c738421d8bba05ba022c049160608741848044843b012498c8b0282df0b640b78aff043a283c11680491606165c320865b0b860c2455b822f15fa3fbc0e684c1160908be50780491606165c320865b06122adc1538e910b1e2b2210ec16f15fe01160248b030b2e2a9c57280451592020c57e8ecf03c601fc2c781051e020e34828416f8aa6012458182d9141e2b242c4816f0b3208b410e8e9d053e2b941e5919d0956090210ec2d90a42283c2e18015007218847148c4a82df0b640b78afc8433162403f89451e2d07de31d85891c3905be507822d0a6e3b3c2c18e292009037e06f80cb02b50126507864702de037c57f800900922bf20b7c5c500122bf206fc61d141e220c44380df15fa17140b78aa702b618cc55b8b0506720b7400a8039253e4b1c86d92cd0fb21284315416f81be3b3c0468a0f15fa17143238b050c5a040c84187d705b21c3c0db8023044a3a6455b40dfa1ea0e8c1dc8ac9002a00e406f8ae481972bfc0468889243a1f5c3b980cb0b8a170450782d9064e41ec7908af10072086456440cba0ce073435e85371d9d0126767906680472c0c0468b0515fa0124322880900460052024c08d111217142e08a0f05b20c9c83d8b0515923c84578810300721a6c10c402583b214742e182bf045a1bd4713932f0e3e1c6402483db0f224e5c12b80250b5a16c43e480cb0512107c0b7937483cb36ac82141e1815a0dca0e4c1d7054e173474141c581161ab20ddc595012d06c695d8804835b0f94726419d99fa114a0c5d0e521c20f947754189807a36b20c3d1a7250906160eb89f2819b188c04140b597d627d2041c991016a020c4bf40af8bba2452041c8df0106033416c8177131202bc94d88370c2213fc65b925d0d7505de2cc89028107263c00480831311033633188df130618a44c8904312fa495c4b082a7107902d64c0898306ee237c00a898712fe12bc24287df016a32ec4c740b58d9a39844c540a784c617b2041c647010602d44c840838c8e020c053899081072644066897d066a020c7d68177130a13b44c34177819a191c4be833502ee353c7d640cd830a03344c2418582b602344c881030fae1dcc4bf821920ea2602066c327102635c2063ce11087233e40a58ce8816b263c066898b0c5a031c4bf83a90169033616c898f062603344be89910303172402040cd9322263c7f287d70f6e0b6428e85c11bc218bc92481cd014e172418785ac814f263c3168961014e263c0c0897d02b6023408187d70f4a25840668803131503364b0815b011a040c3eb8dd90a5a198c962898109c603344c2418192c2263c3168355014e0604041c57d0afe020c4c5418186aa263c08187e10e921f5491c862d12c217144be86f721524ffc285898682ef263c4be8335111d05ce2d382d882c7172452c87fd1db504561748114825308b426041278a42065a091c6351f7504767f98dd082332a6c19a8a40821742343fe851282133a0454781d3161900465c48010820f0bec48d40f98d1a14e422740e99c7a4ae478f40df9bc2127206dc3352061033692a8bac819310ac26340c785b2378469740b188720ef483b8cb703ed02be4c880af0b8e17244c580b1131e18b497380b585ba2602058c66f0cda264432085970cb617b44c382a1168e25f410d8982815f261c4c885c10c3e02bc39887f9164e260a057c66f0cda0ca492b897d12c208b419a81e0814f420c16c40978a4a49fca0c899881073d8c45980830bba09642f640838c8e0c544c8862d036e08942ee897d10223fbc4c4858d0c96480489187d70faa1f845c4871b24721d2411b833519ea42a40d093ff27160b1c91791df02ca1094156827d06a23f5c0c3907880cb10ac556405f8e36012e19580ad0096036a02dcf45041e46ca028d0271e8900e656b805100762e2c01c867514b5014601d8b8b066a30ba01dc05b184e0144449803a80b700ec5e8858f0072296c0eb8625002a3f2c9398c2a80a300e452d8b4300ca0c9c02d8ced0106309c56b81d7056e017c135827305262f4496480511dd9020e56b80831856270404b8c1481371afc3f7826a812f016c614852116860af4311863d19da00e452d8065064e00ec08282e30e4e4b5421788371839020e5a1805b19da14ac4e08c2917a2162403f808325a64d4c2a740838076166478b405b8072296c01d80650b2e0adc2f685dd18562b5c5e8805b168601d62c792f280cb00ec03280678c82165c99c406580ca309c5a180670e4e4aec4028ad680cf2e2c5a18ea91851019603380650076166426b4067807616647028609267101965a1875719da0c2c001405f80be3e4c01d405f98522d0c3ab863d19da27049a9800315ae0af45e8858900fe08846588f170df2110c3928f1b1e2500ee01c8a5b0076016e11c8c26807730b401d80bc809f1684020c335201100ee616808d002a30bc08188090fae00ec01c8a5b0472331201dc66315ae4aec01c8a5b0dea487c92b403980762e2c00a8039184e17140ea8041185a1e240ad4041807200ec5c5824515ae01045a1903f0b2e) (ReplayFast.packedGroup 6 0x495a01fc0cd0b8e001c12189bd0b9226dc2cb90172632190401f859d1d0a15cc94d8665264e3f62003c0cd0b8e090c40e896702ee001c065417792ce033412181d5137a17244db859702ee40fc0418993057a37dc3998b2482ef26f44b381d5133604a62e18128807f03342e382430c4a19b419589bd0b9226dc32093190b2e17b45a382b9051a357c8b940078b3205dc2f689bd0b9200fc4db82b9104e19042928006819b033406589bd032e266c0138e370105092e27084ed24f1065e4d980cd0196020c0eb8197064e17046d6801509c2413c4d84197819a032c28e8967032e020a066c0270472259c1218177136626f42e18b27247203343f3403f8b86090c81f8083007e264a0bbc1770029090e04189bb0486002406589bd0b8234da121c00913764b9406542418f4a075c848423b894a127c01c405f80be040a11bc6310c9241243ef422f89de486a116c5990f8108760bb84ae8317378c0c542199f0a1bd20c0c61f030107761ca831c837b18c46c341158eae09b200dc32b0035039e0738114835f14c424b40698cda467c03484370472079a0c0c5c1140505be314905682db170454e413992ce11244cd40f781961c0c00480f713262ccc11c8177165a4a3c218830b1e92379a07bc1d304722872067c08d0205032e56580f70c4a032c59a80cf16fa0ca418492b302de120437a87210f2604e40f18dab253504e6603905f1146063c6808bec819f301c19a83570cea2932065cc070682032c5be80cf0e321bd40e6816d0e4e1c6c3e48225063204e20b6c0cf0e321bd40e680cb16fa301c1a0863901ee0afc16f81eb03a603fc5268c01056e0d942cb92c9026d033e5ef8c068197301c1a0863901960afc31188d3019e19ec42a8425136a060433581bd0e324aec39293970e860b8416f922f147206849ff816d035e09e412585a106b506f606789b5180e21547748bd3004e13cc1f38bec83030d0431c82bf0e921c8c34e8f0727fd033e60387f910024aec38d87490dea48bc0d081cd04a2033a0b7c1cd207e0c242cb81d3149a0adc1b28319259235d207bcc07180a081c0469363039a03dc5be86bd0273403452640f7980e30143168207011a192c3f087490fae1c6c9b181cd066a3adc0d081bd019f08941508f051499032e60380cb16fa0cd47c58c07019602ac5be40cb81960c9c067929b0cca2fb42708bf6819f032c6038c05040e18b4046864b26c6033c3eb81cd0e3604e418c40cb980e29340658a4d01ee2cd40b78f49180505be1098c0681ef293418481e303a60792067cc0706822cd4565862d011a192c02fd3631d561f5c0e680f100bd032e6028207011a40a205fc0450092025c5818023154e056c1888afd0aea164c57f81f301ed008e04b8b030092008c05f80cb15f902fe11c80448047025c581808d008a222458281030fae1dcc01190f51fde164c1d192d303ba103c1db80be8047025c0118048812f261c04b80450092033c9598181011605ba0c0c7570d7e0c620b7c0450092025c06792b315fe2a9c0f98625064e20ca07bc7bd040a000a067c0450092189404580f70612033a07bcac9012e2bfc022804900fe022c2c48625154e07cc07b8657019f417c3de83d7019d03de8ba8f16812f2b2402280492632020c03f859701160c245538ae50ace025c0828afd0b1e3afa05fc039002a2b94243903c80cb1dcc34a80648093012457f80bf01ee02bc581808d00922bfc05f80af1606011455b85ef160903de0248aff017e1ffc57e80bd10b62c0a05fc0bf1606378416c804915fe2b24022823923fe2bf416e8015116a00e205fcac905b201140248aff0d9a12041958239106e2bf457885c1017e421c01c40bf865620dc00d8ecd24ba35b2024c0490b122b22024c553156e01141228883160a18d40248b03243a1f5c3ea87e10e3648e43928749017e2a9c0d98edb10aa16742e893ff034248bc80d816b01a209fa05fc04916062c1455b80bf03020b6205fc55300922c0c90e87e10e921f5491c87d70e362c1431a8ab71992402495f8c6b06b2171c2e885d30542034407b80bf06a503de5828ab7044a4e2c19182c7110e05ac44180b70dc63ab409d4049960a18d4564804905b217246648d3d0ff61e7482c8ae4809301242cc8afd15922c1431a80f700720ea400a8ae519de0fda07bc66322e20112024cab7199201240228b050c6a0b642e48fbb0542066c2f640498cc6235c022c04515fe05bc0248b03141e03dc2cc8afd1592146c40187a30eaa086410e85b70b8e07dc572421d80922c0c07b859915fa011457f8a0f10061eb438081e31d9e2b242be816f0c2e14d410e822d0542020c03f822103d607cc553830920da247c37992c9045d087610c8049160603dc2cc8afd008a2bfc50788030f5a1c542e28ecf02de2adc1538255044a17942dd421980922c0c07b859915fa011457f8a0f10061eb43808ecf159215f410c8ab7054e087210cc04500922c0c07b859915922bf457f8a0f046e08643f14237845a0a840228049160603dc6828a0f0b32078c7678aff02de07ac0f98aa706123bc448f92c90b6608be3828f90845b012458180f70b322bf40228aff141e200c3d687011d9e2b242be821d8446086603f898681ef05bc0228aff00922c0c5078b050c6a08745b68d7b01ee2adc9e982a7017e171c6648fba81ef))))) (q (q (q (ReplayFast.packedGroup 6 0x23a048c0eb0e360254048809319ea227a075c71b105902560758095038a023c0488921126e248c48241c5811e18b40e241a38c622292075c095011e03ac067c0cf11c248d449b40eb81d640940d141c58b72023a0d1c08f01d6056c04a80cb114e18cc2c8864b011d025607587d7012a071438d8233011e056c38d87b7161e068c04688a30c061804416808f175a227a0e2c7d70f6e1c6c0e28233161e15640d14233905a222a0e2c6950e3620b40e240958fae08cc31387d70e3620b401186950122025444f84cb114621fa119c71b0122024c4168f1510d50716048809510ee1f3443f41a3905a0b62075c0eb034622e40eb886c834721b411c81d3107d05be6f0813fa396193a075c86d0122024c71340dfa5620682047c0df011e230444c80eb10c60244049882d038a389c38d80f1039a1d0c7f040eb811e024404993c31131023e06f813f011e024404980eb19ea0cd438d874306b24ffc153884f03322032075c091012603ac434413f811e20fc0488093278621b2075d3c3113d023e05680eb011e025468a88d681d702b4075808f0126342446b40eb8466363c056808f1d4e03ac3218641069a1bf468286bf04ae05bc34b81a281d7363c753862504ce32e412b80eb06be04fc331828484af08cc6c780ad0122023c7c68f8f04ae3e22133cd8f161217fa0d1c2670346023c12b8fd108f23e1a133c08f1f923f147c1847911e6241427688ee84af19dc0d1893709d22482119cd8f09fd068e45b8335120905fe0ae851702fe21920c3c7391b8d05be7d38fdd0ab63f3209fc5ff0345037e09f80df02de246404880951132257411984ca82df05bc0c38095012208cc91584cb120908ce3c787391059079e0458006830f024404a808310f621c421784e90f42061c3c5886b0f020c2424493190df905be0b788ee838b337c416416f904a21fc048809302de23944168e270e661cd40e6928d0f224fcc0788329104213c44898b0f121105be2728d84827f037c498890711e6024404a8097105a1cdc3c684cf126d037e09f86651132037c4a9882d0e6a1e445878e8b1279037e812893d1132023c049882d0e6a0f6c12b82b110c502c611980b10b8a091405e808d03ce449c06f816f074607142708afb1122031c2408e81081505be05e808d224e228412286290b8a45dc5b48b1309c22bec3328439196e23445a984810c9e1f5c3d2853d1c36146416c853302dd079e05e808d224e02c411985c5048a02fc0418ac1113a227c8ff88f10c9e1f5c3f087a50f6e1d2493182ab05460b745899177074607142708afb018e0b6466181e70666172c1c09310816302c40ad808d0c5a171437b82670162056c19082450466037c19480cf0fae1edc314906309c2408c16e8af484cf02c44718232816308cc13380bd011a0c8406787d70faa1edc91c8269009221bc2708ab5016210e416c872d05ba2aea134d06b0179099e771862d0c961f5491c85c50dee422c05f825d8b4a14248544233802a171411989cb12b208cc00a85c5017e24345774233802a1714323823311ea4a7a119c0150b8a0c846818b3f253d079e16c8f53035107164048a24834b01bc06241058c520da207cd3f3017d03a6a09827281c308ac2cd9353081d02d686e81e680f70afc8e340758a36160c3f6406f834a24fa01dc08b038a00ec04180bf091e09d201dc0e100ea097419480e900763e5c71d80ad06e237cc3e18fa4807701d407492b3038a3d2407080150c4601bc03d803b057e1bd438c8721272e1de44168105085202d44b7896312e225d4241863f01f22af205ac6f50e3248e422a8997016a2792082c9c312d2271c40f8024807701d407481c501c201bc07a803b091e09aa03dc1d303ae08cc008406f83c601bc03d8ffa81c301d412e80e91dae18940708105270a0714078806f0b52410a082cf490c4a495c71d80ad1f4a32941b8856280df074c0eb927d00de2972074c07b04d1038669085fb01c21f0a03ac07524aa118a03ad2b3038a0ca407482671e920944078826d0c7e0af413c8075000a032c082848f0ad22fec7ad82d303c6002a03ac4930916279403a89e884f3094413a426d84a20714959826d04eb1ae4821426d84da124c4ca426d800a123c599426b84c6410a134c32904c6369a133cda70c2243aa02cc3c100b209ca128d2d3270a11a20e2c6cd038908ee11d8bf909362f52018c25100622b9a128c1d704a1071695990430116181c00082630cb2009c14f81c507c21a642f585e50822105c6868d2284c7022c35c404d8bae013492e420ba242082c7a0425d8cba181c821425b9d763dc423c8f6084b3123c42b42558c8a3df2128c1d314d5090e2488c60846b03d426241a985b237843cd41978a3622a20bbc65908ee198209cc0150e6103362c182a703aa06a2040c2352431001e18483d6800b001c002803f8012032a003c0071372001406585990e1208e42088e40800b00fc002899b000e3d244dc403f807e259c04189bd13761634845403f810626f401f8b17137500fe002899b064e001c41089b8800b0d544de8083027200fc4de82450106001c4dc8819057e0cd425f86f526ee2d6c38e82a10e3e1c64112827702ca034437f9239036e26dc31a8d3d0cfa171c2e887d30bda018c13f86a10afa00140408220807f075c041400784861894003803f0c1e) (q (ReplayFast.packedGroup 6 0x98495081308033006401f406fa7e60c3437a4019803201bc30e8313027e500c06487130b822fec6088de10152009a064c06f016214dc0a0806f00320c4c09f87d71bc2009c318897b25ca0b6200cc009019601bc00c80bc8153123411b401980de002405482b100320324082806f027e1f7c3c98a5514ae292c51881a51492081e27691ce834b01bc04680da820b49cc18a8104819301bc09f808d0cc64a1c92a83290ce203240568207056e0d946f7810506ce0692064ca55148a292c5d680c914910ac633191710281081e15985788283032c0378a07162e2952054c0b101950246946894c80df0244529806f18260cac5fe8acf057e2fcc46e80ad09f62e0c15b80e9000a12d49418b5317b102460048acf00de2fcc06585c503b236b42708bfc80df2b3c0378a530012032c0ec85c518261bd495d87431b5a0054471809080df0ac46098009040e0504567832b015a13ec5c182b7263a02a41bd8e0f00de044c672830682830cac056814125fa050c0ae42b185622e0c60980ab159d0abe0458f00843b02f410e42ab9ad61bd2147c0d1011d068e14781a31d863eda032c01518de019401c4161865205844ef42299d9e08a202cd0a100b10a561cb8fea845b12b4764421d802a1c4204ac74d012905de2cc821d007605da114c6f5017d04c66bb829481ef03dc54f410195d2319c1558b9d0156040462d8a6d15d20aac5ce81310392009c03f89d2826304041708c5a820329b411489d305562e7453682a70b32314c633819924c61d1436c8027128a129403f8de5026203c4080822d095e40cc1a6833513b508a611485e685570b7c62d82ab18a60b6c11c82ae85bf0b8416f42e3895e00ea157cf49055d0b862c7802685bf0b7c7a482aa85bf2ba463182df055e08e46b98c5a855f318c1578ae90c46418453642df95d20b7c0e981d714da08e462d42df855e2ba455e8c5b18a60b6e270902518910b4e16d8220855f0afc574422984522ba2155cae90bce0aac62d8229047229b2155c5e715d209d615780bc845323f413a82ab169e04fc3eb92bb045235442a38ce6855709d415e8633127607346f087e509e109d660c8c530932074c7d18b4f1b3e04fa0fbc1d904e9042e01c8b9505c2042c5c98b9505562e3c01c8635002a249c92d410b82162e3416982de82172e5401c82e105562e3c0858b910a422e543e5908d0ff61e745ba81f7170d0b862778b868217042c8198b1c8217341c0e682ab171e042c2c48b7482170b7c5c6859905ae2e5401c82ab171e45d40f98b8709de042c8c2823117210b7e55882ab171e0b7c58e8e430e321c9431e876d252d0b7e16f8b910b820aac5c78e3915610b7e1558b8f05be28cc40187ad0e463cb455842df85be2c245c942df827e1f5c95d86f515610b4e0eb8ab0859b40ec09f42af827e1f5c95d908885570aac5c880af05562e447b18b9515622e4c58b88b317190aae5ca8ab1002a0aac5c98de11a6e4d8c2e081cd055d0aae5ca8ab1007200543668481059a0aac37a42cd956207347f78d58855f3fbc5c642aba576411c5c342a98b0635ca152d1c70bf21dd214bc2b90bd90a561dc920c852704fc3eb82918c3a1cc209fc08d027d023e047868e8513023c7eb4285811e1b0205bc08f016d0a0604793ca84ff023c3b3427b811e1a42060c0c10401026e3ab809a830f061c3e44279a6322bd213ac5c5067909ce51b92cf14e509b601d8d2a84d7022c134cf610cae3d92133c493094a311212bc07f0b1e0fec120876084671cbc3b480ea8097012c9588fe0833b2fd4119819d1916164432787d72576095c63f908915f5095e004819d84ae099c57d89e3046609a461280f5189e10a446d81cd10ea0e8c0ce426984ae099c2ca838a84cf31fc12b858f015e2bec6988c88836307cc2c481b103ae1b8212bc25718fe2bec0eb8afb04ce29f412b8c7f190a162437a871f0ed238843cd83a9191210cc612426784ae31fc64288030f5a1c8c7968afa84af278c03f8599128a32142c48c4f125e41a2129c0f5070508ce4f18493189d08462c78d72838b0924129910283470a3c382824d221506161cc83a10af5025678b8f650ab63dea021c043001227ca021c083030a02544d482bf13d6010c4fe86230b821474471925513c213843898aeb21ce25dc0e686bc830b020c02181a3057e27f44bb85c3012a26a40c283fd002a188c6a5832d001a3a2c8168dac834702b40c283fd08320a540c789eb038a00540418623183607d20c2c1a3044a06144e4804313fa020c11c89f30fea075c3dc87951a5a26ea0e2c04313fa170411c89f2834702544d481851e62061411c804313fa27cc2e080151b5a020a0c2c9770106074c041804313fa25dc2e180151b59009604780248087020c0218185008607342a78cd916d9010e0218977012a26a433180830dea1c7c3918769034610347b185e710063a2c4f941a392ee27844f584e1010602544d486230cd61714194907f13e5010e4f580951352198c0418839064e0adc6b892c313c2010c4e486f50e321e1c92681350472383c7d2869f128503ae2c18fec812b025450040cf81e2012a04ac083066a0afc45f867512ed024e0328cce812323645c1408f811e02443eb80cf01221f5c393808f012a024c075863320363954108864a81d702443eb808f01d6068c32540eb9bc2) (ReplayFast.packedGroup 6 0x4c7c0cd8529001a2cac0c280e08197002c059832919e6321c48b8af9004b14740ec802520060f7ca0382f4816706745d58335016629ec33a8af881672be40ce84491755012e0258324815317146fc409f8752001204dc1771749025e53c832118f502460bb8af280cf05dc623405983aa22b202ac34105861ccc39c94030e52200465d8bc5188d006664680b11501002e0459299001605d4678400b80160062013c6c91b6d0066013800502ea0062013c0270c0601362088db6804f189c31286290c06025c002809b02ea002c00c83a30822105c26c8c1b1ca6397c68b842107d60e1c013837910c202c409f85230fae1aac3d2874b1c36100a00cc90f07de0fa4722400b801605d400280972832006494c8d91012100660268018801705d400280970016189c33786291c2a0fa41f980671c1a38641c887eb1b4a016402a409b8c4a18a40ba8c1b1ccd025e3128629253212c46784091841e3772033c00b19ae0fbc7044055800a18a409792108017024400580050c4e18941388de11e45002e313824503c6002a026c3f307de393200cce4907e239a2005c04d048a001431386250bd6019c00585e91bc241c401e94191bb60062005c24500aa17ac31386291bfe36fc005824f0212005440440678bd60014313862507ba08ac72b8d1d2592105c0d68cf680ab189c3128054809b09143138625009a01562f580550bd241c4115809080ab0a2c93486c907ba00cc7b1823c809b027c002804d1102015403383eb25a6334c1268ccc8123189431485eb0459013604f8005009a220402a83e300cf019c12687b080cf17ac6df40559b6609346fa404d9b5e09346f840278c4e18940aa4019999a0fc46d7400b8c4e189405940078c4a022c0039252800b019c00c800b155e009c002819907b20064568400b809a002c00c817315990066026800b0032025c0488b7f061201543328c4d1d1101560058091012e2dfc96280548123013400c809b01520244184800726a636aa048c0a90cca198c04b81050196026c311806717022de437a85c1012102a602a8097009a006407b903f170a02a408280cb0136019c0578027170218dc27785c1260e1fec33c91710b8e28c42f682a107bd03de2cb8018815300642cb80550872025c01381050196019c00c804d207e2e145bc84e101ed026e00c81cd11b602a204bc2bf00ce0154005801902ee032c844800503ae1c7c39092bb03321e443c9874327fe498c60682a10b2e1b3405785ed004e120460885c71192170428e932f0b5606741d183fd18ee413a033c04d001600645fc809702ee4c642cb80cb17fe0c2401381d716f618dc25f8d9b1a99015602a80390032025c0338105019600543668005090202bc07a8bfb0b820a9202ac067020a032c00c805515a22f6c0578c11000a170419d405580ce041402a8015009a006404d8bcf09da0efc065810b131a006405786cd17ae001424085c12529026e03381050196015400a804d003203fc0b98b79015e1b345f880050902170404d4173877e0062049c4ed012503fe07f8067002a00643668005090203d476340ff80ce04140658055131a005456380ff02e613b43988799108a0012098c335026105ce00c85c1015e0b62098c4ed0cd6494482e824b0e720ff42f985c7063e06540b940ff809a019c00c83bf155d019e002800b00aa2fbc5ea8acd047603d46e9404b81e2012a02ac05520b6006202ac019009a019c0028309001630345fc8acd17aa2dfc07a805480cf00640bb80cb002a002c00c806726322b32033c04d0032190c00586252632196c2be8a2303ee0cac527404d8032013403381bb0195019e00c806701fe075c01d8625095e228c96281410a0213fc9a986ba81ff001456880bf153e005c01340f78c3e006436680af09022e042e0929c8153075c06540678032019c026409b8332187c0fa404d80162fe459b8c0d004e005c002400b815204c400585530656013407b809b0b9239dc27d82d88137002c098804d01ee00640bb80cb0b0602a431a80ff0136075c6b98d4d170103de00c832b056e0c240f0409b803205dc6c680cb06560b642e080f701360adc0f040f7803205dc6c6830901373624966404d8aa6002c195809b0032189407b804d153d03de09880ff032e2ce415480f6832f0064312855300160cac04d804d83e6013492b40a9803202a456886230262304407f85c1046504c600c866311ae002e00c817701fe032c005807514aa292c19a802704b20012005c1050196002c50380ff00e9002e098800b020a032c0f181d702834b1404585a8801700640bb8019007603fc06581e303ae160c0cb8a450016050432b81e482833ffc07a8004826303fc518810500ea032a082c177003103fe07f8105026206742708bfe8263199446b8018820b03fc52a810515a103fe07f8141026200645038a9f034a079c7ad41a5828204c450380190c4a2abc0bb80cb1b1206942e4927305b106962c186350cd234f46a98fbb0ff608243ce855e81ff00640bb86670196009c28d8341058618d40f9858301fe1534393872b0d261dc42398560828300640bb80cb057e19a407581d7204104c6082801902ee032c09883551b120202098c01902ee032c40187a30eb200640bb80cb0c4a2abc8118e2b05b1041600c81771ece032a064d0390f5902a60bb80ca807f))) (q (ReplayFast.packedGroup 6 0x5be13e8287043d035e002858f074609043eb816f0df6075c06b825700fe124c24084a50446275c96985a9007601d415388d714d1035ea0c80050b1e0e8c12087d702de031c96981d70086035c76c90b52172195c1f490bc81af00142c783a304821f5c0b78043018e075c96985a901ae031c0eb92d30b5200ec1d180050b1e075c23584110bca4a6c19581cb1a62233c2e2897481af4b4c25a84af08b2035c7ea815481af194432b80c30bd64c640d6891e818f075c96985a9000a163c8918f0100fe031c89d80d7217e12bc20892c30b7e44fc640919681af075c002858f018e44ec9698f0100fe14dc20b8f9b00ee12bc7ff8445100e035406b905101ca4262063d2d3000a163c0eb941919f502e68f291e30986429203ac1bf018e02e4559822702022e6c03a8d73146a06d45cf40b9837e2e6c05c8ab3018e02bc5cf82110009031e0df8b9b000a163c5598669037e2e6c0f0800703ae031a0f0c4e11731031e0df8b9b057e233c55e83a307522e7c063810a83ab001c0e1c66502e906fe0bb80b8819f1bd49f981cd019d02e65d0899f01720c0c5cd8647094e06fa05cc0b9156604fc3eb92bb021603d49f941bf95662e840df81b31bc20b345cf41bf9742198c16e8175020233ac51a857f1d19002e00582948377002c4a741b5801649ca083c00b020d015e00580568363002c46241ad8016246a0d2c00b1ac90686005839e833f002c511419d80160c020cdc00b05e5065e005850c832b002c2b5418580160bc20bac00b24ad05ce005830482e3002c468416d8016070a0b1c00b037d055600586708283002c30d413b857e2c62097c4e1248246d42884129a65a02fa08dc2e707a1044e0058cf2820b253411441038f8e044c21e846681ff05ec0ac40b986060102036c1a1048e4e2a020c0bd001f003c0208b9b001e01045918005175e128c4d286470171010600280410b5e01b45868a8f0486074c7d1406d8b5e0104002806d20de0ce415e88be80db28444b882bd09522dbc8e0819f23450106020800f086606ca020c00f000a47f40208b0d001e00148fe80410106003c00291fd00822aa4007800523fa01040368f3303320122036c00f000a47f455c804181fe1f5439287d725760104316810300da2d1408d810a820703fc3f087490faa1c943eb92bb132e3b744d28e43245a082499d404196d627d46ad8c36801f002c0ad80e100823da40078b6b229e4a7c1948cf31455003e005815b001e010407080071ed203fc3eb94030c3a040c4a6887d151e170c1948cf3194d040e95d8e430e36324c53f8fa9279a23a412784bd085903fe65d885c81c3199405bc00b24a501565b581091aad010600586470622022c1eb9256801f00140ad80bf09462c34005832910fa288c003c00f02ee01540208ba5008201544d0800500fe001c58f800f156a0c2c0d89319174d015602a82e3001d015600781772086184402a8cb7012302b44df405583c60ca4007808b253605040ce84ff19b63b3c7ae86ba800f003c0038005008226845d184a5012201540208005134201fc5d38589001e2e5c1e583dd04d5026e14f92611d7102460208ba3008200144d0807f033a46fc27f806781163d0202ac041001e026c0208ab5000a003c0578ba90b1e34c2020c05500820244007406382ba161413740558082067403182d900aa283466d812880ab010402a8aa50046003c0ce832b066a4a6c05684ff15c63b3410d8e3f05424c7a031c00b0082003c33180af15ea018c92b8a0c80c7067419a808080ab0674033806300aa010416c4055801649cc02a406780ce010457a4067801e1a9498c40558082015450640638b06058a02ac2d71d7a01041aa800f061609e2029c58f00090106020805303ae018c02a81991dca067202ac0b7001e001402a8c6f00ce022c2c788d707ae195c20740b780ce018c00788d7000a099c13140b3894a0012033c19d06aa29cc13983d914cd018e0ce8063089225b2031c32b09f60672029c19d0082014c02a800f00ce277402fc19907b101560bb800e80a729cc11c8c6e8083074c15384bf0339003e0ce80b3001e01040048b5700a6357463c40538166010402f800f036600245ab82c3174a0ce40db822500aa0c7a020c0b3017a003e05980ff008202cc09f87d7257601bc007804104722bca007c041001e02cc09f87d70f6e1e94046862d02d9010602f8a37016604fc3ea92392152014c539400f816604fc3f087490faa48e43ee87710fae1c6c04682d70c5a017c0708103146e212c27581a1008242a40b5827d01a2109405b828100c64c8c00781b5027628e2081c0b301ff04fc070800901621f5c95d8a751e5a2bca070c0ff01c102de19a938b064617dc16382c502761b94371874f04f602dc2ea806b0ac103fe059813f0fae03de95d806e81c302cc046805f0bde2ad204bc1030fc21d243ea92390fae1c6c36e8eb709d642a40d0804102e20a0c068842500c5017e005832919e6025c059805f02b604fc3eb87b70f4a02340ce862d02da038204bc00b0166017c0ad819d065233cc04b40e1962e0b6204bc13f0fae1e94046853719b61e6c04b81a880bf002457980b3033a017c53a81d31bc24d8a02fc05f0339032e0058e2a80bf02cc6f0805e816702cc0048c7c8167002c29b80b3065233cc338837b019629ec0568365056e) (q (ReplayFast.packedGroup 6 0x6a0bfc5c30b82015411c800a82df198c004800b0b8a058e0ba805482b7067c003406f80de056c7d782471f71056e0e28ac2803300640ad413995762ee46988bc081d7434c32b90e2819314fc51f8bc1019203aa074c18b000902d60b180b480df440c7ca8249221d018e46680be808302f419384b71836022c35c8154807f00fc1958dc50036002c7ac8041015a0cac0258097017e058419a821b07b2370c150818f0ff21c6c031404b8656170427d82bf009603640e68dad265e013e27083a32342001a020c0bd0a3a170406f814102b601d431b84ef008205bc07b87f9211a06a403780ad06561c649468ce3129a109c0038cb70cca4b040bf817116b9010615f84ef0c6e4f740c3883b0ff6089421383cd21cd006e027804102720cd400d80e9008204e40278335008204e41ab82d8803719d416c400b8016006a09dc00b0275010e00580428233002c08c41a98016179a01ec00b00790626005859e8303002c8d6416f80164e6a0b5c00b22d105a6005892c82cf002c461416180162bb20adc00b176905060058abe827f002c56f413980162f1a097c00b165104760058a628227002c542410580162902074c00b152d038e0058a9a81c3002c5b140df80162f2a06dc00b18d903660058c9e819f002c621409780162c62046c00b145901960058a6e80ab002c50b404f801632ba020c04f00160b6454b8009003607646348c9b01c2001c2708dac8047238c003400f8872001a005c00b036a003a00cc4ef00e9002e1818023001600640208b0d06da0152020c0410606002c007801900ca023458382bf068222fc0658bb8811b3574032c3030046002c00c8aa91ac62d9c2c3936280830c0c011800b00322a3c5138a888047191c004800f019604fc3eb92bb0032008c06c813f0fc21d243eb92bb011a003c2ce801911b2284442986f5039e025a005c00b01b60102005c13f0fae4aec38d800b00ca033c05f4065801e3d8c2ee8e31000e0ff404680db003206f40028c61094621f2005c00f0bba38c4003800b057604fc3eb92bb01b608a400284a310fa006454791bb1619002e00786630c8a065c72d800f0fe214b433180db0c8e002c322832b015a12d45a981fb01d206ec8a9400b8a5a19143318141084e04fc3ef87930fae1a5400c84c9065602b400584b3000e0de403280e3025d036e08e800f8606003a06cca8f1e5a2c3206bcca7151e03645df4023803228ec7968ab8801f003c020813f0fae4aec38d80d7019e008a06bc041001e037c0e680d701b5037e00780ad06ca036e020813f0faa48e43eb871b257600640678b0d1572370c57340d7827e1f5c95d80191bc202f407080d7000e132443e8b0d186e407c4fa404f801a05d2007c61d001e005406d81b3027e1f5c027873081b7003c00a80e1000e036c09f82930fae1f7c6078e1f25761e4c37a82290212126410340db8032378410e8c0f145601546ab83411cc63b3a007c019001e006430e813f0fae500c95d822901b6238c0028007094625346078f2d10fa2a3a06dc13f0fae4aec11480050946036c027cc0f0a7e04fc3eb871b2576006479682bf151e2a2c027938a81b700646f080db15722efc485936281b700642d28ca7151e03660ef8b0c81af1bd401140c799f2001a05ec00d22e1006613a801880273dbc00940a3853e1b247b14019803206d405e808d027e1f5c3d282d91c360e8c0d481cd0f6e170400c851d1ee90066051801902b604fc3eb92bb018e0aac16c40c781960062058c0e1000d028e05180070032056c09f87d70b824aeca0185370c3a0412051c0e10031028630881b08093136400340458a2e001a00cc53701424aec02480c70032028430e8138803302c416e8049017a04fc3ea92392806023405085370032281450c8c0f0522097402240198a6e187406b80a3000e2534345801881af170458b8a9881471e9405183a3112233e424080f11b9d031e2e082ab181d028e70d91a88093012405080b10145012605880bd011a2c5c0248a0523fe07c406d800681474aec8448a1881431f5c09f80bc812305dc646400d801a1af2034c6631b72467c0ae400da6a60f5c11c8091001a104c0348329001a199433180e91e4a0d846f9406986520dc4132806902b902463328367015a058200dc0a1177a028c585804319220afc0708007250630d400d809081472c2c0508bbd01c20ca48b58189022631a2050cb0b01420d546548fd3057e317c62b8637107a19f415087f925761c6c37a938b039a08941238f051519028665480e1177a2c2c1aa88b106ae070c546407d81be1b7202ec0d7000a163c1d182410df6031c96981d700fa01740b780d880fb059c0b4904a80bb075c29b80050b1e0e8c9698ef32832446c1f4911f0142105c7c8807d00f2419406b80c70146412c12f90111fee1ecc22f805d08360e4c88e40a383ae4b4c779941922360fa488f807d20ca028c7fb88f90d5609fc21180d98bca4492050c1d7000a4b4c779941922360fa488f807d00f201fc83280d70b1e0f241e380a12096028c7fb80d902d305ac0b481652242445c84a8099197e0be4341891e81b30a049bf88f9082e3e42050d2d3283241940eb911b0746059c23c847b08ea0a04890936b26fe06fc16080d501b206048088ff7212a100c050814b09aa3f020dfc61f0512023c15e851f1d5d) (ReplayFast.packedGroup 6 0x18dc080403b853a00a41054001801200ec00080b6801b014c6f64001809e067c045840f00021ab40f28699082e10440a3856280030024307903f0c0e196ca0c927f07860004006808b03c61b441fe8b2b022236d2035d319001101967fa812103c2079477c405583ca1ab201ec03d0171013e32b808b07ad012e07a8253010900a60148f2913d900a62798028808f3cdc8ed81fb03e2475c93091d48087165c004403f80fe3cea01ececb040a08ca014c4ed139d008e899913903f6022c77f40218d9a002200dc2190a1d006604c813c8013061c004400b95ee388a004c01b02c6002c00c8009012e05040b080bf0302370c27781bf0ff21fec38d8781218a4e2a005c02100f6006c005861f0012025c0a08131017d006e00d802100f6006c01185330146006425a855702d5008e00d84330041006e011803d0042006c01f800b0b82187c19a804300520194086811280870afc010800f241a0e8c0eb932e804700f4010800b02760364021801b0096008c0714043827606d406c80210016038c05484e100f500f60108019001201d406f803d01ee010c3bf81c508fa009201ec009057e037c010807502ce006400581050b8a076402182cf038a1c7c38c87690e4a4e5c3be884108fa04bc0cf800f196e00f41d1846701f6011c0b88f3f006a006c0d5821f2325011e02a800a807b002408281d90b8a013a00cc01906560084004808b062a0f5c9614025833e45c200cc025057e002c01e81d90032006c99781e51579006600c81890012037c012800b007a076437a871f07b603740db4019804a00f415f8047003101560d4822b11f5006601e80250016076437a871924720afc2e2800900ea070c0d4804f03ca2af400d8009036e177400c86d304a9013e02988ce808f0cd445f403d8012009400580210232041403280e30086011c31b806b0412083c01e867d0cf6139c27984f704fa011409a8b5b00e623340e881db01a2023a023c83d00fa139c2798135008900f63fc880125761c6c3a486f527e61f2486793ff03a2011c079827702ca0a3a012c02502c60152012c0970012050419a802102c2002c2e2806b004a02fc27083d904364f74068819305461fe4104820f050a1edc052807b080208ea012cdd90ff2187c7b993dd001e04a2011c0a9009e404a004c009004202f404681f9001602c432284950036008c00d800b007a032a011c023017e05a401240b18162008405e800903f200f4046800b0196008c06780be8197014c7e5408d804202f4004805501c6019408980cb1fde225c0df8023039a411c36f808c8047008427080228197008405e8055057e002c01e8053157a02c6065801a80f7003c0d98db7008306cc036400980120102036c00f0091010601080bd03c600f4021859b045601fc157402180da05bc020801501620084058823d00f502c600a84bb02de025c05f873b0f2623d410380b100d901ee25d816f002a01ec39d8779017e04fc0368329008622f40ad407b802a01ea067c0d90426038203dc16f00f501b611c806d02c6015404b84bb02de0054398874311b101b611c823502fe12ec0b780150fce4e5c2168743057e36b406d80cf00da047206dc01502de36b425d873b0ef21f9c9cb842d0e860afc06d903d0906488403680d881b7036c0368064846b05bc0bf8015046e08d40214237846e08e211ec0f5008508e625d816f002a19ac391814127e61bd479680f1039a1e0c082417f847205fc085423b9ace006a11cc17f019e04fc15f8335046e22fc08e42378156033a0bfc09f0012002a00cc0df025e00645b8416f82fe002400585c100361714334811d01c64884089809f046e3d8c0d4851b0c6a05bc3858064846f0ff46d881b282ff002400585c102fd05be15f816e82d705ac14e9216804300846d6408f81e6023a119d1ef214e130c8f5422d820213cc3df4227a3aa08148eb42258e92498a0ffcca7151611245dd413d813a06ea090d0b71dee048482640ff89c2024e6608092804304fc0e9811c802f15f411280170c8200841dd822d01fe4c6432c845f283206bc08d8955044e04f474d40ffa83208941dd8017004207fc4ad8417044e105409e80ff1b2907fe112822d0afa005c32092d30ae215dc14d81b903fd01be26e81f500dd07064b7897907fe25aa0dcc03302da07040dc8e0b0bd243a2116c2250afa46f2113d173018908961dc80530015087e09a81ba802f005c1dc822a802f087c0f38053020205dc6468ca3002e27ba10fc1e7044a05dc10f42258afa040481f8053012205dc4f78ca300be2ee2111c00f08c5087e0f3805316cd08760a2804482d705ac06c84e901b500161fc800484230fec002420f878e0012104c3c9000908161f2800483f70fa4002407980f200120fac3eb000907c61f7800480ff01fc00241e78b1200120f2c3e3000907861f88004839f127c00241cb87c200120e2c4930009070e1e58004837f122c00241bd897232f2003c4db000d06ee26f80068367103400341b189a2001a0d5c409000d067e332800680d30cac0344091812206a20c5c63d252d041e0838204830f05dc00441078532041a098c33502de138482e85f10261058e0b182391eb2025c020816f0e621fe40a08335017e4f740b0416382c6199400384e1017d05fe0da801a82c709140b14131826206aa0b7c17f02de)))) (q (q (ReplayFast.packedGroup 6 0x30ca053c18f12ae05d204ac4bf26ee3b9416982ad03223efa038c2d903c635ac0388ee4808300242e380a70116154c48881e702d2010404a8f7700d619dc7a74041814e079c2e38553122201fc02085c70bda061c0f18011034e0a340604041801205a42e38553122204c409e8eb115a6205425780290081029e0c385c90aa6171c16c81e70116103c05d807f13e2075c1ee89d50386029c89a40bb8b8e02ec00485530116079c1ee809500d60cd47a740a7830e078c0538154818343ec2ad91348177154c1ee80750386079c2e480bb00ea04340888169045d02ee03a81c303ce154c03f81c507ba022c05040b7838601d2001c11b000502860c9800280f7039c00140778336000a039c185000501be177800280d70bac001406785ce000a030c13b0005017e2ed800280bb0bb4001405b85ca000a02ad38508ba10440a1814503761ea405b4051808602bc01f805124d222040a8886680a3000c01f8021023202ec0c4808b02fa011c11f8009030e078c42180611f3a069c0bc81170236403c07781951a72012620780550d31011e0ba80ad203a103c34c888100a900fe2578020807b01bc49c403b8dea020a01bc21d0445002e0f480828013032c001400783b2233a001c06b00a204c402384af01160f5c005800308b2001c05d80c3035a0ecc1dd80351f56043a003c00900a2000c02384af08b204c404583d70a6e02d401b80770232001c68d403780ba020a003c047023201dc0728d348007011c257800702060144045804707ba001c0e380e5095e011408b8099006e0f5c00485370262030c0d68003016a00ec03981750351001e028808b07ae001c8c392b502e1001e04583d7006e011c257803d018e02a4003403d806e002c02881770bd6179402383dd01160f5c2578009026200f40d691af009208b201ec05107ae04c40ce82cb0a6e011c0618189037a0264961803d016a104c039803f1b260d1417e403f8a6e06a45c440378016014402383dd011612bc30a843b001e028414e8201181600dc342400b80a205dc2f2804707ba022c1eb84af02620074017803305921c1c0b68d5508b2003c74b829d0016365c028403781ca002e15a803c8013061c02f800913a227d44f281c309de002c01b83dd23dd00de02384af00a204c414e918707ba003c04681ad016a3cec7378002801738bc95a800a8013002463080d1012e066402384af00fe00dc06081cd00f500de0a1805a8013011c257805f001201d408e807f038613bc033829d07ba023479d4009808e12bc028813100120a748c3819f001e06b495a90528013011c257805f00a204c424080c1007e314406781e700fe06640cf800f008a023400480b502f23bcc0c48037006100fe0e181cd00da0234682803e8183022c03f8f4080bf040464680eb1946017c4f7405b81163b7a028c06b00a1012e0cc88e71016012c3bd82150449014604583d702ea04840c381e301160f5c023805b03d6080c8ba801d005e00cc09980c1053e0774028807302ca058c0b380cd02c1016e0c381e30116247c2f5883080a3089c79b4047827e17ac02340498006016c028855b1cc9011e04581db00420f740e880df0c1610446db8049008e07347a081fb23dd011e01081db07ba074406f860b07ae105c0988187036e01d41eb891f1aaa041c08a81a3008e288419c8a7083b700840ed85eb027d076e06f8131011643543ab93a683a3074479d81f123c107460e581fb1e71008e0c381e30052004401141cd89d213cc04b41b782ea078a0d9c1a90021000600081fe819300040644139800204e20d4c0011291069e000829680133724004419384d200220c4c00108d502be0578008830300041a3417f800240da0bbc817001105c61e2800882df0004815416b800214fa0b4c2310011059e000888c82cb000443941638002217a08bc001022d0586000890a82b7000441341539f6200220a4c0011269051e000899c828300044fb413f8cc2002209ec659001104ee32980088267194400441318c860022097c0011775042e000810a8253000445d412180020d3208ec001175d046600081a6822700044d241118002268a086c001134d04160008aba81ef000455c40f380022b02075c0011771038e0008b2281c3000415c40df8cba002206ec0011409036e0008a3a81b300044b240d7800228f2068c001177d03060b680c0819f31842768c508197000418540bd8012067c0bb88d714b902e6000800900a605dc55c4075800201d205bc15302a902c60cf80a9829a0552052c1cf013e0842051c14902a90266004848101d215f432b80eb1b920814868407b8012026411180c707464b4c01281870212078c03d857d0cae3bcc03f808312f227d42e288ce80f7009404c818703c6042406392d3074601ec00080d700a63c0403f808312f2404c4ff40998012067c46b800101fa02644d5808312f2077c03d89fe813303c404c8009012e023c92e807f033205dc00080091582290c0e981e3177e3bf477980530cae3c0204cc08f00fe04cc36b86db25761d1c04c84f500024c4c5604099a7e6286204bc00902ee324c0298009000227b40bb8c93017e2edc03f81c9150e34c40da8c9c811f023c4ec81bf13d9023e0e280b318b102369699385018d021600480232242195c89f407d84da0022039d11b22320814779404f8c6a) (q (ReplayFast.packedGroup 6 0x5c01081050292003a00bc00302161204008c51503a9003e00180f700a6042c04f8e1b0f461d5428e8635016e1572005c4e303a90026056832b1f2e057c0c483d2800b022c20781748007002400880050016003c38c877d026204f42408003053a025c0458019039a11f40c381e31d9e44fc0fa8efe801f061c114400b80163e5c002808b002d002e0048131000a04f422f800f0015005e0c08046801f00440048131000a03c407c87190efa04f4240809700060f0c23e80188017022c0248174800b017c002800f08c2118c02a8da900be003c23094190016000a007c0090262184430c819700be000c8b8800b853a061c0f180030022008c00c8ecf038a073489c400580be15f400180090116004409880e50016184430c80ed1c6a065c0618183012e006400281ed066a07340c3802122e2351c0b080848017017c2308463028a05340a5856302a9000e0cf800f0006017c1118031001e017c7ab4003801e067c004808b0022025c00d800b008a039401280750006044403f8eb48007014c00b811d0006343a012c045026a0cd403180f1006d002e00481310036004404b800b001e067c04584e7009a071c95a80e9030e05a40aa80b5004a019419581a8804b02fc15f89cf022227944f48335107a3acc663401b801e1b24013806c8017050c0054019802202fc04b8075066a0d5c33a8a68802f014c0f380908027014c66340118032138400d805f00220024045801308221b2404c80170826056422d80fb01fa1b24208809d053a04c448184131b5205740f181b30cda00940d081a50ca9009614e807b00ce0194014820d227d005e04586c90822026402f801708ce03ec0a681bd0306061c0a981551ca2011c0d985a8802f039409a808b0d92104404c83fd00be109c26680250f1649640f181b3251a019401d40138012006c0458019053a017c00882d7088a004c072802d006a005c69d80291eee423c876903500f2022406a8086806b119c3088155029e1062016c45f0069004e00d808b00320a743d48155007a002400880190036022c14e87a902aa0cac020818703c6017c0ad85ed129600b40ac841708ce004c30a81af03de16f436987ae8083004400c801b01160a743d48155065600b402f804102b2105c04c810308ce185493f81e303660194014913f1dfe078489740418032006c045829d0f52055401ec45f02ae1062016c0090036022c00c829d00be004409883dd283249a4016839d10ce00d43d4819700ee07f402d818d018900d60a58418804b017c4814019801202340078019033e006c02f8131004a4ad48c3804d1b6e071c06381ab01f603f48b88fab006a069c0dc8306804b009401bc06d0822031a012c0b10089006e0088009026204f412885eb004a1ae400d800f0446118402680a90089006e14e801b00fe3b9c7b88199039a01d200dc29d09c2020c0148f71239a085400d402584a202cc0df920b011e01d415f8335117e25ac012829d00521aec0ba4031815206ea008c011028600dc02883dd0302022c08c81871cea05ec59591710046078c059807f04b600c477e401182860624240805f002200f41e984e1008900f602883dd0302022c0c48187008e03840f181a7021204dc2e385a903d635540b9803d0382286454a807f03ce0b4a008c05f090201440a1808b0312063c027801109de1aec00587970b8e45c40d3401180a2013c2408143031e040400087970017067c0518044800b0a740e68f4d240e07ec901400180020104030805f00f90006020857d0aa6171c000800500ba061c04581e3183e01ac041801100e2002c77c81eb0386072c11086fb04822742038c1e303e207ec89585eb062e355420885ba80d7154c000800500ba307c0c381e3038a00c4035812b025a07c40fd8ff9225642e402a878480d70104002800100ba061c0e280310aa6307c0f1808b00be002c035806f1dea049433b81431dfd017600280010082017c2a9805d030e022c00881e31dfa01c460f913080e3017c2a985c70ab6070c10290f7225a35540698417222629dc4b5405d800a061c0f180410002017c2a98c1f00ba0cd40b080b7226101762a98c1f0116017c2be807f01423d2c2ad806b1e2500160da800180021724020805d00e20204045818703c60b6403f8e7f000902060c380710b920b6402e80410aa6001419a80c8800b01fc0f182d900be2a2c00281d304a231740e28efc80e3172416c805d021a11244ba405d80021724045805d00e205040ba4071886a05d202ec18700e20104000808b0b920b6402f857d0ba201fc02e8f4b00de047c85d8ef503ae025409740718116172416c807f00e207ac0c3807f008215f42e4833505a6075c09740718082017c2e480710ab6070c78980b318a901c6020805f0aa601c41ee8f6080e3010402f855300e2026c356917080e3073c19a810a80bb01fc02e8b0102e901762ad808b1e15002e776855b1df1001603f805f18662a2c0e780f503a63fec9c28efc80031724020805d065a0b6402f8553030e022c0028001019201c40408974800b01040c385c905b2017c2be85d10c6a002c086812f00fe146c0eb82d30dea156c38f87190ed21d8c6718541084e0e8c23081470009002e045818705b20174196809513e2075c0c0800b026a36a204ac245030e01fc04a81d7014e00ac07880f519aa) (ReplayFast.packedGroup 5 0x27c00581cf01ea0afc9f984570e3e1c8433487690ef2114c2fa81d70a850056005800113de073c07a80151ba6075200ac00b0002328c00484491511000e0018014805f000c41a402d8006015a014c003182d009e0018a5c804b000c4e240238006271a00ec0031865006e0018a5e8033000c618401780062982008c0031879003e0018c40801b000c61b400980060024006800b015e075c085809f00a6003c0b588ce801f0024029801b001b000c000800b0012075c08586f50e3e1da404f80531bda04e40da80d6801303440898003023a0024007810a8013000c085800101d6073c057800b01ea05ac00a82a48003000c0058009001a000408581870226034407a863502ea000c0858663033e04bc21593f30a42338c38c40018006002c0068009030e004400a8001186e324c24d804b18c1000600182450c6a000400b8039033202cc3cb80bc802f073c0018001002a094c3fc93608023061c005800d001202ac4fa400f81fe0752006c0030012002c0068187151e27d461b80d1021203d415382d525761d0c9318c92801b061c007800b0012003419a80010c6a048c33d82a70ff21fec4b892bb0f3a03d416882d50bee085c743400f830e00240058161001a003c071811301ea0b5439087790252078c06d8001039e2214093812f0022005c2f285e90f5d005e89e805f01161e9a008c0030aa601bc0089001227a4b8c02f8ad28023000c2a98d55033e177c9cf8073003a00bc01992e30fee15bc7ef807503623fe423c8ffc801f0024005834100020af40f9909f03161c9c95d91ab030e036a006c0030216000431a8009001635340c388348013000c004810b001a000431a800b03ae3532006c009001600340018f6714c9003600181b50b0634c462040098016003407880f5001e3d9c0048978801f003c00086350016003407a81d70076353438f90b101b1003e00680f10011003600585830a36027c42c400b800600340058187007e2c1a006c0bf0006002c0c38ad9161a2b9c000847f0105002e001805300162b8404f800d002e020c0e7800f0eee1d8c052400f80060044570400d8006002c570809f001e286400b800c8017000c0298019001e020c03f800b004a282456d80231005009600c800b001e020c03f809f001a0094509400d80a60034011c7db00b1002e00180530032009456d800b00062b6c04f8de90045009631a80010106003c8c18199017d008e0da82d88037010c0024019800600fa00bc07f0105003e007818701ed003e00180b90216027c00780dd0b8a05bc2a287ab0eca020c03f80a4801f061c0da800301ee0b64029810b013e386c3d5877901e6))) (q (ReplayFast.packedGroup 3 0x1dec391805303ae492a003c00b0012001c22480030002008424080af000a027c00582bf08ae03d40098974800f0004057800b0006014c0fb8d7315310016000800b015e0014006800f00a634c2002c001015e00240058005003a001c013802f054e0f7a003c00100860144004832b03aa05d4045802d0052103c2d484f3042e20f2002c009000202bc021800b000e014c03f81c90022001400b401180a634c40054007800202bc00580531a62008a000c001000e00940048001000e004400c800b00a601fc0e4801b0156002a003c001002a027c01889fb00a6001c4b9800313ce024c0ea4007801617140034031802a) (q (ReplayFast.packedGroup 1 0xafc19a802b0bc24bac768817e801f27d44f891e912e100360008051065605d4056802d00d1001e0058005013e00040108481000e075428a87770ed2) (ReplayFast.packedGroup 0 0xc3800b001200040028021015e1204003800d0006003c07a82a5003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40590 : (runProg 6 (evenMask 217) (s40590,get4 s40590 0) p40590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,Z7094,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z4903 u76 76) u127 127),(R Z7768 u28 28),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5693 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2951 121),Z6488,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z163,(R Z4284 u90 90),Z7265,Z163⟩,⟨(R u7 Z1143 7),(R Z5293 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨Z3317,Z6720,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4616 u107 107),(R Z7502 u28 28),Z493⟩,⟨Z1390,(R (R Z5399 u90 90) u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6040,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3515,Z6804,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4789 u76 76) u90 90),Z7627,(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5594 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6296,Z2669,Z2669⟩,⟨Z3719,Z6899,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u76 76) u107 107),(R Z7131 u28 28),(R u65 Z24 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5213 u107 107),Z7849,(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1995 7),Z5764,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6542 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4312 u90 90) u127 127),Z7337,(R Z268 u14 14)⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3351,Z6746,Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4647 u127 127),(R Z7528 u28 28),Z551⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5436 u112 112),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z6822,Z3569,Z3569⟩⟩,⟨⟨(R Z782 u14 14),(R Z4830 u76 76),Z7682,(R Z782 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5623 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2723,Z6354,Z2723,Z2723⟩,⟨Z3769,Z6962,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4205 u100 100),Z7198,(R u1 Z40 1)⟩,⟨(R Z1074 u93 93),Z5245,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5785 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6596,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4463,(R Z7413 u28 28),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5351 u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,Z5958,Z2306,Z2306⟩,⟨Z3390,Z6763,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z632 78),(R Z4692 u127 127),Z7566,(R u78 Z632 78)⟩,⟨(R u29 Z1566 29),Z5465,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2584,Z6180,Z2584,Z2584⟩,⟨Z3614,(R Z6845 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4861 u76 76) u112 112),Z7714,(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),Z5643,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2777 62),Z6396,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R Z6995 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,Z4246,Z7224,Z87⟩,⟨Z1110,Z5273,Z1110,Z1110⟩,⟨(R Z2183 u110 110),(R (R Z5806 u107 107) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3123 u128 128),Z6664,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4511 u100 100) u127 127),Z7466,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5381 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z5998,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,Z6785,Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4768 u76 76) u90 90),(R Z7595 u28 28),(R (R u78 Z704 78) u110 110)⟩,⟨Z1634,(R Z5490 u112 112),Z1634,Z1634⟩,⟨Z2637,Z6236,Z2637,Z2637⟩,⟨Z3653,Z6865,Z3653,Z3653⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4881 u76 76),(R Z7741 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5674 u100 100) u107 107),Z1820,Z1820⟩,⟨(R u120 Z2858 120),Z6442,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3864,(R Z7043 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3981 u76 76),Z7099,(R u1 Z10 1)⟩,⟨(R u20 Z971 20),(R Z5198 u90 90),Z7792,(R u20 Z971 20)⟩,⟨(R u102 Z1902 102),(R Z5698 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2955 121),Z6502,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4288 u90 90) u112 112),Z7281,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,(R Z5834 u127 127),Z2246,Z2246⟩,⟨Z3321,Z6727,Z3321,Z3321⟩⟩,⟨⟨Z515,Z4627,Z7510,Z515⟩,⟨Z1427,(R Z5404 u90 90),Z1427,Z1427⟩,⟨Z2455,Z6056,Z2455,Z2455⟩,⟨Z3522,(R Z6808 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4793 u76 76) u90 90),Z7632,(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5609,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u20 Z2676 20),(R Z6310 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3735,Z6923,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4024 u76 76) u112 112),Z7154,(R u65 Z28 65)⟩,⟨Z1027,Z5217,Z1027,Z1027⟩,⟨(R u57 Z2086 57),(R Z5769 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4351,(R Z7356 u28 28),(R u78 Z290 78)⟩,⟨(R u20 Z1194 20),(R Z5321 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2262,(R Z5862 u127 127),Z2262,Z2262⟩,⟨Z3359,Z6750,Z3359,Z3359⟩⟩,⟨⟨Z559,(R Z4654 u112 112),Z7535,Z559⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5441,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2541 121),Z6116,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z6829 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4836 u76 76),(R Z7690 u28 28),Z811⟩,⟨Z1726,Z5628,Z1726,Z1726⟩,⟨Z2738,(R Z6362 u28 28),Z2738,Z2738⟩,⟨Z3780,Z6969,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,Z7204,(R u1 Z44 1)⟩,⟨Z1079,(R Z5250 u100 100),Z1079,Z1079⟩,⟨Z2143,(R Z5791 u107 107),Z2143,Z2143⟩,⟨(R Z3092 u64 64),Z6614,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4478 u100 100) u107 107),Z7420,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),Z5968,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3417,Z6768,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z681 78),Z4703,Z7572,(R u78 Z681 78)⟩,⟨Z1585,Z5471,Z1585,Z1585⟩,⟨Z2602,(R Z6194 u28 28),Z2602,Z2602⟩,⟨Z3619,Z6850,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R Z4866 u76 76),Z7721,(R u65 Z856 65)⟩,⟨Z1770,(R Z5649 u127 127),Z1770,Z1770⟩,⟨Z2836,Z6408,Z2836,Z2836⟩,⟨Z3833,Z7006,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4251 u127 127),Z7242,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5278 u107 107) u112 112),Z1119,Z1119⟩,⟨(R Z2188 u110 110),(R Z5812 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3191 62),Z6694,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,Z7483,(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5385 u90 90) u107 107),Z1370,Z1370⟩,⟨Z2402,Z6005,Z2402,Z2402⟩,⟨Z3469,Z6790,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z4774 u76 76),Z7605,(R u7 Z713 7)⟩,⟨Z1640,Z5495,Z1640,Z1640⟩,⟨Z2649,Z6252,Z2649,Z2649⟩,⟨Z3663,Z6870,Z3663,Z3663⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4885 u76 76) u112 112),(R Z7747 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1827,Z1827⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6452,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3874,Z7050,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3987 u76 76) u90 90),Z7106,(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R Z5202 u90 90),Z7814,(R u20 Z977 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5704 u100 100) u127 127),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2959 121),Z6510,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4295 u90 90),Z7301,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5303,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R Z5841 u112 112),Z2250,Z2250⟩,⟨Z3326,Z6735,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),Z4632,Z7516,(R Z540 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5410 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u64 64),Z6072,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,Z6812,Z3530,Z3530⟩⟩,⟨⟨Z764,(R (R (R Z4798 u76 76) u90 90) u127 127),Z7637,Z764⟩,⟨(R u65 Z1689 65),Z5613,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2686 20),Z6324,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3754,(R Z6949 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u76 76),Z7167,(R u65 Z32 65)⟩,⟨(R u29 Z1038 29),(R Z5235 u100 100),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u57 Z2097 57),Z5774,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R Z6562 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,Z7386,(R u7 Z305 7)⟩,⟨Z1210,(R Z5342 u90 90),Z1210,Z1210⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5874,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3376,(R Z6754 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z571 u28 28),(R Z4667 u112 112),Z7548,(R Z571 u28 28)⟩,⟨(R u29 Z1555 29),(R Z5446 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u121 Z2548 121),(R Z6132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6833,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4841 u76 76) u100 100),(R Z7695 u28 28),(R u1 Z825 1)⟩,⟨Z1736,(R Z5633 u112 112),Z1736,Z1736⟩,⟨(R Z2744 u61 61),Z6372,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,Z6976,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4228 u112 112),Z7213,(R u65 Z64 65)⟩,⟨Z1086,(R Z5254 u100 100),Z1086,Z1086⟩,⟨Z2159,(R (R Z5796 u107 107) u112 112),Z2159,Z2159⟩,⟨Z3105,Z6632,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4488 u100 100) u112 112),(R Z7445 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z5980,Z2332,Z2332⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z689 78),(R Z4708 u127 127),Z7584,(R u78 Z689 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5477 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2612 u118 118),Z6204,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3637,Z6855,Z3637,Z3637⟩⟩,⟨⟨Z873,(R (R Z4870 u76 76) u107 107),Z7729,Z873⟩,⟨Z1788,(R (R Z5665 u100 100) u112 112),Z1788,Z1788⟩,⟨Z2842,Z6420,Z2842,Z2842⟩,⟨Z3841,Z7021,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4267 u90 90) u100 100),(R Z7250 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5284 u107 107) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2198,(R Z5818 u112 112),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6710,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4594 u107 107) u112 112),(R Z7491 u28 28),Z440⟩,⟨Z1376,(R (R Z5390 u90 90) u112 112),Z1376,Z1376⟩,⟨Z2412,Z6014,Z2412,Z2412⟩,⟨Z3473,Z6795,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z720 7),(R Z4778 u76 76),Z7612,(R u7 Z720 7)⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨Z2660,Z6264,Z2660,Z2660⟩,⟨Z3670,Z6878,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z922 20),(R Z4890 u76 76),(R Z7752 u28 28),(R u20 Z922 20)⟩,⟨Z1834,(R Z5683 u100 100),Z1834,Z1834⟩,⟨(R u57 Z2940 57),Z6462,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,Z7076,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4001 u76 76) u100 100),Z7121,(R u65 Z20 65)⟩,⟨(R u20 Z986 20),(R (R Z5207 u90 90) u127 127),Z7828,(R u20 Z986 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5756 u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6526,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),Z7318,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5309 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R (R Z5846 u112 112) u127 127),Z2254,Z2254⟩,⟨Z3335,Z6741,Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),Z4643,(R Z7523 u28 28),(R Z545 u107 107)⟩,⟨(R u29 Z1459 29),(R (R Z5417 u90 90) u127 127),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2507,Z6088,Z2507,Z2507⟩,⟨Z3563,Z6817,Z3563,Z3563⟩⟩,⟨⟨Z777,(R Z4809 u76 76),(R Z7648 u28 28),Z777⟩,⟨(R u65 Z1698 65),(R (R Z5618 u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2703 120),Z6344,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3759,Z6955,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u76 76),Z7182,(R u1 Z36 1)⟩,⟨Z1056,(R Z5240 u112 112),Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z5779,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6576,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,Z7404,(R u7 Z317 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5346 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2295,Z5906,Z2295,Z2295⟩,⟨Z3384,Z6758,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z618 29),Z4675,Z7561,(R u29 Z618 29)⟩,⟨Z1560,(R Z5450 u100 100),Z1560,Z1560⟩,⟨Z2563,Z6160,Z2563,Z2563⟩,⟨Z3596,(R Z6840 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4845 u76 76) u100 100),Z7706,(R u65 Z840 65)⟩,⟨(R u102 Z1755 102),Z5638,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2767 u118 118),Z6380,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3805,Z6985,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,Z7219,(R u65 Z68 65)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z2164,(R (R (R Z5801 u107 107) u112 112) u127 127),Z2164,Z2164⟩,⟨(R Z3118 u128 128),Z6648,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u100 100),(R Z7450 u28 28),(R u1 Z398 1)⟩,⟨Z1355,(R Z5376 u90 90),Z1355,Z1355⟩,⟨(R Z2342 u110 110),Z5988,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3434,Z6779,Z3434,Z3434⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4719 u127 127),(R Z7590 u28 28),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6220,Z2623,Z2623⟩,⟨Z3645,Z6860,Z3645,Z3645⟩⟩,⟨⟨Z882,(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z7735 u28 28),Z882⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5670 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2850 u56 56),Z6426,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3860,Z7032,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4278 u90 90) u107 107),(R Z7255 u28 28),(R u20 Z157 20)⟩,⟨(R u7 Z1135 7),Z5288,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z5823,Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),Z6715,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4602 u107 107),Z7498,(R Z462 u14 14)⟩,⟨Z1384,(R Z5395 u90 90),Z1384,Z1384⟩,⟨Z2423,Z6024,Z2423,Z2423⟩,⟨Z3508,Z6799,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4783 u76 76) u127 127),Z7619,(R u71 Z733 71)⟩,⟨(R Z1657 u128 128),(R Z5590 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2664,Z6280,Z2664,Z2664⟩,⟨Z3713,Z6882,Z3713,Z3713⟩⟩,⟨⟨Z954,(R Z4896 u76 76),(R Z7763 u28 28),Z954⟩,⟨(R Z1843 u40 40),(R (R Z5688 u100 100) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2947 57),Z6470,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,Z7088,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),Z7095,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z5193 u90 90),Z7779,(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5694 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2952 121),Z6492,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4285 u90 90) u112 112),Z7270,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5294 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z5830,Z2243,Z2243⟩,⟨Z3318,(R Z6721 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z499,(R (R Z4618 u107 107) u127 127),Z7505,Z499⟩,⟨Z1391,(R (R Z5401 u90 90) u112 112),Z1391,Z1391⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6044,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3517,Z6805,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4790 u76 76) u90 90) u107 107),Z7628,(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5596 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u20 Z2670 20),Z6300,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3722,Z6908,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4018 u76 76),(R Z7133 u28 28),(R u65 Z25 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5214,Z7851,(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4334 u107 107),Z7347,(R (R Z269 u14 14) u38 38)⟩,⟨Z1184,(R (R Z5318 u90 90) u107 107),Z1184,Z1184⟩,⟨Z2259,(R Z5856 u127 127),Z2259,Z2259⟩,⟨Z3352,Z6747,Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z4648 u127 127),(R Z7529 u28 28),Z553⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5437,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2530,Z6104,Z2530,Z2530⟩,⟨Z3570,Z6823,Z3570,Z3570⟩⟩,⟨⟨Z783,(R (R Z4831 u76 76) u112 112),Z7683,Z783⟩,⟨Z1712,(R Z5625 u112 112),Z1712,Z1712⟩,⟨Z2729,Z6356,Z2729,Z2729⟩,⟨Z3775,Z6964,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4206 u100 100),Z7199,(R u1 Z41 1)⟩,⟨(R Z1075 u93 93),(R Z5246 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2131 u107 107),(R Z5788 u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3048 121),Z6600,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4464,Z7416,(R u71 Z330 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5353 u90 90) u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2310,Z5960,Z2310,Z2310⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩,⟨⟨(R Z651 u93 93),Z4695,Z7567,(R Z651 u93 93)⟩,⟨(R u29 Z1568 29),(R Z5466 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2585,Z6184,Z2585,Z2585⟩,⟨Z3615,(R Z6846 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z4862 u76 76),Z7715,(R u65 Z851 65)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z6398,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z6999 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,Z4247,Z7225,Z88⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨(R Z2185 u110 110),(R Z5807 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6668,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4554 u107 107),Z7470,(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z6000,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z6786,Z3446,Z3446⟩⟩,⟨⟨Z705,(R Z4769 u76 76),(R Z7596 u28 28),Z705⟩,⟨Z1635,(R Z5492 u112 112),Z1635,Z1635⟩,⟨Z2643,Z6240,Z2643,Z2643⟩,⟨Z3656,Z6866,Z3656,Z3656⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4882 u76 76) u127 127),(R Z7742 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R (R Z5675 u100 100) u107 107),Z1821,Z1821⟩,⟨(R (R Z2877 u103 103) u127 127),Z6444,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3866,Z7044,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3982 u76 76),Z7100,(R u1 Z11 1)⟩,⟨(R u20 Z973 20),(R (R Z5199 u90 90) u107 107),Z7799,(R u20 Z973 20)⟩,⟨(R u102 Z1903 102),(R Z5700 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2956 121),Z6504,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4291 u90 90),Z7287,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),Z5299,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z5837 u127 127),Z2247,Z2247⟩,⟨Z3322,Z6729,Z3322,Z3322⟩⟩,⟨⟨Z518,Z4628,(R Z7512 u28 28),Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5406 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2458,Z6060,Z2458,Z2458⟩,⟨Z3524,Z6809,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4794 u76 76) u90 90),(R Z7633 u28 28),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z5610 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2680,(R Z6312 u28 28),Z2680,Z2680⟩,⟨Z3737,Z6926,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4026 u76 76),Z7155,(R u65 Z29 65)⟩,⟨(R u29 Z1028 29),Z5218,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u57 Z2089 57),(R Z5770 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6556 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4352,Z7364,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1196,(R Z5323 u90 90),Z1196,Z1196⟩,⟨Z2264,Z5864,Z2264,Z2264⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4655 u112 112),Z7539,Z561⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5442 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2542 121),Z6120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z6830,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4837 u76 76) u127 127),(R Z7691 u28 28),(R u1 Z814 1)⟩,⟨Z1728,Z5630,Z1728,Z1728⟩,⟨(R Z2740 u61 61),(R Z6364 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,Z6971,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4221,(R Z7205 u28 28),(R u1 Z45 1)⟩,⟨Z1080,(R (R Z5251 u100 100) u112 112),Z1080,Z1080⟩,⟨Z2149,(R Z5792 u107 107),Z2149,Z2149⟩,⟨(R (R Z3093 u28 28) u64 64),Z6620,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4480 u100 100) u107 107),Z7428,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5357 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),Z5972,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3420,(R Z6769 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z683 78),Z4704,(R Z7578 u28 28),(R u78 Z683 78)⟩,⟨(R Z1600 u93 93),(R Z5472 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2607 u118 118),(R Z6196 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3620,Z6852,Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R Z4867 u76 76) u127 127),Z7722,Z859⟩,⟨Z1773,(R Z5652 u127 127),Z1773,Z1773⟩,⟨Z2837,(R Z6410 u28 28),Z2837,Z2837⟩,⟨Z3835,Z7018,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4255 u90 90),Z7245,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5279 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2193,(R (R Z5813 u107 107) u127 127),Z2193,Z2193⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6700,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4571,Z7485,(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5386 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2403,Z6006,Z2403,Z2403⟩,⟨Z3470,Z6791,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4775 u76 76) u107 107),Z7606,(R u7 Z714 7)⟩,⟨Z1643,(R Z5498 u127 127),Z1643,Z1643⟩,⟨Z2652,(R Z6254 u28 28),Z2652,Z2652⟩,⟨Z3665,Z6871,Z3665,Z3665⟩⟩,⟨⟨Z917,(R (R Z4887 u76 76) u112 112),(R Z7748 u28 28),Z917⟩,⟨Z1828,(R (R Z5680 u100 100) u112 112),Z1828,Z1828⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6454 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3875,Z7051,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u76 76) u90 90),Z7107,(R u1 Z17 1)⟩,⟨(R u20 Z980 20),(R Z5203 u90 90),Z7819,(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5707 u100 100) u127 127),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2960 121),Z6512,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4298 u90 90),Z7309,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,(R (R Z5842 u112 112) u127 127),Z2251,Z2251⟩,⟨Z3328,Z6737,Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4635,Z7518,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5411 u90 90) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6076,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3531,Z6814,Z3531,Z3531⟩⟩,⟨⟨Z768,(R (R Z4801 u76 76) u100 100),Z7639,Z768⟩,⟨(R u65 Z1692 65),Z5615,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2693 120),Z6328,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3756,Z6950,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4034 u76 76),Z7168,(R u65 Z33 65)⟩,⟨(R u29 Z1041 29),Z5237,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u57 Z2099 57),Z5775,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R Z6564 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4422 u100 100),Z7387,(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R (R Z5343 u90 90) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5886,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3378,Z6755,Z3378,Z3378⟩⟩,⟨⟨(R Z572 u28 28),(R Z4668 u112 112),Z7549,(R Z572 u28 28)⟩,⟨(R u29 Z1556 29),(R (R Z5447 u100 100) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u121 Z2550 121),Z6136,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,Z6835,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4842 u76 76) u100 100) u112 112),(R Z7696 u28 28),(R u1 Z827 1)⟩,⟨(R u102 Z1743 102),(R Z5634 u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2761,Z6374,Z2761,Z2761⟩,⟨Z3789,Z6978,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4229,Z7216,(R u65 Z65 65)⟩,⟨Z1088,(R Z5256 u100 100),Z1088,Z1088⟩,⟨Z2160,(R (R Z5797 u107 107) u112 112),Z2160,Z2160⟩,⟨Z3106,Z6638,Z3106,Z3106⟩⟩,⟨⟨Z387,(R Z4489 u100 100),(R Z7446 u28 28),Z387⟩,⟨(R Z1312 u28 28),(R (R Z5373 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨Z3427,Z6775,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z690 78),Z4715,Z7586,(R u78 Z690 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5480 u107 107) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3641,Z6856,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4871 u76 76) u107 107),Z7731,(R u20 Z875 20)⟩,⟨Z1790,(R Z5666 u100 100),Z1790,Z1790⟩,⟨Z2843,Z6422,Z2843,Z2843⟩,⟨Z3854,Z7024,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4268 u90 90) u100 100),(R Z7251 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5285 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2200,(R Z5819 u112 112),Z2200,Z2200⟩,⟨Z3229,Z6712,Z3229,Z3229⟩⟩,⟨⟨Z443,(R (R Z4595 u107 107) u112 112),Z7494,Z443⟩,⟨Z1377,(R Z5391 u90 90),Z1377,Z1377⟩,⟨Z2413,Z6016,Z2413,Z2413⟩,⟨Z3501,(R Z6796 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4779 u76 76),Z7614,(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),(R Z5505 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2661,Z6268,Z2661,Z2661⟩,⟨Z3708,Z6879,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z926 20),(R Z4892 u76 76),(R Z7753 u28 28),(R u20 Z926 20)⟩,⟨Z1838,(R Z5685 u100 100),Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6464,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,Z7078,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4002 u76 76) u100 100),Z7122,(R u65 Z21 65)⟩,⟨(R u20 Z989 20),Z5209,Z7830,(R u20 Z989 20)⟩,⟨(R u7 Z1990 7),(R Z5759 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6528,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5312 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z5848 u112 112),Z2255,Z2255⟩,⟨Z3337,Z6742,Z3337,Z3337⟩⟩,⟨⟨Z547,Z4644,(R Z7524 u28 28),Z547⟩,⟨(R u29 Z1461 29),(R Z5431 u100 100),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6818,Z3564,Z3564⟩⟩,⟨⟨Z778,(R (R Z4826 u76 76) u100 100),(R Z7650 u28 28),Z778⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6348,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3760,Z6957,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4046 u76 76) u127 127),Z7188,(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z5241,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6580,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4448,Z7405,(R u71 Z324 71)⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨Z2297,Z5918,Z2297,Z2297⟩,⟨Z3385,Z6760,Z3385,Z3385⟩⟩,⟨⟨(R Z621 u14 14),Z4686,Z7562,(R Z621 u14 14)⟩,⟨Z1562,(R Z5452 u100 100),Z1562,Z1562⟩,⟨Z2576,Z6168,Z2576,Z2576⟩,⟨Z3610,(R Z6841 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4847 u76 76) u100 100),Z7708,(R u65 Z843 65)⟩,⟨(R u102 Z1756 102),Z5639,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2769 u118 118),Z6386,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3806,Z6986,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4238,Z7220,(R u65 Z69 65)⟩,⟨Z1105,(R Z5270 u112 112),Z1105,Z1105⟩,⟨Z2166,(R Z5802 u107 107),Z2166,Z2166⟩,⟨(R Z3119 u128 128),Z6650,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4506 u100 100),(R Z7451 u28 28),(R u1 Z402 1)⟩,⟨Z1358,(R Z5377 u90 90),Z1358,Z1358⟩,⟨(R Z2344 u110 110),(R Z5990 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,Z6780,Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4720 u127 127),(R Z7591 u28 28),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6224,Z2632,Z2632⟩,⟨Z3647,Z6861,Z3647,Z3647⟩⟩,⟨⟨Z884,(R (R Z4876 u76 76) u112 112),(R Z7737 u28 28),Z884⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5671 u100 100) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2851,Z6428,Z2851,Z2851⟩,⟨Z3861,Z7033,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4279 u90 90) u107 107),Z7258,(R u20 Z158 20)⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z5824,Z2209,Z2209⟩,⟨(R (R Z3233 u61 61) u64 64),Z6717,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4603 u107 107),Z7499,(R u78 Z473 78)⟩,⟨Z1385,(R (R Z5396 u90 90) u127 127),Z1385,Z1385⟩,⟨Z2425,Z6028,Z2425,Z2425⟩,⟨Z3509,Z6800,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4784 u76 76) u90 90),Z7620,(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),(R (R Z5591 u100 100) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2665,Z6284,Z2665,Z2665⟩,⟨Z3715,Z6883,Z3715,Z3715⟩⟩,⟨⟨Z958,(R (R Z4897 u76 76) u127 127),(R Z7764 u28 28),Z958⟩,⟨(R Z1844 u40 40),(R (R Z5689 u100 100) u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6472,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3883,Z7091,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3939 u107 107),Z7096,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5195 u90 90),Z7785,(R Z968 u84 84)⟩,⟨(R Z1895 u38 38),(R Z5696 u100 100),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2953 121),(R Z6496 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4286 u90 90) u112 112),Z7274,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5296 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,(R Z5831 u127 127),Z2244,Z2244⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R Z4619 u107 107) u127 127),Z7506,Z503⟩,⟨Z1392,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1392,Z1392⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6048,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3519,Z6806,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4791 u76 76) u90 90),Z7630,(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),(R (R Z5597 u100 100) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2674,Z6304,Z2674,Z2674⟩,⟨Z3725,Z6911,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4019 u76 76),Z7139,(R u65 Z26 65)⟩,⟨Z1023,(R Z5215 u112 112),Z7852,Z1023⟩,⟨(R u7 Z1997 7),(R Z5767 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6546 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4335 u107 107),(R Z7354 u28 28),(R Z270 u38 38)⟩,⟨(R u20 Z1187 20),(R Z5319 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2260,Z5858,Z2260,Z2260⟩,⟨Z3353,Z6748,Z3353,Z3353⟩⟩,⟨⟨Z555,(R Z4650 u112 112),(R Z7530 u28 28),Z555⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5438,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6108,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z6825,Z3572,Z3572⟩⟩,⟨⟨(R u78 Z787 78),(R Z4832 u76 76),Z7684,(R u78 Z787 78)⟩,⟨Z1714,Z5626,Z1714,Z1714⟩,⟨Z2731,Z6358,Z2731,Z2731⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4208 u100 100),Z7200,(R u1 Z42 1)⟩,⟨Z1076,(R Z5248 u100 100),Z1076,Z1076⟩,⟨Z2136,(R (R Z5789 u107 107) u112 112),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6602,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4474 u100 100),Z7417,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2313,Z5962,Z2313,Z2313⟩,⟨Z3413,Z6766,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z679 78),Z4696,(R Z7568 u28 28),(R u78 Z679 78)⟩,⟨(R u29 Z1569 29),Z5467,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2586,Z6188,Z2586,Z2586⟩,⟨Z3616,(R Z6847 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),(R Z4863 u76 76),Z7716,(R u65 Z853 65)⟩,⟨Z1766,(R Z5646 u127 127),Z1766,Z1766⟩,⟨(R u62 Z2790 62),Z6400,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,Z7002,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,Z7240,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5276 u127 127),Z1114,Z1114⟩,⟨Z2186,(R Z5809 u107 107),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6672,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4559,Z7472,(R u65 Z424 65)⟩,⟨Z1368,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1368,Z1368⟩,⟨(R u62 Z2360 62),Z6002,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z6787,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R Z4771 u76 76),Z7598,(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5493 u112 112) u127 127),Z1637,Z1637⟩,⟨Z2645,Z6244,Z2645,Z2645⟩,⟨Z3658,Z6867,Z3658,Z3658⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4883 u76 76) u112 112),(R Z7745 u28 28),(R Z913 u84 84)⟩,⟨Z1822,(R (R Z5676 u100 100) u107 107),Z1822,Z1822⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6446,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3868,Z7047,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),Z7101,(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R Z5200 u90 90),Z7801,(R u20 Z974 20)⟩,⟨(R u102 Z1905 102),(R (R Z5701 u100 100) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2957 121),Z6506,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R Z4292 u90 90),Z7288,Z194⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z5838 u112 112),Z2248,Z2248⟩,⟨Z3323,Z6731,Z3323,Z3323⟩⟩,⟨⟨Z519,Z4630,Z7513,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,(R Z6064 u28 28),Z2461,Z2461⟩,⟨Z3525,Z6810,Z3525,Z3525⟩⟩,⟨⟨Z754,(R (R Z4795 u76 76) u90 90),Z7634,Z754⟩,⟨(R u1 Z1677 1),Z5611,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u20 Z2681 20),Z6316,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3739,Z6929,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4030 u76 76),Z7156,(R u65 Z30 65)⟩,⟨(R u29 Z1032 29),Z5220,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u57 Z2091 57),(R Z5772 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),(R Z6558 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4354,Z7377,(R u102 (R u78 Z293 78) 102)⟩,⟨(R u20 Z1199 20),(R (R Z5326 u90 90) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z5868 u127 127),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3373,Z6752,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4665 u112 112),Z7542,Z564⟩,⟨Z1553,(R Z5444 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6124,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z6831,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4839 u76 76) u100 100),(R Z7693 u28 28),(R u1 Z817 1)⟩,⟨(R Z1734 u38 38),(R Z5631 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2741 u61 61),Z6368,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3783,(R Z6972 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4225 u112 112),Z7207,(R u65 Z62 65)⟩,⟨Z1082,(R Z5252 u100 100),Z1082,Z1082⟩,⟨Z2151,(R Z5794 u107 107),Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),Z6622,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4484 u100 100),Z7437,(R u7 Z339 7)⟩,⟨Z1296,(R (R Z5358 u90 90) u100 100),Z1296,Z1296⟩,⟨(R Z2320 u61 61),Z5974,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3422,Z6770,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z684 78),(R Z4706 u127 127),Z7581,(R u78 Z684 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5474 u107 107) u112 112),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2608 u118 118),Z6200,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3632,Z6853,Z3632,Z3632⟩⟩,⟨⟨Z864,(R (R Z4868 u76 76) u107 107),Z7727,Z864⟩,⟨Z1776,(R (R Z5663 u100 100) u107 107),Z1776,Z1776⟩,⟨Z2839,(R Z6412 u28 28),Z2839,Z2839⟩,⟨Z3837,Z7019,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4263 u90 90),Z7246,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5280 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2194,(R (R Z5816 u107 107) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3199 126),Z6704,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u107 107),Z7486,(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5388 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2404,Z6008,Z2404,Z2404⟩,⟨Z3471,Z6793,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4776 u76 76),Z7608,(R u7 Z716 7)⟩,⟨Z1644,Z5499,Z1644,Z1644⟩,⟨Z2657,(R Z6256 u28 28),Z2657,Z2657⟩,⟨Z3666,Z6872,Z3666,Z3666⟩⟩,⟨⟨(R u20 Z918 20),(R (R (R Z4888 u76 76) u112 112) u127 127),(R Z7750 u28 28),(R u20 Z918 20)⟩,⟨Z1832,(R Z5681 u100 100),Z1832,Z1832⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6456 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3876,Z7062,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u76 76),Z7116,(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z5204 u90 90),Z7822,(R u20 Z982 20)⟩,⟨(R u102 Z1957 102),(R (R Z5754 u107 107) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2961 121),Z6518,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4300 u90 90),(R Z7310 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5306 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,(R Z5843 u112 112),Z2252,Z2252⟩,⟨Z3331,(R Z6738 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4636,Z7520,(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5413 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6080,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3534,Z6815,Z3534,Z3534⟩⟩,⟨⟨Z775,(R (R Z4806 u76 76) u112 112),Z7641,Z775⟩,⟨(R u65 Z1694 65),(R Z5616 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,Z6336,Z2694,Z2694⟩,⟨Z3757,Z6952,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4035 u76 76),Z7170,(R u65 Z34 65)⟩,⟨Z1046,(R Z5238 u107 107),Z1046,Z1046⟩,⟨(R u57 Z2100 57),Z5777,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3029 57),(R Z6568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4434 u107 107),(R Z7401 u28 28),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),(R Z5344 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z5890,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3380,Z6756,Z3380,Z3380⟩⟩,⟨⟨Z599,(R (R Z4670 u112 112) u127 127),Z7550,Z599⟩,⟨(R u29 Z1557 29),(R Z5448 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u121 Z2551 121),Z6138,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z6837,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4843 u76 76) u100 100),Z7699,(R u1 Z828 1)⟩,⟨(R u102 Z1744 102),(R Z5636 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2764,Z6376,Z2764,Z2764⟩,⟨Z3801,Z6980,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R Z7217 u28 28),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R Z5257 u100 100) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R (R Z5798 u107 107) u112 112),Z2161,Z2161⟩,⟨Z3107,Z6644,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4494 u100 100),(R Z7447 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5374 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z5984,Z2336,Z2336⟩,⟨Z3430,Z6776,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z692 78),Z4716,(R Z7588 u28 28),(R u78 Z692 78)⟩,⟨Z1606,(R Z5481 u112 112),Z1606,Z1606⟩,⟨Z2619,Z6208,Z2619,Z2619⟩,⟨Z3642,Z6857,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4872 u76 76) u107 107),(R Z7733 u28 28),(R u20 Z877 20)⟩,⟨Z1791,(R Z5667 u100 100),Z1791,Z1791⟩,⟨(R Z2848 u56 56),Z6424,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z7025,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R Z4274 u90 90),(R Z7253 u28 28),Z141⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨Z2204,(R Z5821 u112 112),Z2204,Z2204⟩,⟨Z3230,Z6713,Z3230,Z3230⟩⟩,⟨⟨Z456,(R Z4598 u107 107),Z7495,Z456⟩,⟨Z1378,(R Z5392 u90 90),Z1378,Z1378⟩,⟨Z2415,Z6020,Z2415,Z2415⟩,⟨Z3503,Z6797,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4780 u76 76),Z7615,(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),(R Z5588 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2662,Z6270,Z2662,Z2662⟩,⟨Z3710,Z6880,Z3710,Z3710⟩⟩,⟨⟨Z928,(R (R Z4893 u76 76) u127 127),(R Z7755 u28 28),Z928⟩,⟨(R Z1839 u40 40),(R (R Z5686 u100 100) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2945 57),Z6466,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,Z7080,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4004 u76 76) u100 100),Z7126,(R u65 Z22 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5210 u100 100),Z7831,(R (R u20 Z991 20) u28 28)⟩,⟨(R u7 Z1992 7),(R Z5761 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6532,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4309 u90 90) u127 127),Z7323,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5314 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R (R Z5849 u112 112) u127 127),Z2256,Z2256⟩,⟨Z3339,Z6744,Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4645 u127 127),(R Z7525 u28 28),Z548⟩,⟨(R u29 Z1464 29),Z5433,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u57 Z2512 57),Z6094,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z6819 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z779 u14 14),(R Z4828 u76 76),Z7671,(R Z779 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5620 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z6350,Z2719,Z2719⟩,⟨Z3762,Z6960,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4201,(R Z7192 u28 28),(R u1 Z38 1)⟩,⟨Z1072,Z5242,Z1072,Z1072⟩,⟨(R u121 Z2119 121),(R Z5782 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6588,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4451,Z7407,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5348 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,Z5950,Z2299,Z2299⟩,⟨Z3386,Z6761,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z626 78),Z4687,Z7563,(R u78 Z626 78)⟩,⟨Z1563,(R (R Z5453 u100 100) u127 127),Z1563,Z1563⟩,⟨Z2581,Z6172,Z2581,Z2581⟩,⟨Z3611,(R Z6842 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4848 u76 76) u100 100) u127 127),Z7710,(R u65 Z845 65)⟩,⟨(R u102 Z1757 102),Z5641,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2770 u118 118),Z6392,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3809,Z6988,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,Z7221,(R u65 Z70 65)⟩,⟨Z1107,Z5271,Z1107,Z1107⟩,⟨Z2171,(R Z5803 u107 107),Z2171,Z2171⟩,⟨(R Z3120 u128 128),Z6652,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4508 u100 100),Z7455,(R u1 Z405 1)⟩,⟨Z1361,(R Z5378 u90 90),Z1361,Z1361⟩,⟨(R Z2345 u110 110),(R Z5992 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,Z6782,Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4731 u127 127),(R Z7593 u28 28),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5487 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z6228,Z2634,Z2634⟩,⟨Z3649,Z6862,Z3649,Z3649⟩⟩,⟨⟨Z897,(R Z4877 u76 76),(R Z7738 u28 28),Z897⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5672 u100 100) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2852 120),Z6434,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3862,Z7035,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4282 u90 90),Z7259,(R u20 Z160 20)⟩,⟨(R u7 Z1139 7),(R Z5291 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨(R (R Z3234 u61 61) u64 64),Z6718,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4604 u107 107),Z7500,(R u78 Z484 78)⟩,⟨Z1388,(R (R Z5397 u90 90) u112 112),Z1388,Z1388⟩,⟨Z2427,Z6032,Z2427,Z2427⟩,⟨Z3510,Z6802,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4786 u76 76) u90 90),Z7621,(R u71 Z739 71)⟩,⟨Z1659,(R Z5592 u100 100),Z1659,Z1659⟩,⟨Z2666,Z6288,Z2666,Z2666⟩,⟨Z3716,Z6888,Z3716,Z3716⟩⟩,⟨⟨Z961,(R Z4899 u76 76),(R Z7765 u28 28),Z961⟩,⟨Z1871,(R (R Z5691 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6484,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,Z7092,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R Z7097 u28 28),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5196 u90 90) u100 100),Z7791,Z969⟩,⟨Z1897,(R (R Z5697 u100 100) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4287 u90 90) u112 112),Z7276,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5297 u112 112) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z5833,Z2245,Z2245⟩,⟨Z3320,Z6725,Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z4623 u112 112),Z7508,Z514⟩,⟨Z1393,(R Z5403 u90 90),Z1393,Z1393⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6052,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3521,Z6807,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4792 u76 76) u90 90) u112 112),Z7631,(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5608 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2675 20),Z6308,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3733,Z6916,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4022 u76 76) u112 112),Z7141,(R u65 Z27 65)⟩,⟨(R u29 Z1025 29),Z5216,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2083,(R Z5768 u112 112),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4347,(R Z7355 u28 28),(R (R Z271 u14 14) u38 38)⟩,⟨(R u20 Z1193 20),(R (R Z5320 u90 90) u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2261,(R Z5859 u127 127),Z2261,Z2261⟩,⟨Z3355,Z6749,Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4652 u112 112),Z7533,Z557⟩,⟨(R u126 Z1541 126),Z5439,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),Z6112,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z6826,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z4834 u76 76),(R Z7689 u28 28),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1720,Z5627,Z1720,Z1720⟩,⟨Z2735,Z6360,Z2735,Z2735⟩,⟨Z3778,Z6968,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4213,Z7202,(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5249 u100 100) u107 107),Z1077,Z1077⟩,⟨Z2141,(R Z5790 u107 107),Z2141,Z2141⟩,⟨Z3071,Z6604,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4477 u100 100) u107 107),Z7419,(R u7 Z335 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5355 u90 90) u100 100),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2316 u61 61),Z5964,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3415,Z6767,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z680 78),Z4702,Z7569,(R u78 Z680 78)⟩,⟨Z1578,Z5469,Z1578,Z1578⟩,⟨Z2589,Z6192,Z2589,Z2589⟩,⟨Z3618,Z6849,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R Z4864 u76 76),Z7719,(R u65 Z854 65)⟩,⟨Z1767,Z5648,Z1767,Z1767⟩,⟨Z2825,Z6404,Z2825,Z2825⟩,⟨Z3830,Z7003,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4250 u127 127),Z7241,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5277 u107 107),Z1116,Z1116⟩,⟨(R Z2187 u110 110),(R (R Z5810 u107 107) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 Z3189 62),Z6690,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4562 u112 112),Z7477,(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5384 u90 90) u107 107),Z1369,Z1369⟩,⟨Z2401,Z6004,Z2401,Z2401⟩,⟨Z3449,Z6789,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4772 u76 76) u100 100),Z7599,(R u7 Z710 7)⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨Z2646,Z6248,Z2646,Z2646⟩,⟨Z3661,Z6868,Z3661,Z3661⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4884 u76 76) u112 112),(R Z7746 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,(R (R Z5678 u100 100) u107 107),Z1826,Z1826⟩,⟨(R u120 Z2911 120),Z6448,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3873,Z7049,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u76 76) u90 90),Z7105,(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R (R Z5201 u90 90) u112 112),Z7813,(R u20 Z976 20)⟩,⟨(R Z1923 u103 103),(R Z5703 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2958 121),Z6508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),Z7290,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5302 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,(R Z5839 u112 112),Z2249,Z2249⟩,⟨Z3324,Z6732,Z3324,Z3324⟩⟩,⟨⟨Z531,Z4631,Z7515,Z531⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5408 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6068,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3528,Z6811,Z3528,Z3528⟩⟩,⟨⟨Z758,(R (R Z4797 u76 76) u90 90),Z7636,Z758⟩,⟨(R u1 Z1678 1),Z5612,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u20 Z2682 20),Z6320,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3741,Z6931,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4031 u76 76),Z7161,(R u65 Z31 65)⟩,⟨(R u29 Z1034 29),(R Z5221 u127 127),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u57 Z2095 57),(R (R Z5773 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4356,Z7385,(R u7 Z304 7)⟩,⟨(R Z1206 u56 56),(R (R Z5340 u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5871 u127 127),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3375,Z6753,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),(R Z4666 u112 112),Z7543,(R Z569 u28 28)⟩,⟨(R u29 Z1554 29),(R (R Z5445 u100 100) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6832,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7694 u28 28),(R u1 Z823 1)⟩,⟨(R Z1735 u38 38),(R Z5632 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2743 u61 61),Z6370,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3784,Z6975,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4227 u112 112),Z7211,(R u65 Z63 65)⟩,⟨Z1083,(R Z5253 u100 100),Z1083,Z1083⟩,⟨Z2157,(R (R Z5795 u107 107) u127 127),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),Z6628,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4486 u100 100) u112 112),Z7438,(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5361 u90 90) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2321 u61 61),Z5976,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z686 78),(R Z4707 u127 127),Z7582,(R u78 Z686 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5476 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2611 u118 118),Z6202,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3633,Z6854,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z866 20),(R (R (R Z4869 u76 76) u107 107) u112 112),Z7728,(R u20 Z866 20)⟩,⟨Z1787,(R Z5664 u100 100),Z1787,Z1787⟩,⟨Z2840,Z6416,Z2840,Z2840⟩,⟨Z3840,Z7020,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4264 u90 90),(R Z7249 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5283 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,(R Z5817 u112 112),Z2196,Z2196⟩,⟨(R u126 Z3206 126),Z6708,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4591 u107 107),Z7490,Z436⟩,⟨Z1375,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1375,Z1375⟩,⟨Z2407,Z6013,Z2407,Z2407⟩,⟨Z3472,Z6794,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4777 u76 76) u112 112),Z7610,(R u7 Z719 7)⟩,⟨Z1646,(R Z5502 u127 127),Z1646,Z1646⟩,⟨Z2658,Z6260,Z2658,Z2658⟩,⟨Z3668,Z6873,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z919 20),(R Z4889 u76 76),(R Z7751 u28 28),(R u20 Z919 20)⟩,⟨Z1833,(R Z5682 u100 100),Z1833,Z1833⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R Z7072 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u76 76),Z7120,(R u65 Z19 65)⟩,⟨(R u20 Z983 20),(R Z5206 u90 90),Z7827,(R u20 Z983 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5755 u107 107),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2962 121),Z6524,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),Z7314,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,(R Z5845 u112 112),Z2253,Z2253⟩,⟨Z3333,Z6739,Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4641,(R Z7522 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u29 Z1458 29),(R (R Z5414 u90 90) u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6086,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3550,Z6816,Z3550,Z3550⟩⟩,⟨⟨Z776,(R Z4807 u76 76),(R Z7646 u28 28),Z776⟩,⟨(R u65 Z1695 65),(R Z5617 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2697 120),Z6340,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3758,Z6953,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z7172,Z35⟩,⟨Z1053,Z5239,Z1053,Z1053⟩,⟨(R u57 Z2102 57),(R Z5778 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3030 57),Z6572,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4435 u107 107),Z7403,(R u7 Z310 7)⟩,⟨(R u120 Z1223 120),(R (R Z5345 u90 90) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5902,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4671 u112 112) u127 127),Z7555,(R u29 Z615 29)⟩,⟨Z1558,(R Z5449 u100 100),Z1558,Z1558⟩,⟨Z2560,Z6148,Z2560,Z2560⟩,⟨Z3595,(R Z6839 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4844 u76 76) u100 100),Z7705,(R u1 Z830 1)⟩,⟨Z1746,(R (R Z5637 u112 112) u127 127),Z1746,Z1746⟩,⟨(R Z2766 u118 118),Z6378,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3803,(R Z6982 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,Z7218,(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z5268 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2162,(R (R Z5800 u107 107) u112 112),Z2162,Z2162⟩,⟨Z3117,Z6646,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),(R Z4495 u100 100),(R Z7449 u28 28),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5375 u90 90) u112 112),Z1341,Z1341⟩,⟨Z2339,Z5986,Z2339,Z2339⟩,⟨Z3433,Z6777,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z695 78),(R Z4718 u127 127),(R Z7589 u28 28),(R u78 Z695 78)⟩,⟨Z1614,Z5482,Z1614,Z1614⟩,⟨Z2620,Z6212,Z2620,Z2620⟩,⟨Z3644,Z6859,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4874 u76 76) u107 107),(R Z7734 u28 28),(R u20 Z879 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5668 u100 100),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2849 u56 56),Z6425,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3859,Z7031,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4275 u90 90),(R Z7254 u28 28),(R u20 Z155 20)⟩,⟨(R u7 Z1132 7),Z5287,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2206,(R (R Z5822 u112 112) u127 127),Z2206,Z2206⟩,⟨Z3231,Z6714,Z3231,Z3231⟩⟩,⟨⟨(R Z461 u14 14),(R Z4600 u107 107),Z7497,(R Z461 u14 14)⟩,⟨Z1379,(R Z5393 u90 90),Z1379,Z1379⟩,⟨Z2420,Z6022,Z2420,Z2420⟩,⟨Z3505,Z6798,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4782 u76 76),Z7616,(R u7 Z725 7)⟩,⟨(R Z1656 u128 128),(R (R Z5589 u100 100) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2663,Z6272,Z2663,Z2663⟩,⟨Z3712,Z6881,Z3712,Z3712⟩⟩,⟨⟨Z943,(R Z4894 u76 76),(R Z7757 u28 28),Z943⟩,⟨Z1842,(R (R Z5687 u100 100) u112 112),Z1842,Z1842⟩,⟨(R u57 Z2946 57),Z6468,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R Z7085 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u76 76),Z7127,(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5212,Z7838,(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1993 7),Z5762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4311 u90 90) u127 127),Z7326,Z247⟩,⟨Z1177,(R (R Z5315 u90 90) u100 100),Z1177,Z1177⟩,⟨Z2257,(R (R Z5852 u112 112) u127 127),Z2257,Z2257⟩,⟨Z3341,Z6745,Z3341,Z3341⟩⟩,⟨⟨Z550,(R Z4646 u127 127),(R Z7527 u28 28),Z550⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5435,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6096,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z6820,Z3568,Z3568⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4829 u76 76) u107 107),Z7676,(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5621 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2722,Z6352,Z2722,Z2722⟩,⟨Z3763,(R Z6961 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4203,Z7196,(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),Z5243,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2126 121),Z5784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6592,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,Z7409,(R u71 Z327 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5350 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2304,Z5956,Z2304,Z2304⟩,⟨Z3388,Z6762,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z629 78),Z4688,Z7564,(R u78 Z629 78)⟩,⟨(R u29 Z1564 29),(R Z5464 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2582,Z6176,Z2582,Z2582⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4859 u76 76) u107 107),Z7712,(R u65 Z847 65)⟩,⟨Z1758,(R Z5642 u127 127),Z1758,Z1758⟩,⟨Z2771,Z6394,Z2771,Z2771⟩,⟨Z3821,Z6990,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,Z7223,(R u65 Z71 65)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨Z2177,(R Z5805 u107 107),Z2177,Z2177⟩,⟨Z3121,Z6658,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4510 u100 100) u127 127),Z7461,(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5380 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),Z5996,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R Z6783 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4732 u127 127),(R Z7594 u28 28),(R (R u78 Z703 78) u110 110)⟩,⟨Z1633,(R Z5488 u112 112),Z1633,Z1633⟩,⟨Z2635,Z6232,Z2635,Z2635⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩,⟨⟨Z909,(R Z4879 u76 76),(R Z7739 u28 28),Z909⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2855 120),Z6440,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3863,Z7039,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4283 u90 90),Z7261,(R u20 Z161 20)⟩,⟨(R u7 Z1141 7),(R Z5292 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R Z5827 u127 127),Z2212,Z2212⟩,⟨(R (R Z3235 u61 61) u64 64),Z6719,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4614 u107 107),Z7501,(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5398 u90 90) u112 112),Z1389,Z1389⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6036,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3512,Z6803,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4787 u76 76) u90 90) u100 100),Z7622,(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5593 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3718,Z6895,Z3718,Z3718⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4900 u76 76) u127 127),(R Z7767 u28 28),(R Z964 u84 84)⟩,⟨Z1885,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6486,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3885,Z7093,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40590 ok40590)
