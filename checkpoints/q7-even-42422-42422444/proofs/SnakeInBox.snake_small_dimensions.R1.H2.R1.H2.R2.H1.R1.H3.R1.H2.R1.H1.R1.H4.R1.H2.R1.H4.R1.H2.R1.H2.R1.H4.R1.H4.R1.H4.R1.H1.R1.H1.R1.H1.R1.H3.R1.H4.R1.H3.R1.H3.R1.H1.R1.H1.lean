import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 981890277923356712) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 134700107169812) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 747678907372978196) (lf 6778806307) (lf 6778806307))) (node (node (lf 79791760605864921497911300) (lf 3539307) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 9372026947921477763116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 134703329247300) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 972868789714862112) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 126453166161960) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 15435874404) (lf 4228243495) (lf 4228243495)) (node (lf 186922681532436) (lf 7305631303900850290696) (lf 186922681532436) (lf 186922681532436)) (node (lf 2040053) (lf 7305703380186586021930) (lf 2040053) (lf 2040053))) (node (node (lf 12416360585) (lf 1008923970718318603) (lf 12416360585) (lf 12416360585)) (node (lf 105015642742935) (lf 1053968763756265544) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 7453151215494289850380) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227913))) (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 105564659515436) (lf 10805813393) (lf 10805813393)) (node (lf 46734143692867) (lf 1103473178505953306) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 8781541973183208931348) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1333091880732508168) (lf 119859653066816) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695823) (lf 1103492972668338246) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 891800692518862880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013707411) (lf 589835) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688745) (lf 9371810780636921724982) (lf 62125695688745) (lf 62125695688745)) (node (lf 65427317907479) (lf 765686708812726280) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130743) (lf 891809488611885104) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 128649974808587) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 1117012562409193562) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701915) (lf 7305631306099873546252) (lf 69825498701915) (lf 69825498701915)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 7822284272944942678060) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 1103478676735262756) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 101165136740374) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385031) (lf 3473791) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 16643981384) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7305541231908302716936) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 999900283352629284) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537312389) (lf 15436177510) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 1144019866924679232) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 7305766411889671651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007261) (lf 118760544862278) (lf 2007261) (lf 2007261))) (node (node (lf 2214830093) (lf 123155772080156) (lf 2214830093) (lf 2214830093)) (node (lf 96114251527134608588390430) (lf 134702523547656) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862863) (lf 855760900383555596) (lf 140202833862863) (lf 140202833862863)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 9371900847131911159852) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477224663142154308) (lf 134704671277094) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13355938164155175485482) (lf 828753601236353050) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433759) (lf 963856091224653852) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 131955757547606) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 828744803935240200) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 882806693175001126) (lf 974947) (lf 974947))) (node (node (lf 14429708439) (lf 105557948629003) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 1035933474257403968) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 118756383260680) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1148553160883421374) (lf 972886384317087812) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846487) (lf 963864884028997672) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 134702523580428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332689952801) (lf 693635711844433940) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)))) (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1117009263874179112) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 1103472078725873686) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 792714903646765076) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906463941) (lf 16443441336) (lf 15906463941) (lf 15906463941)) (node (lf 69826572574827) (lf 972874287273082912) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 11543085063) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 17046683748) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 6493992579054663139336) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 891806190077001770) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942537) (lf 119853479051275) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925158) (lf 8486466160781729382484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 8781316788803793485836) (lf 15101305051) (lf 15101305051)) (lf 3178765))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 119858310889516) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021381) (lf 1103472079396962336) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911075) (lf 972865490508840982) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 128655746220096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1103512763877933126) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 118757993873440) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 792708306576998408) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 8781650074967428808752) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 1080992562489983082) (lf 14698127515) (lf 14698127515)) (node (lf 12752076954) (lf 9371981940512506298464) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701903) (lf 972867688861040652) (lf 69825498701903) (lf 69825498701903)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8486367059599694495788) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1103490771363348516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1966310) (lf 7453376400973216923670) (lf 1966310) (lf 1966310))) (node (node (lf 81605370723245044590002182) (lf 1105931) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 5682263782215928414216) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762097385646) (lf 882795692287361060) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954848892909928580) (lf 15704612970) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061472918) (lf 7453367386077380771848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826438225983) (lf 118760813297738) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114341567) (lf 1103492968507588616) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099679) (lf 972886380558991372) (lf 122610245099679) (lf 122610245099679)) (lf 3195173))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 11544076450) (lf 8855401020266358947884) (lf 11544076450) (lf 11544076450)) (node (lf 58829174300739) (lf 134702523826218) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 7305793443383040573466) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 327687) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 14630551642) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 972859992011096072) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 118759605190694) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 117656804573256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 8855473088855513284672) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1071975467697684488) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 1071975471724216388) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 589864) (lf 4228112411) (lf 4228112411)) (node (lf 4362477601) (lf 134704671064076) (lf 4362477601) (lf 4362477601)) (node (lf 123710025212121) (lf 7305631310497920057364) (lf 123710025212121) (lf 123710025212121)) (lf 3522861)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 1053959967663112232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 1103486372377247766) (lf 15235326147) (lf 15235326147)) (node (lf 1053968771877191842) (lf 7305766418486741418004) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 614411) (lf 3441009) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832672909) (lf 134702925742142) (lf 14832672909) (lf 14832672909)) (node (lf 69826438324327) (lf 118759605141536) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 981879282806915079) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 972867688592605192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 891813893100847152) (lf 8523800663) (lf 8523800663))) (node (node (lf 972865490509791368) (lf 1035951068658057312) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 9371981933915436531796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 6051225687487578062860) (lf 15101305045) (lf 15101305045)) (lf 3293453))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 128654404042796) (lf 15101075617) (lf 15101075617)) (node (lf 14295801989) (lf 1103486373048336416) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 828753600967917590) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3539321) (lf 10537246853) (lf 10537246853)) (node (lf 129204361732267) (lf 14227767368) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 134706147213392) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 7305676355290286866468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 981884781036519478) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881943) (lf 882806691161735176) (lf 122610110881943) (lf 122610110881943)) (node (lf 25233924214) (lf 891820490707484740) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 532509) (lf 1103463281693196296) (lf 532509) (lf 532509)) (node (lf 105785658228184424395685918) (lf 747674509326467084) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 963864884029227052) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1103503965503078436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 118757322784790) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 131950455947275) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 131955623329876) (lf 3288702989) (lf 3288702989)) (node (lf 12396644407632502259728) (lf 828743704423596040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 202317723713616) (lf 8191246171619522560036) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47832447049751) (lf 16643981319) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 8486466149786613104704) (lf 3691405347) (lf 3691405347)) (node (lf 14564384981) (lf 8781532959386884407304) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884026638398) (lf 130854232637520) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506572181645) (lf 8043735265026314502172) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117023) (lf 1103512759717183496) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699579551) (lf 1071933684510752780) (lf 140202699579551) (lf 140202699579551)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 11544076420) (lf 9371927868729675431980) (lf 11544076420) (lf 11544076420)) (node (lf 12175328519692063694858) (lf 134704671309866) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1071986469458690218) (lf 118757591220250) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5435957261) (lf 100059182333963) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7305604282303086018568) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 882796791798988838) (lf 2007219) (lf 2007219))) (node (node (lf 10805764233) (lf 9060515912) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957927) (lf 9372026958916594040896) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 6051198665889813790732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 999917877820375110) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 1103472078591655956) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 6125057704176870785044) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 1117021358502264872) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 134704671146006) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 7453376399873705295892) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (node (lf 129755929673868) (lf 134703328395332) (lf 129755929673868) (lf 129755929673868)) (node (lf 110620845065368920025317422) (lf 7305793446681575456800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422740499) (lf 12886007872) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 747672310303211528) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 7305766433879904206896) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320413320) (lf 1117015860944044043) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711688377) (lf 8855446079352376918102) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 693631313797922828) (lf 14832803997) (lf 14832803997)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 134704671227936) (lf 56629748359235) (lf 56629748359235)) (node (lf 15503777959) (lf 7305703369191469744150) (lf 15503777959) (lf 15503777959))) (node (node (lf 139275) (lf 3359103) (lf 139275) (lf 139275)) (node (lf 11745452195) (lf 819272) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 5903588682303826657288) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 882806693040783396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981046450943836164) (lf 1106020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607919) (lf 9372026953419035902006) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 118759604944904) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 999906881764573252) (lf 16712130745) (lf 16712130745))) (node (node (lf 15944730714125) (lf 10469572636) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1103472077786349576) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 7305703363693911605260) (lf 123710025195679) (lf 123710025195679)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7896161321232462676012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7305631313796454940698) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 10470088732) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 123159664394326) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 666607517010395144) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 828759099599880230) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279781031942) (lf 17046757502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 8634058116775067467840) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 8191246156226359771144) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271902) (lf 972885284402790462) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 1103469879031496716) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 6051225691885624573972) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408169))) (node (node (node (lf 40134925950981) (lf 3391851) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540153895) (lf 8634112148975479734316) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772278987) (lf 1103492971191943216) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 972867690203217952) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288604689) (lf 117656804573224) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 128657893703776) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 6125039683181291503624) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 909818389563260966) (lf 1859795) (lf 1859795))) (node (node (lf 14563860617) (lf 116554944118795) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 1144031961552699464) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 828743704692031500) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 130856380121168) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 16107044904) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272032) (lf 1103486372243030036) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859683) (lf 738671708118220820) (lf 1859683) (lf 1859683)) (lf 3473719))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 1008911876090232872) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 134704671129620) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 972868788909555732) (lf 7181492323) (lf 7181492323))) (node (node (lf 9740205152082650513412) (lf 3162479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88859811120682653817520134) (lf 105565330604086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 134703463465030) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 7305676353091263610912) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 128652189450280) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 15704342628) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 720650712538939400) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 891813892698193962) (lf 2007253) (lf 2007253))) (node (node (lf 14563844233) (lf 1080981567373705302) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 1144040757645852744) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 666609716033650700) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260681))) (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 11543314476) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715075) (lf 134702523695130) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 118757188567060) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652997286160605194) (lf 3252619) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1333091880732491784) (lf 123158187999296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 134703462613062) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 972886381901168672) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 1138760) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 8043744286519220420662) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 828759097586614280) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 972886382974910512) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671595675) (lf 131950455947364) (lf 10671595675) (lf 10671595675)) (node (lf 12013887643) (lf 8855491117547673960538) (lf 12013887643) (lf 12013887643)) (node (lf 53332690001999) (lf 720652911562194956) (lf 53332690001999) (lf 53332690001999)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 7896071249239915102252) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 134702523777060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 7305793441184017317910) (lf 16712081639) (lf 16712081639))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 17046683720) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 630578719991365640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9372026984762366017710) (lf 1071957877390688292) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295474325) (lf 15704342535) (lf 14295474325) (lf 14295474325)) (node (lf 864788446912544912) (lf 8043735284817523802176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 855758701360300040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941725) (lf 999907981276201030) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 10469802012) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 1103486371437723656) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 7305793435686459179020) (lf 140202833862815) (lf 140202833862815)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 8043744281021662281772) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477220814650114056) (lf 1103503965637296166) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407546245347) (lf 882806692369694746) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695903) (lf 1008892087498440732) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 136353804124246) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 7231799291609604079624) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 891813892429758502) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 1008911878707740736) (lf 14429905047) (lf 14429905047)) (node (lf 34638307680295) (lf 1080969471202197568) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 999873890375827464) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8191246189211708604484) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 1144008871808172072) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1103489670241091596) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 6051252713483388846100) (lf 193520556818512) (lf 193520556818512)) (lf 3244331)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 1144030862041055272) (lf 35736342749213) (lf 35736342749213)) (node (lf 13356277955) (lf 1103473178237517846) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 972874286467776532) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 134705074077790) (lf 13624713357) (lf 13624713357)) (node (lf 62129856929839) (lf 882806692772347936) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 792721505079361672) (lf 11543830572) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 828752500516749320) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 8781541985277836836906) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139169) (lf 1053962166686400523) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925142) (lf 8855401042256591503444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 7305586270103599759372) (lf 14832853205) (lf 14832853205)) (lf 3195149))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 123156845821996) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953868501719538221060) (lf 1103473178908606496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007367) (lf 828752501456273430) (lf 15504007367) (lf 15504007367))) (node (node (lf 10537279629) (lf 3449251) (lf 10537279629) (lf 10537279629)) (node (lf 10994736874783114616842) (lf 131954281152576) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 134703731048522) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 828753601907441700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 14362001419) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446953) (lf 8634040096878999814198) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 972874285662470152) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698143899) (lf 1080992560946429963) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 9372026976508780085344) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701855) (lf 828753600296828940) (lf 69825498701855) (lf 69825498701855)) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 8633941012189639344172) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1103492970386636836) (lf 127008023044291) (lf 127008023044291)) (node (lf 2031846) (lf 891795194960723990) (lf 2031846) (lf 2031846))) (node (node (lf 1187979) (lf 100064618266635) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 14227898452) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372022478413690945710) (lf 972885282657959972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880016) (lf 9371900858127027437632) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 882780299124572168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 1071967774337515594) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691372703) (lf 134699301863432) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 8191246158425383026700) (lf 140202699612367) (lf 140202699612367)) (lf 3227941))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 981879283478380588) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 1103490771766001706) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 882790194729222170) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1140957193) (lf 1105960) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 126458467762266) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 5903651732698609958920) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 10805764245) (lf 123151745351687) (lf 10805764245) (lf 10805764245)) (node (lf 65424633159703) (lf 9371981922920320254016) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 5534689831825006821388) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 8781650085962545086532) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1103503963892465676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 720657309608706068) (lf 123710025179297) (lf 123710025179297)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 1080981565829988392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 1103489670912180246) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 7305793440084505690132) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 134704671473726) (lf 15906414733) (lf 15906414733)) (node (lf 69826438291535) (lf 999900283084193824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 981879282806915083) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 828753600028393480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 101166881570864) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878685320429716) (lf 1053965467167572064) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 9372062998708729348180) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 828747003226963980) (lf 1843421) (lf 1843421)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 131952938975276) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561454579844) (lf 1103489671583268896) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 7305658333195195957270) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 11611234467) (lf 14362001480) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 828759099465662500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46731190509587) (lf 14630871130) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491159056) (lf 1144014369366769718) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 891813890416492552) (lf 135804250415303) (lf 135804250415303)) (node (lf 25233924214) (lf 909834889216999492) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236565) (lf 8264916049926136627228) (lf 18143888236565) (lf 18143888236565)) (node (lf 368669) (lf 1103464381204840456) (lf 368669) (lf 368669)) (node (lf 123710025195735) (lf 972868788372684812) (lf 123710025195735) (lf 123710025195735)) (lf 3162395))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 981879282807144492) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 1103512761596231716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076801099) (lf 6051252716781923729434) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 136348502523915) (lf 1695889) (lf 1695889)) (node (lf 3020201997) (lf 136353669906516) (lf 3020201997) (lf 3020201997)) (node (lf 12396716465226540187664) (lf 7010429355525432049672) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 202317723713584) (lf 118758262308900) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405331) (lf 8634040102376557953088) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930391) (lf 7453376393276635529224) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310388927) (lf 122060287705182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 720662262378037388) (lf 8043744272225569259548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 1103463281961631756) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161194702) (lf 7305586274501646270484) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1008900881242652716) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1103512761998884906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458493610) (lf 828752502127362080) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731785) (lf 105562176487464) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 693629114774667272) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 891803991053746214) (lf 2023651) (lf 2023651))) (node (node (lf 12416458903) (lf 126452897726536) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 116554944118856) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 6124985642184786214924) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 118760812445770) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 819240) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1103473178103300116) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958095008) (lf 6493992585651732906004) (lf 123709958095008) (lf 123709958095008)) (lf 3277107)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 1144042956669141032) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 1103503964563554326) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 891794095449096212) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 12885491776) (lf 26940786647049) (lf 26940786647049)) (node (lf 129757137682572) (lf 134704671522884) (lf 129757137682572) (lf 129757137682572)) (node (lf 110621361578709332567638062) (lf 882793493264105504) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3422773267) (lf 12885426187) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 972868788104249352) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114800375) (lf 7305793455477668479024) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 9371954913417183887446) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 6051252709085342334988) (lf 1810589) (lf 1810589)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 8633895976193365557292) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1103512761327796256) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 792716003158392854) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 15772016811) (lf 15435874376) (lf 15772016811) (lf 15772016811)) (node (lf 16040714443) (lf 6124949611188743929864) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 891813892295540772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 819211) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 963875879145504832) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 999900281473581064) (lf 135804653068487) (lf 135804653068487)) (node (lf 16711884985) (lf 1071964475802632260) (lf 16711884985) (lf 16711884985))) (node (node (lf 1946378261) (lf 116558702215196) (lf 1946378261) (lf 1946378261)) (node (lf 69823216672815) (lf 1103473177297993736) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162959) (lf 891813890684928012) (lf 123710025162959) (lf 123710025162959)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 720660608143589402) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 10469212171) (lf 1302663) (lf 1302663)) (node (lf 130304007577771) (lf 14362116182) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 972858892499451912) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 792724799251415078) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 100064618414134) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 8855419045659984740416) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 8781541966586139164680) (lf 15101272277) (lf 15101272277)) (node (lf 140204243271870) (lf 891817185193279550) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 990879889489035404) (lf 1080949679992897564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325151) (lf 1103472078054785036) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 828747003763834900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3441003) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724199971) (lf 8855473077860397006892) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504387) (lf 134701986218032) (lf 14698504387) (lf 14698504387)) (node (lf 1941739) (lf 828753601639006240) (lf 1941739) (lf 1941739))) (node (node (lf 5436088337) (lf 123154362794024) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 6493974564656153624584) (lf 186922681647172) (lf 186922681647172)) (node (lf 1859763) (lf 118758396526630) (lf 1859763) (lf 1859763))) (node (node (lf 14564139159) (lf 1035944471588290644) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 1008926169741606984) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (lf 3383707)) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 1103489670777962516) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913040483) (lf 972867689397911572) (lf 6913040483) (lf 6913040483)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1144019866924613672) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1103512760522489876) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 828759098391920660) (lf 7181459523) (lf 7181459523))) (node (node (lf 9740205152083120300038) (lf 3244399) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 88859811120685952419553286) (lf 12214403126) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 134703731900490) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 828759099197227040) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 131950455947304) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 16107044964) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 972865489569316872) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 101166478917674) (lf 2023543) (lf 2023543))) (node (node (lf 14564139157) (lf 1080981567642140758) (lf 14564139157) (lf 14564139157)) (node (lf 135801968320663) (lf 1144042956669141064) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 972858892767887372) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293449))) (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 116559775957036) (lf 15100813469) (lf 15100813469)) (node (lf 55531042021443) (lf 1103490770692259866) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 7305631311597431685142) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 12885721152) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 134704671539270) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 8191246169420499304480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8265105215404137693238) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672326) (lf 7231916385199915925512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783959) (lf 8191246178216592326704) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194837147) (lf 131948912345099) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752142506) (lf 1080987063388242016) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701911) (lf 7305649320498383061004) (lf 69825498701911) (lf 69825498701911)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 8043645201829859950636) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1103486373316771876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644964582) (lf 882787995705966614) (lf 16644964582) (lf 16644964582))) (node (node (lf 647199) (lf 85770966892555) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 117661971955796) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412361) (lf 972854494452875272) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 7305766427282834440228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408773) (lf 15704580202) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880044) (lf 954868680830386240) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571222) (lf 972881982243979272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16376496348) (lf 1071965575314260038) (lf 16376496348) (lf 16376496348))) (node (node (lf 88521223397517) (lf 126454307012636) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1103489669972656136) (lf 12953575599) (lf 12953575599)) (node (lf 122610245099727) (lf 972885281047347212) (lf 122610245099727) (lf 122610245099727)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 963864884968865836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477224663142137864) (lf 1103512761730449446) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407546245323) (lf 891813891624452122) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 139652339056726) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 100615985488019) (lf 116557292929096) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680279) (lf 1144019866924908608) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 1071931485487497224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 118760409792580) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 12214255656) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 1103490769752735756) (lf 4362592305) (lf 4362592305)) (node (lf 193520556818464) (lf 828750302298767380) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)))) (node (node (node (node (lf 155659) (lf 3457347) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 1008923970718318632) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 1103475377260806166) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 891813891221798932) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 3375473) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722061) (lf 134706147819630) (lf 14832722061) (lf 14832722061)) (node (lf 69826572574823) (lf 891813892027105312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 7305649318299359805448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 118758664962090) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 123154362826848) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 8855419056655101018196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 675616915288408076) (lf 1810651) (lf 1810651)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 11543543852) (lf 12953329809) (lf 12953329809)) (node (lf 11953940559313576148996) (lf 1103475377931894816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007335) (lf 7305649325995941199894) (lf 15504007335) (lf 15504007335))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 10994736874783047434250) (lf 136352327729216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 16443441232) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 747687703466000420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 14630469639) (lf 14161240211) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 8855401025763917086774) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 8781442887394336833544) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 104465953325118) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1117024658043895920) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 9372026982006338224234) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451415) (lf 7305658327697637818380) (lf 69825364451415) (lf 69825364451415)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 8855301941074556616748) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 134701180911652) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644964582) (lf 972886381230080022) (lf 16644964582) (lf 16644964582))) (node (node (lf 1187975) (lf 105562176487435) (lf 1187975) (lf 1187975)) (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 6051198663690790535176) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 891802891542118436) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 16107044875) (lf 47830836371475) (lf 47830836371475)) (node (lf 1080969475564863632) (lf 8043744292016778559552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 972885280778911752) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563640382) (lf 14497022032) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230797) (lf 139648446742556) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117047) (lf 134704671031304) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 118756651696140) (lf 140202699612319) (lf 140202699612319)) (lf 3162407))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 11074289796) (lf 8634058105779951190060) (lf 11074289796) (lf 11074289796)) (node (lf 12175256455500754599946) (lf 1103492970789290026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207851638955) (lf 891797393983979546) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731789) (lf 327691) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 128657491050586) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 828747002958528520) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1071957877524906022) (lf 2007267) (lf 2007267))) (node (node (lf 12416376981) (lf 123154362794056) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503578662) (lf 8855491103254022799424) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 5682263784414951669772) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 118760544010310) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 14362001448) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1103512759985618956) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961569) (lf 972865490374623252) (lf 123709890961569) (lf 123709890961569)) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 1117010363385823272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 1103490770423824406) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 882786896194338836) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (node (lf 129757137682628) (lf 1103512763341062206) (lf 129757137682628) (lf 129757137682628)) (node (lf 69826438291503) (lf 7305766425083811184672) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 7231871349203642138632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 118759605272624) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684649324680) (lf 1080987064931844192) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136902151184567) (lf 981902373222563926) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 7231817308207136849932) (lf 15101304989) (lf 15101304989)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 136350985551916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 1103490771094913056) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 747680006884605974) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (node (lf 129204227498147) (lf 14630469704) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 5534653800828964536328) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 792723699739787300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1243008891726479364) (lf 15033491552) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106114751783085) (lf 9371981917422762115126) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 909828288926007304) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924214) (lf 107764488208452) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 173727132516380) (lf 1103466580228128776) (lf 173727132516380) (lf 173727132516380)) (node (lf 123710025195727) (lf 7305676342096147333132) (lf 123710025195727) (lf 123710025195727)) (lf 3195163))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 1053936877918814252) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 1103475378334548006) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 828750302701420570) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 85770966990876) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 139652204838996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396716473473078771728) (lf 7231790284410349322248) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 202317723467824) (lf 999917875538673700) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256777031044682629126) (lf 16643981323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1378131176212152338) (lf 8855401031261475225664) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101272279) (lf 891787498379329544) (lf 15101272279) (lf 15101272279)) (node (lf 140204310257855) (lf 130856380727406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 990879889489084564) (lf 8486484144393913319452) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292319) (lf 1103464381473275916) (lf 12819292319) (lf 12819292319)) (node (lf 8265145767599913156766) (lf 675621313334919188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 1035922479141126188) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893198019) (lf 1103489672657010736) (lf 13893198019) (lf 13893198019)) (node (lf 1062978719843958954) (lf 7305649331493499338784) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473609) (lf 9060286504) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 15033204832) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 972862191034384392) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 972886382303821862) (lf 2023635) (lf 2023635))) (node (node (lf 14563942551) (lf 128652189450312) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091735) (lf 981902372551442504) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 6272559594774731063308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 999917878088810570) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 15435874344) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 1103475377126588436) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958062240) (lf 828752501322055700) (lf 123709958062240) (lf 123709958062240)) (lf 3309875)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1144046255204073512) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 1103512760656707606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 972886381095862292) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1333091880732508196) (lf 116561118134336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970471896088716) (lf 1103503967650562116) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 110621361578709332299202606) (lf 972885282389524512) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 12886040640) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 7231889363602151653384) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 882802289357127728) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1144037459110920203) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259563) (lf 8855473100950141190230) (lf 12819259563) (lf 12819259563)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 8855256905078282829868) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 1103473179177041956) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 972874286601994262) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 15771984035) (lf 15704342600) (lf 15771984035) (lf 15771984035)) (node (lf 14966972615) (lf 828739306377019400) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 101166076264484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 15436144742) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 1053947873035092032) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1071957875511640072) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 909835988728627270) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888187405) (lf 117658213859356) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 1103475376321282056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862871) (lf 101164465651724) (lf 140202833862871) (lf 140202833862871)) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969251) (lf 8634031084182186917932) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453641) (lf 1103490771497566246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 7305649328194964455450) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 10470121500) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 126458199326806) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 8191020976244990836744) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 972874287675736102) (lf 16175177905) (lf 16175177905))) (node (node (lf 12282159251) (lf 963870384875814966) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 9371927879724791709760) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 909801896888844296) (lf 16711885013) (lf 16711885013)) (node (lf 140204243140798) (lf 972886383914434622) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 1103473177566429196) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371950412022486253726) (lf 7231817312605183361044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522857))) (node (node (node (lf 9740061023700435124228) (lf 3457387) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540137507) (lf 8855491092258906521644) (lf 56628540137507) (lf 56628540137507)) (node (lf 15772246211) (lf 134704671359024) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 7305658338692754096160) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 9060515880) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647124) (lf 828750301493461000) (lf 186922681647124) (lf 186922681647124)) (node (lf 1728691) (lf 999890383050244134) (lf 1728691) (lf 1728691))) (node (node (lf 12416458901) (lf 1053958868151468043) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841239) (lf 1144034160575987784) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 12819095707) (lf 17046683688) (lf 12819095707) (lf 12819095707)) (node (lf 106115221553312) (lf 1103490770289606676) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 828753600833699860) (lf 7181475939) (lf 7181475939)) (lf 3309885))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 963886874261880872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 1103469879702585366) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 7305703368091958116372) (lf 15772475619) (lf 15772475619))) (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722117) (lf 16443179088) (lf 14832722117) (lf 14832722117)) (node (lf 62129856929895) (lf 7305703374689027883040) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 136348502523944) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 16643981412) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 8191075019440519381000) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 118759605223466) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458889) (lf 1008926169741606923) (lf 12416458889) (lf 12416458889)) (node (lf 7010591510958326464662) (lf 1144050653250650184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326217))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 117659287601196) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 134704671178778) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012120989734) (lf 720658409120333846) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9731940485) (lf 3408249) (lf 9731940485) (lf 9731940485)) (node (lf 10994466657705893576714) (lf 126456722931776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 1103503967784779846) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 972888580924456992) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 963870382527004726) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248672278) (lf 7305703361494888349704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783927) (lf 118759067615280) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361555) (lf 139646433263627) (lf 10537361555) (lf 10537361555)) (node (lf 12752142490) (lf 8855473106447699329120) (lf 12752142490) (lf 12752142490)) (node (lf 53332690001951) (lf 738667310071709708) (lf 53332690001951) (lf 53332690001951)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 864785693166534700) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1103489671851704356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16644964582) (lf 972885281718435862) (lf 16644964582) (lf 16644964582))) (node (node (lf 647215) (lf 9060024331) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 5534689829625983565832) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762365821102) (lf 7305793448880598712356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525670533) (lf 15704342539) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 8634031095177303195712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 111063023091786) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 128653330300956) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 1103490769484300296) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612375) (lf 891789697402585100) (lf 140202699612375) (lf 140202699612375)) (lf 3326241))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 8634040091381441675308) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1103478677137915946) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 101165405175834) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7600842271574581133446) (lf 94567060045864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 123159932829786) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 675614716265152520) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 101166210482214) (lf 811059) (lf 811059))) (node (node (lf 118209782145171) (lf 117653516124167) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 8634112159970596012096) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 999917873659625480) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 999917877686157380) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 12885426216) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 134699570298892) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 7231844334202947633172) (lf 193520556703776) (lf 193520556703776)) (lf 3326251)))) (node (node (node (node (lf 286731) (lf 3195205) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 117654455762984) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 134702523662358) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 101165002522644) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 3408241) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 12214632502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 1103490773108179006) (lf 15906463885) (lf 15906463885)) (node (lf 62129856897071) (lf 101165807829024) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 11543863340) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 738665111048454152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 882806693846089776) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302433935496) (lf 123152013983755) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651826838) (lf 1080980466318475348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 972859992279531532) (lf 14832853149) (lf 14832853149)) (lf 3260685))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 126455380754476) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 134702523744288) (lf 14295802051) (lf 14295802051)) (node (lf 16577847527) (lf 972867689532129302) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 134705073340496) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 972868789983297572) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 9371909859828724056118) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 855785093397463048) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 118760007991358) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 10469310492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532525) (lf 1103458883646619656) (lf 532525) (lf 532525)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 9371810775139363586092) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 134704671260708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2031856) (lf 8191246163922941165590) (lf 2031856) (lf 2031856))) (node (node (lf 1302673) (lf 123154362793995) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 128657088397396) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 6124985639985762959368) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 972886382169604132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832446984211) (lf 16107266160) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 963875880085143616) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 8191237149027105013768) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884563509310) (lf 122058139484240) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 864776895194464284) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 1103503963624030216) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699579599) (lf 999876089399083020) (lf 140202699579599) (lf 140202699579599)) (lf 3211559))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 94569074278532) (lf 8855419034664868462636) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 134701583564842) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071986469458690250) (lf 8191246166121964421146) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473613) (lf 100064618266664) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 131956025983066) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 7231817306008113594376) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7305793449980110340134) (lf 2007251) (lf 2007251))) (node (node (lf 14563860629) (lf 123151745351691) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503578646) (lf 9371999937318829768768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 5903624713299868942348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 1071965570347958342) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 1103469879568367636) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095064) (lf 8191075026037589147668) (lf 123709958095064) (lf 123709958095064)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 1144031961552699432) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 134700241387542) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 972885281584218132) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 3506545) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 120959836651660) (lf 1103490773510832196) (lf 120959836651660) (lf 120959836651660)) (node (lf 110621361578709332567834670) (lf 8191210140623480274976) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812127763) (lf 12885426183) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1071957878195994672) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878685320429704) (lf 1117015861950873696) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622839) (lf 8855419057754612645974) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 7305604284502109274124) (lf 1810645) (lf 1810645)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (node (lf 47833655337027) (lf 134700912476192) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577781927) (lf 828759098526138390) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 15033172040) (lf 15772000427) (lf 15772000427)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 972874287541518372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 15033524320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030849709) (lf 9371999931821271629878) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 101164197216264) (lf 122609976631495) (lf 122609976631495)) (node (lf 3080313) (lf 118760410644548) (lf 3080313) (lf 3080313))) (node (node (lf 2214830107) (lf 105563585773596) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 1103469878763061256) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 828759097855049740) (lf 140202833862875) (lf 140202833862875)) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 1144008871808401452) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 1103478676869480486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 58830516477995) (lf 7231844337501482516506) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 10469212167) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 119861129461846) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 7305577260705321746440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194349) (lf 828755801064947750) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777044239291965446) (lf 16644137080) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499315) (lf 981890278594658368) (lf 1499315) (lf 1499315)) (node (lf 16711885015) (lf 972886380290555912) (lf 16711885015) (lf 16711885015)) (node (lf 140203773386943) (lf 7305793463174249873470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889489084556) (lf 8634058096983858167836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325175) (lf 1103466580496564236) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161194654) (lf 972859992816402452) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 1080958476085919788) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 1103490772168654896) (lf 14698537163) (lf 14698537163)) (node (lf 1071985919098699946) (lf 738678305187987488) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957257) (lf 116557292929064) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 6051252706886319079432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 8191246172719034187814) (lf 2023603) (lf 2023603))) (node (node (lf 12416376969) (lf 963886874261880843) (lf 12416376969) (lf 12416376969)) (node (lf 135802505339063) (lf 1008923970718318664) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 6493920523659648335884) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 122060286967888) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 15704342568) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272048) (lf 134702523645972) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823844512) (lf 7305649324896429572116) (lf 123709823844512) (lf 123709823844512)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 100067101294636) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 1103472078994309146) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8191246162823429537812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887580933094851559428) (lf 3473779) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1333088032240467976) (lf 117660629778496) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129757137633420) (lf 1103512763743715396) (lf 129757137633420) (lf 129757137633420)) (node (lf 110621361574202983892762670) (lf 8191237162221244547104) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 864791190724673590) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 972885283463266352) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 126452897726564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259547) (lf 9372062999808240975958) (lf 12819259547) (lf 12819259547)) (node (lf 53332690034775) (lf 7231844329804901122060) (lf 53332690034775) (lf 53332690034775)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 864785691287486508) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1103475378200330276) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 891813891356016662) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 8633859947400709554314) (lf 16107044936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 7231754255613330292744) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 118759605174308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 15435874315) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 1080969471201968192) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 7231979435594699227144) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007277) (lf 108863999836230) (lf 2007277) (lf 2007277))) (node (node (lf 2214830101) (lf 119857237147676) (lf 2214830101) (lf 2214830101)) (node (lf 11732696719620923834398) (lf 1103478674856214536) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025162911) (lf 7305766414088694906892) (lf 123710025162911) (lf 123710025162911)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 8855392013067104190508) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 134701315129382) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 972867689800564762) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 954848891969896476) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 128657222615126) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 5903633718300100444168) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 855785095410728998) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12282224791) (lf 1008906381149601846) (lf 12282224791) (lf 12282224791)) (node (lf 1466515) (lf 1008911876358930496) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 972888579313844232) (lf 16711950553) (lf 16711950553)) (node (lf 140203706269886) (lf 118760007139390) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846491) (lf 94562832187432) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 1103475376589717516) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 7305604288900155785236) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 3506539) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88858040197222780681601030) (lf 9371999926323713490988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 134702926594110) (lf 15772377291) (lf 15772377291)) (node (lf 1974509) (lf 747685504442744864) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 126452897726504) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 7231844327605877866504) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 999917875672891430) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563942549) (lf 1008923973335646294) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 1144037459110920264) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 7305577262904345001996) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211529)) (node (node (lf 14966579355) (lf 963875879145439272) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1103492969312894996) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 7305658332095684329492) (lf 6778806339) (lf 6778806339)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p39330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6603380c900ce1e6445187ab2182054a87cc45d21ef1b3c26950f587ce0842879c633051943c60479078a1df039c081810903b543b6409877ca1d7019c0488773219d43a644d8870a1871014861503585f640d2873c815104f22d441350e5812e0c1c07350e3867e039a870c06721c14166064905902a9438603f80090885121604c8484a1bf01cc18480e6a1bb117c26850d983d2023486c50c780ce431a86dc5df09ad273e1f389ce8fab0da43ea50d9822e0da483c50d781a60d2a865d0cb0909435601e80a0a1a71e043f150cf8946019c20290cea1a3019c867c45d0889432686480c8a19b20b426950cb8056039a864c7990f020202863c00900fd1e7e3cf80c8a18b019c0aa50c38caa11ca860c3610515428e2f090a2a17f1e0441847958f2a032245bc2710501226e45b889b0dd142f60338297008201f285dc7810fdd41468288084a17303cc14c82f50fa942de1f38332a16b178426b504183ba033c07087490d3a0f0436683e306951f56033906510ae1f5413f8013000e4102832c0670f0a1ebc8324803910e200a823c0c9208e0852859c2c1068542c682d87b6a0970064064904b0ecd1f9642b87e49023228c40850af84920baa856c6db1f352076403881ca1571b6c1a5506fa0de0322854c05b214f0b74852c24904cd1e5e3cb80c89f2f03247cb84d0a147032426b8f979f2e1e52850c1030685427e83d82108f73091c3dc508180be420284ec06701d6027403f909b8f021e3284cc11702a5425e26f859f0ad140b6039902ca12b137427d42a7811e0a9a849c06701e60784108815320b61f0a848c837100e1e4a847c7e510ae1e42846c10305be0d0a839c09302060b7c839508b84460752404c8a910111dbe3b78836a1130c2414547db912a1f6a818c0c9206201fa3bbc777108140b6184902ca10f22f4426c8b710993f4e2f28fd30e6922a645588a88f3b1e74064508590922184461483b916e20ea841c7110b4a1d3a45cc8bb1172406a82bc0ff20ad42061238266a0ff032482587e08fbf22cc3ef507d847e187c14347d191461f4283dc7c30f03228c3c0507780d60a6483b507980d2032482c8158a0ef00fc03e478b916a1e2a819d033065d41d67c28862a0771ba481d8862a0e7016c05b5071916a1f82833c06b20cd41be3ca88b30f1141b607782cf065d415e0498051016d1f363448a7a8ee720743b7c0c90ee61e7a3b2c7cd0faa1d943b7877d1036415a835c7990191415e82b8080a0d3100406484450f32205e4518816a0cf08fc140506580fa00140a9506380aa3e72198c3310191418604e832d20bf1e2c3f6c8b50fd9417682c80c88edb1db4064505b91461eaa82cc7ab11461e623b6c76d0f350cc63ce83310fe31dbc3f85057801211123d3c8b30f4d4156034804101e6414e03e9051819240c6818877c8f730c54039837305151eb644387b88edb1db43d68152a07b40f43e6504f83ce054a826c8b30f991ed645a87b4902722cc409504b916a1e5a824c7bf0425411e81887bea08b033c1a150438f5a221c3e9504182a601f481fc7a7207b22cc3be47a1916a1e8281dc8bb11313ece04c8fb2a0731dbc3ea5037917a21e645b887884e31f54064876f0f3909a6134802104e140d611f827ea06703243f5903191661e52817c073062a40b6123828a9127230436987758eea224a815c023006e099a814c4bd0bb93e1e3838f86a04f1aa43ad47fb89963f5a3bcc7790ff54096381854f0e79408e12882530dfd3f8e2cd8fe28eef1ddc457477b8ef622e2810c1630719407e055849ea03b1c24398501b8e0e1d3a3bdc77b114a1cd280cc715087e149280bc0e50bb540563908701072a1cf2809c7070e69404619586d2a01f3edc01c500d8bca136c42e883d09f9402e389874ea0130824803c14303a9401638184e50aa216640a1850ea007137427e50018b1a1d127b7c68d087e3dba44ec89d0dd120f6455883c9fff1c6c3ad4ffd8b823faa7fdc839109722ec4254ff9909622ec4524ff782120d0a7fac22b0bed3fce374884f115622727f8c5251072210e45d88429fdf0e9c1d4835d057d3fb61fd8feb86820ce40734fe9806600d43084fe78b3602ac11481d69fcb095c18982be9fc7089c05581d69fc31bb47c94fdf861e0afa7eec67b0b1a11fc24a4fdb8e961b447ecc8b9117622327ebc7311fab178c7e9c8a9115621727e8c71307720db27e7c4db09f53f36125824907553f2e1d383ab012e092418882be9f930f241d34fc7813212dc20984849f8b12f4101853d0ba91ffe45987fe9f773eb47dd85469f8720647e0c8870f593efe2288fbd8c5618d437f4fbb83f23eb439285d89f73036406f80389f6f092c12686fe9f6b01d425b844e9f6712e42424fb18982039a7d7c59309353eb60fc85d49f57128c26a4855916621527d4c593093d3e9e34187449f4b1c0438d873c9f470d2c7d0c0e104693e7e0378107010d3e7603780869f3704241f9834a9f33204c7cbc8b31059152618686c88a87152437a85428baf01d420584508ba7175c07185d29f2b1a0c3778f938b361d127c8c7330c2a3e3e4538865916e21927c6c6ef1f171a0c7c4c5930e893e1e399874d114a3e1645d88b89f0704b40d74b498e1a1cd252fcb49075e297a7c0c4e909d600e27bfc24f061e0a4a7bec59f09be159a7bdc2790539) (ReplayFast.packedGroup 6 0x47be15b8670a3db06140ea51eb856e0e928f4c33d0dbd479e12482bea3cb024404791d2a3c7197c8f0c73123bf22a443d51dd8eaa0e9a8edd09723b3475442751d784120fe28eac8a90e69474e2fe865ea3a313742b651cf80d6206c40b9039239b41ac0078280a39702442578794a393024c08080e6a38f007c13351c58b1a16128e1c40b089d43a68748622a2a308448a8809c9f5312142068fa8a383017c13650ed888a43b404051bf808a01a407691bb111246f63d38788a37706f404e51b985ee0f9c1de51b78c0e19ba8dac59503b546ce021845b088a46c6876807ea35f02542e085b701ce009c0d751ad8b8a13b42bf51ab8d0612722bcc5791f0546a6392875aa34f45b41a351a5813a454410951a3820e468602b8f9ca13f0f9c0f1909ea33f07b41b48152a33b13b42c485b30afd1f2e0b48531033109960788049014104e63d187cb0ed2099409c511b8c1e446a8cdc7470bb946662cb91978e061d128cac09303b1464e2cc8744a323105c20a86fea1ff023c17e90fea31f40f4140509986d24264821827ea31b1abc3ac518b861604241f88342a313018c7e6826ca30f167c1095185847242f481e827e9e9712a42528f4b1e7a18c42285183894e1e528c0c0710402039a8bfc7250b7a1d728bec03d08be45ee03f9179a136027a8bbc67b0ce941263d39048a2eb19e48b9c6a30ce544261869108a20701c4881517185c21d128b7c2ff20d545b633f8744a2d707a40ce516987c2459e1ab83aaa2cb1a041765163878e039a8b0c34722bf19fc7c9515d840a3ec28adc4010885456635280e6a2af19f41765155823a05a28a9c213013e45463c587c0a28f430c21947f58982451a204c4090fe93ec618c8fb084cb1094132514f8f461e328a6c6790ce9452e85f84d0a29312f422751478eae44ca8a2c6cd0c91450e2cb850ea28300f403e513f82aa410c143513d8f2a1e7c3be881d2279449e11f82f3224d44f60408009088544ee3808744a273014407f8f9ca26f147c0ac51358f2a4122866c795219944ce18c86c8a1630554858819ea263203434d512f8f4a1daa896c40b08ad0b961728744a2573edc13751298f020202893d0770efa1f7c156512588021112891c7250eb1448641684d0a21719ec3a250f98eae0c641f050eb90921ba286ec11703be1e243d9819ca0fb027483e878ca1b31e0404250d5881610ca868c411007143162c98234a187104420786fea17307ac3ca50b780fa42d681f904ea15712a4269509d8e4a16f43ac507d8f0201f2830c85f0bc541560778047059e41521c3c3870dee0e3a3ccc0730f31410625a9040a0ab022c8304fbf811642aa45bc06b116d3e8e03a8fbe917703f487c48b5895643aa3b2c06d0ec922ce0f09054915703dc86e48a3894e42d2450c2f7216d227e04890c2913b0c0486c489980da41f244ac08b2139222e0848fa291130784885488783c24312441c1e1217121f625290d090ef022c86a408180ce020203ec06700f9020e033808280ff019c03f408580ce02120cec08d033909fe035827e8143022c05042a9811e0aa20cfc08d033d068604681a0888b01b4222409d81160272237c09108dd110e0368442889301b4224444780da111a141c06b05050a1e0358286850301ac140428580d60a120acc06902b10556034815482af01a40ab415380d2054a236c09108d911c60488470813f022c04f40a38116028a156c08f055911ce04884728557023c155487391562272433c8ab10e5211e45588468fef22ac3fb48619156219a3b4c8a30ed11f2e45187ca8f47228c3d1479591661e523b1c8b30ec520964598882901722cc41247e990161fa23eec80b0fb9217e430885e90a72184429484990c22122420c8611081208e4308822881322542044875912a21f2437c89510e9208644a882090d3225443447f391761fca42cc8bb10ed215e45d886e900f201c4454837900e2162407c807106d0ed642b83b48ee3215c3b8480d90ae22221aac88706a91f1644387c48ecf22d43b347fd916a203a3e4c8b50f911ba645086e88feb227c37447f391321ba2204c80d08110ed63fe83b486ab1fcc1aa47718fea0d5200cc77100311dae3b580188ed31da400c47678ece00623b1c7630031427e0798067213d40d60359034a09f045c034904ea23b077c88e508980e64222812c71f20493f9604b8fe49fbf025c7ef428b80e60a2a149c07305250a3e039828e851b01cc146429180e60a4215fc097057d143e381850e88a301d4228416980e205a205bc093016d145638185148a231c0c288450d8e061432289c7030a251cf6380873c9f0702547c141af812a06ba229c07508a5115603a8454889f01d42274fb588263ed27bfc0731efd427e84f807ca23f0b04133511d811a04440d9819ca237183401c507781ea41da3f6c2f701f20f9c19647e18fda1f8288cc683092942660f4806b06d2426222bc07508ad445e0fc85dca22b17642ed911389da1612888c67d05d5443e351875e900b215c402510d8b4a298a415c80710551ece45987b284e309c4143510b821e054a884c6db068d441e1239105862e43ce03990f2a20707d40735101848e09b287fd07f055943f618986caa1f712f4320479b8bbe0852064c79b019143062aa85f6810f00a40108086a15741bc05047ab861a42aa3d2c8870f49)) (q (ReplayFast.packedGroup 6 0x23fc47e843f084e3cc24b2c07500de34cc14c8f1092b701cc038896912ca25b44b989710e2a136c13c85fb12b60e341a7889b241d4e460398ee6a71f006c9c6c02904d94e2e99d920ea7131c548759018a70f1a0c80050e18f06206422e90e0a373078c8dc53858e5a46429c1c2f5116d4e063b28280a6ff1be437e8258a6fb0d5c1d3537b84724de61818280a6ef1344894d12910614dd67dc8450a6e712fc22853718c724b729b7c30f049e0b6c7ef8679068d4db606980d10eae1b2a9b5c10907e208d42f58194a6d31c9c3ad5367a0460a2a9b2cf93016d4d8e2b281a0a6c3023c0468d21074233ca847c2f3211d05660f3811702b14d7e03481ef0f394d7608081c5016d4d6e20d86fea6af0334065840d00c200e2992c2fb050d46b62c68477235942c60f38117036642c24c2c9850e1a45fc1eb8a94965b08cc2f945f1a3923ea20b5c54d262617c40b59324930b1c2c3868705165a26145cb85b707ae1d724c2c70b0e1a2cb41eb8984973b08a49a049858e161c143868709173a2cb43ae875b0b86170435f86b306ae158c4c28983074a4d5c1d3535990ea21429abc0e726ae0afc056868326a94d5e0738033051206bc1c88389045202ac0b691b4a6ab3ea47d7535387260fe29a8c07100de08c40c8534f80e60a3401780e6a69b229c4328612a6971aa49a4c7230eb14d1e272872d0dfd4d1621393438bfa184a9a0c5950be54cfe39383cd0eb94cf60fb9298a4db168493686e50dc6196481b874aa4db16849369338a677109c91552378d1217f491b8658a67316842b353378d0e180c32c53358d0602d417553338ab648ba7a2c31b0da53cee79d8d3d08b63d12998ced71dca1954776532f84b61852996c86111214cae2ae873ca31f463c04050278e46409a994c2610c3143a613c90e8a64f00bc145530d8b264c32992c4e50b7a1c942a253239f0a1d323bcc6790ef14c8642084faa63f2104374531d8b36126a98dc7250ba93796342874c9bb737946ed81b51af14c262c49308a61b19fc98653198d0a1d6a98bc093003a025c0179300a5ff024c04b833d25fd4c5604980950b32050c0ec53078126025498353138b22153490d53118d3a20343ce530f9bc606d46b8530d8132024c24d530b8bfa1852984c099012a16dc2c153078b2a08ac0eb5305813202542c584e70b094c0e00e802f04cd18a631486fea60309b417652ff8d020baa8b9c2ed11630074017826c8ef3026404b917286df1c341b787350ef222c22f8c5bd0be14bf62d08568a227026404a9112a51b00f4946807ea5f7088c1fc52f9812602542ca92f7844a075a97ac71f0e7936660de81b31b314bce43988bea5e31a8c36f52ef8e3e155c39e52ed861e093c14652eba07e054a974c30925b94b9e37086e50a494b9612a82570dfd4b8e37f825707554b867be859f109a216c2f252df811e0bcc3ce52dd848e0a3296dc5eb0bb54b6603582390ec54b5e08483f306854b5630f8446a5a7045c82c524d890a163492652d1812212b43ca4f75860207c48354ea79eea178475352cf8e1e1d32966c109259707dc07352c989121d12963c109258b07e407352c3897e115245cc8b911494b062fe8f90a57f13742b444ef9f1e1cca20bc4ef0a76105c37f52b380e24aca902c4ed24094af694c80e7012a0eaa95dc6d325731dd445651b1a362110a95bd0870ad14ad64158018a56701d42a152b1897e1d62957c1011b054ab601e809ea5571594236508f858e423a3f3c8070fcd4aa611f908f813a423c15352a78f5a1e3c04f52a583ce045c0ce52a3a17e134a950c0f70946416294fc4930e894a7611f929b8caa0ab294cc0970622039a94bcfc7252b19ec3385293862a0a2a948c10f022e35b2947c7670efd4a363bf878b10ed41660349058a1a7434c153528b858e4a2611f82a6a50f018c136528580c600e2941c6090e561bfa940c0d301a21d5c363527f86761a0c93ec0ad05d51f86179832d0fc20a9a93dc0e501a649e6043828ca4ef07ec0928168a4eb14b4939c4bd08a948f625b923ca0bb078482e8156a4e3196c937c3b7054a0e92936c8531186214443a86890cb249ae370874a869b0e7c8b44345869a03441a252698786499e1ab83a4a4cb166c05a81daa4c7132c7ed5261a4a2169492d83b710760fe442d925f8412179292ec5fb0c29496e26d84fca4b3215c431525189b6494292bc5a5210649562f2925390be230a928d08309fa20f445f524f8b221d12926c4ed0b01492e344874ca493165489d524786220f82922c4e70a19490e33c8744a4831304364523f87321cf291ec41308a148ee3408648a4731c047d352378c2648d6430887aa46719f43a252318b421792917c58b09ce143a916c8a7202548ae41d88650c261b9427d456f8b5a15ba914c4e70a25489e05a849ea44b163405a81a903b1488e0b192218e5a152a90fc72d0715487643a865ea437139428752198e5a058c1c55217856e0eaa32ec6890cb948563788744a4270edc1d352118b1a11fc2bf520f90b6178a906c72d02c615442a2456b8b4215aa905c8af0e6948264538734a40f163c902c1a90b01480e0a38512a40313ec20f849ea3ff139c2bf51fd8122023c32e50e3866e438a8fdc75923f31bac3a251f78d621abc11485f2a3eb1ac407342298452086407351f38286143a8f8c33d07f5) (q (ReplayFast.packedGroup 6 0x19400d8f1112ca0bd419782c1016e122c79e80910f2a079c0c781c51cc9234603780751a6600fc09880db00e2027c43b81b1037a06e47468e6507424dac78182c71e211e9603780751a6601cc77190bd271e3aea03cccc900ea01c403c89ad1c9d01e6468838f09961334664827d1ab6453c2b0818b08be131406f80db00ea1e9466a8e1f1bd214242ea85631b9601e400a8005022e377c2bd8e1908da20a441587810f263b4404f8d7e80f301d46f481e100e637fc032801b005209dc6bf8ef7217a3b446fb807904d6499446a4ef78ac6078403980751bfe036c032877d0f061e9c3d987c5233e054c0cf82111c220d846ef83e321f215ec7108e190606472a768c07300ea37fc00d802900fa42f414c8df71c0e39be16f826a84ef022c01e809f0f1a1e243c0905b0f2a01f413b81529b971c0c03a929f1afe06d46ef857b1346126a3d2c8d1071e1334664827d1ab6453c2b084f90316117c06d8075004e00fc08789ad1d4a3d8c0f085030a1239646e587a5036206cc737848b0afe06ba3d2c07300ea3bdc01f80dd026e1e8c3d287c30f06084485e907707c63b448468f249cb306f47b849ad84fa23441c784cb1992356c8a785610e06117c06f80db0baa162c4d64d979b2e39640dc8da09b2f06f40d98d96a29f117c06f80db00ea23d47b08fbb8baa48bc6b34ec78e6e1ddc7e74d5b91a2037c06d827d030a23d42ea84cb199201d422f858d194a0e3c4d6c9a30e8926a63d38152934719fc4d489ad134617f49a6873691a3145c13e845f1992133403a807300e200ac00d802911a2370c2198f6119aa390c777818b021e3a6444387a91f821e2c3c190bd20ee3b1c78d8d5b04d5370e06f807500e201bc2a884e511ea06449178fba9ab70b0416f88771b85354e24887449a9f231c3ca4d498e0e1d2a6a0c47f0cdd234613e845f19920e3c4684cf186d20c0482e48d180ea00ac00d81851ec210cc9cc87290c9509f62658cc900de01d46ac88d100e6345c0388ce5098a13341c780df01b601946ab81850316335c680810f03c233c428b85610baa176c2b184e70b161d1c2898d490eda41ac3cb879f06ce0da441388071a821d5c6ad869b0d3a180c13e938909c21da423680451aa6122c6604d4980e601d40378d1706060c046ad87571a8133c6037807500e233940f0810f00e6345c06f80db20b20c0c17d83011ab6347c6a087570bb2158c1d090b119e123460378075178e024404688d11aa633c433f857b229d33ae34192268ee71dcc2244cc999920e3c3274cc988b2117426284cd09960e3c06f80db00de33246a68d311a9e33ac6a485510ba93526273858b030a144a675c06f08b201c422e8ce31a9a15840c581850a2e14bc67f8cd503c2043c0aa87a90f5e416c413880d0f8633ac2b190b119de15ec6a492d3880a11b2675c06f00e2338c0f080731a2a037c06d80270bb21d1c9698cef035e06c447e821119d60f8c69f90f91aa20c0c30f869ca5a7023444e92d31a7e0c0c3ab8d50999300ac00d8cc908654e7e0f392d2a29f036c0138f93035d332633f80df01b61c0c66488f5273e4e848a785d4920b01cc0378d1b00ca35a4482830326214e863929398a73f1c0c06f80db0bb2453e2c5874499d701941b4830111964172664c67f0a12465a65bccb7199632cc0da8cc8996f32dc65c81b919d532de0de81b3196d3dc604f914f026d239e037808b012232f42458d34871f0e3c473873b123e157403a806f0056006c7b88d3308663cea7b8c06f0056006c22e84591ee14e7679d8d32a1db005c00390ec935319fc33d89a8a72f17ec309539589b64062907c33d07f93dc62198d3099ab01d466a845d08be384a66ac07500de335c22c8cd49e77117422f8f309acf00ac00d843291eb01d40378d6708ba3dc2473c38f11ea3cec1cc839711d601d4039801b0052247c473845d1dea0a5c1368ece91cf0374066807300de006c0148d1b04da344414a8d2b0696190c47348f5871e01d4039806f003600a46b38eff1ee2117447a829704da3b528d9c3970e793de636e87449db710048d9493d8e3e4e6247fc07300de3464756829b1db5239e48a827912790e3e9078397272e0e3c9ca88e691df0a5414b8d2a91cf01cc77d801b0052239c136864300de23bc76982971ac123be47788f311fd241603a806f1ad2187c6ab48f381b601d40388e511eda0da430f8f5f21f23de2473c70101ba033403a807300de00ac00d834b1ac23bec7b68f27053223cc47a890508b60ca47b288e708664e6e2cb8fa6a73301d403884e50a8d4e5e1c78f76a72b0e6490753938b2e442a9c8c06f1acd483e1c78f531e77037c06d873d25ea1c6c2ed438f8e760e3c06f80db0aae176c7a7499f8e9e25ee83088c292e7006c014868304dd25c62c781a903a925b616b834292d30f241fd495b8b1e1d1247ec07300e20f5c1ab839091ef0a6414b8eb2871f15742ab873b1e9e037c06d85d50e0200ac00d9391071e23dc219806f1a6e01d479f8f3508b623d247bc06f1a6e03740668299052e3c4c75e834705c240021c7d3910e36190c47b938f0056006c219806f11fa0e3c4b9897b133e109c69882971d710e3e015801b086609e41c7895a91fb01d40378d33052e3aea1c7c61f00ea01cc038806f1e7610fc3ab838f12b923de015801b086601d447c88f511ee) (ReplayFast.packedGroup 6 0x2f1c066801b0be61d142ce8d671a8e090c0d881bd19821a0c05b424384e2013403780751aaa03ec0388ce503c209042ef810f00e6345c03282130f861e8c82d81371112136c210836706d614944228849113622bc121873711a61da24c6c59322d914860de91528a370114211c0ed1cb1090603780751a66355c39d806f00ea35541388d3300e233946ab818b1a02338c2f084a70a36148407d810f00e6345c4cb8823009a1cc445282410c9e233c03286cd131a108c26a880f0031338e03a806f1aae145c138813101be036c6ac838f00f217542b0899709ce162c3858513083e208e398882308c5335603a806f19fe340c22c8d00997f330c22c8cbe898b349422c8d2884ef1b747cd427184ee09c403a806f098a4e2469944c5898a09c413b818519a93366038806f19c611646734cd580de335466c4cd7a5721b42663cd1508b234624cac7290a9509de4ca845f04ee331c9e280751c35331e4ca845f04e201d446849a3859e02824cac27704e2131403a8f31030a384a46ac8ad0e6d09de22e827100ea2344262827108b611740c28e1484e34f0c2628185132a09c466b84b127864e9c2628071134637540f782771b0610f6248929e84ef4e9c39d843d1c1223543a280731c0201c46ea80db00ca009c2cd858d031606bc6f582771bc110f6075803d00e63804032801b00520a6417a843d1f7e447c6fc49a380de33623b7c76f09a9265666b845d278601bc262873b04e201c4663851f0056006c21989a31c0e14249d3916d132a15344c149a3898a00ac00d84330a124f0c39d841f0996268c8cb4cd7a78613141388075278e386c66b85e1031637a266bc07500de335c6ff873b00e2374c0f784a701ee019470c879f101e1354703c6cd0c9d37fe03980751bfe0bd418083031c0e384471083ed27931b6c7684e1980ea022c0488d7f091638629e3d3c3278b0614262427781e609da9e1c4c500ea01bc6b3850b19a2383422e8e0ea75f4e9c3a24cdd8dee152a66dc43f1de923e638587348eef1ddc27d4277822e09da262c2710b3a01d401493ad19b64f0c0be88f9098a333c7b68ea30bc2337247cc59d278605f42ce92b300e601c401493af08ba3bec72891c10a3e3b4c14b88f8a78705f42fa53c181ea0a6417a879520b21df4002807ca77f1df403e53bd80de2f343a24cdb80ea336c70e845d1c45336e0378cdaa75b01d49d68f4108ba3d329ddcca32767117c64b53b18dba3b429d7c59d256601c40378d051ac233a42f0851f12fd131603a806f1aad09c6262859304e1372e8b68f9a84e34ecc9d88271098a372c9d753b9847e22da9dbd3a719354ebe22e93af1e994ec613884c51b9601d49d88f40a0cf0bec83353b5852e46129d9cdcb098a09c49d893ac917322e480953b18b264ebe0be85f6a75b01bc69c53ab8d021d1221ec2f504720b3c7df80a1087a1e343e88280a7070a549c153a98d661d6a9d3c02b00364b9e38184329da30374066834a9b9709c426292e71b9601bc7688459030a156c6b38d309da34b9c0378ed104e14e960d4937c9b974b9c6e58270a7471c9c47e52e784e24e8c22f841f25cd4e8e262827100ea00ac00d81850ab610cc79d8f34a7333a6422e8e9aa71334c422c8d36a6d70a5c75e52e780ea061446849938e0601d403988a710ca3c0c32086ff0d660d3c4c9889b0bfa26328e5c45d1ec9453e6ab8f719ec2117c7b64dcb80ea01bc0c28d32898b131449a4dc386d23d6a66ed1c11ee23b3a667c07500e63bd2138c4c504e201d40378cd71c36383470e873b1b96265c467845f01ee01cc6ff8065199e370c4bf8cdd1319372e13880751c3638746658cd499bb1c2c39888a7114a219442192e70a4a185c27084e3008208e494790bc84e309c42628cdd1b953f5614c88fa9b9711746e580731c023dc614b88fa99bb09c422d845d1c2a388c665c55b1acd09de0da827684e301bc66e8271199600ac00d8cd919aa370c2194ccb80e201bc66585550321090612182410fe53d8e3988cd38fe62292665c5eb19b509c60378cd104e2332c0c58cda84e301bc0388209032209c42ad8cd9199f359c66a427180e201bc66381e100e6333c66e8bb1098a037c06d807500ca0e3c467897f0bb617544cb8561087e1474291843b09ce162c4c885130e46336407d8731114e219478186ff0c820d3c3ab889b19a6090c180836904e13c0e20f85f90c262632262c06f0bbe01e42628f0319b13c9640c88171f8241ac00681549e07177c2628f029047208c4574f0380f201bc6b0806f00f23b460c28d369ab71d1446ac6dd0c9d13162628d5b030a01e446a8ed09def0c043ea4ed19ab601e41c78073005247044838e4f9da60a5c77d4e1f8b2e486a6adc0791ab6372e9c78df89ab701cc7008297071e26b648388d59faa1cda262c0791c1e13140bf80791e991316038806f032e13141c785610a1601d403c88d19e7e1e9622d8f34898b01e4015801b0aa2131422d84331e69131603a8f3e80f301d4037802b0036332403c8d331e763d042628e0d099b142c21944c580f201d4664806f1a663d0479d8f4300e238fc0398ee3098a1334265838f01b604c401f810f0f4a1df43bf87850f4e1e2c3d087f1233e3cac4688dbb11aa063c9b581c50362399409b81e709f2055428b856091ab01c403a8e3f00de04c40398ee3019a)))) (q (q (ReplayFast.packedGroup 6 0x238478885a305ea41dc6a7877c91c311a4120827100e201d471f810f06ce220c79f80f707d63d0c0f784a71012320c1f893b11ace14243a2480980e201d471f80731dc601941c38f2b06020da4465876c87d711a403a836700e238fc79f80731dc616741c78079132e23841f583b706d20e1c4af43eb80ea3c441048f2b07e2258c1f588090e6d2386120807508d23cfc2ce807900e63f54771488384e201c4234806f02620652234c367048201d42348cc11e46330444193a704e2090421e80f5007e01d466790770efa1dfc3d3878b271e372403a809f014206e44d182c711c239741d08eb09983062c1b34965859e0272470c07500e238b4762810f233d220e1b3824100ea062c7b8446980ea220c23493a72775220e06e82768f2319fc341834888d30fcc1de8744881307b477b43bd81b603342cd90c486cf0904138807506ce3a342348e87077a10241718075186a1d142488790881301d461a80dd019a006c8b080b6877b01d401f8da101d60ef4204878d013d10261de807500e23894087803f0f4610223c8ce9908be3a821dec0751b4203ac0388e25021e01cc73e80dd019a365c4418e9503da0c041b4919f0faa1ebc14b88051cea0ef41f1834305820b5c3c88e8291070374066807507da0e8474190b30f2301cc03a8e7d047e0bec07582a70fca1e4443b446984e201d403883671c4a043c0398e7d048241dc17a877d0fbe1e9c8cf8e9508d2220c6d08d9707424a2c741488384e209041b3807508d206c40398e7d20ee1e143f882f5053203d4066801b016e0b041d8832c88d301d40388e25021e01cc73e90770efe1e8401f8409826e13e475080750056006c22f843327310d9e1388241007e01d4039807106ce11a420480c303c2078c71f8e331c9638e422f88c520ee0a647218e4d0efa1dfc39d904d0f42359c27c81370026044c13f836f0ab6265a204c24104e201d4039807111063bcc7258f2120ee0a6417a8f6d118e1022441c24104e203cc01f807500e601c422f88c504261f0c3c087a311c241dc71988831ddd238603a80711e3638e4441cd67021e13e409b45a380ea01cc4b28ee288d33404234827102620374066888307da168a462c5df1a19220e138824106ce231422f84691982345c08788e107c6220a660c07500e6333c62e8cc09a2f01d40388c151c9a330639d859b1ab52386079803f00ea0784849821106d21f0c7ab87a3026e13e46b348c588d20d9c120827100ea01cc0388f3f1de6392c087888307c60fb46e19092910704c406e80cd0b4749941a1446986ce0904138813100ea01c4037818f032211a42d18e4b1cda4a94087803f0f6e18163d181348b47090422f88e30ab615542af88df11c23b1c4724469918a090413880f301b6019401381af08d2168c30288e30bbe345c0f284a72269168e03a807318ba168a302c0db004e06bc03a83010c0a0e841f693c91981181603a8c8f0b471634270c73b1ab511a6462807500e63bcc234830105f63d6c1d08f0888d301c403a8e4b00e63bcc079803f003600a420490bd1d9a099c16082df05ae371c9548f088813078408780f3007e01943be877f0f061e9c3ca87a10f8a221c09b82130a2e13e42ef85a3071e15821b3c24104e203cc066807500e601c400d81b1037a06cc1b38ef31c96371c73681e1016e0b04204907305b23b3478490bd04720bec869440980e201d472580731de63c84693907705321f543be8f5b0fbe0e849448f0886cf09c40de81b1048203cc03a80cd00e601c4032801b08be347c1b38c151c7e38cc6c58e431c9a02dc248873b09160b046ad8e491c72349c04884a320ee0a643be87850f2a1fc4105832c86cf009c0d880db04e2090422f8d1f035e06f403a807306ce36b4777849300ea01cc2c68c5d0e890d9e0f08271021e036c0d880270482117c68f81af037a03cc01f807500ca35546dd8be51b921cec2c68d5b1b72349c83b829911061f543be877f06d60d9c6df87a70742221c6da808f224e351c3ca84e108d218142044d598b1a126a6aac2411aaa033400d80b70d06036c01381af0b1a01d424593bb0e893556066801b016e1a0c06d8027035e16349d784949a4f01d417a830105f63c641d08f009a3f06cc03a8c251b2e10f47344d178ab615542af88df11c2239426d870b0a4a212490548e39a1a238a680c271026201c4037818e99cb416c087888904ea1da2671d09b20ed330618182fb1e15131e03a801b005209b4624424180ea01bc1388d330482338c68084c71aaa177c037807500e233940f0810f02aa416c3e18bc7019a006c07d8213036206f46608f8b016d131e037807500e233941388d330482338c68081e1021e055482d87c31aaa03ec6868213036206f42638cc09a1b178403c44c781f601bc03a807119ca078408781550f5e1fc47e080731a2e0334032801b016e0b046ac8d1f1a1a0b6426584c71a4e233c17a80c89ab301bc03a807119ca078408781550f5241c40398d1705f64a22686c0cd003602dc160807300ea01bc68b8d5705b23434693829505ea03e41974d15837a34526abc0cd00360b7405b4d47811e08fc3b34d25808a3456076809e99ff1d1c1f04ce380ea01bc0c58d5691a71cb41c8424180de01d41208d5684871e8c3db424180de01d41208d330ab6157c0c5859304e201bc03a82411a02) (q (ReplayFast.packedGroup 6 0x3f041f5919f117110e6039806f198d0ef606e80cd068d0dde04580911b5d04de120845d08b609c401f82770096062c1de837708d217b4079813708721cec3bb807d1ab64e3c47f477788ba116c0398ef1021e037c06d877d0f4e202c1f588871dfa145c21b843b0916175477c856308d910e622d845d077a019421c873b0eee356c78e477788b611741de929e88730784079810f20ee0a6417a877d0f021e9c8268887087e10ec8e64137a71e043c09b80f308ba037c06d80731b62369c14b90bd0efa1e9c82683eb110e467c6e78517087e37042ed937b0eae374209bc73b01e6116c22e83bd007e043c0de84390eee01f43be877f0f4e1e8444381370a2e13e42b047779ab623fa21cc73b01e6116c22e83bd007e043c03284390eee41dc6ad8eb48eef06f40f080f3007e1dfc3c1878b0f8a02741d782108873022c21c45ed88b611741de803f021e01d40398065273239fc94f8da3011603ac9c78e77087308e421c90bd086e4a3a21cc239052e022c07590bd0efa1e9c82692d902aa10e4061828088d309c4120804b04ee0ddc22d818b00ea11a42d1939888d309dc23485a38a12359a234c24108ba116c13b804b04e2036c013873b0b3616342cb81af0ac239ac28b90b10366239446f873709ba1dda1bbc5930abe156c22d845d077a0ddc6ad802b003610cc78e43bda74e32621bbc55b08ba116c1bb80730532359c77843778ab6062c9c780f5007e01f43be904d0f4e043c0398d6708ba116c7788e9b1d920bd44438239087e0a021b5c4f70dfd09de138810f00960904098807300e201bc13b845b08ba4edc1b58efb0b2606449a883771e4e03d483b829905ea1df43d3904d271e3b4c8c2823906c20a041f588f31eed0dde06e8dca86d709041b5859d0a3e4acc494436b84820dac13b845b276e09c422e803f021e012c09880db019a01cc038806f071e064477d8377046a0ef40d88d5b1e4e41dc1b3877e86ef01cc77d83f31e4e0a64483436b84e209dc120845d08b604c47b283771ace01c403a854301be036c1b54377848209dc22e845b1eca09c409880df01b60ddc28f8fbb1eed0dde138827704821174098807100de25fc39b8191115e082442f85e686d748bc9d085d884ef09c4098807100de0644025824104e201bc6b08459094a35342f684690b26168c1b5837703da09dc6a24377821e01bc032876d01160244662848b1abd0dae0378bcd01ba03f46e58d2a84ef012c13b837711fa01bc1208d6108b23534234859304e204c406f80db03de23d46b3922f2436177213bc5a300de09046b084690b26012c138810f094a0dac06e80db019a232c1f0822504ee1d1c2f791af1a5643e467a81e71011168e03782411ac211a42c9804b04e2043c252836b00e6346c06e80db019a0d841b48d4507c21d1c2f790f90b4646bc67a808d04ee079c4048d2a84ef11a42c9804b01ba09dc9de480980de35a407e86cf1209168e1128469809609042f68271021e01bc6b084a506d611646a680df01b603340328235036211a42d18809019241643d685170a3e4e449528fad035233d2404c0db00de09c4025810f0482358425284591a9a0dac40480cd046a07bc0a8827d12fe40146b34809809609040378d6108b23534138810f094a0dac2d180db019a08d423485ed00ca1db40f7827d126917b6039806f1a36037417a83031a5642b46b445a380de2f340788cc5077a4a7a234c08b011a33140e28cf486d701cc0378d1b00ca0fcc1f78d2b1a8a0bd407e836903da1db41c988ca86cf1e8409a404b848209c4038806f003600a41b38ce1021e34dc22c84a51a620dac0f7851f0b46348c2348045009632f47378d0a88d301bc1b3827100e2338408793ad1a6e090425284591a620dac0f7851f0b46348c23487a90f4234046b3806f00e2338408780731a26036c06684f9026e06c42ad823507e215441c38d2f06d225722d1c06f00e233840398d1305ea03f4473905886d734041b3806f048234dc22c8d31275a01cc689807500e234ec2f58cc9071e265c1b5895f070e0edc45c899b0eae1d5469e838d0c3e1bec320899086d70e3c4cb806f1a7601c467080731a2601d41b4836b1a5e22e4398899b114e1d5c3aa88651a7a187c4c88f030c8111a6680836700de090469b84591a624eb4138807119c2043c0398d1300ea467c69783eb1a7617ac664838f132e22e44cd87570eaa34f430f89910c821bec781838d10d2257c456836b0e6109ee022808b021e078468a80ed0f1a1e2482d87690f2a09ec0a9436786ce03d4120845d1e260d9c075824108ba01d44688c871b7a12447bc807504821174468836701d636f464380dd019a0d1c1718d5286cf090422e807306ce3b9c85e938f1d790d9e1b38469274e1224243874488d309c4120845d00e2390408780731dce4eb43bf87a10efa00fc0328f470122101496c8d471d7a3c146b384f90a1204dc0d88d5712e6126a1f5c1ef0a3e05521b3c24108ba1e92120c075048211a41b38f3b1e7d0d9e03a8469048201cc771801b00523cfc07b83670efa42f41368eba86cf11a4120827100e201d471f810f06ce220c79f80f707d617ac7a181ef094e20242f68c830b463c441f893b10e89168e03a80731dc6019414c82f51a9d0fae120846900ea09c40388e3f1e7e03dc0398ee300ca0fac7a181ef094e) (ReplayFast.packedGroup 6 0x137c2b74cf381e245f2677c2fd054d228e07d88a2914303e4450489f8956227a44cc2ff1131225601e8894998f163c66348cd8b1623324c8c2511321233e03188ce8eef128c3bb45ed83fe17b2674c1ff098909c6081827099cf011468a4ce58b3633aa671c3992655337e1dc900a99b3081487c4cd58b1e4812444c069111121de075887684fb18b413e493d8a9e24f2667c39925dd15e60ff8578999719a47f24cc98c3e241a663c1a90b0533160d48cc38b021bf41d54cc189820c4c0734cbf897a14b48e14cbb8dee0e9265cc31b07f532d61159340919b06a4466499b848e0a2a4a6c35707110b5633f894d05aa1a0c4cd4b8390c218524cdc90d064e23b2440c7110e951fa68ec8f7c85ab2e0c4cd88810fd20b525c2c6890da50b5616a868312190b56476808b011e0b525c1c67b128d0b5649d826105a92e0634289ad879a4da24cdd1e51275265e130925c8fb30c24148429f84c20a7c92e88650fb1264e019801f04d926461b8828e93070fcc11a497f848e0a3a4b9c6d525721cda4b2c0f5120d258e37e838c92bf40fc03f495da2aa06623f6c2c30fd924a625d83130cd61b12483d0ed2701241626082050eae176247fc23f264923f602f814891f70ecc51a48f5821217d2479c8f317061a1c5c248f38d1a1a245c048e7820e0d2a472c3ab05ae3f2a360c03d0d81238e29b902891c3186446fd32d0da5234603780ff1f61233e16b90a4919b139c2c048cb81e212a47df48c58dfe430c441c60b007104de38381368eef100c23646e78c624dca361c24f1fbd1b06075907c8bdb12e42bd85d88b4719ec306847d0cdd148e4d789b104c2270a290c5952755147610083e08a131b0407286c288730adc17443bd8d1a1d3445f87f710ce0db4373862284fb1bcc37686f9204609ee184828c84e30b64120c05d016d04e602681388097187c9bc401b80e2090400d804b04e21174728427180e201bc674404b80e201bc00d804b048209c413d818b19bd09ee22e80710316389a138c0710036012c120827100e609f401f845b08ba0ef421c827b1c6a363439d8d5b1a2a338c71d427b8b2e359c13d44398872124413d443988b60ef494f827a84fb09c400d807100de10e465a81bd041209f409884e111c6339a270c59b03b510e6037801b00e22ecc120843d04f5108e0de8964877b01c49d38c1284fb090400d8ccb04f701c466c845b08ba391213bc5970a25083637786eb0a9504de3bd874a80f30114290406584724e0a00dc277041a168c138824104ee012c0c58137041a006c03280f1011612949d3806f09c2359c21c8cfb00f207bc3bb407984e209040258277026e083400d855b0aa209f413d4065826e0834039806f00ca32ec24893a7253d01961068277199609dc10680650aa2359a032c24104e2012c13b8137041a006c9d3818b00de019465c849104f601e4265851f22da260a13dc277041a012c0c5813704821cec2b0850300de037c06d897f132e10fc28f85230a3a1cc44c88d070bb61c8c4c9406584e209040258277026e083400d88c512fe10fc28f85230a3a0e3c2b0824104e2012c13b8137041a006c46285031322233c0878065077a09ec1c789970e6201bc18082f5060622e4696899b0c5e264a1dec2710482012c13b8137041a006c46280fb03c212940c58131037e238c10992650f8e0ef440786cd09a909ee07d81e10bda08541d8821280374e9c0c5806f0056006c219850904f64a7c661427b803600ac21984f9021e01cc037804504f6108c67c427b80de019468180450116043c0f080ed04f634522f4c5630ba909ee3c6878b20b617a40aa80c7086e09ea3bbc04500de01cc67c82f500ca3efc167938f19ed13162bd81ae8873078409b8271021e0904039806f00ca01140de80ed1a4a14843c588c50bd2346417a8d28841b090409b843900de083426282f504ee012c0c58cd501f20784138810f00ca220c36687771a96100402688cb119a17b42f482111a8e1d9c0d881bd1a4208e465f8d571a1d2336037808f011a23346908cf307420fea465c43905ea03e403783e71a864d840378d4b009a10040f08439021e01942f4878b1a8e1d9c69082391a1e34548548cbe8bd31ea42f487968eef090409b843900de083426282f504ee012c0c58cd501f20784138810f00ca116425288c511960f9c69f8777042606cc67783a11a3a023c3b748cb85ea03e40f0806f00ca08543e185ed20b6023c046919f1a3a33bc1d08d3e910709dc02588098e76193a3d0c2a70fca4b7a3bbc1e1021e01bc03285ed011e023468e83a119dd17b63e187bf20b61e542f4c43b02a9083613b804b0e7608343274469808a06f40769150841b0904037813704e2012c13b86db0bda12cc21c861f0d9a1cec0c58cd503c2043c1068d4b178a03ec4628d5b08d2164c46744698606037406d806f00ca1db43cf836106d2201c69f869d07da33fa106c24100de04dc138804b04ee1b6c2f684b30872187c366873b0316335418d810f08b210045e58d5b08d2083428f83eb1f861122106c24108b204dc13b806f1ac617a410689ad11f511a6037808b0122330c2468d5c841b09c40268241080212cc18181e1026e01942348ce5132e41ac106859b11c917b66b284591aa111a6181861f0966043c200804d19ca221434e9013115a1f6c15182390ed6))) (q (ReplayFast.packedGroup 6 0x38fc6b48e1915d22c244e18af515b62c042d0820f087e3a922a1c5570a853a7e01c835f09e21bfa2a1c71f0e7a150c2a086fd1f060e9c1ba83e09d372a845548aa515462a6c5578aa70b42109c3488f6a9d271c6c8c64d5d897611d407180d301be3894152846722761b7c16c849f1d063a4c2f787450de21554219801f035e0e9c1db8d5b1d3635a46ae8e198bfa38649a24d5d95d22c245838d5d15b53a6e5768b15162e357456f4e938dbe389411a8e9305b2127c00f84329d332bb457c8b171d2f137499c8e959ff613ea749c2d9093e38941598fc7013200e40d7806100ae0abc89d87450de21bac376864b074e19041f083730702063a741d1f9231939be1db88b89c8b2bcc4e68e4515c93966348813682cf13c40b392209c7f2bb44e38af916062c5c55e85a1041e109c74f4defa456229a6aec5ad117133768e8836f8e0e4762103c3311c4a0264242802b1c7e357416c833f21c63ea474187411cb2121401a8023029200ac1528467040e0f6c1ea933d1bdd081e242841900563f1c152809908ce0e9c9be834f0dee1d74103820919ba39ba103c20702960dba72cc4850832106c743833f006a008c0a4802b055e02642338d5b1aaa39641ce91810dfe1ce47ce933d031d396615283a726fa0d3c3218e5913e62ba45848b01151e1374301870f0d2243a2743c71b1cf93a0e242840d05b2127a6aec2b306621214011826d1ab939f637f839d0eb9337615780e7267a07d466e83a69cd70f6c6d04e499b4e39ac55092e1153d357623383311f8e3894242802b0832106c20680231c7e0acc6ae82ef091a026415780ad01ce389c7244def9aaa37bc72e83b1137e272c4e689b5137639de26e8b491ff24ce26f7caa1136e2a8c5578e390b4206dc0dd8dee9c972bb44e38aa915f22a4c7258b169c4f17cc3a2933d1c4d392617780ad054a3924104933d03ea0e9c6d086f70a9639be6d38d291cd70ec44df92e1137939267358207076e0e741ed83d507363922734c0fd219939261528d291cde392437f87051cba39a42fe865f076221ec8ea89ca9cd32ba45848e69138539be5768af9162a2c5c736c5a1117139ae152814b04020e9c9be8da1069e0dba734c20f0b423a4a1b7c36f1a5139761d889c086df36e41d889cb136a0ee41b74d5da27612346ae4e598bfa197c6b4887b10c24d12725c5a1041e0ee474b4e498dd6152c2b083b1138626e44dd84271935391610792e09c87008c1364e399c722a7271fc3310336389471ac4671c6938ee8ec91d09c6b0a946aa8d5b1c720ec44df8e35138538e65508aa51c6b4744719c5fd243a2142712c2af067a3884242802b006a008c7128e3305de0acc1364e33867a388404c80ad091a039c3a283c71c4f1bc41d34e25874206bc0f983fa9c4312ec36f43319c2a0cc25cec311173925764ae81969c370cec1774e19a46a197a70ac58d03523e542c04e13887e1882330c6030d221982708c689026d382680987310e162b92700c4271f9d0cc61988dd29bff113c3204dd5908222bc8094dd38b1a37462c08dcf8dde1d126e5c6891f0d371e031849e9b8727241d88aaa9b832a945568a9f0bfa1c2c8f14dbf954626dc54f9251037e495a6dcc9cd07622aba198c3311b5b11dc23d80991b72245c15981ad0b1a36b26dcc58d046217ca6dac68d259d36c60f980e69b5b34ac01c80ad0be6127c0848dac9b5f127c6d6c06305dd369e4e083b1154536868fc875c9b1b01a482e4d8ba3be40725c1cb8310f535a64dc83b11535359e183834a9acb20ec43c84fb0dca197a6b1caa51abf0ec44e14d5d84da0bba6adc9bb1aaf0ec454e4d55938e0ec45544d519f3a063a6a7c75f0eba1c8c4944d4b9082496a6a3c71b0eb9351608f81489a872c5c5898abd16162b7c2658f6e9a7f07cc11a4d2d849209b2198c3310b1a11dc23d8099035a0acc3a28d2d1a5600e4380849f00c60bbc19f864e9a5f2f9c5f585e117b134b69d3849e8663163423b847b0132122c05980ad066224d4695c2af0356039a198c331013206b415989250071256618986c6866315f40d6833091b3272432e89cc8b531c1c3868a9886630b6419885a9074202643a286df0ebe23640f982af1297006c07348d9874202641fd88d9056600e249cd01316922a6246cc8d9128a24644a58959041e1a2461d45a985b20c4c2d481f3123f472400dc01b123d16a618983a101321d141fd87010de21bac3ae86cb0c6218cc49c85a901ce07ec2a583911a4f158464ec39b191124e661985e119390cc616c80991a4e0cc449c81f3055e16a40734939874224e2694caad15522a9455790130bfa477c32f49398e8a0fec3af8c37192231ec6578cb107ce1d2455743319a4e0b64189833103e616a48e4433186260e841608330922f23641d889188b5324e4213891e86631d141fd86eb186e324463d8caf0eba0f9c0f180f905ee1b1c55789170d9a16a41984d2799321d12692c0f726ed348607691a48f97080c3e54d1f83d243fa211c0f9084501e607680789a3b1cfc9804d1981ee438268bc0ef211d34560358f749a1f07fc8d74d0d8602426245dc4a9117522d607b88b4930704244c148d18126234221cc67d0871268e02389a29a0f1a249364d0383d64d8a680c703268d33fe25992d499f703c404f4cf986164b3267bc1f925b533d602291ba8adf) (q (ReplayFast.packedGroup 6 0xedc0fe820107aa0eac37b854b1b4e341c7228ef11d8a0ec473b89b49abb39ac89d82e508ce0e941d4834f06ae3f947258da71aba17f47788ec51b721c1c26e8ff31d4935765748b07161239dc5474167840e059c697d2150755059e89d82070be20b947e3819b035e00d41af8485074a039474183b707c2059c6ad84671b4e341c7228ef119ba3b12683cdbf155d0b9619e82e905d6388424682e5090a1bc401a83ab19870e940fe81ae9193062c1c644ffa1c6341c27f45f18132081c23d84770b1a330c2f881ab035a245c87184ff11920ba412583a51a0f0c6436f48c9a1c600e43a9c0b305d517c62c6847701321d1419e927f0dde1bc417482eb0b020e9405981ab078a4e3407344ffa1c649f407342078be213fc10345f19c2a081e4648d070b2644ec10384670be21d4c4648d0701be164c6ae8e27015a3ea22f8c8c91a0e164c89d820708ce17c43a9c7530b2644ec152894712aa249c46d8f23127517c64648d0701be164c15785f31aba07cc2f84d079b5a374a464c8c91a0e081c0468e349a57033c7ea4d079192119c1528e2511b23a1c68348c99ba606b42c6847708f60acc10380991192245c01c8d2b0166127c03182ef02121d140458d2f1b4d23266e981ad0b1a11dc23d82b3040e026446480391a5602cc19d8daea0fb1c7432050738e52190282ec5ad0acd40a607183e09ff7167c3fd4fe583e608d47eac1af01a600d42424b958b4a2e527ddc01f004606bc07184849f2b165c21892029acb13746b2433184460fea103c207066213fa7b5c2252681037e01580de9c7713747f2454389ba150a6b2c0b50cbb3eec39b45438b424ce4427884d107a216c2f284fd041204c493244ff854a119c6b285431c763e5432e84ff15962b447b58ad48cbb197c2fe8b090cba2c127cacae915de3dac579487f90b2223227fc4dd016a166c233887b10fe20f442991d1033607640988f1b09fd3dae91b8f1b883e339274cc71307721d3271dc0b50b36119c5768acf162e44ec58a8e990e0e4bdc0cd8e3a8a870a9423385431e363fec7b5905d1f2a2b2c5699029150d3e5605a907309ba3e547ea8a8e9f2b166c7ca507389ba02d42cd8b070bfa197c43d887f107a214c8e8819b03b204c427f8427158141765748af1151640a62fe870d23c53dd610b80e69e37150c05a8aed159e2c5426e8ffb1ed63f545494d65816a166c15284671e363dd46b28acb0bfa197c43d88611ddf339470cc41f268535962cd913b08ce339420f8d651dde229c8098b071c322b027cac5fd0cbe3e5443d4e33960e2c747198afc9ff712ec242840d19c93dd67ba8ace9e3736847418e6b07423c6c7fcc22103ad3f9639a88a71076213427e91d10262066c0ec40df81be12127efc41b09093a6674c8ace9fab3eec5a44f6b87ae3daa7ddc59b114e20ec9004fb189ba166c752884f1f2b20f49004f7790a6230c3a54f758b36119c74c82250be53a662cd8e99083e489a7b8d0e30dbd3dbe2c9913a9ed71c9c3b04f5b908221aa7abc7230c813cc64e283b1154d3b1676289be9e570e2c790c1fb024a06ba785c3b915253be63fd8abc9de73df47fd925a9a9f137477c48d98792353a103cf0b040e0cc4233875311b13bc64e583b1155923661528d070b261d1437888d89c930f0c9be48d99c92236456a8ad11e3a2b4a46ccef11de6272c4e68eb111b13bce7798f211dde1974344870710fe21d442988c123a23c643a64f219e462ba2779caf1163a137477c865c9de32bbc4e48b0509ba17f477c865e9c932c5c58a8aed138e2b3c38384dd0e62229c41d884d1de5341e7248d07158e3bc456a4d079a0e2bfc57e8afb1e3b1974758c70723c1341e78e8f211a0e3c8c75889cc9a0f2ba46838b089e4717f432f887b10fe22a441e885320261cc457986e31de53c865788d0716393c765778b1b160a38ce7198ea49cfb21ec6e0c8a90e6d362e45387368ea73c746a783c9054a119c3a993490eb21c946e083b11392272c4e28d8b266d1d4e6a783db09761d4c2428f1b0832106c20680ad1cfa1d0424f4f1d9a9e0f246aa4f1b890a00ac94c4f19876e066c1d34f0b8662081c7434f09869e0e9a781d3591d493c0644786d09dfb1cec67e4efb89961b4277cc87b10fe20f44298ef38ada06ec27e4ec98e1e1a343a54e878e021d142c98543054a119c7438ec89de32b446838ac89d0f3bbc7438ab715ea38645644e879d0e3bc46838ae91c322ad2778cabf1c322c12777cb0915aa38645614ec988ce150c38087450b2612345818af916262c5c5678aed09ba4ce4427885110c21dd4764831b05de096c30c8ecd884e2af2764c6d51d8f132c55e4ec587622a8275ac3d507152d9e5b6868d16cd3ac64df8d0713912e9e3448691174d3a1e5638d0715a138e634486911619150e380871b0eb212ec242841908363a1a103c331054a119c71282071aba164c24385431c7239247508d5b1cba3ac45748b0906de2c1a758c5fd0cbe36e41d8887f137e214c752c4dd26713a865508a9d15462ab41b78aae9c932b3c71fcaed15f22c5458b836f89ba0dbc99c4e39854a46349a587250e4e4bb41cd8e491aaa369c71c83b1137e26bc4de89c5136a167c13c8eea9c7326dc0db8e388a87038c069823509760abc7e382a508ce190c74985431c7d3a6e27d852508b2178a71fcd5b1d36) (ReplayFast.packedGroup 6 0x3c0e1db83a89abb264c6ae4ec58df60e9247dc8fb13953a0e13089fc9cd709844f84e4586ae0f4c1d242078e5623120b3cf192035037e06f8acf0cfe081c3808f9301be26ec0b38e449c7f1a447629037259d0b9638083570e421bfa103c20705ca037c2338ad315aa2b2c71f920b144938fe33f91ba9c4b1a048f44e1586ae0eb2330c4ef2685081e06f8a9d040e037c3308542840f037c56a8ad30e0e2a7456585fd040e150e1d78a24840f1a040b38207016a0bb412d8f9081bf150c33080df05ca29d68568a3081bf150c17280de8fd319fc7b742e585ca19843f440df85ca037c2a1867f0b26198453a4d4f884e4d14990886a81bf150c172867f0cc21fa406f87011f2634ae70a8fe481bf0b942a1866101be1fa61e4875f197612ec35891af0909037e17285430fd217f4330867f2696037c04c84671a9e121401b840d1a561a143588659057e21ec65d88a907b6039c7128e3b8b36407a712cef1203a3cc2695c2e5090a00dc2a186610cfe037c04c875f0eb20f641ed86f70dd6039c15f8f931a560eaa6a7c5430cc219fc71246618cfe0b9406f80990cc23ec47358e8321c51fa66d6934b08ce2bd45838ae916022a3c30187090fd22b6c39287590d0a2d2445388790cb1150e33f85429a530a2c32045438a8634a43808d4f1f26271a694cd4f0a8634a471d8e3e94eb17cc7128a749c7f271c5188cb5215938ee17285431a522c5c5768b1508ce1c1c2c98167016a38ea694c54305ca119c71f4b9d884e13ea2a1c5431a9e0b947b787011f26119c4e089cd137e3c0c85446618b36059a2a1d2030a86353c1728fc708ce164c2f98a7501ca034c25d8e210cc2272c11583428cc34874330922e94eb037c04c84851f52008c080936526ba02dc37883ab173a0e9a330c7070dbe404c4538745109a21e433086f10dd61bb48e8819b07560e9c15286c307e234a48e98641075e29d2917ca29137e08ac913c3af1541487651b89cd04564732901c20702ce339405a840d05da392e03184328cc3180c26e884d10f2226c8e88e4b0cc147ee1db9266a11f230c7194ea1a3f62a8a719c6910e1e1d2a2a1cd4f05ca150c7198ea09d0f1cd44538865268a294a719d08f08ce480c5838af115fa38cc2fe84dd1d4a1684152884f10a649a44618a9720161c4c1db8e8710e5480e2339203243a48849058a2aa44313742fe87071d4a1684427885110a621cc43a88c3069e474c937901aa43b28a4905c5fd2026229c43288790c2a0b248e9520388ce480a902c2611f21480e574836f15e9423e4e68b09163a2bfc7f0859b0e8a1bc4847884f10c24d14561508f95e6037c7e3846723a23df40cd8ae51fc60eac1d382a50d860f1c94c91d3097621ec83988a9211d3f567ea883f09f53a862a182e508ce477c8f18ea123f60dbc900c3af146947ee1d78a2aa3c72a848f0c3af1451477e51b91cd875e2aba8ddc33d1f63059c10393349d0f0d3c1d245439d0e0b9423381671f622bc42a18afc9f631c1c172846702ce081c05a82ed04b646ec7d892c115e946ee9608ae89d0f353c17289cd15e6359458e4d4f9d0e353c71a51af806e0afa743c1b102cd392e15291849b7f066c1d44d4f83620b942338dbf02ce0ecc47d8a371a9e3b147434dbf8362059c72583b3146e288c2138dbe9a9f0ecc6a78a28a34b164c2f75185833645f61a783aa9c9706c40b38e4a9abb06bc6ae83a885cb19fc1725161944a0ecc4dd5153875e2a928a8c3c9197537466e8886aa24f0d5c93483c30e420e543618388a23f008484450ff876626d287cc5a50e953eee1d989c49cef0ecc4e146278c4e09e44fb4da190ae2292172c58d1cee13fc6d082e51f7635542c691fb0d0a13fc9a58467138626c44e285fd0cb221ec4308997135d3eee7dd8e76a1d317ec3848f90a1c31c245484e9b8c061a44709484990be2124420871109b6169474d50c586ae1cac1c650b18afa1bfa854cec50c86271273bd0a91cee163427f858d2276272a854ce770b1a42a427f89c6a15b0ebc55450a99cee0b942c684ff215a119c2fe90a90a461852856c5f1138542a6431886910b222b48e982a5198a404c4e65099a57a3fe60558ff89d631b0c4a64e7785ca38d4725858d1cee17f42c6847708ce0ecc70a8745146e1bbc2c081ab21323ac432c50998132242c7f58f22a1272c743488b0e9ba7374c557508fa03a2c427f9c71b0eb13f964d883af136d3eee1728fba9fab21a49a14fbb9b423852791c6850dbd33162c78cc49e1710649ad4e2581ca034c7124ec58c061a4432c4e878c8628ba73bd13b11f5392e1d98a2c9c2b0ec470a4e458766289271ac3b31461389e1d78a309c4b0d0c7104e15876628826e9c691154d374642085009b7f48ac9164da1879236843ae85751b5f1bdc7e44dad87ae1c9c3ae4cdd9e162c5a2f8c58f09ff06a46e842e58b1a081c6628167840e17c417280df0132059c24682eb05da0cdc4c984ff19ba357407181fd090a3f347214d5d835e45a266ec3a507520d747dd826c89ff32ec1ed84ff035e463437b83aa997732ec3ae4167840e17c417280df0132119c89d81670be61d1468386f107560e940cd84ff1d06356c7788ec519ba36e20b3c2070be20b940b38d5a9a0f07cc0fb83a88a970d5c1ea83a482cf17c40b380e3090a1064735913b040e0b947e384671aba))))) (q (q (q (ReplayFast.packedGroup 6 0x3dde5558ff915424f2453a8711212e1a247bb4a3b8e22425c42988c319be420c3a583b70d12499c51d4f299e5242a28bec7110e262c9a794c5cd01be174c7948e18a21b16848864f298b3649b438093c51e520d5c390926728460edc95c8a75083e4d0c4318f8527621a243a84f29a78a166c93691b3076e0e9c1d4834f06ba0afc183831325c633748be83b91e514b8e96a8aa115522a0c5558a9f0bfa500426f92f2a3674f142cd926d14ea46cc1d7917ca5ab1c443898a88a2fb17f45148a1f1466289c389917d19bd46ce2fe8aa115062aac54f8713201645f634484df117a21e444d917d1a8546be0a1855d0a1d3fe62d093209e532a5434483291e5138662e691de9a8717f432d47cd8d221f3206fc58f03521c0406f871f22263354276859d238a0e3c23d8929198b4b549c14929a5c63f9206fc58f03521734a0d86f50dfa139c2798fe507560084361843301be4f842ed924727be0e5c8d9838d02ea05bc0ea40df83521734a0d86fd1fca139c2c78ff9074e0edc1d582a5005213642c1846701be331423b8929267a07546a191af0b1e06a42c1813108ce474c43d883d09fa38626a1cfb51a8546ce37e86f52366085a96ac1410162076271fca3724a2289a70ccad5159e38fc56642178b1e06a49eb9247042e4b5470c541b83524714903847727c2176a70cc5831483123c0eb45cda83a1c047c985cd0cfe29049d74b43884e4252520d0a916860ebc5188a232872132c5208a2496872a6c554943709962906a0d8e188b9b1c047c9859b035250b495986fd1686471490383a90132123c2ce85cd07b2075c1c7822101cd28fe5258a3f1481506e435886510be223ca0d5439946228a451184dd1a9e28b29c5c4cb2715291e5b18b3f286a2d6a51fca45147e50d45234f01a6763c025a1c35d073a2d0aa1bca9b15522a845528a9d286b109c26e8fd4a867180c38b8687286309e4311542f9ffe13046a352b38b3650b49eb8fe507560e9c014831107b64acaa16c5cb08ee160a8a8d1510a4d50ae25c85d4a85312ec7858484a6b347449ac8658a813502495f5427a8162a6a70cce19257150769b181a928392d1e5ac8a6d875e29b252ecb47075e2972a11cfe5075600cca115425a322115aa11c03709ee4b927adcf5b0c3129ae53583af16ad2d0e7ff8313057d296e52d83af1685506e368941b0bc5508606985daa83f1c2c8ed541d999e4ddaa0dc6850b3a3fcaa0ac0e5062650524b9c32b12e550660d1941789821752a0ad1a90baa1d7a44bc8970bc5504e391875aa8230c9c36952bb8d124aeaa07c41f092950362d6884b0ad12d365a683af14c5502e1d78a22a813213c41e9094a80f1694764489790be225aa02c05d03b1500e3448e98a48f0eac92383a6a11f214c84751ed831647b25d4c6871751280e1948327140549c6447888d10f23e143a587510dc249c2a00c6890e261d2a9b1c3c926c54ffe1f08feea7fb1a143ac529f83364a7a9fdc35327f30d44897d12f02694fde0b190aca7eb08ec3b487e3054d48661c99218a2fb0a948be535387864d4a9ccc59d0adb1c949a845678ace4e642b653f396922a1a9f8c19d0f5a1daa469c16311a54fbe93486c30e4e4c0297ec4dd25f94fb62e38cd4a7d70d741d243bd8e260ef29f4c3a7075200941ae93b6a7cf1c2458853e5944a0ebc54e53e3a272063a9f0c0d525a94f7e23b8494a7bb12e42ed4025812a00949d053dba7060e929ecc02904b20ae407353b7a76e4e3a9ebc095005e3f929eac90b12330ebc48c4b358e0e1c343848b34a7a72c5c2d08aeca6ef1c6c1e493511ffe13042ea80d526ed4f4625c84bb1fe54f3e1d78a1ea733066c9cc53cd8e1a1c2c54453cb875e2a6a9e4ca27075e2a7a9e3caed0b3e2b7a9e2d3c315e6167c57253c38b4a168456b53bd93ce0ebc4ee53b781ba0afa9d8cae121062c6a9d7ca33075e2aaa9d6c3a507f64e9e1838103068d4e861d383a9012e4e0a9ccc59d1b5d3fee3858ffaa723025404b83a8a71f4e0c01c938d834e3f929c4c0d30ba94e0e1ae835f0071465604a9194a5430244950536387520e9c04b86f726c54e0607280d3068d36be6d79350a6fb0f241fc5379860e0afa9bbc1ff25a94d9615283a8a6c70f247f783a926c30c4c3ad535d8e161c3459250ad86ae0f5c39390ad07214d6e1d28ccb0dfd4d461e4875ca68f1a246a452b98b324ae299cc6030d2249c49674dbf8dc60edc32d8569054a36fa992c22707f54c862d28b4ca6030f0c1c9894c910316b444051d5a3aa224295dd2bb20254b86272854f0a194b6e25f844ea5ab03841028fee99af335c39a4f03854a3c0a966c19b0ad9417626f905ca4cf1c841ab83a50d86499a95cc55d24dd4ace7fc80e6a55304c494fc20903a94a3e1ab83d7074d4a2e1ab83d70749484e9099082998b1c742cd81a919aa331423d84770b021b0c4ac86f91bfd231601c835d11893ac693483c31d614546423884e91b323648a84b378e0e1c3459b5289857e49a293ec059016d49be0a18514a4db19fc89d4e359c6a271a5cac5a11729499e1cb894ca46b0ee4841522fa4022ab290ec72b2407182c37f4fbb9f7628ba8f4ca3723770ecc4e651af961238fc58050ad8d860e9280fc597203d42a68a98a2ca03f02c4218849e9fcb0eac1d38311057d3ec606f8f198cfe4662680c3571a01) (ReplayFast.packedGroup 6 0x24be4978b31283e2c9a497c70d15d2476c56d492580322b2a436c019145a00648a9486180320b2606f8b068033006439282c910c24d8c1e49351235202540d185cf14562be434282c515f624d4436486185923a823b0d09109a10b2600c93ed0362249443082c9125e1d8251fd2bf1b82213a3b0c725145228c426e8761147e287a3b0c5fd0e1a2d24453889b069e0e9c1d2819b054a1d82497c3d7122b28a4518890d1212287c26e85fd0e1a2d24453883b1136425427e835106a61094214912e859324944308019215a24541d782c8922b42b4492886100324fb4392935127ee46a42ce85cf26c6068c0cd8095125e137495f884f109a22a441e885b09fa1794098820907f6138418680ab0e6a039c3868914925f1a144978aed10da0b1457742c9a7da2a8426e872515520b2451fd28f2516066c15287611b150b2655493ed154213743928a830e1a17f439892c1114e0b2444d8a3f0ec142b61d7886107ae0f24541870d15524b0413089e690c3037c51a88611ef70ebc7bd4861924a0064904925509ba037c392936326a246a40cd859d0ad2213c428886110ea1a148568b14a4ab037c9f68af0a413037c51a80df075e0f2455651d990964afa46ac86911a946ce8ec92bea2fb0b0c6a1492580321c949f2936307924d4404a81a30eb6173c5128685124a2b3c162c2c5111e219443c90ada61639ae1648d42924b24944368ad096e72dcc39b4761909a21e42b48d430b3a1a143b047a185e61e825a6c0fd0d9e0be48194019969a4fbc00c87dd26ba2be451589519cd64b023eec0df15f900665a690ad0fba4fbc9b181a903360f249e6801915be2b5c2fe84dd2412213443c889b0ad20d3c2ce83a50ebe24b615286850cb500668ed8aed151617f426d83c9125a24c45a488a7107621e444d925b09f60d3c1a88113084a10a41d28019054a20ac32d865f095e11b23eed0ad169a4fbc9b181a90336037c0d8814f95c62bc44aa8951162a2a5c26d859f212e17f438c94090fba213c2128429029e20f443993f924b542b65a693630352066c7c78ac7158a137c2cf870b212e1f74427814b115242b49f94f8f81be2b4a5a6cb4d1d41334e6698b48969b4f948be91b31f1e2d34947920183361cdc453884d2792425c8f14b4da79a3e3c1d78a29143e289c5a4859f169a229c4578131109a217c84b85e50b364a7a7c7ca7503524a3c9e685fd075e287c5138b4909b63e3a8d9d17d01be48028bed1271ef545462cf940f2811449e5108aa9153e279c385911584c24b027c7c8a711360d3c5c74f7b81be2ab25d5c6af0ba92e3e0d492b296e73e3c9854b4d8e6a229c41d925b09fa13745a6486d8d623fac99280e68fbb45442b4438f90da1f747bd40df81be2bd406f8af9071e333c5b948df8656237c985438f871e2dcc9bb912701be166c9368aff15ce28ac56c8afb222a16b434482c9171e2eaa88acad915f64b542d6926aa1971c4426f85ad256e1d3a803c03327193bee6a3942f0ba9386605884e0998b12f47f94ba78132432a1c7c38f174d2eae5468aff28022bea1c7ccd50b3a0e3c0d485c527da163c2e491150e0213b40d4871f1252163c8898ba98b1e06a423d8cc4974f06a406f8b7326c63fe4a0d86f90dfa3f8c9eb83a707563f941db83c7078a0a94361802901ce11dc663859d098212f483e8ba71c322bfa5d3cba717522eaa5c7d0371a852dce06f8ea08b9b066c0ea40df81be333c2e6487f84c24c2c99682c48b9b037c89385cd10fe2c248be8b73172a2ba41cc822307f20edc3a788bd1076213456d90970336166c0ea81310286496c5654b7381be449c8be85cd0e0206a42c7941b0e8a136437e84e7074e0edc1cc822307fa075c0ea86dd091e04c4663859d0e9e22f4461883b10be13f42f18b8f09962dca595d2550e9d21fe77d85cd01be449c2cd887f162e16841cc822307f20edc59588bd109a2b7c84b819b200e3ca243fc59b24da3bec06f912710fe16841cc822307f20ff41db831b23664b543a788c10eea2e1493851b38732088c1fc83b70b42449c96a91b30e9d49c6519826113f149ae344874b236741d4985487f90fe17342e980df278a44341cc82691d8144367418a369657420c8058b2a9df7173443f80df15da3bec7fc8aeea043265c4f74b23a106402c5914ff98b3649b277dcefb076e3dde1cc92fa9df72bcc34493c30ea223043ba839904463d141fe487f81be17340d4941b0df21bf427393d707560e9c7f28029078e0edc36182a50352163c7f1926d253211dc663859d22ba12f483e887f1df63ca656f8acf1e13495c95492509df738e470ccd43206e1d4243fcb1b162e28dc5888687058a21fc6a14b83a4d6196a51fc19b1e11037e854859b24da037c555859b24da0ebc5194a3b95020ebc5b840df9df628c477d8e1901be16841c78a3f147617f4344890f170613741f2884d10f24bf432d819b054a3ca41d58a1f069e1c4c44d43e5911e22f436983e50ea12e0e344859b144a153c970921b028e2e0ca054f298e3e0d5c1cb90210d860eaa6dfc5a10bfa1a243a88dbf0e95037e06f8a291df70ebc51fce191476037c8028aa1147e2aa42d08689058a22349388f8506ae50045414b83885e3bec9c19270858b17f436982c5059a2e0c6a14a3b9e52066c2cd926d01be38647bb93af075e44345148a3b144d)) (q (ReplayFast.packedGroup 6 0x2b840cd84dd0446075437481311a95220e579824322be2bba424c84911062c9c08d8357119a2a2c51448cd9092220c593811b06ae233491348498032220c59385fd02360d5c1a781b127ca477c48a93cd244e0ebc26e8a9f0dd2212454d4883823624d437e81a90b1e16140a18882964f318c5934dc18d12498a631d005029d2c9e06f811b069e0d5c2fe814f164e1bf45988c629b7f0f249b1935128321d6a631c599152e2b8c38c8af110e7137c439884f212e066c0a1908a966306a49b1941a91071664289848b03b11dc639486ff0c131824441475586c61d5208dc11b0ee22be23eec1a9074d1dc608d8a2b0ee21f744a9c70712a121b62d6816690a71c3488a47dd82362be408d87dd10a61c0c272886d12a62bfa436c11b1d41214e08d801915fd1f763b8811b14562b6438589508f7710bc289477182361f722e2d0850a4d0ed60b3873484871a24162411b8ee21714436811b04860ed42d09005159e404c1ddc4dd02cf229c452884d1f0a059c2b443b590da17143b8811b0486214c6318b168487158c0d88adf278e23a458b82232026090c4538acf109a16640a185cd212d090e26f9013114e22bc41d884d2456217c27e90970852179408881350486447208dc7710b8a158c43683bb023650e4598411b8bfa0f8c0d8859f09be1c2c4748a370e62229c45283b5109a226c7c287bb212e046c8b5901a98c71c0c272895291d31c2c47448eda2be28ca1ddc7710b8a21b41dd85990286401411181d5033623b42d08e1118373c64575d41f15c123b62cc8223028607540cd81db200a3c6447683c9275924a628781c3125123b6a0f8ae491d32d2c7e4446b854a21e46a143bb8ee2171443688530e0e168488a846b07762792235ce4915d627aa1ddc5a11c221c1c88a89eb11da23a4910846b0e6a229c45288af10ca21347c2885f268a4bf480d85e50bc6077c1dd80fb21992d2e0cd91da9663289c8028a248ee329d43b890050b8a21b442987070b421dec1d78a25164722e41db83a715d7066c8d9477ba45a2a74432934515351dc62e2886d0ef61dc49478b230336507c513477186c217f42b193c523be1c1c9e48aeb09be06c48659083033622f445f8fe51136211c11b811b0a4e1dc43dd92a496470ebc893477b8b8a21b43bd88cd15152bae1db83a70336507a545c599144e287c2cf8b49283e22bc0cd885f20121792466c703279a0ebc54f859f22be2aac3fd8a9a8ef717142b1886d0362006442993e5278a488470893af0b3619fc48a8467279a0ebc54f91510ef6066c90945c5919a40142e248d591aa18522e2c86d0b8a2334429836315da17f45148707240a27ba466c5c510da23343aa8a8b278a2bcc5768aeb268e3c645774aeb95ae1c2c3bd4a8b95da28a41e493ef074a2a2c1528b49114e219443c8d430d0a1d6c391902115d523362e2886d0032214c46685d3278a2bb459192690d864c043958e5915d52c8e576870715162cc493b877b164650041db8aef074a1b0c8af8c6306d2306a598cac715ae0e9c1db925724a20824098859b03a92336436885303520e9c1d581a9054a0edc2c787071e521cd445388a510f23e148e9901b08ce16742c145c5966223348f181a919aa163c1d38fe50b9217141e9802921312cc65988b4a96e74a0c90e938e96972d2c8f187470352163c1d383b716e6289c5129257255238fa5b9c1a9074e0edc2c783af27923c2454e48cd919a1d1c5b991e310f706a443d8cd496e723343a391e30352163ca0d83a7248e1bbc9f081f70b06075c2478744919b214c5a591e3119a06a49f6887a9697214c598c75523c521b60a7900510da037c5938b3127de49a472486c303364c043958b1d0b422c545718b0f211e425a598c86d029e037c5988b730336168457190cb076e2d2c1d24b738b420eac5a5c2a5162a2a5c2fe88611e322c62598cb27029e037c2cc8b1d0792050c11181db1e324eb24a9c3c90e4a4d6c8d44363a7ae06a47e58fe507561b0c1b1486d829e401406f886d03522bc23aac1a90ea921ee2e4924690db053c06f8af10eab0e9c38184e7119a506c3aa892890a7053c00c8b17146e3a0c5b9485196960ebc530414f8592037c0a78afc86c706a41d58257074e0f1c66a85c51fc64f620a7cb271f1e00640a783570de20d3c37e80df163a037c58a8a970bfa1c4c1b18af109ba21cc427887b117e36fc8af8b1886c7037c58a85fd0352506c903859d27c217144a989571fc6457c0738b19078a4d94430414f964e3e3c06f801916622c5406f8b1d0bfa053c93486c31c92066c93482a515e24bf442888750cb6424c3959300829f037c58e85fd01be06c454b8af10e2613742d08dc103364bf40a7886d109e214442983b710e621d446183a506c60d9499c94010e961b0c5878b190d0a457c3768c0b18c614f48394dc18b420e9c1db900b117a20ec5a18ac096632c7458a85fd03520eac3618fe51f964f5c0d48e49152e0eac12b82a5074e0f1c2c78fe327b211dc2c28cc70dde16748af886116312c9e06f8f7b146924d62c781a900321bf41ab941b240e161488985c9125f4ffc06ec0dd1751249633f849e90ff1a2443f486d8b424bf4843900a90c31a24a0090370cb5006600c8af510c200644369363033606a4492892f27de21b2497c92f0e4a4d442ce89350e1a2a3a49ad1b315d1) (q (ReplayFast.packedGroup 6 0x13743b587cd9a9e288a3b5c4dd1a9e4f2a3aac5fd244e298c51c8a5309b61c6481d93448e9f16dc90346e98b2a44ec37e81a90b0a123c97b4657879245fa329c5b319a911ae84884d4805700ac235922f003208ac2ca90c088d700642a9811b8b2a08942fb402b805600642ca811b245e08ac122846b0cfe17cc32985dd01ca12e426084bd092a126c33f915f0dd63f8405884330c9600dc9448d288ca7068c9f0446b962a48bc329865715c61c4423586891631195e1228af08ca72e7c5c984db1a9e2e1a27fc67f003206a427f80291fc913fe2ca81a909fe0e9c1d58fe70b6a16e494c411b8236180600c83e584560b162ca82178abe17da08dc217023600642ca926d14ba0b14382871d0c02194c53e8a4b14aa299c53c84270b5a1a3491583e48ca713743298657084e066c27d83a7075e20e41db8b6726450b1652e84dd0ac61c04a11819b0c02195c52a82c514cd195e26e8653084e13ec1d78839281a2d4a329c3af167918065b783af14fd0b162d684271d2a15a208dc0190b2a49b410b82c50236194c382871d1476180453487cd08d5180626e8d4f0c01194e00c859524da085c08d82c50ac61c04a11819b1476194c5348a4d21960edc1dc92671479194e2b183af148d18061d78b3e82370b1426e8d4f0c021c1438e86530d1211ac528811b075e2d42329ca570236194a300c2c509ba353c2b187012846066c300868906aa2cec1d78a508c0313746a78a5709ba353c3004653875e2daa300c3af16810b1600c859524da297c16287050e3a1804344846b14b2046c5c4446b8b5a0d543a5819b117a11ac1d5460194c2046c5c842c58ac61c04a11819b10a21a241aa82c514b10d5638885ad09be4adc3a54217803216549368217048a0d54576442981a6177220dc55f247d0d565148aef04862bca122c1a9074e0f141e385fe842f00642ca926d0836085c1b09267076e0f4c1ea85ff0c0229b42fe83af1222244c5388a6314de1a2438884db0e9a22f441d8879113613ec27e8d4308521094089824506aa1daa10bc0190b2a44ec10b80190b2a49b48f0860196ba2d6c5ac8a4510fe280220dc0190b2a44ec20d926707a60f5452d85ffa7ae00640d48fe51fce00a407384770b6a331a20dc21714b50ed61ed81a3074d0dbe0a785c101ce02ac9aa436387b21ac43ad42c98b821d7a0a7c59523ee1d62015cb8f0032401c9eb82c9005608ac9b183c926a20fec0d183a50eb61704361830719960afc01b824927b213dc24280ab029e1cfc7d742c98dd61c6c391915f162a28d4587811b163100ae164922f171e006480393d70b2a1c0493694230336068c015814f0dfe0f642fc83b5146228944858a3309ba0d8c1b78a2f0d0e3f5420d9358876b006438093d7200e2e3ca11802b029e0f6437f859524da24641da93ae8837107c23380dc876b068c00c8701171e4f5c1b1836f075e2aa408d8aa686df00640d1860b271e02c41b785c104523f7c270806101b90dbe3ac93410d7a08a21b1d0c308360372164cb8f0032401c9eb8af10e021c6ca11802b23c60f240a7d35b0eb5046e34382c48057068c37a84f70056430c20c80dd01bf0f649b083a481bb165424b81c501564d042e080e68033037c57a80df1606053c80282c9069e046c06f8019161203745748acb0b4213741b740dd81be046c00c82c91612053c66a859d0b1e444c38387350dfa163c0d48585114a3e143a783b701ba3fba0a7c14f05921bdc1a786fd0236037c5988dbf15d22c2456d8707172a1cd426f88a7114a213443c889b1f0a0d8c7be436f8e0e1cd41b788a7114a21e444d8f8506c7195c3298b8285930b2480282c9029e1d5408d80df15d22b6c38588e90b3e137c1da8b088593053c16483630032046c06f8b0915d216843838b2315950b2606f82c9023600645848b9515d21c1c5658adb09b60ed2164c0df003206a42c783a7076e2c245658f0915b5053e06f90a882370b2406fc5ff15f2046c06f85ff1456254c57f411b8dd2053c08d86f70c0217fc75046e98bfe06a49b18ea081bf037c2ff8afc829f053c2ff811b06ae28ac546870d12a118068028dbe8bff17fc374811b01be2c545188873075e2aa48028aed06ae2a4c386859915be050c1118b4b03a917fe08d8357029e1ba400c8b37069e06c44a38943162e2b3c4398aed27a6137449c88a7114a20ec426889b24563e1427e92fd0bfe1804214901b022207a49f8487382361ba44a289490dfa06a42c78ba90b091ba63749005003221cc593811b06ae1bc41a78915145228dc2d08882922b17f448a8707222a27bc4f584dd113648b248aca990e1a44544fe48ed9fd60ff2439c1a90b1e046c37e858508ce1ba466a859d27da2c9c1ab88ed146e287c4398b4891db046c37493ed164e0d5c4768a990e0e44544f248ed82362c9c0d4858f0dd24fb437e858508ce1c3488a920b13f921ce45388a510f23e148e98f032035212625482ff01911ba608d88490dfa2cc459385fd06ae0d3c9e686e91452289c50f84df19a51ba608d86fd10922cc437b8dbf278a1ba41ab8b270bfa0d3c47688731c2216640a1822303aa066c60d48738b324f344398ae491db4f34466d11513dd1ba608d86fd10922cc459383570de20d3c00c93c50dd228dc441ce1111d91ba69e685fd222a220c4fe82430b36457c9e68aeb15a2) (ReplayFast.packedGroup 6 0x1db6034876c96df128c7a5449980d23c9224bc4990e86125a5b5c1e114892d9e22f804300fd1f4e3e9878300fa001c1404b5d9a3211747e08887002a00148d84b5b811a4e7a5acc055201d2d4e32f801896a30cec19a80e694ff162453f4b4b8e361d6418c8d4696831c8c35f875a967f157c39e4b3d8b2617da59dc5c30be52cde2c985f296631d6c18980df075204ac0d74b278d5e47d2591c3f7161f0c349634aeb87a20f3c0734a8b84660fea53fc5b70be529f606880d30d8d29e607080e30d8d12760498099093929c604a80990b0929be4a9854494db05741c64025812a025c06a80d722d20092533c7b50efd298e01c81a7274129860fb924694bf1a843384a5d812a025c1d54a478132291a52dc5d90bda296610283a694af032c06b834294a303945284a55860e0c343384a5381c24112528c0d3068529360248cfa949700cc8e34a47881a00e2522c10f02a9290619e82ee947f38842424a3d81e6084251dc65505510dbe37e86fb06dd28e669c8f1505323ba2214c0cf0851280618a828c930b0c643654953897a11424a8c391073524f628f939e91d3040c47449399e5e3d4c3a48f54834b06942c049358c3e3b6a497c72b06b21bfa47bc1e120b121fe43f8d0b11ee3aaa474c8e90dbd242e4858f4e923314a42978fb686b30d6448c49298406065a474c0d101a61b2a43fc8e910fd24661ad8038922b0c5c146491380d64f02488cdd31551242e7a887491e5923a614d82951a2504fe2cc8f81007204fc28748e3816a4c72466d2230ac1220e7978f1507ce3a4243fced911ee348a439c67d227508861108f7490a3166c8d547cd84f23f423bdc73320264f9a3b5c3c522c51ba60d183a88d8319f432fc5950e89150e054833b05d513fe3448fda883b0c1c1a340dd9f5e3ea423a8fb28057037401584ff003216547fa40dd805600642ca80dd0dfa197c8f940dd8cbe03740158543083a29d400c85950bfa050c90d8515083e4d34704441da74610722a1ca750cbe037401580190b2a006c20e8939114e21949a1841f24dd10769eb80190a860f6420e465f805613fe2ad801884af0a9432f42198352161206ec02b0e06457c06e41c3859e1b0206ed22f005600642ca80dd0dfa46ba06ec0190b2a037427f802b038617dc00c85950432499c1e983d50bfe1c8439e83730e06095c2ee84c112521be432488e320f9095e329801884330064381931309ca24f40a386e90c91070e00c859501ba13fc015821904ae070c98942578032037427f82190ca606a40d185dd01ca130425e83e1074a1b0c15f825720fa192232fc4670cbd1d3e06880cf07c11ba69eb8b728433006492393e104324d0232cc70322bd13fe06e80190b2a00ac27f85430dfa143c2868f95085e4fa40e1c1c30bed150e00c859527ae0e942a182b906261d6c37a850d1f2a10bc9db45438a861072329c5950bdd13fe00c85950056037427f86fd23e513fe1ec801927ae006c20ec5950bde17dc2e0822886df10749c142458816114a121c5fd0cb1037600c802b0ab248ba015c36f0ed6090c01580dd159e2cdc39888a71d9a48aa06ec02b04862b3c1b79363033606a406e86f726a2167451f8aec81bb006411583c907f64d8c0d481a3074a0c1c15f8021005200dc9838cb51f6610cc06e424384861bc48af80190b2a0dbc12186f10e8a1bdc1a786fd045600ac42882450ca608ac27f84dd0bfa1dec3838f62848b17f432b83c907f61d6c18d86850e6e229c45687750da6261444d8245171a137c5c5424589ba136c5cb424386de00ac12282430dd21dac3a78a370e0e28947438a1f003216544398b488e9f1ba4122874f0f9a220c38380190b2a21fa441c2450dd21d3c3bd87cd95e61c1c466474f95aa1c1c88a89ea8a8700a415f424386de091400c822b00561d3c32982430f9a150a121c2450ed6194c00c822b09fe220c54c82431529220e386877b04861cd44538865268a2afa3bdc4dd1a9e2b0a27fcaef09fe2bca329c65314491dae00c822b26a5194e3298ad08e9f00641b79307045600ac2ca83b507920e941fd83f9054a1b0c18382bf0e6e095c12488a710f2350c342875f0b821dac9ec46e980324c1c11583b507920e941fd8339057e32d40148ffc8a8729bc53884ff9b964aec1db8cb886df29d49f2836f06ae0d3c01585430dd217f41d78a29143e137427f46e986de1bf437480188a874f941b78357069e1bf401580190a861ba63a786e88a872a8426e85fd150613fe3868f6286df29d41b7854300564f943bd801909fe28a42ca91df0e0e21fe39a88738cfe137445381671076167484a8fb1281d1dee1d7802b06de1dec8ef475586160f821b7c543076a2e3c9eb801927aa457c33f86eb06c60dba329c24315a9150e32987550a8629d41d78a290f9b13743e647558ca62a745548aa109ba353c54d4653805606a45c783a7076e4ebc3aa86531c4d1d5655486539b96477a300c5bd269500ae015860100321d543298ad3162a2bc4a1a8ac08eab0d5c1a7875490a306a452085848ed717dc055818523691d565698b1515c62a5c2fe84db0e321fcc431934515811ba61ab86fd003216540d492070b0a16e404c892e8c031ba43008a31075e333c55446018032194c30093e50ed6478a374c0190dee106c53a80190dee106c00c8357069e4f9437487550ed7)))) (q (q (ReplayFast.packedGroup 6 0x4d7646480771326043419e8c4f008232741b0815d032a306469f81531f821e0c9ac807f01ee32b29acc8c9006a007c38184331936117c6564d3f86c2030c05d81ed276a324c1b98c60993b1c0464e48c9803e0cfc7ce8bcb003e00d4381843326ba4d6419e833f05822f1436d8bd109524d840ae8bb306c20434380864b0c3623245e38401088a205440c878b1f82099482783eb175e2ed45e781c51a7e17ac5e648c982ba1bac37888c8a6cb062c5e6535da6b20cf400f936102ba00d437586f10e021c0c219864b178a11645e388c9979a18e44645359867a007c9b0815d17660d844c98bb9021a00d43808703176e4d64219864b0db607840a98bc50c362f443d7845920722f1c31c8bbb060608e41435359a6ba4d629b0c70107362f029aecbcd030a2f029accbb701f6264c5dc833d067e0cdc34086cd26b21b6c5e884a926ba20bc269535d97a22ec401a8027005a1bb437886ef058241c43c58b8b175e0b643388bbd05fe08ec1548655179212e47d980e70af6056c097535997622edc5e788a31062416c00f93591f3a2f029acc70107360d840ae88891766063460c5355a122134a9a6d2ed25d20bb268ec037004634729a3d1bd02ad477602e91dca6831d04381806309361034219532da0b21264993c01508854c961d581fd07494c8e12d8438a62f0e5c1c3530f8abe155c2e9426f886600dc137521b8042486a8b2c681262d243e48788dc9ca7026404b914c921f0ecc4874de38126025c8b24dd985fa1db26ced30f1bb1366e6cd8e530372378a6cbcd971b394c862ed85890b09459e04b809522cd480e3919202a5ef0b6418583ab03fa039a979c6831f2548de24f849b083e119c91b52e3807206b49d052d587461bfa63ac70318ea435463b52b78e824302959d09b10ed4aa622e8c48a54b11e4337529f95c2132c55952898e021c0c1188560a4df043c0f78154a4d705d41c5526788ba3292931cc17182a304c07b8edaa4ab15ec7d65251a5da0e9285dc0f701ea31ea83bc0f5053241dc17a90bb0665254637586f10e0233e41f990df12a10a0e11c829705054916380864ea45b44e47ce8057093d28d658389fb04c228d2913c9f115ea0984515522384d20154136824924431cfc7cf913905d54876031826d243700dc2195213856e49a2906c23924170bd4140520983ca01e2902c0ad05dd47de3c5809ea3eb07b452251f381ee2d9a8f7cb27213947b62e7918ca3bb1c0c86a51db8de22972877c74121dd47563958390a38f181c33851b38b2e3d428d8c717286146be0fc81f31b5d2c8e1e4942f1a8e3ffc591937ca3571acc338519781520bba8c9c31b0c2945fe3819192a2d714b47da4419883215dc2425169a5ca0afa8b1c2b30755454e35989ac961f130458751518d663fca89bc7250ba21d72897c4c1097246da52cc1ff14b1081e1ac8206a24f019c07a82f3019141561f382f720a9444e1168b26a197139439681630a8d35262d08d489faf1c2c2cf8fd68b8b136c38890830b4a1712864c55b0a2942c62c48595035d42b60b6921aa133139490650938e0e1982277c4ef2689423e98985910a9a01842864ff19f9e136c7f84e578d12196a72ad0b10755364e33e82b707520e9437d812b19d219d2363c4c10d8d297e3038a5e8f93395c72a8d9284c71f3c3e482628247047c09185808a271664289508b8d4246da843c74103a9395e0de8d92999312cc6644de981d602026f3c5090d8a13043ae4ddf95d61d726cfc5970a2936566ca81b90366367a6cacd95037a395a6cecd9d1afd37766ee81b51bcd36766f481b51bbd364e6ce81b31b2539560dc8e54a10b2a3c1308a1e92eb19544ba507ba64e039a804c041201141d6020807e8d8f0c643635047822e0552822c591232d41062b181aea0771cbc327503785ee411a810c62d0dfd403e9b78744a0130a6c03e5007880a12ac2224ffd807a01fa094c12902d11f8611d82c30fc12d3625482cf16993fd6127830f05153fbe083830906953f8e25b841308ad005e0088017116d3f7e18690d70a913f6e25a869e9fa31a041744fcb88fe47127cac31705213e3e2da85ee9ef70c6c36a4f758b3e17926eac4a309a509be031826e89fb136c6ea84fc9ea319ec89d4c1b876e306a7a5ce210d4a19ba631c86f118121d66da907524b918562fe886910ea318c30a4f2980c6291a4b2c2f512c93c9615d82af00313c2633f868306893c0e07e90f69e03019c8644ecd8c72175a74ac03f022206cc079819f14ce01fa4c8c99108ae509401b837b051d3a1e08285f69d0712ac20284429cb307bc89b4e3f99ce46f444449598cd62562713c6a30ce138262658f009ba715747d24dcb8c0e2e5a6dfc3570719352e37b86f5035247749034d198b1e06a48f644e3821e138c2934cfb8b3247ca1dfc803077d236633f88d899eb136c2924cf181e6084483d807e877716841dd4cd5a3aa1b4a669c07500e63b8c28f8eea999749643124cc786ae47aa65cc86510f24974631cd4304b60a941744c1b86360fda5cfcb97056e3b125cbc67d23dd2e563c0807e972719fc7d44b918c7a2452211c04508452e3e2528d1894bf19e452f4851816a214210cc58f04312e362cc91ae91a3081446849a381de268a5c5c0ed19e92e262c5924482d716440b54b878e420e5c59f4b83860a41025b9c06b19e1) (q (ReplayFast.packedGroup 6 0x129c47e882d09a923f664581ef021e023c3d38795148a0fac17e82fb05fe334c6418c7f191a12fc67c41cf839e2f5a443cc2f01e6131c46482d918d208ec03388fd052e316436d8073190e323425488870efa41d45b3845d126a3202443c2ff011e0b043ef8795055207740f28655110e322c25c8c8491fb30bc07984c71192010403e8787101e1b3447e8c810916321464384a309a6117449ad1dd190523f636686db190e323422f90aa9193131c020833d11fa24d407b807f0efa1e9c4648be10e020e6c5f5836117a62fa40c5817b17b222245ea4beb830a2fa2464c93501ee23f44644bdf83c2055a49ac93511fb1a04263825b05da056c3a087010db6192c30d8bdf17ce32c447e8c5f00e618e41278ff519460d8422d8c99195a126c52380611802321c1bc818b182e38fc61b48fd81d623f25efc7010c961b6c34084c704b60bb419e82c101ee11745ef8beb0e02192c85e8bed0c723fd46528c8306c20de40c2818b182a2ff471f8c3497db1c0462c8c61073606140bd818b06c22fcc60591bf18552fae16092b297bf186c5f68be50c722f7447ec297217a40f49bd47ada18e21f2263c4c70f5a1a0447e4935926a2f9a5cac0eb2519131e3d68bdb098e24d607588c985824a32263c7ad17b603ac045868105da019c3a08701067e0b0432586db189a314c22e84a91892131c31c849b187a21dc25b83030f1243940ee87948f5b0b7c5ca89350f5a117c8ee8c468f5b02cc49a8075172a232416f82d9187e023c3d680670e821c0c19b86810d9a1b6c86a8c53092a12a417f84b7219a07748e449358db624d25ebc059029124d65ca82df1892117425288c905b230fc3668c53126a122c6258655080a2f7c269493585be0b6461f8c5305fe1a043768671172a312422e84a51192023c04987ad066e1b34623804308022f8c6258bd700e624d461e4bd797ae12e49634be39baa19545efc82f104e11ba5ebcc5117ae311467c8fb109852f5e03381f120612e5616f8c4c91930b7c07b8c4c8f5b0cdc19e87ad01e603ac614908d17b11eb638086810f5a232436d864b172a0b7c6238c4d23ba4aa25cac0670e821c0c16088fd188e3134629845d0936313c624916b0c7243546288c3d06062f6c01d88cb03ca30a247ec7412682127a464c337067a0b044648c4d211a4a345f348c98f5a056c38182c111922e545eb8c3317c622540d881bd11fa2fea5ebc7410d020b0424d8bd7251a2f625ebc06304da091c11b80290e060b5c68e815b05821b3461188fd251a2f7c5ee8bd305f600fc03f877d0f0e1f7c40782a91146134c60f865117d603145eb8fb30ac63a52611c7030e821c0419e82c10362075c44a8bdf17ba307c41887d117c21b6c86a839b17da2f941b08898983f1b3445184d317d612840ff8886972b1c0c6148c4717b622540d881bd17e22336030814891931eb416f8c4709161eb416f8c4700ba056c38186cd1896232403f803f17e202d40a448c989464a8a3d6c337067a0b04366841f00861eb446482df189a117c03f87810f0e20c44668dd51895233616f807f0efa1ecc626815b0e061b3440788a318a23394059814919d22fc488e8c1e9193107c3a08681093d1eb60218c29186e423422f8bd90f5a0992443c33f0d02438c872809322e51eb65ca878c82b7264c0ad87ad030a313c46487ad02b605f444380f701e630da443c33d0e021eb41cd836102b6061408f811d1192309c9ac8c19216a41d23d6c8c90f5a03dc64347ad82b6047460788c90f5a009c01690e3119a30bc2508077021a00d400f87010e061b340cb8c870866320462d845f0efa1e1c3d3880f110e135c28b85df0ac123360bf8c888f5b038c0ad811d181e047c611899318862324013802d00661d043778337119a081467c8c8b0b0230bc0798c951902316c3d6877d04721e9c62c904f06c2422264ac035003e4b9a3d6c8c9004e00b419b803302b604744c98c43023e308c4668cf9185e03cc60781e7011a0104033810d006a316c3be87830f4e1d8c3d683eb02aa100c0da8c830a2e32145f084571f8e0b6452f4c5b96ce321a3d6c1e71f821eb43e28155230e067a466cc0f0dd61bc41c58c7f0516316414b82391a19056e19b803318b61bc4377815b025e07f4375833d0e02232403b81f3031e0e6c1c8828d03fe4d743a087030be618e44664c5ba6ba23244c98033066e316c0ae817502f604941458c2f210e308c6218bf718b206cc14b89ae98b7264c464935d004e00b4871936f006a007c3668c5b189a12843818433188e117c9518b6698b71bc4377812f021a23249ae8337004e00b4871936f006a007c01987030d024e3421984a10e021b6c3259263192a1df483a90bd16ce117462d8639192d3256380864b0c3612843a087a7104a325464f8d29096e1252694c61b0dda1bac3668d2906c2054c06181ef03da1a7445c938f08ba4eca9c7c7011581327e30d8c9f18ca3b6c31c8ca8992b41343d38297233e4dec8338c95074231ca931c61b183a304c9318b670c721df4605904d052e4dea9c6c8c926ba009c01690e326de00d400f8c17271a1df425080670e021c0c2198c990db6192c658861b1db6328c25b84bd0c7232ac6578c5f03de0c0c968538d919200d400f87010e0641d485e8c5f0866192c31c8c9926ef116c651536f81ee03cc61b818b190d) (ReplayFast.packedGroup 6 0x360425d8d890d9e2f665ec84d6986704149578cb3183e0a6c0208c209863093c123868305d930ae1f68d78984f05a46b54c2387e635e2610c0f70101307e22e8c1d97fe32ca60cc2c3052a0cba412cbf91ae6091c07e8825105a221440b880d096601b422e84d717b2186c97692dd1aea0c5496f8d7b03da35ac1478c1186f235e25ecc45d096621f4867844717b236042d385ed1b0d1f9e88f8f9c85530bfc15487e70d31303e183834b06860adc7d88c0d89721062605cff50d2f0dcc6bc4349873a1d1c069831105ae23941a486510d721b3434b8d88980f023c9dc4c059aea300e1d08d6c97ff061c6bc4bfb9b062fe65f78bf799662fd66c28bf3831a35e25f7c0fd06060a645f6c45d19912fae17a806b116e1e748198237047e20341608d750d320e84328839d1fc92f86001800f231d1f563ea8d6a97bb2f4c3a245ed894a17b4412882d1e0517b625c809900e6077417c86cf01fa129434c869d0ca21d1c5ee8445102e20c426b85df0bda35b40f481df03ce35ec6b78d6b062a0e04073822d0a392f765e983ff08023ecc6be858d25912f6600882f90d9e03f4252806d21992f569768d74976b35e45c8c17b1b0905ce0b98d6e9667113c4c1c5351b0925460bb8d788c5f0b0c15346298c5e18a249acb270dbd232646491cb1a99232622c845b1ac11f263e48dda909314cc29586fe8a7714dc29d902286eb2d2459942df8bf618920e2c72d0a8906962c781a482fb166c24a415b81ee44a46ea405182fa01444a88bb726ca05f44a88bc080a305f419f833d00a20d849b08375067a1c04028836107362fdc160815b17c205f49b081c5181e05e464e41c597161e3482d81bd008a1c0438181e116d6348428b85df1a4d056e19e805106c205f40e24051841205f419e82c100a224d44a893611766056c0c78bb106e646fc4448bc3175e1ea416c82df20e22ef44248bb882b70cf40be8951126a2ecc5e5936111920144039815b0dd61bc419f83370d0206141c58b910c724d341468983006e12842284b918dd61bc449a833d02fa25449b088c9030a0e2c5d98bcb00a201cc0ad833f0d022f1c2528983269a0a248e0817d12a21a045d78bcb01f624d45d982c117720bb402383a101422ed40da90dc9307078407d870301260b645eb81c9177a06c45da808f022e413c3b6905b05fe1f0c5e8821322ba17845e749518e820cfc340922c926b23240be817911f92326644817d179a060460181810e020cf4028839b06e60de41608c191192324c44482d905be1ea46388c4f20e2212611d8cee898f12fc5c8863d006e115a028c17d058201445dd8c59030205dc5f98c0b237e44e45ee405182fa0144263884911fb05ec5e0484982fa2f32263c05102f205dc644405180a205f4160884911fa2ecc5d791bf098e2ec247ec051109206040c682c111932fa460c91bf180521260be86eb0de20cfc19e82c1071a4d845f08c0f237e2fdc1bac0531f390146028817d0dd61bc419e838d038b44e49b04051838a0b6436d88fd02fa01441ba84c7830a2f32028c05124410dd65d98bbd17962ec40f0808f01f612a40e7c10f0ed9071636d817d22722f420bec15b0e020cf426388c905b2073c1cd8361038a0dcc1ba817d01e61b6c42493b511fb0bec1818c72909303cc0338c55181623f462f8c65011e07847e0884891fb1c0c6058889209e2fcc61081c917ad05f60e7833d0e020e6c0e2837302fa0d8446482d9098e30b461582fb276a03dc61b41c582fa073c380833d038a05ec4a88c07030a2fbc0878c3103da23f41cd83610db630dc9b78c3b095224d24a8c8fd011e073c0e2817b1192131c020806701e6254460881e305fa1b6c60b8c1d095241ac3c0807f16ce117460991dd1829254607984c711fa08ec0e781c5030a232416081e112a22fe417e808f00ce1b6c6008c0509521e5c83590710f020aa45b3865517f6122c5ff495183c203cc26388fd0476023c37886eb067a1c040e7839b038a05ec1c8807306c22324049804100ce056c08788890f523f043b3878307fe01fc32586db051218e401c805d12a232446588ca3096624d24a8cb6708ba325a47ec6f10dd60cf438081cf073607140bd8391030a05f41b088c905b2131c0208c0d17ea30b444480f31f821e0c03f864b0c7231bc22e8c6a838b232416c8c7111921c0419e81cf02fa131c16c839b038a254464984c70476232403b8701067a073c0be81910e06056c5eb81c907360d841608c19184e23f4827495186c205b41bc8bef17ea2fe45f980f305fa4ed20e2c17d067a1c040e7839b06c2232416c84c700ee04c40c88379187231c463080f305f64ed20bec33d0e02073c1cd88c905b2024c263815b0de20cfc0c5817302fa087411281c5075524d60478dd891d717048c641c58e821bc40d783a51f1e0dcc4a888eb052e31820bec1cf031605f40e28c0291fb1ea48388cee838b073c380833d02e6062c1cd836111920b6426382c118e2306411d810f1a7e054c3d49071038a260c0fb8cef1925071616c86f10389221e9338cac839f232444382d90de2073c0e2c1c50755073e44381cf02ea32220e7c70302b6232444381cf05b231a404984c7067e0cf43668bf7181e01dc0ca823b011e019c1608c8726de23f411a81dd03f207dc6458c7f094e0bf483f8cee91fb019c2ef85eb1916))) (q (ReplayFast.packedGroup 6 0x21a06dc0db029a07d46b780f300ce080c6c382011af60a240ee807d0f0205947fa8d7518e21e662538d8282cb30440a640db829a038406d80d517a601040218d711afa091c146828b0e560dfc0b28c64829b2fd40a6453b8d2e35ea0a6cd6b196614ec0a68d848a7735bc0fb8d7b03f2361c0f98d6d01c214ec146828b231a186c1b08d89209e12d418287af0f32201440680f5132114ee6b781f703e6094412783ac829b32cc14480f3029a36248c68247049e35c46ba804100fa1df43c287a70fe214ec6bd87ed22ad14ee0ee81fd1a3a4a440aa414d99662e0c0a68041223e35c20a6c289029a03cc0ee853b00fa0034975453b80ce0a240ee80f3029a42dc8298d6d060a07f46bd408781c20a2c0678086851314ec6b58951051114ee459853b051122ce070828b0042033c7ce82888a7714ec30d86330c7236246bf80cf234235f41b08bff1ade360c259840101f6116489f84451af620640fe82051f824a4472c8d868a77033c0709278851307740708cb305124b7414692ed052235c48c38d7506c231a46c4808f05fe35ac6bc83730a76360c6b78d2101ee07cc948876c851332cc03381dd019e038430d86330c7218dc6c48d7f096622cc6b5820103f6080c0fa8d7b1ada361c6b783050e9202340798edb0f2e1e746be9071101a1a74366828905163fd411b8d7519de0b0419383471aed0a2606d80d517a60a24634837f02ca31946b848b38c66362431c8d7f096632cc8c788b31b0e08140fc8c0aa31f32cc06780e10516091c6b8829b1aee35e48c7834b0c860e6a8c7ccb31af20a6c6bb83f307da302e29d8d6e916735fc28f8d890c3607741b081570f622074459844900f6004400a876d060a0bfc6058d7aa31b038487951879ae20a6c8abd1571aed2e0e25984b5095e35fc6c3916b1b0126465c18d769167147c223414d86c23fd46ba82ff011e038414582471ae2008414880cf1f3a32cc45984b3029914ee65980f31af6077407080670a760d844cd8ff5052235c46ba86390c6635fc6c484b318e21e0483a845d1b0514ee65980f31af6038c0708bd3223e35c414d8d771af2455c6c48305227e35fc31c828d25da26446ba85170a76023c6c384b51b19455e07180cf01c21b6c31991090d8a4bb48ab513f83ba0c14259913f0a3e361c0ff8d6d252245ce046876ca27f12646c6808f225300446ba84490c364bb288fccb301e60384123937125ba35fc30d86331b1212cc76d92871af9440e7fa808f1ae9436e16b83468f33045c04681dd01c21e62305c3610515106645b8795000e4efa0a6c6391afd00a61278d75011e091c6b88d6b22060c5428f8d87040a145c11b861b17a601dc68e8029083236040a68d828833034c12782510c16106490184290af60eaa20cd295083100a66b88d6b1b0a147c6c38237005e00a407384b91b0636040a68bf397e632ca0a6c40500da010486788b5102a05343b34d1d8c66093c6ba82471ae2145c01b802f0052436c6bf851f1b0e3614260915d0eae347467b810aa207093c6ba82471ae2145c01b802f00520bfc6c490cd22ba361c28f8d7f0c7a436e25f8456a19b0bfc6c482f31aee18cc68e50c7840205a2605cc0b1ae942d67fa8d74a157054c6c281e1031635ba851c4b91b0d421e18492e9052231a46b8507f8212440a821c4a3080611ba81ec00d02a52cce30d8b331b0540c61f3821496670c3c6ba808f061235dc18b8d8900d20bc407280e101fa12a4367879f0f2e201c3da86990d3a19543a387491b02361c2ee85630af635b494881a082b3362436784a901fa186c17880e50a2e2ccc6b5806903da3e3c6b9830f0c7635d496f880d0d321a7432a87491b02361c0ac92969f1f07b403483691d2a41ac83c87d100260a1a74ac00d001e44fa734c31517f235ca599c44b1665376e8318cb282b3358428b853d1ad6186c2bd8d6d02b235dc1788ddb1b0505661788309061635cc6bd823f06d205626edc0fd16b50566143904302b137663678e689ac3362425984b51afe35366c3852d1b09277e14d89de9a7f1e744028361237134a60f081e31ad60e046bd4d2784760bec14b82809a3b041c65981091ade360c07480d11a3a35cc6938d210519349e07481071966360c0848d6f1a3a35cc0688d291afe349c1464d29821235bc0838cb303c2023c0338d8301d2034c067845d16ba147c83a85171b0e1df43c387810f2a203c63882ff1af636243fa87570d9a436c2ed4d27806e034c2284d2197a6128c25284a71b0235fc6c3853b1fc5347604781e105f60a5c9da88b31dee0d8425384a91af235ec6c38d891a1b0fb466c462f85e618ba669c5170a3e309a0b8c1ef03ca35ac6b78171187632ca658c4a72145327e10287570cd64c842ee4c959af21ee46b84c9380de041c0734c858d9a0d12639c1e305ee1e52638c08f05fa41aa634c2971af20de46b94c65a1864a1262dc07317a6402403e8d710076091c0218039218635f2625c9511ad530ee60f806d1aee03f414d804101021df4409904d187635cc17a823917de09fc6c48361098212ec6c38d8125a23a0c0f781eb0a2e35ac93b8d6c9877307c6bb80fd053601040408787101e1e143f8877d102630ec30d8c3f1b12130425d8d871b023a0c28f8d6b188f05d46c24c3f9aee0a6c07e82f90d9e4bb419782c31ae930ee25080fd219e) (q (ReplayFast.packedGroup 6 0x2ed46b581e7011a01a405e810d006a00cc04383610f7a35dc0b2828b1fea1e5c3ce879f01ca35d43da880d103a06842b19295090a360420286551a06112434f8d870a2e466a05fcbb51ad600d45e980bf03de079c6c38d6d097a20da05fcbb51ad602fc6348d731af20da46bd8bf51966312c5fb861b06c201a405e8035003e009c016808717a60c440fd8d7707da360c1f0814d0e8e1c8c9c18349052e35c431586310dfe36240968d6d011a1e74406869f0ca223921a4c035005a009c00f8bb51ad602fc1b48d7b017a2fdc30d8c4b17ea32cc1888361010e35e40fd8d7707da4e0c6c1814d07c201a46038d75074235b4097808d09e222dc3ce8239101a35c41a4844e83f72ed46b58bf519662fdc30d80bd021a00d40b2829917d612fc3e98fc103f52fae05e816518962fdc30d8bf519660a646038d75176a35ac05f83691af6362464f8beb011a300a64fcd890d9e360a188c30b062235dc6ba81650532301a634c63917ed312e5fb863117063622623c6311b1107ee0fd815497ef00d45fb8450983b1b3436787f51b1130460a684d297ef2ed46b580bd021a128425e84b71b0e36046c181ef0122053482c80350a2e114a05fc0bf097a361c5da8d6b094207bc6c1814d021a02f425b8d8101221db205fcd83006a113c6a6814d006a114430d844f09e2145c5da8d6b017a04345e981ef094e41e40468e951ada35cc09580be94cf0204003827e906f04ac0968fa28f7b0c24019860a8ed312f425b8d870aca360231fd0790c770d8414745af983e332465945818972360229fc58d0b0114ee0a68d8288e7049c1d340bf8c7618fc37f40bd817a0bc4019828b017a02fc6c483050a75030622e8bf6817f02f4178803321e502f605e82f1021a00d400f8027005a00cc0438d7306060c0417a82fb1b1235ec6bb8d75017e039c6498cb327060e846b680c1057e23948718d7125021b146c3847309ea12146c090bd14ce340a239cbd30c5103066b982fb1aea0c046bd83a1006a00b4013801f270602fc1818d890066021c5e986690182361c23984f11d3e14fc09744738eae327c27a85dc818335cc17d8d75060636243358d810ca20c046bd83a11ada0bd46bb802d017e009c67c8d6f1b06031c061810d006a17842b28d030f7a20ac41b84730b5e101428b92db1afd02fe6b983031b1212ec6c084bf1afe10142608d87004e360c17d8d7505ea35dc1808d7b018e030405f810d006a007c0169383074235b42b28d030f6e1ef441584730eee19446be88e51ae208e43b48041234632ca129cc1117a6094412988491b09304601b8452981707946584bd58caa35d25c1c4a91b052d6e1868b2701ce0d2c260933e947707b43c08069029a31c46ba877d001a1e541808d730c664bb20abc1ed00d2053431e89910efa1e0440987a702ae054c28b800d002a257c6c484c71afe129443e8c710c362f524c8c14d17a62d9c6be90c300fe11746bf8d8504fa18e442484528c7b07b4034814d00060024002804102a635c43d8905b25d2207430d887d1afe18f46c4895f89520c14835495180d635d4047877d0f2a35e40b9cd7b03da35ac0f1817291670e846ba47d787ce40da041c7d7209a20743be84450012020a3d6c7ad113b07bc0f28d6b188e35ba3d6c45d029a12cc03682ff011e03243ca879f1f821df440e889d0f5a187c6b992e90fb235c41b080410102421c6b5851f264e39623d6c08f05fe12cc036814d0f3e20743ca877d08ba1eb244ec06d029a1e7c40e87950efa117430d87ac9007116483442ab86120d1c160834b09720f046c090cf102a41c44018d7505fe1954155480389723604867881d0f0e11740a682d71fea35c402083c3010235ec63483051ad607b445a449985fe28ea1e0c61b078235cc18487d90696191c1ca8d788783186c252814d00da021c30f8d8909820c3436285490fea19443a38d7b040243940738d75012a08fc68f8d6c84030c040388d6b03da0da476883e307822004401905b207a03220fac4990885021e5fb81f51b0605341008d7f010e35cc071845f1b0a35f42eb91c3197e186c31885170a6a361c6c48d6b0f320c0c7c78b5b1af607f46b642898952128c14441f59b0607d42518d81094e361c1008d7f22d636120facd8503ea2fca0fdc517089d07d66c1814d010e35cc0fa808d000600346b681fb03fa35ac6bd895f233d07d60fa8d6f1b0605341008d7f010e35cc071889d1b1218c42eb8d7d11660c046bd82051b0e2d9c2f0914a9167038c1008d7f113a362431885d71afa360c0a680871ae601ac0ee906b0f022d9a44ecd83029a08046bf80871ae601ac0ee80e3060641ac3c08b6700fe35f401d80050816113c86a85171c3e4164404c5351ad507d66c1814d010e35cc0ee81f503e607dc44e8d6a829b03dc07d814c8f5f01fc00484448403021c6b987af1ad608046bd830103ba07ec6b6808d1b0607d46b780fb0406361c03588b31966117465886cd1b0a20246bc48b38f5e312a3f6c45922b51ebe6c184a5010e35cc0ee87af1ade03ec3f6851f1b0e08140ff889d9af635b4948830106d245ca3f6cd830f5e35bc25280fb16ba2fda3d7cd83094a021c6b98bff03e607e40fb8cb31ada361c6bd80f70a3e2272144cd891b02104c373416581f203d40a6cc1d1add036e07a9008810f053406d8cb31822) (ReplayFast.packedGroup 6 0x16be3be87ff237114ee22d87991afe36146c3863924e90e166bb86971af60e1404a8e14870b34a41b08165002e0d5c8dc8801100a1e048328c5b070a35aa278c7d91b0611266bc815786c20de41b9837b06e235ac0ab8d7a86930a640b290d8862348f46c042a79ad607b43ea4275862e18cc9a7425388161b9a0fdc683068d054618488b6825b18e405fc253051902f60f292d08173005c017801d006202646c084ab1afe18c49ba402786e235e200bc0bf1afe23946c1801703f635ba00bc2750a7602fc6bf8bff183e32cc00b881d0f0e021200bc0bf1afe04b46b98c1f005a009c00b8d890172361c5878d7704ea2ffc65989650c362ed46b580bd00d2054429d8449227a07b46bd87f50dae3a0c2218d81080235f42438bdc84eb005c6c4812d1ae602e46c38027005a07ec6b78bff161e32cc14c8d7683f7005c6c484490a7605445da8d6b017a043447b40178172361c0fd853b02a202fc6bf8bb51ad602f4086802d010e09d46bb8d83002e35bc0f08b5d1966324c25c8d810122416200bc01703f602e46c3802704ea35dc6c18151176a35ac0968d730a7602f405f8d7f0c3e3e3c6bd802d17fe4b1c1f88109183e32cc25c8a51069633fc14b8d810d9a206c6b8880d05ae2f5434c40179b0602fc6bf812d1ae6187c29d8151176a35ac05e801703c235bc5ff85ae84eb02fc6bf812d17f635ca0fdc151025a35cc05f8d7f176a35ac05e853b03f6362430f8f8f1af60c2c6bb8e691b0507ee0a8812d1ae62ed46b580bd021a0c641898d7b1aea07b41b490f082a314ec05f8d7f176a35ac6c28517025a35cc05c8d8703f635b4086827503c207b40a88d6f1af62ffc2f584f1196609ec6c48d810c3e10146c1887d10323f048558d7884eb04b46b980bf1afe18ec6bd827506160c646bb8bfb1b1109d628b82750892182c6c44275976a35ac0968d73062235e41b0863b1af602fc6bf8d850172361c0fd8d6d00d202f4043906b0f3e1e5c3c0880720e218fc3368275069235dc68683ed1b120e841f08d750e8e0a9c34e82c119090d2614c83488cdb04b46b981fb1ada02f460388b28c7f09e421f808517e50c465da8d6b0a2e02f408683108c772ed46b58517025a35cc05e810d06d20c461888d8908921db2188c311176a35ac05e810d0eda182e05f8d7f025a35cc30f86850172361c0fd8d6d006a009c0168087011e024449f8d751b0212e42bd848501ce10a43368f56862304b46b980b91b0e07ec6b680bf1afe00d404380e50622023c0488d751b020c4c2bd84851b121774336861f1eae24fa188cbb5062235aa096c63b176a35ac30583151af607b40fd8d6d025a04ac5e98b330e52408231dc0b91b0e182c1878d75062e362404780bd061235dc0b28bb51ad601a418a8d7b03da1e7c415869f0f2a1efc072810d0066021c31d8d6f07ce18fc0f685170f36175234fc1fb1ada02fc6bf85630af6227c6c0463b8c160c3c6ba808f017a0c246bb8165176a35ac03483151af607b43cf882b062e362407280b91b0e07ec6b680bf1afe18ec28b8d850bd609ec7d68d810ac6227a31dc60b061235dc0b28bb51ad60c546bd81ed061e35d404780bd021a00cc31f460b83f635b40968035003e009c016803317a60a2c146862d125d13c6260875719ed09ee25c9254817300cc05c8d7304f60c54305827b176a35ac0f780bf1afe147c0fd8d6d017a043429d9079011e22ca13dcd7b017e35fc0868bb51ad609ec72c87b1103a416c05c8d7303de147c03480bd0a7641e4638912884f702e46b98361176a35ac0f780bf0b3a07ec6b6812d00660a3c1458995166502e605f8d7f09e2362430f8bb51ad6147c0fd8d6d017a09ec04780b91aea3e3c1d08d7a84f714ec13d44f1976a35ac0f780bf1afe147c05e810d0a764164224c1fb1ada00d404780911aea360425d866b035a121213dcbb51ad602f40f780bf1afe147c0869058802f473c00b844883f702fc6bf8bb51ad602f40468beb1aee05940fd8d87096224f20fdc0bf1afe239413d8d8903f635ec3ab802d17d635dc31d8027010e059434f80e7176a35ac0f3808d033601a405e810d006a007c3cb87b527060684097856309e210a21a4c18d196507ee5f58d7703f635cc5da8d6b06d20d225f5c27b1b1207ec6b98bb51ad6079c04680bf1afe02f4086853b1b0612946bc893d0eda361c1b083691a1a35ea34fc27b1b122ed46b581e7011a02fc6bf8069017a128425d84c10f3e36046c38d83103a101428f80c108850d260b28beb069118ee0b2827b1b1207ec6b98bb51ad602fc6bf83191af60da4472834884f707ec6b980bf1afe1a7c13d81fb1ae62ed46b5830b1af60da429d863a84f714ec05f8d7f03f635cc13d869f97f635da13dcbb51ad607ec6b9863b1af20da46bd80bf1afe12cc0f380bd011a01a43cf881d0f3a20343cb87b504f6187c0868035010e0fb41f087470d3a1a7c0d086cd0ca2158c4738cb30696034c6c184850f7b433c6c0463b817e1ef46bf427b817e35fc2598bb51ad6079c04680bd021a0d8429d876c83f700cc0fd863b02ca09ec6bb463b83f62fac019863b06912fae05f8d7f11cb12946c148b78d2e0a2a41bc75708511f4e1f18cd883f714ec30d862d0c6607ec05f8d7f1b121ef62598349976a35ac04681e70623043405e876c83f702fc6bf8d890966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec6c1814d17ea32cc03380c5011e41ac3e888ff02ae35e40138075010e056c6c0809901ce0c2c6bd8369172235aa0adc04b1aea0bec6c1814d17ea32cc03380c5011e1e743f2929c818b055c0258d75047e35e46bb802700ea02fc04380c502e60c2c1f680e70f560d2c1a180991b121b341608d810caa0aa20abc04b1aea08fc17d8bf5196635e46c1814d1aee009c05f806701ca128425e84b7097e361c6c08d8902ae2e440f78d6a82af1954047879f0f3a201c3f2869909321b34160834680972fd465981571af20a5c6b88d83029a35dc013807500ce021c87282ab0096233c25e84b7097e1b341f983ed1afa361c6c08d891ade35ec22f80910606078c65841579b0605346bb802700ea02fc0438d7902b643940ab84a1097a12dc25f8d711b0e36046c4809126f60c0c81c827482b735e46c1814d1aee009c03a80bf010e35d404782fb20ce1f4481c820102b6039c25084bd1b0e09d65c8935f1ad5056e6ba80991202056c6c042019aea023c0a68bf51966019c186830b1b1235ec0b9895e82b718ac31886771b12195448141579b0635dc013807517ea32cc04390e50556233c25b86cd1afa3604021845f02b5009e0138d7f017e2fd465980871b06053422e84a502ae36048678817106208046ba809721ca437c6b9827505b61b34269427580e235ac5fa8cb304ea22d4180876484eb07840f683be840335fc05f8d83040209d46b982e104fb2ed46b5427584020a94013808700e60c24934907a84030a940ab8d811afe2fd46598d8308ba009c04382011ae609f413a90df0cee25d46c44201817e2fd465990cf102a41c411f82fb116a1eac6bc8d8902e6126418590b282af35fc6c184a517ea32cc22e814d004e02fc0338017010e026486f8d7302ae080416d8d7506961eac6bc830b1b1235ec0b98c71102e1f4422388990a2e0d841b48c2685b7021c76890e48403009c043809921be35cc6bf84a5029a02fc5fa8cb300ce0b6c6c4830d01ce01c46b582e11aea25643a383c9040235ea170c4a517ea32cc0a680671af20fb46bd817306d231c43e888fe85b712945fa8cb308ba053405f806706060e1414b8d711af20fcc1f68d6f1af6078c1558d7512a231c440b87ae85570c1c86d41579afe360c36e8bd30e8a2fd465984a5029a02fc2438edb1af9012e183896c804f35fc05f8bf519662f4c07284a100961d0c0ab82ab0f560d2c6c48d830d9a0b846b9827d269a0b6c31b85811b0212e46c387ad1aea303c01386fe8b032fd4659845d029a433c40b883109a50b8616084a117ea32cc1818385052e35c416b8d750f5a08fc2c042ab82ae128405f8bf519660aac6b98c231ade03cc6c185af1b12130425d82e11b0e360440b80911a2a1d966158d7a8b5f2fd46598303070a0a5c6b88d7905ae0fb46ba81730f5a22d42d7438597ea32cc0a68bec85c32fd465984bb0f7a360a155c157067a1d0c9a686331b120aac6c142db9fea40b417642ab97ea32cc1558d870f5a35d42248ff482af02fc0729109068e36245fa8cb31b0611740a686cd14a2128403382db1ae609a46b88d7907e60fb46b78d7b02ae078c7fa8d7520ea1e0463842db97ea32cc22e84a1060635e41f983ed1ade35ec0f188b51b0212e46c388a30e9220d4406869c809703945e9804b234e03945fa8cb317ba1b743c882db05c235d46b882971ae635e47cd83ed1ade35ec1c28c31211116061548d870caa1602025c0bf1afe2fd46598bd31b06012c88484bb1b02433c40e87870f3601048b88d70809712846bf8bf5196602fc6c1814d08ba1d948768bd31b12012c6b987b11b0212e46c387ad201e35d23d8c4a11afe02fc5fa8cb31b0611740a690ed0eca36240258d7317a6119c2618f7905551e6e22e8c208c7f117c0ad840318421a1c3be880b08dd0efe31f8d7a817f360c1df87ab1b1202fc6b9861f1afe186c91e8d81095e024403a830317ea32cc0338087029a1e6c18390e5068612f416b8d871ae20a5c0208d8520a607940f78d6f02ea35aa3cdc14d077e1eac6c480bf1ae6187c6bf861b247a3604257809106062fd46598d75047e0f046be840b0bae114c4a98a511b0e0b0424c87e51b0a4d7c40443c1895e117c201914517c50efe05f8d730c361a7c36d83391b12360c181861f1afe05340438b8307c62fd46598067078248f425e8d811b0e02446158d7b0e9207c41df80c88d3f186c32443c180ea039c0188450817f360c30d92ed1aea021c34f8d8906124d3c05f8d7f17ea32cc3d68d8707821b743cd934d14a11e6e3ec92ed24d11a7e184934f01b21f6403986db22122d6c9a6867d0a1102fe18480be8cdb408c146463f87e235ba31dc2c3065d182e17c906a8b5f428c6c0453b894a116489240c19afe35cc0608d710a762fe46c440c185ea01b40a684a101a6005c0438bf91b1212ec2608d811b0e024420280c1113a1e743ca906b20721df440b844319a60d845338dda8a770bd418d84bb1b0213046c380c1012205342508bf51966010461d8f0103ca35ba0b8c31b1b1213046c3823700da05342508247049e35c46ba82c302e21e821c2cd79070a35dc0ab8d82870b0bf4152808f1a5203cc1b0807300ce005c18d8385053635c469f8247094216bc31d807f0a7635f4031860a8c77128403980170076010c6be860b948e3b346c084ab1afd) (ReplayFast.packedGroup 6 0x2fd46598b6700fe35f422e80631b0a35fc86a8551238500365da8d6b004e03a40698bf51966019c6bd81ed001e35dc6c1800d1ae60da49da80131ae100360078d77001a35ec040cbf5196640b46b88041004e13c45da8d6b1b0607b4074806721123fd41288d750c6e31c43c08990801f00345fa8cb3001e0a6c14c80871ae2091c6b9400f804e03a45fa8cb3176a35ac6bd81ed001e3bdc6b9400f801a2fd4659800f008235c400bc247004e0344145400f976a35ac6bd81ed17ea32cc033802701d2414c0068d7b176a35ac01380d1011e000c0078d75002e35c4124808701021df482680bf133635ca05fc36904fd021e01380d117ea32cc14c828b1ae5020601380e917ea01f46594017801a2ed46b58d7b17ea32cc14d80171ae60da44784017a20600366bd80811ae602fc0968d7d1b06005c0478d75049e02446c08027019a3ca46b8800d06c22ed46b581ed01d22fd46598087029a35da0abc5eb04f505360a9903f201104b605f800d00060d845da8d6b03da009c0748bf51966360c22f92eb00fd02fe5da8d6b03da009c07480d117ea32cc033879520d61df440b8d83010e02fc6bb8d7d01820a6c6b8937125ba35fc30d853a817f2ed46b581ed17ea32cc033802701d21e543be80d3019a032c00b8bd3010e35dc0858d7906e20dec05c8d7118663b346bf40b9848e3192043cbf5089232ca040c361176a35ac6bd81ed004e03a40698bf51966019c77b93b5053235c46bb8d83002702043ca906b0eda1df43e8800500262d9c03f82871afa117430d85d71afd02060138d83176a35ac0748bf51966023c0068d7502a6233c7e08d7d0f062d9a038c5e10b61009e0388d7f017e009c25e889d1b0d009e0388d7f17ea32cc01380811ae60a6405f80b91ad607b46bd808703ce35b404a807503de361c8ae8d891b061b3c94c8d75025a0bd40b2814d0efa1e1482687f120ce0cbc60c861b058235c48158456817304b46c180b900e235fc03a8027010235cc17a8bf519660a6400b808702d20d840a6877d209a40d413f82851aea001c30d80971fc644b40738d811afa0c4c31f8d88829b04b46c180711afe2fd46598027010235cc14c80c1238635f2096c0bf00e235fc0968d6b03de3532096c071130635fa05fcd83017201c46bf8027010235cc17a8bf519660a640b280bf1afa010c22f8f0117c2024430d8310817f05346ba80971b0602e40388d7f00ea009c0408d7305ea2fd4659816500ce021c20580bf20d602446c084b72532039c6bd8313025a05647da412d80e235fc0488d81096e175a05fc14d1aea025c6c180711afe01d40138087017e114494c80e7089e35ec1898158817f1f440388d7f096e3604048812d08a6186c05f412d97ea32cc033802702ca02e40408d7305ea01c46bf84b71b0202443cb87b5053212f46c392d10fd6360c25f8d890d9e0ccc1f180e5029a35d4043812d1af6055c3a383e106c20e8413f8d6d00261da40d04157804e02046b982f502ca2fd46598067017201c46bf84b71b0202443cf88070532360c25f8d890d9e40cc16080e5029a35d45e9869b1b0a1944295853322d104b601380811ae60bd40b28bf51966019c0388d7f096e360414c84bd1b0e4b443f58d83097e362436788a1025905366c180b900e235fc01380811ae60bd45fa8cb305320594033808f047e301c96f906b0c361f943c080c11afa102c91e93731b024a6c6c440c18086117c61040bf8172009c0408d7305ea2fd4659829902ca019c20c40b980e235fc05c8d89095e36046b08fb481731e646c38027010235cc17a816517ea32cc14c8bb5054e35ec0388d7f00ea02e48ae40719b0610d401380811ae60bd45fa8cb3053205940438bef018211742528d89120e186c05f8d75012e0c4c07380711ad6055c463814c82af07b40b88d7a817f02046b98bf51966009c14c82f5094a059422e89070c362fbc6c48435018208fc05f8d7b0632055c0b88d6b230202546b681eb1b0e1d5c4c283490ca21f8c1564171802e021c5e981e703de07846b68d871ade1fd436b8745038e056e2b981ae82af02046b9808f094a2fd4659845d004e0bd414c8165029b019c82840bf810235cc04784a517ea32cc22e802705ea0a640b2806720a207b413e4081804e05945fa8cb300ce02fc1788317061e0c546c48d751af6023c6c184a90d9e05346bf845d010235c4123882502ae186c34e86990e9219546c38d81250e17b44018d7c82af35e46c2873b0c9505366c180bf061e35d418b8d8901ca009c0b28bf519663b3431c8d7d247a0f046c0408180820a6c161823b21a60202096cd6f018b35e40c58d84817f360c0138bf51966021c5e9812d1afe129405f861b0c6618dc3168d8905f21b3c062814d053635c46bc88250f72266c1bc869d0d3235ec1b88d6b0ca21d2437f81ed1b0e22d46c084b90aee2e9a0a6c16517ea32cc3cd803b0012010443e8d711036091c3f8826b05820cba062c6cf094a2fd4659845d02ca1df43c38813101e2f6205fc12d1afe009c18d8bf51966021c96e8d7100820a6c3cd87850fe230fc1468171269d012e179863a804f35dc013804b1ae60c24096404b9b0635dc0138075010e055c02584a9094636246c0830d0132039a025c1571af235dc0138075010e012c6c4830d0f56039c1f69390809735dc05f804b1aea)) (q (ReplayFast.packedGroup 6 0x15fc84a8aec82331f8c3d88b150cfe1f7c3d588a510863e1445687db114e1b7c18d859d13ee08f43ea85b90b8616fc5768b1715be137c383901b0a4a149c2598118847b27dc3f187b1162a19fc3ef87ab114a210c7c288ad0fb6229c36f831b0b3a12842dd85b50b822b7c5768b170e16137c80d85250a4e04660f68943128e0a1c585861d0c3e110444d82a1053a04641b28041047a1d9c3d48152850f07b418286cd1286251c30d8699157a2c0c44288070fa21e7c03d82a3054209741b482868fab19fc3ef86df128a25243ea47e38f622c5433f87df0dbe16744a28949026e2c5c2e185c10fab3fac3ea47df8f622c542ce86850fbe1ec458a859d0b6e16f43548aed15be2c2c26f87ab114a210c80c8abc8fbf04dc58b47d5a1c629d23ded0ad0a8d1ec62ce87b10e3e16f458b89f70c862c2c58187bd0d0a16fc2dd867f128a252420d8aa9075e3dc451847bd8bf62e1c20d8a93155246c46318cde8f63190c56f87b10ab22b3c26d8abd0b3a2c2c80c88450f7320ec7008b028c4317ec31047b5815a03723d8c5930bee08c41128d548f5b0ec44e347518ea22b3a3d5d013162e16f447c8ade8f3328c41d98019138d1e46219805d1f5d098e14a8239059e011c13147298e52151a311c6030d22188a2e4c1e503c622e20d2c5c903491da61308b048ecb165c28644cd80c213323a8c7030e5a13942a68d01211e143497290d08dc33fd414886d9862a0e9236bc2bd04b11a761e486b31ffd19b61c5838d062a19b234dc71b19c51a5e426885b037e179231fc25b21d118f633d8f92877f0efc9a8463b9122219c8d8462f8bf21b846f286708c1702fc37c8fca8bdb0e5c97745b18b32076a2d7c26904da1a048574581a236453229dc7511fb23d1222bc75708ae08140eb81a909821774860890489e3018421944ad894a2d7224cc1e10425115e2c785951209112636c874488332bac89b8b2687df18cc7ca43c18e46170435e8758877f0fe41fb8b0f0eb50e268c8844e870b01848a3437b80ba451a1bcc49f0b1a121424b43718d12350a1a4c39325f50cb603190a4862f1a8c4d643118e461d72187c29b213d0bee25692aa85c3019c14c82f520a5035606580d504690b6e08f81ae855b07cc0d742aba322114a154c6a323510a9e94f8ad8851319ec6a042858dd63e9a13fc47f22e909f630780be84f7012407681b5254e067a13ac5d3040a409a135c67d056e0bb2133d0b10e8909462cb926c849f1a8c3ad423f82be0d5c75a42018d42372a0e3c6a722b10686218827682e71a0c17741718b2217da0b2c6c323a9056604c84b9258905460ff942a829b1bd437e838a825b0cf41fb40b981160bcc163903280e701cc05c40cd89be21b2063d207043229649ee40c5840a176a061c67d056e19d205fc47f22ed021e33d86830031020634188e280771bec37983888053129c0f88794804f0c64965401781f2182a009c0fb2305003602e8a468013142436484bb0ce9001e33d91b6800b00241b0800d1ae62ed46b58005004e001c8168d71219a42d2003cbf5018a001a004cbf5018a009c085800d1ae600145da8d6b004e004c6bd80091aea43346b8824702a100260098d7b001a35cc0048bb51ad62fd4659802701d2093c1d08d6d216e00ec0208d7105ae099a009c0271b0600346b98009176a35ac5fa8cb3000a031c06180e9060a18f46c4807d0efa28ec4d4400d9af22ed46b58bf51966031401380e9001a35c40208005060235ec17a8d7707da0bec6ba8009001e0d8485b8c02801f0e6c39d8190801b00141808d7b05ea35dc1f682fb1aea0c0c0068d88801300145fa8cb3001235cc17a830306020bec14b8d771b1235ec6ba8d711af20fb4006c6db05ae0d12004c005018e2fd465980091af60bdc6bb8d8308920202004c005018e0022003c10b004d001600288e51afe0a246c14005801a001c6b9800500131a5c5da8d6b004e03a40688bf519660a2c148902f1ae20a6c6bb81090c72360c6b78d7f00522d72002c005019a1df43ef8bb51ad6079c6b6800d000e35cc009800f1aee0e846ba8c95047618ba002c00d000e35cc0098bb51ad6009c0748bf51966019c829800500821db46b88361002d001e004800d176a35ac01380e917ea32cc0438d77017e0f8c00387830f0a04b43e287f11ade0cb40f083b31479001e004802701d22fd4659807d019a000c003412d87de35e205fc0871aee00240068bb51ad6009c5fa8cb30026001c0f381ef03c235b46c38d6f255e03343be8787209a203c05f8d7f17de362466c8361206a22ca05fc027176a35ac0f08d6f255e07bc6c3800d017e30443678c47183902fe0138bb51ad607846b792af03de361c5fa8cb308be02fc6be40cd804e2ed46b581e11ade4abc0f78d8701d22fd46598b67010a35f460f8d7f017f32fc6c24007810e35dc0048bb51ad6009c07480d317ea32cc033879520d6414c489877d0fa2001c28b8085050210fc30d84551afd021e004800d0026003e5da8d6b004e04246b781e11b0603a40698bf51966019c3ca90530efa0014021808520b235f422e8517010d00260068bb51ad6009c07480d317ea32cc0338299052e35dc6b881091b0635bc0f080130f2a41ac3be881716ce003c6be8009000a1db482c82790a2e21f4043d1c31afd004e047808d1809003e01380e901a6) (q (ReplayFast.packedGroup 6 0xcac45486d3112222344338f8523624b3c4da928b1b7122a669582b7264a0e9490b867d122e1a1434686731b724f441ec8ff3257a33a44c980ad04d50db64db8d2b01862e5c25d8685138a0adc33e8dc311ba245c4e1836d0da6223c44888651152497412d843904d629542a481032516039c4da83db264a40741d48ef1035626a21b6cd2b0186245c18d89830872016c12d90e91de2267c1b68483270523c64db8d2b1b961acc6dc8685138e0d5c4da8e9911821dd44db88f10da5271e6958dcb0d6636e43428607056e0e944cf83b70ff33e1c778436d9a56267c37b834f0dfa0ec44cd89b5172e1a1406182b70cfa26a41d483b719b20c644e39151101227146e18717135e09e4195836d0da61dd43fc49c7876226fc4da84671b72147474c88bd109a3dbc4e08ea51efa356c4de854f0a8926a61d889bf06be1bdc37e846703360e7c6748f211a8e36e474c8355117a26f442685450ad6154c4e0499f93361c045cb80c3056e19f490b83a5264a0c643a283e10aea1c6c7c186fe93371c0406182b705ca1c841ab854b1caa3e0c90b4995845e042a4c8c67d0c1e0ad433849859efe19c24c1c2b7222125d604b8cc092e7023485c496d894603ec05e912092cb11744b2496395fe16b456c49598b42167c5bc495187920e924a4c3fb1a5525167da8640928712a46ec493f811e0bcc835493d90f6439c74149078936090424a4903871219023dec71f09ca153c97087bd204a42b42178a6e920306447ce81071e4d230e392840b1186114247fc9a320be41b247cc6b3236d23de75f8f15052a3ba2478c32b135d239601a802302911d9e0a683150ecd238e03190d4919f03ac8a048c98c56175a463c34b05cd19b637d866c8f7b1c7c3de902485fb0c0417e8ed69187173c95848b7824e431a03ac35d00e909de3868707165d036620f827680eb1544227807501b222cc06c86fd03424e0a459c13d028a00e2103c15d040d188e3878622854718f4151489f8e2243e244ec70905bd22660479126910b12a4781487d8cf23d2a3eac0e10fa921ee25592d2850b164c14247ed894a1fb2436c2d9274d1f9e08387e68f77165c3dd46c78eae1b1a422c0eb1ff920ae19e8fd0904b00f46f4481b8aa2432a404c6791c4d00960188024900f1a0452048058b1647fa401c72523d9200633c908a8fff0f64598406f80de2d623f4c4b914b51f9604c8ba88fc71c746ff47df89422dba3edd3ed10f51f561e79414804b007401247b996ea2df42d28b7a8f633ed424d41518af605423cec1e7208d072e03481ed0f39056e0ff811f0396056a3d5c57b1f651e66189866b23cd1d9e37a89628ea707c43a493108c4f23248a74559a73a3cfa292c5910ab217ba0b3c315052103363a98b15019a2be431385251626059c39b87991aaa22bc42f85e50b3a3ec40404627957a189c5678b030ea61d9c58a462782ce2aa40668af9041e271c2928b130e06166431345258ea62c540b38aa90f5614923d6cdef0e6d1eae0668ec715f11d4e066870102ce0a8c6aa463b8b4a267a1b2c68122fd0a8e979801882cf033457c82a315be059c58b85a506ca2c5431d8b130e223be21b2c2a315be059c58b80cd15f2169431d8b1306ca2af20b3c167162a25144a483991645059e3a98abd0c762c4c0668af905462b7c38584cb0ff63f5c2ce8aed02ce1d623a9c2a315be1c2c0668af90c762c4c3428abd0996335a0b3c6eb02cd1d4634183a30ea64e0a31dc0cd0f321d448f882a315be2be44a289490c7616742d28b171b5e1d7c0f991128c7703343cc8751025a47c410482a315be2be42f2885d115223e431d475185462b7c066879915f20edc1e48b170b4a420c461885f1172179458a82090732483a151cabd0ea20a8c567479f8d020cf42d78a408ea31d445818767a676362a151c0cd0f321c0c2cb92f305451d466678b148c770e6458a41678b1a059a313c0cd27561e622e6c58d24d90d960668af909961734461940716160d942ae8b0327162b3a2e6c0cd20c22be22dac58d227508f61ab83a525da234a08cc72f0c95033608c85b5019a2c5420d8d548233033458a823d0b3a046458987050e421c6c38f871d15262c5c56f8b0b1d921a3445f8867157a10fc31345b5819a2c54162c225058916ce09491550a1d13f62ad8cfa853b3c841d340cd847a033458b85bd15be1c2c27e8703053913f62c981678e8a0a8c341802b1605033611e859d11720edc809874709fa2aa466e87ad06ae08f42ce8945129216541d383a50352069c57680cd02ce2b7c26e875089fb404c453884d107616d42ca822b0bee13f42ad8ace89fb165411e859d0b722bb42d9897115be04c427e45b989ba400c2b481310b9916d61189013138e0ecc518823d0b3a22e41db894512920fec31d8acf0ece2bb42da85b916a11d9e453884d107613742b481bb200518ee3818591054516fe2fd863b0da116ee7bd83fc8a4b25cc4fb444187860fe21b2c71d247d08f67b5823d166d0a8e4e383b30e8a1a0c51842a18bf646c214ecabd159e1cc43dc88a6847b08c46aa41198fd22c5408c8b37044a355414e82a1138e0ecc11e8a30854325244a281190cfe164c8d28b37165a087c8f792890e890a7608c8cb4850f373c2bf423d8d0208f48228ace847b04647d88681162e046480988a71076164c24a8f8d083e) (ReplayFast.packedGroup 6 0x350a632c74305dd068654d8be117b104be09781a10071316e0688fa09897068c5a84be181ce16643818be08a971c9c2a54c478b9e252a61fce371c560a6c6704c3b8b861b143af4c338b861d72618c599044a156c2fb4c2ba4be49921acc3590719309e17482ed1847040c1a549038df21bf44814a8b8b860b245458b2698430f2461140e781ce0f246108c23a7222c8e1cc8b229843039c610864e85930d041644c218792409c325441990061062164cbab164e0b224bac9b90af30ecc511438f8af206bc1af935a84cf16dc13340e781ce2a6a0a7c261132e0c941c740e781ce1c040a782a317b1006e00d89749337006c4cd44f5803613d2288c01b0a2122ce00d88b2840f006c1034b2380362c8a1dfc01b077d1d4600d87508b03006c2c0415980360562304c01b0c111dc600d8770983f006c7f641c78036071a20cc01b0831003600d800c983b006c6324c1980363ca2013c01b004d24d600d89349823006c97b492f803624ba607c01b25c5301e00d90ee980b006c6ef4c0380364f6a5a8c01b16a12bae00d8aea964f006c5934a638036298a110c01b04410dbe00d836e8ed7006c3b5413f803604fa1acc01b06b11f9600d87e491db006c4764bff80364e0a5fdc01b2741231600d88c497f3006c99e4bf780364b1a5fac01b25312fce00d92bc97df006c8714229803608a25f1c01b22b92eae00d8fea8073006c01c43b580363e02073cbe31756053c5ec801b0cfe1c941b1880305464fb42cd86f10dda29741da80e7015638ec24d840d090a10cc1278809074229025d5c14f17c615845d58bd897db1a8c5cb82b70df61bcc8ba83ab02a21d625d5c2a30de20ed464e872707ae36b49d28bab0eb52e9e43891b0829f2a6c5ec8ab917c64be400d814f131a2e9c37886eb0dda00ac1da836311d6093c40480e707423f9a0a7c01b0b6e352c0a74beb8e020a8a5f1ca9b17c62f622a9c5bd0aa617ba5f1c64f0e020a8c32787010b2a2f8631e8ab897bb2cc45cb4bd9876226e231ecfa70c7a00aa5eacf4507f51ed600d930d0cfe170c87186df0d461ed45934bd3867a2ed633f92f097531a8c33f80510dbd076605a885103b2119c9664ba78cfe4bcc05a808100a238849788fa89723166c7a846978cf646aa0dbc59f0d2e400c8068839036e476234bc1bb0d2e4afa5c1c683016a0bb25bec77523261b4a5bdc01b11d63dc25bcc3430206075a5bac72327512dbe00d8fcb035a484423f867907421604339915d014e35625b3c2b71d8a030a5aecb5d07423f2a5aec67b08fe02fc33986070fe92d6e90886f90b1a11fc05f83a10b052d662c486a30cf247e458b4b338dfe2cc600d911a965f16dc2f74b2d8d66372a58bc5b70eb12c560a8866e96270f6435d875a91b316348854267a6a21bac37a8daf035a06ac2c4857f11b2099a587c6b326910dce1b98ff4961710bc3b24b038212359a57cc4010855187e7a08ee90c3e3d52576c59d27f92b7e14a8bba959f33f469d85e11a6d0ef613c83bc957b490c00c45b98b4216e2554c58b24512a0608b8563033d29d605a8172817702ec03f4a6f8e3a1cf2533c4db1ec5296e14486f92421295614d8d1a948f0af41d54a4180c2501251ec67d242a485a516ce77145928ee2738f8294633acc39d8eb693ef166428a441988322bac8d449c787ae093a4b6c96d1b3926a64d481b9036a37aa4d4c0050366368a4cfd0570b2644624cdc0951b6125b66cd81bd036636424b1d3c512c62b9a496c92d1b7a03f46db492d81de03c478948219042135248bc67f0dbd07d602a910080234cb400881f491e317844b648dd95020c945b842778e1609da448c4a309a2208684880a08fef280492845119166144227ac4f509e600e23e6cf550d9e3c523dec75b0bb91a9e25486cf09ad189632187bc88c717ec41f8869104221bc30b8463052e1892333c3970e424caa2a5c3d7251624b43ad436d8e66229c43c8cd50586196a052c8dd1a56245c15b80a50a961bec3798607242e4c941b68dc322ea1a8c448875927a233a487189930871152e0528d2b056e2e5c40486b31335029669589b7056e36e42a589b507721c4c3338b970d0a1d3445f87f7014a4c941a786a7040227143e689ae8d4f34ac15b8667172e1a9c33e8dc311e20022052c9b71a56199c5cb86a71b72152c4da871307721a143a688bf0fee1fe406182b711ba245c1f080e7074a0ea41a786f106be0d740d7848325c615d44d780a513061f342248f3111e2370a353c6b70d4e266e1b68dc28ccf152c69582b70cfa1bec30383a5264a0db41f08dc3063217e619b86de8a9734ac15b867d11ba245c1ab854b074a0f4c333843904d6040c07387f90c0e0db46e181c70bf219ca3fcc0c309762e5a333cd2b056e0d5c1d283b71b72199c5cb899b0d0a1fe2333cd2b056e152c33e88dd122e183c303836d1b86199c33986a521c6260c454c05b04d9199e3038d2b056e0d5c1d283d3242e152c33e8667112244ec2ba8d5c91232714778836d1b8634ac15b867d11ba245c3398b9713861bec992863f0bf310e423c90e286db271469582b70cfa237448b86cd06da1bec1d29325138617e477888910d0a1a343398db907b243a412d843904d6040c23c80e691233bc4695870919aa43a4446c31b264517e64db8d2b056e1b344e2836d0df60e941db85f9135e)))) (q (q (ReplayFast.packedGroup 6 0x16165988663012e3412279c1a90b1e13cc24185849acb0394814466981a2034c36446638a122cc4334866301ae18346828fb90d91357e23e91769abb12e43394d4b9c823cb41b48ee69a5303ec69448498c5621226a0c035086534fe6898ee308ba3b9a004c0090ce13416338867301322cc252ad08925260fea477ca5511de344414c8eb694ab3b7452a8eae99d73444769845d1d9d30ae727829708be3b2a5bfcebb08ba3af25bbceab1b560b2c76b411d823a0fe25b2c63507112d5e22786268f732ddc3dc895916fd2bb601f803d00091e9607982148ab3156457687a51a6d2d1693992c31fe52cbe42b883895db3cec22c8d30912f225c36a4a93884e3d6c700492f9c122bb49c547f39ba24e5a3b9cefd1a0919762bc85f28a334a0c304892e880f01b420385190ee506960d28a93034a2cbc54789f71ae2197438393cd0aaa1fcc54c4b2f834a1cdc453887910ca2a3c67c85fd26864c2c20f825b04ae27de6ae8a82834b069406641d989ba400c84a813103b106960d2903a8fe7164c59743638cfe0d8c3edc09701260bb21b1c67f0e4a200c68d836317de48144a544d9a272344a0d2c4d9034a34ac08d8018834b13640d287db0fe6356c3ed870d0762270c2778bd88fe71c343b2841f0cc2357a3edc70d0cba401433f87db15963594574465d8e66197445347658aa213943b241a5834a40ea3f2c5fd0cc2350498547db89da08643f287da834b069469581a509b2046c67c41a58fe613640d2870d154a356c2778d688fe713642a884e50b2e143420f870d0cc22a920d2c70d200a069433f8733114e19745ab8d651689197643c8d4a8237155408d41a5834a45948d68bef14ea096c3868733114e21949858aa48ca7378c5f791971295090e8f2824323a60bfc9fa4569a272468c17744d98ad213643298d630e1a1ccc45388790bfa198496091e5009e1c3439988a7107622941d88d5b11ae19744de46538ad21c3439988a71076194c56d8acb1f9e3c6c428465d89b6109492d93fb0fe5194e3868733114e4b0412d8661083e21e42fe825710a113f60a184fc8ad340ec2b48653186234aa26cc4d90e1a197226cc9f709b234ac341904493ef40ec38686530cbb2a6c55284ef1539194e67c85698b2e1c0c9d544fd844a499226cc65d044a136427e926510a113f63868733114e20ec0988b6489b319743868733114e21944268a9d0b2a089427e81430ab64ccc26c81d513ee066c20f934316ae15a42ce8652900b17f49a1930b083e096c69f465d8e1a201467c8731114e21e46a580b50d062d145a784db0cb92d9692d8a9e900b20146758b5e900b20143868731115e217c0a18ceb169e00645b285a5185520163868731115e217c2cc814301ce33ac5a7801906ca2d8c26587fb0bce3f5c2ce820916ae076c554848b100933ae38685990cc2107c67588509ae34f3c5414a69864a29a2521c32714852c0e53a8b03170535be7d98fb09adb0ec44d74d6b84f22a9a6b3c3b10a4535864f38261144135761d889b4988f17446234d4d8e462a426a5d2c10bfa19846a0c25b083e095a69fc257005533e600c8d2a918719fc67c41a18cfe068231ec59b0c7915e62db85788d4f03f435348b791860912038c4a700e112b607984ac86fb0df445b47bb89d21eea077c06720a502e607780b885c303d4170494385f2250a608c09318211ffe07087fe861f01041874c7381f231ca009c1e5002501c60f280709a530c047c74c0fa722303a601d3911805214601590a884af2e0c12b88508dc713bc3718d4e92071bd44814d21a02632744564bf387b60f645f94aeba352173c57541d9883e07624d5c9ab23ca269208ec197023a431a188c3c9062106661188198823b066408e81969a3f17448914d1d835634742c186fd14b134760d5858485af2fbc16b93249a370f6c89b4d158e1a4382545c75715152ca63848b289a1b26bc1d989dc8ea712d43a94d0380be00e2594c70b0e1a2ca2680c683233133fe39183c926c6099c9a8875b071f07fc1c74cf98b2e126a677ca3307662722670c3f707f2086c5d54cdf82fe06141fc405b80b6017c0ed4cdd8442076a1eec3dd0d624da266bca2f076600644e24cd5803208d21e5c3930796057c1c34cd381a6038c11a4c338e4e0f7c61941a589da06920b8c55b046205c2664c0cf01a617621eac0cf284105961ab83c31c9249a4790816487a70f4c1ea894a876b165c1da850f0a1a10bc45943b58b2e13a41da88b308621452454c2e911520baa1bdc49506f6126a660c05114a532d60d9852299671d0c2fb4cb182ea17ca64ac35707863cac7244027845e009a597c5bd0bdd29b62c48b2e853b0a741c8435b86b629b235fc6bf0d7a252a446c3cd19291f363e68f4c8dd3223436946b59b961ad435b876b0dd2252a64fc0e715852dde3dc85a10b5a2dda64ec68916f907662cd81d8928b25148db4be185d63edc4544b15a3223e8a55ec6db1fe51ed635185791fe50aa635186790552093c88786f70de62c541d341a186821b7a073c1a11e32039a34dc3650e06166455e45798b821ed20d0c0e703421a6c55c81a117c22b0455f89b90af2248c1e48c95150a1c3439988ad10de27a464e8abb0e462cb43ad80cd0d0a1a0c5be4c9d8bf650cc8d880cd0d0a364c3af4c958e4e0e4c1df4c8588720332634c86310b2) (q (ReplayFast.packedGroup 6 0x1cbc88586f114b2046c09c85dd225e192a09ccd19027108ee01b8e42826704cc531421f8cf61ae495241398b1a19fc3a286ed0dde2d6c90882890982338206cc0d9034a04e46958b2d037618fc79841bb8cf60adc13580b3015a18340498bff18064c945f986b908f219ca09cc0d9034a04e410f81ba84670adc21c826b0c1a024c0598bff18063594608421f9b721c3439988ad0eea34ac6e182b70c1a087c7c386d3076e0c6c8f587510751087e69586850d1a372c79841bb81b227da09cc0d9034a1cbc09c82010c9505ae15b895c827303646954133857a300a06fc59d14b5036606c8d010265036606c81330e06037c328823b23d24d8c0cd838f279a1ccc33088a7083e213409c8d75166a425c6bd413987922aa466f8b8881b304cc2cb87031f4e04e4099870301be194478c8cff04ce4d8c0b58a7105b628ec06c8660827308ec8f4413382661a0c10f83c90272037c119870d04861ccc0dd88ad15a22df4343868528262b32121c70d1b3a096c96041bb8d060f2439988a7115a20ec4268d150376090c12e86850eb646a43af86f70dd616747e487451fa6066c2c681bf257e496c56b425d8e66229c43c88ad07924e442fe8b7d0cb61854152833b066a254465d8c47069e299c570424395f62df434286870eb61c8c57b41bb8e6622b43ba89c113922df40dd8687138908ce34183c90e6e22b468a8a9516fa1a143438d4d0eb504ce8b080df027208cc6be870d043e0f242fe865107c63e443998661009e229c4568d73084a219441d887910de1dd40998cef19ae06ec36886d30cb63eec2678b490fc104ce1d9890d12120f2481389dd1a363eec5ba825d04f2496c0db889d02661aec121423381be26d44d88853135d087e11d80df15aa16a42778ac28273037c11d865702722b541e4821f15a21ccc45691610d060a1498c8b7c827308ec06f86570271087e1e49391131a1bac9a88a8b0eb504e62778c9e81bf037c3419199027106ee1e483110e4616743ad8fd30d0a08245ea413981be033481d823b25fe2f4c2d48ad50e66229c41d8daf15e62d0c56140df81be302c71a40df81be08ec0668139136228dc51287370f5a229c20f883b109a3f74514900303764afc9cc8d9a827308ec10f80cd23d219ec39b88a7115a219441d884d0eea0ecc677916111b626d446b922b0e1a107c7ee89bf09ba400c2b3846711f23eec2fd90e9132e226c12f82cd06a61b5409c88292085037e11d80cd23d2164c88586eb0de219ec1e48fc912a2037c9a8875b1a1e19ac1198faf092a09c41fd421f8476087c0668d7723d1087e986823b019a180410f8ad50e62229c99d8ac2843f0db45da821f07e20b221b6cb370b261a8c5da8b3b0b82068419c894a8477404c1b6823b115a40ec68ac6830f430cf430a86851c490db668a80cc8477361c80988a51f0a22b43ba88a710f22194383836d1b6217f49858cef0d12384495d924b1cae1b4407e81f10476129c48487a09b63345471a436d9a2a361c80988a710ca1c1c06685fd261644544fc87070d120db2003c685000d361e78c8d869b5f11fc0618b670df22d6a68ad03b0cf6466468a8d869b470adc8f587f924fe1daa68ac1190d423892052c3b10149195e9e686570b51180668a93cd0c0216a26afc6851b953376351909c96f71c9c61986a30ef22dea4a2c67914be3fd44a24b7593da289c4cb8adc966b289c1d989bc96530f245ba416b966a05ac5944b418bf62d0236bc60f0dad19762c9865c92cb0a644b24c0b8e064e4a306c60d1abd2c2e2748b0a96f71a045bd412f8f7604ba5b7d19519b91d4e182875296bb03ec6054b5b96de2d745ad4965894a259231dc7110c751d4604a875084f7077c13d4c11820630426c3cd871459368615b8d9319753676415880707920abc8f891af123e1abc7124d9b9456289ca0f8a289b2b2eac36f4d1b87924e4440184191a362eac11683fa9b131c0c6c44c4b856e2d9c1d48b9f0976312a6a4cf231a9136463428b9e9b070f0c6c14d898cfa493a6c3d013114e458499d8974862b0a4418a83f691eb00cc0d74583812a02642c14429885223d26c2cd710035271e39389c6912303c4448451189ca1544288466d8df219b26c0d2691c924bb46c04d83872604b201dc393007536067908386879b176c26086de877f0f3439383be8c9b1c8c3264d7f97fe458a6bec3b3143d101e25884069af728a41d989be9af343fc50f4d7787920aa26bacd7313810e3e1e487250ada46a42e3838e99af033434286870eb61c8c66b4d73876628aa410c0f11041233e95988ce918f4de41f683a490fb21f44a546978c0e1a5a06bc58d22d9025e04b80930196035c4634b5796ae039a6b8c0cf2711332e91e93730ce5251635187230c0e2512634cc6926151aee20292b510f51ae635d86b91295194e340865296831c5c13c8ccb132d0f3e1e78b408bf31a042fc45718e4619f4359857111f130ee391867d0d6623e4587875b09720f442ea45bb841216ea2b8c5710e892d265a48da128652e9e2fe8cb9174d29c607080e307a230ea441c0c5110500166ca8ddd00091e6e020879a86d7430c1b5449d806210cc24e458194e2394a241c039090616022b8c5710eb129c637c8a709a0b38cc3488cb9117925761d2932507c10a4e0728292925313042ee45858c1e1612331c92912b9) (ReplayFast.packedGroup 6 0x1e4c40784a501d217840f284d50d9a14923d7c66b073a3034314936c8ea3339c36bc1831bf9149607f8dab0116041473d81071db23b9c252806d01d21b5c772840d030605e46fe8e31037a043c292878d0f121e3c82d8c730f8a22241f58edf04220d843e98eea8daf3b9c252806d080a03fc6d58ee70116041473d81071db203a436b8eab008e268c16787890f1e1e4c7df880b18e61f14407846f1dbe19443638eeb0bc23eac36cc32304291b5e327855d24391b2e16082c7214a3b5a35fc2531dc5131688e8e60823f06c40da8e61023e131235ec7991dad1ade29689b08d2f0e847304667a1ea3b7a2e5c16f1c6116464228d128a93028416383a11dad14962668ce71bf914166898ee71a7e117c2eb8ee089ff129407b84d11062205c3c087ae89eb02d491b44eb835228f2274c22b0031133e672841f11c112ee8e2937f09e911265fa801b0f790c464c9844906222f72241d1eb056e2e7c5b38d930c1a1bdc1d4927f097630142a48750890319f48f582b70df60022220c7130b4213fa1ecc1ad09050efe2d2897b113d0e56047916e868f234422b42bb8ac6174a113c0190077392493482bb068e19e401d866b044e1b7c1a0899b26a5089e113803b078612041ca4227a4d200ec1a382bb06ae297472483c3034611e460f8227129500ee1e1834924d20af41ab834710021fdc1e1803b24d20d5c1a386790576297472483c30cde1a941df81ab17560fec48f8d58868f49a415d921307260f0c1fb8347045a4d4a1dfc3c3072b0e4c2e5425d81b228d2126cc41177230f483b84ce845f35647d78cc884431cf438e8648843b1c841ca8441202907ce1ca83be81ab19e415b833d105622a4126835d1b4501ce33380730aba035427484eb09ca139c37e86f9043a08bc12e889d03e606bc11080e512ba0acc1da422184421f8c79286d884bb097411780d500e6087427484e50dfa1be400c8cd318b61f8c361895c84bb08bc06a855d09d61be46cf843104b908be06a8073043a157432184e70dfa1bd43818597076a08bca148a7914fa126c0438234845f1adc429898304d218cc36b421d8aba190c27484e509ce1bf437c8703122a374c77d818707b223b4429821d0d7a08845ab85051f4e34aa10ec9151df63d5c7f98ff5205e35c4173869719a901ce06a821d045e01cc1e086bf12960f64a09407389ca139c06a85912192149437a822509d62e1c32186fd0df21c0c88b86cb11ae01cc7fa82e71a550356487931501a9243e3218c31003a00bc1368097121d290608291a0944b2bb403f43ad97fe0eb2509c6ff1f6e04ac60c408581e60212131c23904c60a5490549ff9ac22a924edcb6313b6083c5d249e1823606922ddc5bb13d1277669a8d3b0aca33b229bc5371f45097e1e4825f1b41272690b86fb0185270637883aa936318c496149af894622aa4d4c0ff092d12c63d388130a3e12c499383ea929b010c03f91f301e639fa48ac1f703f2351a484c0e1019e0d2a476c71d0c6233141c447e18fc227844ff832914251f863f08a4316a9235e07290d6913b29841d3486f803e3502429c109069520261858ffe8fc30cac5344661996e198422e8d968f9f1c8439e44b5896a12cc7a14283850603ac8fb87ce8f5b49cc96187588e63114c7a046cb898243ea35dc66b0d9519864d48e5b135236646f04657940224547ff463f8b1a48e2310c5a50c01185638092f28c031c447198c631d3517762d283598bc6494c76442c980aa05e41ac4247848e0b222e5cd810e5632522ddc261144516a6056810a8b47223c2dd85e68acf10fc231c4631c01144e4f782611451133e6f98ccd1bee37e44b28df0828f16640a38a410a250db6213836c827f2c2c09f8431028e145223ec4db1a9d11061ab83c324d611021b6c43f0e2a3f3c7f8883f0b3a21bc1b6875884871c9c121442f86ae0f5c8f54289a4220a2405f8fcb07aa07fc00d4425a686033206ec67f015603721c7c3bb23c50db6342862086a738e4066433185664faa164c91525d21b7a154c01d0939090e1eb894c8277046c0d280d90b3640ec09d80b5130601449d5413ba076046c0d280d90276090a142c67b203e0d4c09942438e5e046c06c81a520760a14012864b0c0e297c350880104863c9423c8220850b19ec2cd8bb522be47e415486ed2316202458983a116f1090e2cd828482773dac1128c31261a19ec2cd865f0276090c16486f10dda0974055833086a719ec217847d02f90d3e02b8432867710cc2788e18866329640e343118b3602c46e342c98cf6166c7d7849f236a11f427842b5834e0eaa158c47d0071075e05a867b0b362c0c5c18a7524ca075c15882b5023e0d2c98e9357093d08ae33d859b1b9e08aa142c243027609720eac41f0f5904ee0d3813b03a909c607e80f51a6d04e62e586bd2691046e06c822301b2046c09c903a84bf312c4c14139816a166c0eb833d23e20e8499a411b8236036400c8139207509762d19295057a00e2121c1411c3108ae23f821882730364111867b1fc2394c09c83c70456034c0558341021623b40c084e084570f1c729867b0ed6071c95241398b36490c3788331074e0d040d1867b1fc2394c0e392a5183d046e81d80d9260e08ac2cd867f166e04e408d8b3b0b822a2c6ca4139816a47c422b8e2482370364015822b167a19fc59b93070b36))) (q (ReplayFast.packedGroup 6 0x9ba014cee700063b8c252807101d21df43c3880f0052134a051c5170a6212b471840299026000400180ff0202004c7708e7b02063b646898ee71dc6129403680710d9a1b3c77680171dbe1fd430d90cf09163b9200bc3b707ce31cc1fa89608027040473d81031db203fc6898ee71dc61294036807101d2034c06880431db601fc30d877d0f0e1e04405880f00261b343678eed0fea1b1476f865103c631c48218ed70cd63b92009cee710261fb428b81011cf6040c76c84a500da01c40748c591baa135c77285df02a2398404681df18e6005c49f8edf1dda1ebc76b40038002034c62c852d16ca49ca000c0d318b2000477480031dc6004c4d8845512063ef2009c5330a562c52001c0031dd5002e16082cf058e3aac1968ed68007000c77280cf01a2034c77385e11cf6247c6d5808b020a344c03381091db2129c038800b05820b3c1638eab1dae1e648f38eed0ca20be43678943117616ac89888348017033c06880d31dce178473d891f1b560414689803d00ce042476c84a700e203a443b878d0f26205c3c0880f104a134c36683211f7e169c34f844680073b9c2f08e7b02123b6406780d101a6247c6d581051a26129c0388405000621dc3c68789102e202c741859f08d9000e773807101d2034416082cf058e3aac76b91e70ca211bc414880b0f0220b4412832709a500067738eeb094e01c40008ee3000636ac0098e7b020a04246898ed9007a00a4772800b11220c746924029820a344c01e81091db200a477384a700e203a42688d25105e21fc3c5887705820b1c35e4013811601b477384a700e203a405180132241028e0148ee7094e152468981071db20bdc1798edf1dae141441788270f16028c772840505f61a5a051c0e901a219ac4d18eab23ce0b041d08699014500a677680291db2041c2a48d12818301c43c088448053022c0368ee700e20be436786a716ba20c473d8781020a1642001c0011dc601b477580711dce040c0808ed91cf6000c772809100523bb417c86cf16b900a67728405020239ec0818ed901fe344c0368ee71dd601c434280c100523b82060c4a7008626bc6928831105e23c414d8811104e0bcc2168c69208500a67728091020239ec0f281031db203fc689806d1dce01c40148ed705e622d45ae861b0d9a039c334402980ba3b940808e7b02063b6407f8ee70052429c05ecd1310fe1e6c755402983ca01b477384a700e203a43be87830f0e02f43e2880f0db2135a001c0030f0e203c01440039dce129c03880e900061342014c0711dce129c0144003820239ec07f8d131dce01c4074800302063b641798ed705f23bb407f8d1301823b9a000cee71dd6129c00083771dca048c6d580ff0206344c76c82f905e614147768ed710621e04060c0ad09161e64770887f0181048e7758ee7094e048c3c9880f0a09048e775800106ee3b9420980cb0a92344c08381051db239ec17c82f31dda3b5c3358fc71346339c2c68eab1bfa048c1248d028a933b9c253807101d2452c2a446c7901e134234cc1b51cc11526038884486ef3b9c25380710a0a20c44178781104e0ddc76c8103020e16446d543779dce0bdc17c82f31dbe3bb476b83770eee159434b40019dce3bac25380011b5603fc08085051a2639ec773807101d2000a282c0711dce00a607484d08007019c418882d0f02004c001807e80033b9c77584a700e203a404580011c6201a40f78f968003022c7738eeb094e03a406980d10196000473d810520fe344c033850512e600a47308edf1a2600f476c807101d221143bf878b0a910dde1298ee08017344c01e80671db2022c77384a700e203a444884d1058e20b476b8973005239841d08ede8003022c7738eeb094e01c406883770a2e1414405801300ce00040058d13020e3b647da8ee5112211bc16082cf058e194475591e71dad14160388ee701d24482235cfb51dc90dde77581e501163b9c253807101d23e5c104807112ce25ac29a85f480e301c477440b99bfa047c77240718d8e3b9c06980b904a626c43188ee10a2e14d42968505247a38c4775810701fe0414772837700d23b646d58e7b0ea21e2440588550026410c03882f30ca21d1c87e8ed681731b1c77380e901a6316477687e31dd611ac77085d70816470c464861b109218d428b85350a5638c403481ef0fee02e476c8103021236ac73d85e1105637f40308698905706f48248b6a8d33032c5ff40b9819602e46d5805d17fd02e67738eed0d9e0be418d8eeb03de01a425480e901a63164045935f0ea6203476f86990ca20e7476b933101724934509887e8fef3b9c25480e9020e03fc0828ed91b5639ec17c808b20de1d42235c7e31dd63b9c25480e908be344c08380ff020a3b646d58e7b0d9e1d442f0846a8fc73b9c25486c701d232fc8b58ee11dca117c0488d130312041c07f81791cf63b646d58e310ea20be403481e120dd1b1e77380e91a7e3b8c08380ff020a01b425284591db236ac73d8ee101161d443c585251dda0be43e94525820e3b640368ee7094a041473d80ff1b56022c3a8878918e63b7c3c9880f10161e2c07485251dd61f8c772840510f611bc2b18651120a1b1c2ef86cd1f551f8e0838ed9020a39ec07f8dab011631cc76f80e918b21ebc76b82f30fa71e5c0f087bd82f238c2292c0ff1b563b9c0828e7b0ea2) (q (ReplayFast.packedGroup 6 0x34448f81091b563b640088dfd00261edc00b80291cc207ac0dc81110339005e009878d019e0344069891f1b560414689803d01d20282009c0cf01a2034c48f8dab020a03046894011800200440f480cf01a2034c48f8dab020a344c01e81091db201c4074887f1d562094167877f0f160282008c1091db2033c06880d3123e36ac0828d1300e23b9c02f806110fe3aac7708825059e426c132400d8016000437e853f1dce002c77584a700020e7c76f83a303e23b5c0068dab01fe040c0808d131db239ec44c85e107ce1f143d2400d80020e7c76f83a31dae002c77581f11dce129c074800d1db2041c6898067018231c2006c00107463b5c1cf8edf05fa002c77581f11dce03a416380111a26041473d85e1001a40c2008cee700163bac25380e900ce00f47df400d80163bac77385e1094e01c407486c70f8d002e00080711dce03a4008800b1cf6032c0068ee10156344c4a680430efa1dfc3c187b30f161f1408f8e610026293467882131b56177c0818d711db2158c1f3819f1dbe045c05e4013801a3b84038800b0156344c4a68787101e1e0c3e28001002239ec0658ee701d201bc6d581031db2004c6b885df0d4e085477683e7106e3b7a009c06f1b56002c73d811f1cc206cc6fe80010242003477080ab002601c4689894d0efa202c00b8ee70ac61ddc772841317ae01d45c4411f801a3b84038800b0156344c4a6877d1016005c0008ee7019e04ac0d78ce9023d01be0068ee100e2002c0558d13129a1df440580171cf6000477380cf036a01bc7308ee5025606bc2b187768157005c006800b1cf6000406780ff1b5602ac0da81bd1cc237f409581af00a605240c18b88815700347708ee701fe36ac0838ed9000200440058e7b019601c452687890f261ecc40788851dda02ac1be839f106e38c45408e608157041c00b800b00e2070200bc1b1001a3b8477380171a2633cc0558daa802f06c40068ee1000200440058e7b019601c477380e9020e03fc76c8dab149a1e3c3c987c5101e221477683470ccd00360008011001639ec06580711dce03a40068d13020e03fc02b8ed91b56022c7748cbf1dc601b4252812f04aa060c6fe81d3008a00a404e8789002e1e5476f82f908ae3bb212ac00b1cf60034689805701fe36ac774812f020e0044000807103820df41cf8e311cc243743a841c19db239ec76f83f5139d04be0d881b5037a39846fe850b1a89032e0f181e11dbe02f61be8e30801b002c03b80cb001a065a037c1bd00dd00360058e7b019638c40f0807700ce000477380e9197e3b8c25281c10206017476c80bd0f0224fc76b8255025e02440468ee51cc204ac006412f800201dc0058e7b197e3b8c0e081031db2019c0658e3103c23b9c25280e900ba02f43c0893f1dae04bc1ce8ede817b01dc0008ee7017a07a6125826c825f01dc0058e7b197e3b8c0e081031db23b9c25280cb1c620784033801100e20f9c63987bf0f4a177c07383d48197000400880cf024e0d5c0b4400b825e3b8406580d301a22fdc76c80cf123e36ac082800a825f032c06980d117ee3b64067891f1b56041468980010dee1bf40388ee718b204bc7308cf3172a06e416082cf1bfa3aac02f912a825f033c06880d3123e36ac0658bf71db20414689807100522e5208fc56303d100a600086fb0dee1bf462c82c7023d0046773851700223b840148d1323e61df440987ed025d07a63bb8ee4805300a4097cee30a5a3ba2014c0111dc203fc6d580491dce145c3f68815104e1e2c01440119dce004425484a50d7e3bb208fd2d51dad004628b80011dce047c774852d0a623b8c71880111a262e3c7e0812e80233b8c03880e9020e041476c8e7b03c2004417c831c825f1e741cf8e60823f145c00086fb0dee1bf40388ee701a603440658c591dbe04bc6d5811f1cf604145fb8d131db20bdc13d81e903da3984718853d1dc621143be88131d063b94509826e84f7344c01e808b000201c40748f0110fe092c943411f9dbe145c03880e903c6047c68981071db20bdc774852d0a623b8c0088e30823f047c773412f9dce03fc0808d131cf6047e77480a38a5a028c771400b9a2601c40058b94817331643a2406f823e37f2000c0011dd100a607f8dab020a39ec6738dfd01d2033c04f80b9036206d42b1800385b63982000c00100063b8c0148dab05a201bc7708ee7020a39ec0838ed900e209ec776812f110909ee0368ee7094a0bec76f807101d209ec48288370bbe145c2688f990fd90bee0828e7b020e3b640458c730f121d4213dc0710ac609ec730857b1dca24f428b82fa84f7041473d827b02221b5a037c2d1020e3b640148dab1dce000c771807100de3aac4d18793101e221418ec5251dd901be16880291b56000c771800100e2034c06780cb18b201bc17dc0e7020a39ec77384a500e203a41ea85df09a204be417878b0ea101be02b852f0a6214a448c90c300de039c8a384cd0a9a04bc0d685d885a300a46d580031dc6000468981c10196034c0688e7b17ee3b6403888450efe1e2c168887684df3b6475580bd2136268a0e0cdab1a2600f477384a500e203a406080a30f1a20a441884d10bbe35c42b180b981d2033c673809f10f602e2091c1c119e500a60018ee3000201c477380e901fe040c68980131dc2017401480bd00fe00fc6fe850b015a) (ReplayFast.packedGroup 6 0x6246898d3f144a1df40ba8e310962055c775403d891e123405c40178442193a005c00b1db202f4689806f007a018c0098dfd01460444730810f1c62005c3658894802f018c04a8c591a7e01c420588e31dd2114c93b8503040d002e05e80131bfa028c0878e3100de002c07582c1002e34fc038840b2702113a00bc0bd002e344a01ec0bd001600f406080eb9a26004c6fe80a3021e38c40888e6100de002c44a8d3f00e2102c229844f24ee1cac98088d681830b0404d8001007a10745bb40bd811601ba051cee7002637f40788045013e18143c6406f9dce004c6fe80451dc233cc5268d130f1a1e8c7748135002637f408787bc8017002c7744017802637f4022806e80173b9c07880131bfa011400b800b0a2e062473d81791c622dac8fb87a88017005c3668ee701e2004c6fe804500163b8c7da8ee50946027c3c487931016203c26a80a3031232fc73d85e11dd5028e2ef8fb51dca3b9c77087770ac6028c77585e1031239ea051d275097a09d42ea400b8d9a3b9c0098dfd008a12940518ee108b2002a051c017011700048d04017802637f40228d1300de3b9c6898cf31dc21b340788c591a7e005c2058cbf0fbe3bac956878d0f26416c40784d50bbe016412286350c56190c03ac40b0ac2140c03a86fe80b3004c6fe85170a6a49bc718403d9a263aac76c887f0385005628b80131bfa005400b916b0a6a3bac71881ef148a1ea47e0878b0f062114689818901790056773801500b2344a00ac08b007a005473d403d802637f40de803c802b145c771808b01e2004c6fe804500fe1e1c40784a50efa204c221801500062e3c7e084a50132004c6fe8001095a47d41f58e7b1dbe3bac0ac8be306163bb487b8ed880b3122c6d5808b1dc6129428b8ee9002637f40c481791cf638c467381e100b21e22045c517002637f469f8ee9091606246d58e7b02f2339c718878d20b62daa00bc0a300023bac04591a1002d022e7da8517096e00042458ee71b5603c4253808b1c624684038408b8116004c6fe8001021e07bc82c8a4505e21ea44cd878b017b339c73d40179a263ed428b80131bfa00fc730848b1dce01c46d580f11c6206e400b809e814745ac77440a1821e06f40228b6b06ce1ea2042c0f921e901f6000808523423b9c042840b1f6a3b9422784bd1dd6024496d8eed0942091430d8d1301ee004c6fe803f00ce177c62c88e301461d4c7d58edf106220bc3c0878b00fa21fc05e80a11b5502f60098dfd1042339c160918b1cf5028e0428ee708164b6c776844f01ca000462c86cd0d9e3b64050859303f61ec2050c4931f1102162ef8ee71dc23ba404280a303ba3b842ef8ee7002637f47da8ee50122128c0c48e7b02f203ec03c8e311b5601a44cf81b10b2a126489a8b3b0f821f1c413880f20861354328868b0d9a29e477640859dd23b842ef8ee7010a0284055c1891a2502167748ee10bbe3b9c73d80850147344c050c06108d502167da87bd1dc23b9c77284a3012203ec2ef80131bfa000403481e100f236ac049899f0362126489a87c10f8e0bc4413880f1296410c26a84bf0d163bb2030d1f3217e26ba009cee900c23b9405080130aaa3ed2030cee70306344c05084a3010a3b84030850b21a9028600981831a26177c7718ee71a7e129407b80851dc213fc268861b10621e044228dab0926164c89d864a810b004c2ef91f3217e22aa038cd3f0a6a3ba2037c84501d645e202fc4c11295016640987a7088600540aa403d81f600f48bd4017a37a1e72009cee900e23ba400b808502de38c40f0806f0aae00040c18d1300be3b84021806702623b9c00991f315661df43bf87a70ffa028402c927d17ae35140868e6102a6023438c80a31dca123491c40a39016100c8218777085a10ac3b185fd09ba400c1a8931e81433b8477381231b55021677481831a2601bc02f8ee103623b9c0428cf31b55021600981b103920744730926d011a077c55f818301f600046898067008647cc678877d0f060f8c3e2821309921e54178832306963b62037cee900be3b8400b856102fe060c73d8d1301e6010c32786cd010a01fc3c3880f00de3b9a042cee900be3b840098ee680df028c4518eea80bf3ba400b806f02fe39ec0b78e310306344c079856100be3b8c7738d3f094a12b428f8eeb09e2039c2078411081a4c3c7728563238a0a2443d81ff1016176c41684c109a63bb483e88f280df3ba40c18d1300de3b9a038c17f1cf501be774851700be3b8c0378e7b095a172a037c17f1dd1017e03090d5002f005c7744029892e446482b40179dce142c770801309f215440c18d13008647cc3bf87fd15f210ac771840308d5004e22f81831a25004616788ce801b344c0338ed90116094c4718eed1d5621fc5a6400b81e24d5404f400382ea38c2000c0031b5603fc68981031db2002c77580111cf63b9c03880e9001a000476b400d80ce07942f084a7011e0bcc44c893f16ba1f143c0821506560212000c0031b5603fc689806702063b640058eeb002239ec0f28ee70bc2129c00086fb0dee1bf40748c5925aa0e747308edf011a1f5a001c00b1dd6004473d81e51dce1784253807101d2134441987c50426004c6fe80111cf6003406781b1036a000a009cee700163bac0088e7b0bc2129c03880e9008a06f43b0809e8023002c77580d3019e))))) (q (q (q (ReplayFast.packedGroup 6 0x148c051d227041e27fa041c01b0cfe007c05380a30b1a126c48381010206020c4b48d2a810719fc2c6849b092a017400f801b014e028c48381030dbe02ac31984bb035a186c129810101d2107c82b86cd0e8a02e429180831e320522041c083186e06fc6004083817631d463c8c6718ae2efc255829708ba020c69340bb8176315462e8bbb058611744ef40bb852a08e417a82810fa21fbc199804b185a2ef46358c6d041622d205ccc4d1772310462489651879029e33f858d08fe1604305827d04fe45dc33983d903561be40e3857f014e08ba00ec01d260a1272055c67f093623a448340a3835227045a9401f803e11fc2c6867f01463ec400d87450de23f9452c82b90bfe02ac9b18d2a81573c642c6867f003e11fc00d80a30e8a1bc47f282b91f6229642ff847724da11ec3788a59074e2fd405581a11a5502ae3788fe5004200cc0a486c30d9a1b6c87e861b0c6210cc49290571a560f8c724824d04ba28b2051c57b1f61007e33f858d0e8a19fc6ac86ef0432471400d83a10b1a19fc48381030202252200dc67f0b1a02ac00f8d1d0e8a014405182ef05d202b400d86de8147007c33f858d0e8a02ac05182dd1ab1028e02886f122ca19fc17583a5015a2f8c36f401f815619fc2c6857b08ee007c3a286f100a229641d383ab17ea02b4051401f815611ec23b857b013219fc019801f06be303c52c83ab17ea2fbc056899305dd02ae2c685831b5e3ec42c6867f050d028e33f82eb05de24941598c1881171a040d4858f27564a3c37880510be21f7466c86de80ff166c34184f480fb372c06640758afa3e0a038c2af078a0ea2037c5fd0a95018601d811a80b309e400040538cfe125201fd2f51f3a007c02990c7032500f605782ea8027163c275400d93da0984513400b845216dc58b83190eb9000e57591228003002c775800300023b840388d1300de3ba402c8fc10f0647cc773400b800601c403780130a7a14b40ca40039dce000c77280011dc201c4689845f23e601843be877f0bbe202c05c80e70eee256477540019dd201bc20580010a2e113c96d8245007a39ec0ba806f097a3bac0388d131dce03dc77684a10c36004c6fe803f00ce000c77280911c6207bc006800b1db21b3c17c875301de3b7c43f83a1231100360f780711a2603dc776806700063b940488ed726620bfc9af8797101a209c7ed85ad08e1002e776806f097a3bac71881ef00e2344c07b861b002637f401f8067007a39ec0018ee50122002c76f83050ea61b349c0886d0582232c6d5400b81ca0fc4429934b218a3592000c00d001601bc1298eed1dd201c46898ee701ee000c77284af002637f4033806f007a39ec0488001197e14d47758e3100b2043c0f7905b2542257c1ca82f105f23b7c76b8ed907e22fe41a1808119a500360058ee700de094c776840b00e2344c01e8e7b00063b9462c8245089e18d431584bd1dd63ba403a80ab0c86157486a817500ba38c46d581ef2542003418288d707e23b7a005c06f00fa00f473d8003002637f48ce931300fe36ac00581b1037221bc1568e6080ff004c989806f00ba435203ec07d0ab63ba2037c03d1cf601bc0ba8ee880df01bc038c03d014639ea037ce311dc6000c77280131bfa344c01f80711a7e01bc74140719a2638c477185170a3e3bac7748d3f007a39ec2f581f9002637f401f80031dca3b8c20284ab1dce03dc03f877d0f0e204c405880f200e21ec23784d30d0e158ca0b8eec80df206440e8fc10f0e02ec522403d80e236ac01e8ee118b210f201ec0711b5600f477385e100063b9403084d8807b3ba4775803d00de01c40458d3e816f228463987ea811744e46d5406f802637f4775808b1a2600fc079807f0f0e203c3be87b3007a3b8c77380711b5601bc71881e1017a07fc262406f9dd602dc0388dab00ba024c773806f156600f477180031dca12ac20280131bfa022c689803f01e601fc3be8813088a1c543c3880f00da02440008c59040602f40ef80cb03c6398476f812524ee2f8c1c18eed2186187401c82370ec6044c08a90eb09c502f604980031dca12ac2028813088a01b404880010f2a0bc44a584c11dda1a3c269408b811602de0018ee5007a3b8c255840500de3b8406080b7105e1dfc05e844500da08240488ee7129a03ec6ea8d130fa61b3430d82f10d1e3bb426080e70d91030677080031dca00f477184ab002637f42ef8ee701f601842688d13105e20cc3c587c519ce36ac4cf81b102f2126471840bd80de000c772803d1dc610142558815102e20c405b85df1dce03ec26840b7904e000c77280b708d902e64138777016f158c07385d280df00f477180031dca004c6fe85170a623a0c0378e30807b082429684bd089e00040098cbf0006316424b87bb00fa00f42c68fc527c500f624b84bd089e008c88c82a3016d000e0018e7b007a36ac038c0131bfa06f4005406f9f862daa001cee700e2000c03740158ac61212001cee90006129477480710156005477080a31a2647cc3be87a70f0203dc033800107d63bac2f5815102b23984178808d03ce41aa055c0131bfa043c00140a383123ba2038c0151dc23ba4038877d23e602aa038c517002a3b8477488130f4e1fb4771852d00b23baa037cfb51dc5005677480131bfa122c6d580151f6a3b8c773800b01e206f40dc8e7b1cc2) (q (ReplayFast.packedGroup 6 0x7e5378649003e1cf45378207159a250408686f313ea2aec58084271f9e11f441f80cd10d24ca4517920f025a0cf40d581f7045a21f20ccc5930462085a086c01f01d729bc97a8adc803f04c4101801f03f6405453780f3000209e44f5401f803e3e940fd89fd04f229bc80a810c803f007c0988fa525ea40541188199042e00fe2c483f907fa10a401f401f83f61cf437986f514de3e9497a90150e02082c0aa89ed04f2084c5598adb084e03ac00f80cd0cf208541f78984842b3bfc14485d281d72b6c9e280eb0d222364066421384164bd457081550e7a1bd47d282a706b216749e2863f144e0ecc90389bc823b4bd480a82231eee04741fe8107007d082e0aa85a509b607ec39e81310e0a29bc80a820b0b8a149c1db884710ba475c2f2420b8296064c1048b2b076e0da477487d907ed081e39e86f50262450a0fdc73d02621c1453792f5202a2a2454889e5150a2a3c21f820303f62a1a101c73d0dea450a0fdc42708c507ce393928f07ae4a2c6d681ff1b0a1d6a0f8cb931f5d07ae593894b0eb60c2c36f41e98c6245247f941e7853600420efc29b1d750766186880883af4dac69b41d1892245b20e6d30b019907262cb8624838f132c2ee41c3a44a13a2042c1e3010904fe2cc813e83431bcc0d041c18e1613ba0dfc03b1d6106e600587b4836b40ec58c41b384e630aa0d5c3190bf10686376866c833f181c2c24165807605920cec63d157106560aa8afd00a6067c08f80530006360c57d415580a6000c57d89f1032a2bfc55b819d15ee1c3c667815515e9059e096816700010676001864315f506560298ccf00062bec02989370c862bdc4f88ab703e62a3457a871702ab09440aa400380a6065406681ab15ee068434e8aff033a2a343898053023e065406681ab15ee06844398607000623046e582b701861a143a6874b076e0ea42ba81ad999e258a0d5caf50356014c08f8195019a21cc49b81ad0e360adc9a883c904be364c0e683a8835b186c00188c1023e0654066867d0d9a014c57f868d259e0edc15b91eb09020d7419a88a88357014c57e819d0235000e00181a180a62bf40ce819f82362bd20cec195019a014c909811e80071dd40018195019a2e440ce8af7032a0334303811f10e6372c0618685091a1b4c18d8982833b1b3457f8195019a014c08f89370c361a3424183b715ea1ba443a400395ea047c0ca80cd23662b2431f887310d2000c2138ab68007047c33e8053126e18649cb825b15ee30ec35988f90006123470d419580a606540ce8af5032a047c02989370d0634844468afe833b087457e419595ea014c08d8afd032a0674380939b023d067656c8ac908fa2ada0cac0530236333c57e415787a6331a0a9d4031d3204966af80cc824720ec42681d880a7047c5518123024a2bd40298af71546047c72e8737114e21945968eef019904be4498e98824b2bfc551812515f6047c09780cd1cba01fc57a412f825e1a140928afb1546047c72e81d715ea27c412d832b099d04be0298af71b96047a092c11f00a62bdc10080cd156e049457e812f15921b8c57a412580a6190c57b4053824a2bf4029813b15e9014e08f815715f61a0430d812500a62bf43bd88a710f22bfc5518195019a054c7c38685023e24dc1ab82b7172e485c57a86f90dda1bcc874825b05da39740d380af1665065630186910cb63e1c15291fa82af186c092805315fa1dec4528f85114e21e457f8db502a60d5c99c80cc82ab2b24213856715b1054e08f8151876e331a092caa31cba185408f4053956e014c0928afb0e36054456c8af506da0944564415195ea014c0928afb023e09442e68ac9084e2b9c26e8937026a3f54066413590061a8c68f8bef1769014e57e87090e66229c432812515f6047c34089371b4e4bcc2cd80b515ea014417785fb0276096c029412f9546047c1b28e5c80a71c9c30b930b083e03341278bb500a60f7c23c8bee824b2adc551811f15ea0494066812f268a3404564412f824a033408f886310b24cdc23380811cb9049608f81bb04b6497443488ad203a048e57e86151cb9047e08f81350c9104865bf8d0a823f04d457b812102462bf4515867915ea2adc4f885fb132e218c42b8151023e19d433783130d0a04bc09285ed15b1047e0918afd15ea489c55b86f3023e3a820a8cea1026a048c57e923d04d2489c55b8af70732333c75d843f15b104d6750812315fa1c7457a9227156e047e6678ce3023d04be38a8e12824b2a3430d8a2b13e2489c1348291168203ac13c84591d59048e6ba8af51d42089c08d4121803235d208fcad915262b2208bc8dd1439045619383291409044e707873b1c45044613c810d800203ce3ec8314801716dc0798b0f04ce002c6d681a48017002c08682671de1002e08880f30e464c241e0800b12e10446536817f14fd03ce0798a7e821b16242db80f78abe17ba079c0f301ee043407993090d5e009a07bcb590b6e162407b8b16821b03cc5ac85b70b121d7407bc6f51f6215fa079c5b70b1217bc2af864481e31a241df40ef803635ba075c2a124b24e5a065c51f105503061ab829c817b24a436f40bb9e2e3b0c14d8d3c814f0f1c1fd401b803609a400e401f9c66318c311401d8b1a19fc00f80a7003a11ec7d887ab1a5d02e684289e481074434584401d810619fc2c6801c8157) (ReplayFast.packedGroup 6 0x27bc1928a30800b1d1c0f88681000a0cf497f89170d5e1ac40e88219045a24d20e8c91507a247c2002c74703e21c6c8b2821f000a1a8c12782051fe5001630a89bf000a1d1c0f8870103a21d1c0f882510e8e07c40dc861522ca087c48a8d5b032a1d1c108842703fa083c55041fd9d161cec74e40058e8e07c430a9165043e07f448a80e30422088412889bf044e00142138d5a844f1a0430a825111ca0de2110c74703e218548b2821f03fa24540678643042222dc78c886f119a468433089be83fb07f40ff8d46843f1d1c0f881b90c2a1a04108871b0e02190c10b80d310063a4c9e8942f097a334c49a822122ea087c1d082d90df63c6424b8385234219844e989d106da2752110c74703e2084410b868101a606e430a8cd31d2612f49e888030442125c8d0874703e218541088f1910de23340d7866113a6274423e89d684431c0489c8d530c4e1cec2ac42178372185410b82190d021c6c06881ea84332fbc4a585a9015a05cc02a85ae842f2fbc3408c5b123e2ed478c82ef0476392c1bc41b98e3623ac32e85790372023c98689151696252a109c2790e7600020f8c1f10e020ec431e89be83e32bbc0f88af30e3608445638aa1125e106c0ca41f195de2bcc38d8ce323c62bcc38d8ce31542084c0ca84fd03e1084e579871b19c62a844f7832b04221c0426583b10daa26fc4478599257248cc432841f084908460738af2818f0f240638b2d090507c61d889be83ab19ac24b409d811207840878b6b20b21ea482d878b0f86027418f8210819707842f080ca83571c6c3264139879e04e44a540c78792097c15b8cbb173e02a41d481ff0d71024615b86b4811f1a0405681f0811b166c33d93351706014418840898356362c0478089109a024404683e3035607540298213200a004c49580c7126107566c480908113023c42681d5012202246d74091927606ac0668e7d23c9023e04683af121902360d587371236229c43c808f042e006c4538879109a06ac046809104324794030898b23a23c644be4219811a02444c491d11e3225e210bc1ab134a01844d541d5811a02440ea408f9236023c0d5811b1275075649391d11261023e48d88a7011e21e48f2803b128d023e45388790076268404791fd1702269a047c1ab0122023c78e41ab8356246c10981d512a908565d492f283ab07545f5419f833e030a0d5c1ab033225520eac2d5249106ae0d581d512aa24c4001855d199e0854427883d1256248449384df173a24ea10ac08d012247447be897683ab06ac4cc898701122c8c4ce81d5199e26020eac003011a02442b7884f107a15744b78ac91c02263a0d5c95505aa16d2063d41f018e3df20a3c6590c9d031e0cd8467139102c6160813b028e089c05880c72399051e06380b12375031e0a380c70766018480988a710ca0b0410a4147818e046c1608226818f085c0d59005016206ac01282c10032031c4b188b9076e051c1d383570275051e16081ab032a02c401280192402031e27384f30352031c0a38bfe835706ac09d80b107660b040ea89cd2026229c432803b042b148c0e641d582760b0411381ab82760ebc058819507660b044db8aaf153a05f68098cf904560d5c1c740b1843208541608cf9075e2474160813b07ae4a2c94782bd034e0a1405881d527c902c62cd867b02fa127c05881aa8433085410bc2c11a55085639b872f023608540da89ad0d0a229c456886510f21dd4a0886d3042e454c10c90e913e9086608d89ad0d0a1cbc10a81b5115a1dd416686d2842f03348be81cc842b046c4d68685062e03342fe873711aa229c43c8e6a84270ec446d420b97c20ba2103c7250ada0f242e385d10b9e4e443ff8b51188e08b44b44203a15e0bba0fdcef103f303646b141f79afe00e20e3ca5d022200e2016c02d06ae071c40d844b0e5a13943818fb71162264c60e8510838f426440d84bd0e064e14228402d8aa2058c27286830eca450c218802c838b0cf4327402d8fb60d5c39684e50a16151c0e2840b12a61394381802d0a3106ae04c82b082cf49c453b402d806600b401a88b310dd0476198801880bf07e402f4111849609246618fcc821b3fd43ec82e881e70acc1d240038732000a075c43300ba05ca01fc4ed1f05007e91d8268801b003456d4003a02a4bd4537801f0006044454440038006007c39e86f30dee29bc7d280f313fa00fc08e815501d63432079c10d0006007c39e86f30dee29bc7d292f5202a00fc08e81550b4a03ac13480f302ce06ac13c8d7883573bfc757927319b616ea0b3ca8f157209e421f8ef524e63bfa075c5a5067a1a048b280eb019a18846828ab8821b000c00f8a6f1f4a40545618a99161210fc13c8b4102ce28da001c1f7003e3e9497a901503562a2454c868d150a27940e38003021a3b2430088bf118203344238775272a50445438d89143d043697a901515123e9454c859d0b4a04340014111822227b20fbc01f14de40540fb8a94835706ac00f8a6f202a07de08889f8835729bc8a2417188a6115401b829281d703543fc8b97226647aa00fc0eb003e29bc0b88acc81d705540758fa514de2c442d2801f159a1cf43828597157648e47dd8b911ff203346e08b0c803f29bc97a8add003e29bc7d28b11007e49840aa403fa02a4bd4118810d0cc6085c7d292f5202a00fa086c2310be9))) (q (ReplayFast.packedGroup 6 0x4b5c12083ed06920cec01b8a5482a7040c054801d0dda1bac380870308ba028c9dd8641194a090402e83090ac2089421990a1006e320c1f6834914a9028e00e87410e7e027e7da91dd0929026e04d82d3189d026e160809f0136028c1698c4281471c04381801d0ac20c1c3a092d7030a17cc0ed87010c9e1b6c325801d0e821bb437586f10e061cfc3d8849f093619044378ce906e60e9a04fc741003a1cfc04d80a30f62027c05491a302a6117463782cb1899054e5de82cb1771028e04d87410e7e127a04fcc49059631aa00ec01d02c6028c00e809f01821bac378838d07da4752051c01d02c6007404f80a302820e4c5e041418e821c048d1864f22722492051c6f1013e00740a0870100ee028c1c9818f18860714840414187e60fc490f40a3818218e4106859d003a027c31989ad0de21c040e28a35010639bc90c401da48a027c060861b0a2e1bb4380805106720d0413491db08321b6c05183ed07e64adc0a09073089a252c0b08155146a046c0418701146a09a480988a7115e007441d884d10be054a0aacc29189a30246228c53187a12a469441538e821c0c9138acb15d2400c97e92310b7232d20a0c09f07da1bc47fa83a48147030405486db23b61bb43758c8d190e3224051864119061f9c22e8bc08147027c028826918860d0420c8083018211342968c8b0e921dac63f409f813e028c02892448147028c380839b04d2310c51a89ff017201bc3aa8083077231fa04fc09f01473304484409f8de2027c185830911a5027e1b08517248a014452890a104d23fdc1a18a57192603a40b192b702822ebc5dc8bb71766011c05181e1268e027a0a0d24500a23fdc52b8a5119264adc0b1815321420d843a08141187206145b78d2a828309a4850851702822f6c6048bdf189e1ea40c2878b19ce2fc20a0c6ef01523fdc95b8a5714a21bac38180a30a46301c0a08185195a151c22f90d51935054e05482690e0630bc6438bc11886117c22e80a31902320c291840b06750496084823481cf039c054410d990e039e22e8c8281831c0432540af8306062489c87c8815302a40578199033902a6057815501ce2b0c0a9810d018204940578923156a16840d58bd90362190c3038b97056e02a46639111157e1a141db853a836306ac0868bd9015e190c0668153157201fc55f41ab824a02bc10e8a9a82a703040928ab901ce09a42dd82148183054c0d88d69018204920a9c1ab015e1c044ad89b8824b02bc0928ccf156606cc0ca8ab103e62ad40a9859b036e26e20f9c0af035616d20a9c1ab227602ba092ca9b193e27a454283e3021a06ac0579427157204943218abe824b054c4608775193a0494808410d957627a40ce80af043a2a140f980030c3606ac0868212842b02bc39085ed072e2cfc2e987b91d8107ce51180af03561c041d98f93137106760578701033a35a20d5c0af0e021a0c0ce897481830874057cac1035602bc33c903a815f2b041118737114a3e14453886503e6327c3a382150356009415b8ab9015e331c05483b704d618bc99740af81822b02054c0a9015e331c1ab83d3242e1fe40d38b3083e72b040d581f3284d088e0d581f31581085656081ab1ad207ce0308ab8835703345608c9f035625d455c89e11ad249a41528737114e21e41b88d83157d06ae5608ab90e6e229c43c8865100a0332046c2b7011902462a180910c95030609d8ab880df016c06081ab0e6e229c43c811900dd030602d81190e5e03040fd406f9aaa01bc6b140c1885e34aa047c35d148d016e02d903a811706ac3978b2d0c8d016e02d81ab042a023a02dd03b138e40ec060811900b6022c1eb81f3204e08f2060c11919f2016e02d903a811f04ec08c90a880b7023c060822d07ba30cc11188eb0b2a194c290916500a208a44a5805b015216ba060c72f018206aa116c08f0232271c428408f8232023c69540c199ba2514325408f845a10bc047822d0016088c1eb87ff0eb6379c31980c0811f459411683dd044623ac5bd8c330016023c4a5422d81b204646b142238e461c6c32541ab8232069209cd37d00bf30841e491af272208b402f81390c95017e1e49391045a088c11891af04ca017c37b89511f921f540d78033057e097c0d5405f87924e449a8875b0ffe017a132cb291842192a12fcb271c4903ae72580ea8233046481d83c9204d07f60f781fc84bb0634164425593621b7a05bc0b713cd094600d80ef1f623c2c23a8a5926361fa210bc33f2409035e1898e210d750326401870101ae085a05bcd6b150502160f182f7010a1f140644089811202da0e7c089039d093e0448406839702240e5424d81120b82117c08918e508ae044904a80cb0224032422781122dca110c0891225087e044876e843302243b6421181124b62107c0891b1907f6044905883e302243b140c98112032208bc0892065031626087570189045608b8115149e0cac4f141eb8b821122086c97f021907468e3864a8367157400141218b4216b459240058e8e07c400282690c86144c002812118424ef2090c1d10e8e07c4610800514ae294c52882110e3606cc0fe86dd03d6041c09041fd8e361b7439d81eb020e33aa0d9c1d1000a30845288747042207c45a288b708a200dc011865703fa1cec7cf8eaf036634420fecfa50a5a2af20e8cc21000a2a8451482690a26) (q (ReplayFast.packedGroup 6 0x459404680cc817f2ba404f8061002202f4703809f15d21cdc453887910ca04645798707000a1f948af8ba2817b0044703809f15d2001405e859b24862bba05ec737114e219428981cc81471a140e8409f8022001431e8ba0813700444c64079884e02a2033c0111f1500165748d7b1a0226fc0338af107622a8403c800501522bbc0018ac70abe06540d6938a80f326fc0338af11af602a41d88aa100f206cc563406780ce036203cc93301aa033423e8ccf15ad019e4df8d7b0e6e229c43c872f07622ba4550811900c249a457980cd054a350c1b886851c4a06d2032c60f00660af41ae808f017e330a027c36103f1007603f802a80234914008801d0e7e1b7a008c04f00220074380818d18fa192c89c92230c3618cc5f48c4f04c63182027c7410e7e013c64182530c6248f424a404f990e02a402784591901013e00887410e061cfc02b8433081a44e424d401180222f3404d8bc70152013c5e284591795013e0088bcd009e23f45d9404f81821c0c0088065009e487400e9245013e18cc48b40658c361c0c00e8bbf00f2491439f805d09161b7c5e584331792130435686330146128c11d8bbb177201940ee81e1123e2eda027c703002248745d7801d177e4914366873f17720bbc47f82f505e60be45dd8bbd17a21a84361401180f20074381804f097a019c04d8c7d1936477420585d717d2392c07d8011189d026e03c9245003a1cfc296825480cf013c054845f00f2491400e873f0dbe1adc656404f8152013c033845f26ed019e07e80a8809f0434652801d18ee03d4381873f0e820aa403c92450e021b7c65180670ac2145c2988c15009e126c650805d094610cc01b910518ba0a642048221191e07845f181011869013e3818ca3248a007439f86df18ee02a403c840d0916039c2788e4b17ca062c5fe809b186a042c0274067a48a007439f86df18ee1c0c3a082a9015201e42f58c3500ce3284206848b09e2392c0858be517fa026c027cbe3037a0a6c027406780f217ac61a85df1946491400e873f0dbe31dc07a870310de1d0415480670d9a119c2518fab0f2220c4417882d07fe416c413822f08da11bc64785630ca22f8c3ab8205017a03740d785170a6230943ce8c14821b1c0c39f8741055202a403c9245003a1174656810d0bd6245c08b8791195600dc1ff84ab0476313461b801d18f642ec0338079248a1b3414d80db01121df43c28c9110161fc45f1831908de012c2d48651057e31ba08bcc37003a31ec03c8703081a122c2788e4b17ce042c6008c4d17c606f41878c90821b1c0c054845d195a01e400e87010ac214c463d8c17021a32ac206848b1c962f9c0f38c4c821b02a422e801d18f6491439f86df0a2e12ac0608633021a317c0ee8220821b01e426092450d52006c2ec40fb8c72027a03cc137003a491439f86df01f6045c0a0810d195a14d40bd8078821b02a400e92450e7e1b7c07d811702821bac377845f0296094c2a0817b0219052e64d853501f9050660b820d0152094c22f8c12826f03ec5d988fd1799045e07d9245003a1cfc36f87410e021c0c4d8811717662f346588560822f02a43a087010e06221c2b085f302ea305c22e8c1481fb325c64c845d178903ee0a59245003a1cfc36f870101f60834318864a81f7491400e873f0dbe03ec88380fd022e1c04571411795b6052c342806f022e3e1c57241178dd61bc41db8391027503f600e92450e7e1b7c07d823b25b609a4160910701fa32bc5e78051194d03f603481ef0a3e4914366801d194631dc5e38c5d0146129c17a8299022d03ee922801d0e7e1b7c342870101f603f404f863325da131c1748141146a01bc04181370a3e31dc14d8bc68283314428f8c4881fb052c380864b003a1cfc36f86850d421aa431980a913e61c0438180fd141211f450c40fd8dd61bc438189e107220edc7c38a0b0382286a07dd245003a1cfc36f87010e06030435086a90c6602a404f8a0f142a281c5088a17084e424a051c01d217603f45df409f813e028c5dc82991879028e14d8ade813f00745df8c41052e315a04dd2a9189901e608680a880a31174054404f803a31dc6478c3520aa2f9200ec01d0e021b6c327401d8e02192c03c80a9003a1bb437587010c9e0144134809b0c8210d47da814117a22f2c5dc8bbb179212bc51a806b060608e40378083179a2f04383817b031606144118bb3176e2ec4201804f021e03ec0f0822a81371c0432780510d9a18e40a0826900f200743a087010e062f445e58bb9178e12cc51a806d00de2f340418bc10ac205ec0c585df176617cc5db859d01f607840aa88b880f3007403c87410e021cfc3278051013e1ec203cc09b003a1c0438180791946329432785610d9a014436d85df04d232a46248153095201044104079815200743a087010e061cfc22e845b195a3264327856100a2177c134809f02a6313424d8a35081a321c03784f10316020c6008c370b9201e204dc2c104d20504160809b02a61c0432786db0d9a192c00e86ed0dd61c0c5d78bcb17722f4451a84a900de020c5e080a30c822f1c184806d21424b5c5e683ed176e15845e180fb0b92177c0aac305043d054e054801d0e821cfc04f8be708ba1ec45f2409f8e02193c36d864b003a1d0439f8153190e027c08180a90dda1bac3818ca30c82116c1848c992142) (ReplayFast.packedGroup 6 0xb4220813a8077059401d81b5014e02340be403b8c9619f415b86cd02ca018c0be80c70232028c01d813b0e2636bc00286070186119c02f88bd0e961684033819480c7059433e82b701221b3433e80b300c601c4233819f139102ce0a8888f0cfa0adc051901101cd018e0b28daf000a2134038811920ba018c0ab405f80be0464038cb2d0c95017e42681651b5e001482e815700be018e802811b23a23a940cd81950b2a28f202fc84d02ca36bc00282b702fa019c0ca856b0336485c1d480710df60f1c3fc927f1295006e04f801b1a56006c04d8d7707924d8c09c805f12d21b6c36e80750eb61d7c2b986f703fe23d4463401b80361de404d813517d9006e00d87270e36029c0fd401ba2ca052c34081110136006c78c81bb0eb61d641ed80ad02561b7c03180b307920322059c3db0f5a17549e880b307560b6424b886f02a603540d840b3873a075417680b306dd06ee8b2814b0d02044436d806306c605cc10b8491016612340dd87ad06dd0756248921d05d906fe746873b1d4506ee0dd8a59164d06ee3ac875d07b62c9a0d7cd6713fd04ae0d78f8302563fa407d4111a04e0f2408886430159044632181be81d70d7c15a40ad82aa02b2031d1650036264c11d811101de00e40598063092d018634082170376018411940ad82fa029e0538f19067a03ac011879f0922052a053d2ff067a1a040ea80ad0dbe192c35686ab014e252a0eac68100ea163419e82eb100e08ec36f849703aa28fa053c21b014d00460088b06839b004447d41bf802248ba0bec0111de10596008895682af0044571415180222ab209dc011152d046e0088ad28233004458e40f98022272a073c01113f5037e00881a5160d03060fa825c8163139c002408581f20212009c01314f60cac5244013864a0c9c5b44011802603040088a2c8027004400980c1207600446c18d62812f3c64327406f9b220332030c68322ce080415b815701ce183466584790d4a130a029c683056e0194454402b9162025a008c13b00c2037c08c802b002201bc0298db902a202c208cc09b2075037e0aa802a80c30184008c737115a00ac34180cd00221e8481d4011a07601bc06f813b0e6e229c43281cd04b621e4066802b0bfa4d0c20f82570036014c39b800506ae00446dc83bb1ab6165c88c40df80ce00aa058c737114a3e147c3901b1cda1a1406f402b81620334030802a816300ac39b88a710ca0464985808302fa19fc08d819d0161046e0df802b02361cdc45388a51f0a21e41ab9339034a059451741bf803605f6015811b072600ac08d872f0c8e1cac0df41478afe0012015cd2b0056051c69585950e5e07e20a3c14700de477c69593e5027605f475041479a561cbc0a340df81be00120c6c18d04d234220c6c18d04d23ada105cea71ee507e60b1864e834f25c4002419f834e0adc0cf80c30ce600f43038fde83e7037400241eb899603c20f3c50709e1071e316863701f5053e51b89fd15322abc0a78b1081ef3ce479985651cc5002e2af800b000603da0dccb8d1a5503de1628d2a804f000c695400b81ee22c4005855f01ee08ec0dc8ff3097e17d438d80270eb906e62de91488017157c0dc81dd01ee018c59e80f7001609b41258993047608940e341dd8c4e02a20dcc55f1f4a061c59e40f78abe03dc0dc8109167906e607b81d90016157c00181b9069503de38d81dd05ce31942a981e701ee002c2e181ea83cf0774632855f1d0e26540eec5930abe154c005871b0bde170c2e081dd01a211245c1800b0e3617bc2e185c10ffe077648f85f68023004412841d18022082a0e2c0111aa5070e0088536838300442b841b180220daa0d6c01106f506ae00882aa835300447de41a5802218f20cec0111f11062e0088fa6830b00441c4417b80221dc20b1c01124850586008862882ab004497941538022451a0a5c0112755050e00888c482830044811413780224d9a08bc01123210436008841681fb004486140fb80221bfa07ac0110545039e33e9167198e0adc0ab8be31ab90376008938681ab008401186108117166c03ac0110e89016e2c68004809f01d41d5401380b603540098b1f009e022c8028b4e8117016c0098b1f0e1a02a40458b5f0e6a229442188a7109a013c06a81a5028603740e1800481bb167c26f8f7d20321fec2338b6110022d8a045c05b2152035402d8013163e13f40274013951e016c02780d5200a0ebc06e805b009e004c06a80a90286013c34d808b038629cc5328a771ff6001206ec01100b6013c0d286c12151004e02d90a900b6358c54780d5200a09dc02d81a500260ee458440138e6622947c28adb00262c2400285ad2015035602d872f00de069456581fb2152004c06a80050246229a06cc013000903568098374818300448af903a817b06a4002405ba076016c04fc01122bd016e08d805b00ce28b202dc01102322c2480988a51f0a065402d833d0d023524800800480b704645849013114a3e14516819502322c2402d801900220cf43408d4912b6001202dc0110b36490a002c09f00b600141f280bc817f156405440bd80220a8c002409f954200448f092f30009016e00280bd15e6016c04f40bd817a2ba405f809f0e6e229c43c88650e0e1f9400240bf818202fc5a38011000a030404f864f017e19e432f8a29016229aa060c0050c9e)))) (q (q (ReplayFast.packedGroup 6 0xc553419d80062aaa0cdc00313cd06660018aa482db000c557416580062db20adc00316d104d60018a828267000c1a241238e76004208ec73d0021044e0018a208207000c5b840fd872e0042078c1130021036e2ae8010816b04cc08e406b8006491a026c0fd1379010e00189f6803f03c44dd400d801a01ac79f400d800600447a685571f6a007c000800d0aba013407280d3094212f48318f4f1a6e238c79a8043016a0934789908d092d02d67a681ef03ca02d2035c011001a013406990631e9a157421a921d02c90136008801f000201ac0068f4d0aae157490e823b04d23cd422782c11e7e02fc2008179030644e40c480551c82383c6de8e8f04da043c0268b8b046e04d205ace4102ea3a3a00fc011001a3d342ae801f010707d431c921d017d007e00f82470c91011e28f81fc801b011c006804b80064ef2006c01100063af4023804b1a6e3d342af92270aae075c006829b00023c4c18483450686006c1ea816d0105012e00880031e9a157c0c1913903123a3c27080aa808f3af47a682c1008e3c4c0258dbd016a34dc0bc8183031239047078e8f03c20fa423440b58536233a025c2c1227234dc06d877d209a012c324861b016a018c00040b58d0618e40e281648097004469b80db0f0a1fc414d82710d9a190c025832f1e0a0bd49768000808f000c0238dbd2272040c09181d700020c2405a834a8247000c00891391e9a157c2ab80b51846076407b830b061a242c4fe40b5802202d47a6855f0aae006c321926d005a016c24680bf05761154229812301c600d4820404780220b0475e8f4d0aae011c0cc8643067e0cdc0ad8179030606248d18f9d1c82383c7478f350042008c0878b8b051a114c3c480011e7e1004108415b80223d342ab855d1a6e233c0eb8001051a00dc90d815a833300441608f4d0aba066469b88cf03ae00043248639061205940ab8041031506660018f4d02f2060c0c488e71fde39047078e8f0616352c8df4191a5de00420b6c5a51e9d05462ab801082770144767412d800636e2079cbff01e504560018269010604541a28eb68257000c69540fd80060ec454f40f18006355a057c0c319e902b603c87f2803b1c3c3888adc800f1c440a840038022000c0cc80f480070044001800700de2c14610801c80df190c008401d800628b4001819115b62c240958195018e18ec07883bf076e01ba003c011003a02bc001819115b62c0458480070259007600880af015a000c0c88adb160a2c240cc8011032a0e6400e40af98420042056c0031459001e06385dc8007001c33f8075002206640ca8399015a01e4003801b0322016c15d800301fa3ce2001c011015a000c03c805b212a20e4425883f10d2001c00d819103320aec0ca83990c8605b490e8487092209144038b750b3e425c0cd80df1d8202bc29140ad8022001c056812d83320652056c01102da006c56a8191158a0e648b0801da41e04b410483b724ad001e008839903320654003801d002205b40c88ac5018e308456a85a50c76306c09d401d818e01e4915885b0b45001e0088199032a05b40c88ae115a2136c03c84fb1faa20fc41c80cd10d23e1432489f9265228cc439801d00b62c6c44080ad000d05462d281508323333c008417d99a20144706411180f20444915881e82db06cc008415d803619220adc453017d0566148828f01c200cc0b44157a4360a2a0a2cadd164a2e645cd83bd141904f6590832b1671009e0138010824b082c76a85651cbd03f62cf85a115c902c607b8158812302c404840f781c2405a008c01102ad02b62338e970159025e07b80d513b9010634185ed0c860e5c5c3921d10de1c842cd805b090e12446328569043a242446b85e9119a186c1b091c306ae025c11f80fd024a410405987c9024627740e38051000236ec0208eba81bf048c4ee80511e8639942b28f3c812f025c395821d01be07cc1e18e4906ae0e4c11f838b02ba410204bc393043a0f0c93480df1c924bb41e5838702ba41040f9402b812e153c70f81c909ca153c324802b02da1ca2015c54f000605f4324802b027a0514272871f089606442a2819d02b6050c970419d8a9e000c0be86490056112c09e814503ed06462a7816d82da4bd20bec54f000613940dc41659e6a34dc06e8f3e82af037c0e6415181863fc209dc0c7112d04e61d583a9040a0d32091c1231e8d00a601481dc8193032409ac1f10f1104ae095819900ce0732095c09b058a193a091cf4f0aca399a08dc5b3032102460488146823302c4048850e81531184054411188ca02a2086c437015103e621d80a881cf116405440dd88b602a206ac45f015101ee03d80a88193108405440c7899602a2061c43f015102ce2b184f6800b161c00240ad88fe0012053c5770009028e2c780048123162c002408d89da0012040c10d038501c620781e680c70a54906405f80162faa020c041050500ee00d83cc805b0b8c0e2401d838230ea008c0dd000a00740088155040e05f200ecd010236019c0ca8157036e03e4091885b1eea0824040926508ce04c47794011802202b40da401181ba001408c868300760334008819d03290046016811b09ba168400885fd003a04ec389940110c222f4152884d1136461497e401d80221a24328801d06ae05f41e18e492432066c1aa8156805b02a426581eb02ae) (q (ReplayFast.packedGroup 6 0x8c0738730802b245c001c20100063d4c1ea80f7002a06cc7aa87cd13f2009c7838029020600fc7a4802f0caa2eb2014c20100063d4c1ea80f7036600547aa87cd13f200a401f804506a5009e9768026808b00bc9768a3911ee0154696403f84020f5425c80b1110500be33b86f3023900a610080031ea60f5407b81b3002a3d543e682bb02b61a440b2821303d60adc05e81388007000c56e8201032a169458840279472418c47b4003804e00a40008201040a3c5408e81c1005e27f413c8002805f04740e08027040214241028f15005e00fc024804500e901260db81210b420ee40a24045836e142405180a4807f16940ca402f8b3a08043a1867d0cca047408a82330dea16b40a3402984420fba013c0270c3e047437b81c10dc1009e2ce8221040205c422a822d043a1f3449c89f900b22ce200bc0c31e81005607b9240801f005400782451e81005679b80d51a71003e0288d38801300dc06880d301d201cc007810701fe002400d806f08a200a40fd8291002e06040bb8027069e005404880630141009e0078021001201bc08380170302006c01481fb006e03fc03980cf006600bc08c85b12082230c33f86df01ae0eb200bc00900de003c08380d100520a4400d80ff023a1bdc37980170b2e230c33f86df01ae09640a58268802f01cc01980cf005207640b48017032500260148073004e3aa401f800f0012005c01380f100d2011401080cf00e6012411b8085037a3d7c4808e511a2e3c3412483a11da639c486e842280d3003c01380ff1b99009e067800f0092009c01fc0cf00e600cc01b8021005e2ffc03580d308a2113c3738081035207d404681fb01e600fa024c03302d206ec0bb811c802f00cc0678073001e00dc010802f17fe01ac0a4801703f60192013c027010e00cc0678073001e00dc010802f17fe01ac07f810701d208dc045801503f6005c04e80e71c9a372470e80690092043c67380c90a3502767238dc51ec23c7c03481e1094a385c0878045037a032c04e8f670a2e0434062822b05f23da2045c00f006e00241a740878012003c03980371d46039c1a78e9c804f00cc01083b7019e01cc01b802f17fe01ac03280f3004d01ae00585f7216201aa032c037005e008405a406380c6375c6c78e4d010e38f2031c06900c63b747018db300ca3bd2031c36900c6372471f8e1c80c70da418081e301ce129404581cb044e073c90e9039018637ec0318e0a814300447448ded1c523a0425282f703da043c1b48218812301cc754800f01fe3734042c0f1004201cc0de80911eda240407c806d010902460508e5081173d9470b8f611e3e3a746e2808780da019625281bd010900567ae8f5f01ce3d62004c00f0012005408c401783020802004c0d3001e01cc2cb85f7019e00ac2f480ff020e01dc04380090d06122400b914303b61bd451d811d04d201940d7896c80cb09a42918125031a27640fb89b2802f003c00ac181002d002600780090302003c07f80730b62041c101812a8013034c01b800f0b2e03fc24d801500e600242d880648013021c2838201004200bc01980d3006e003c2cb80ff0936005459880d117fe0af408281610011021e00785970a1a145437a81810239003e043867b2332003a043c00f0056034c01b8073019e00cc010808b010e006c59e869b01de176c048904117f50416019802f00422cc415e8670801f034c01b800f08a2486c0ee408b810e006c01481fa810f003c324403f806e00840178bff019e0344019806b0436410415e801880530704082400f801e07fc045802f0066008430481b900e600dc5ff8bfb01f61d0c06980cf1966042c043848f007e124c22780288117003c341808b028607ea082c0fd0239003e007808b81fa01c60378016801f01cc082803701a601c42278539032e00ac0198021001e022c0a44071820a01cc06781dd243601c401585970235050e00580f50255042611a80510021041601b8021005e00cc30481b917fe03ea080c9f9018e27c2039c0d3006e01cc228844f00560414080921b005e00cc01084970cf600540468bff02f50416069803700e611440808109020a18e4101826911de012a039c10503ba486c0398f190c9101ce08281dd020200dc019802f004206e490d814300e201ca0dfcd6d033504f633f86488007000c09e4011837e004211cc003184d08d63b980108083010400840618006018209cc003027106be00181ae8157000c055400b801600420a7c003029d004e0018012814b000c05240b7800602da119c0030fc107a60f48010801f000c007423180061d5202fc05f002101ce008800300e508be00189da845b000c46b422980062422112c0031ac5088e32b801084431f3c008421f800635820b5c00302d508760018d648437000c4ae4217800642a210ac00319a5084e00193ae8423000c62d420d94620042105c00311cd082698b8010840f000c7f7420580063f7a100cfa5002107fe0018f08804b000c01241fd800629420fdc0030e9d07e6001891083ef000c50141f59fe600420f9c2e5002107c60018f3083df000c6aa41eb8006370a0f3c0030a39076697a801083af3ffc00841d58006222a0e6c003123907262af801083871ce400841c18e4200420ddc71f002106e638e8010836f000c54f41b580062a720d9c003069506c600183e0833f) (ReplayFast.packedGroup 6 0x344400c8017000244e401280c31cf238bc6d480ed041d00966fb8e751c5a369408780ed03c2086200ac679002a045c36f81fd08a1008e011868d033a1a440668685004306640e683610c361d1c0cd80b7004a0084089402586c2186c160829f1682098413480c301ba06dc008802b1d5e3b2c90d828e80471a44346868506c21d1c06680a50046009433e80a5129e2e7c15b8b9701d61bec598816b061600f2012d1650041008e04f8212804319e45cf8b97056e007410e86f90df61bcc16b81d0803b10e45cf8b97056e08c437d9324800305dc00040198302000200bc187000100560e180008023048c0004009801e0014037801103aa0854108812b0316002402d801f09ba08940f780791fa90046033812a800b3404002400d801a04aa007c155001b069410b400993060adc683891e800f03f40004005800a30c40954005823e04ac2ef80db00be001400c8025011e0ed2002c001012a177c06d8cfb00be1be407e801903460014032813e800b06c41d083192529000e000812303b900060018001000a008490d80070486000400291050702075a003c0030042486c0008005000e075c8828386800f00141eb80008007001400083d70006054400080050382075c4d88007017e05e4104814d0282088a003c00103ae001431982428003000c0e480f5037e003c001800902a2036c07a806f000205d40bf821503aa33dc00680070c6618e4041817d017630fc08784b5002a348c69d8d3304e20be40234001801e0024037801719fa000431c801100a2003200bc023002e003c001800901b603d4037800d003a18c469e802910fe348c90e86cf1a622b4403c822e80530014001800f02a201bc0e0822d06ae061200ec0050382008c00b835b001e000c004815101b603d4037801d017e063c668921d02be21fc1168133005a176c0194017801e0014001800902a2036c07a81c10c72020c05f8d0b10de02ac46686830082063c668837f002e071c0d682bb014d008e00780030012036c07a806f000218e401188e5099a02fa011c009001e01bc0008639031e008c01440018006054406d8001052e00bc006805101aa00c422791c304763ae2018c00301b602fc90e8eba805f000414c822d10fe487478780d50019008e001800f01b601bc31c8023045a0034041801580a20052011c00f000a000c004837f0c72057c0a885db002f000c06d80050382008a004c009000605e400780050c664312004c00301b60024018809301320d3c24b40098006003c006817900de00140178035002e002201ac20704160c2c104402f800a0704001823b0181002689c892d001e01bc4fc800d000606240c18179001200141b08eb31c0a3a146db8e370ed246fa004c00f00de27e489c80030312060c0bc802f02e60022017c00506c237d47158ec31ce6043c0f084a905f20862007c00302a2003a011c0bf02a60174019400f800a0704007802f000a057c01180bf006a00dc15d84b90c9204f402d803b093600b40fe4037800600bc0b7800d000a008c0be80bf02ea036c0e0813d0066122c2488357035900d60028023000602fc017815f0bb605bc006817d02ea04f40e28033801a042401980511a762b3c9048cbc80673d0c6dd85e1241100be00280030046036c0e0835703560e341c580bf24362802011c00301b600140e081790312060c0d08357047e07cc1c6838b0ece49ec9768a01269e00cc01b80b3034e0d3c02789a8801f0d5c0d54007800a070400181751b7d0016002806f001e000c0a8815902ea05bc0e480db005e008c0d38006805305f40064023805e0014037800f000605440ac927702ea05bc0bc81c901b6008c00d82bb0052074c003402f837e00bc007800302ea05bc0d3402f80060544002801b03920aec007927702ea05bc0bc806f0046074c014c029017d008e29a80228053122c06f4005800605443248003001e05d40b79277005200d43e5816901c6003401780bf1f6a113c20a8097000900be00181c9001e00d40b4800d005208a406d802f243a21fc0804035806a003c93b8472806b000c0dc80db0052003c1be90c710de00d40728185017d00d6014800f218e000c06d886f006a079c0f480be805f000c06d8029001e00bc0dc862d0c7200e409480e102ae02fa01cc13701f603840938168805f05640074029801e05e4001402388a6115401a80e302d1004e051814a801f004c00780f48027000c06d80128043036c001401d919a02fa00bc0c70329004e00780130322005c0df802102ba007c0ca8023003a089403c850110723e14421804d246a1694057819e80472c445728b0904f21c5c061925b165e0b7a010ca87152202b454740178026003c0988017037e001e00081910c92006c0108a87151e01e454881951512001c54c402184f207c200bc00f05220a3c068821100423542009c00f00de06540f580c70019003e0e4800280131da40b3400380e2008c02581d900060034011800f0012026c0094009a0c64c0c8158a4b00aa002401c4013804604cc11081d91e2a23dc119801302e2005a013d06300aa0024136402383b2019c001400f83b2003a00ac1df1e21000e038820100061b3408e81c100463c5400a89b107de00347a084a5001e01b40738f372342015c520800903f609b47488f2f11ee0222011c00d001e041c8d18f9d1e6e))) (q (ReplayFast.packedGroup 4 0x8c004806f033e00440038135016e008436d83ef1db900260028199036a01e40cc819d0022005c3248009004a223c36a80c7167a0652012c8651076184c372800509f606d2011c0050332005c0b681b5019a01e49a18865111e008c5c2819c80470334037819f03f200140cc819b036a01e49a1886310ae17f400cd1b10031005e0b68023033e001c03780170339008e0cc831b03360004011819d0d02001c09a82a110e2027c0298cb90199008e0038135064e044c18d80230b7e1a1434380cd13220adc33e88a880470c9c0898007026a0c6c36781550d062e9c02980cc8033001c09a4017800a0074011832b026a1c4c1938113036a0c6c00b80790012006401286192686096c64240258022218c4328f85111e1d2c368859d018e17d40ca402396360cac0b6401d809605540df40198d0a1a2403e401793e60cac0cc4015818e178a001c06f0002027c0f840018d22033430d86490002165c0b140018c36001c0118001002a192400880770006487403080b902763b4a00ac61b0d0a1a440038747019a192491e801480031a1430d8691000e000434f80cd247a1d1c00ac6790cde19cc36f86fb060e05ac00a40018d220334000825b000e008c3a380b90d0a0072000c001002e09a40018d012439005e00880268003008c34986950022) (q (ReplayFast.packedGroup 3 0x4d0c30b80cd04b60182004c0050036000c0038ad500f221ac4209095002604b2003c01b000601bc003814e8007001c002800d0006000403780091d3222f445f88651076219c1508acd00f24d0c0668005159a000484a83b101b22712004c00515222a1c2fd80790086184c009886b10824252000c1990002066c0048113043e09a4037819d02660c9c1064001833e00040ae816c800300142fd819b036a01e4004821f0c32218c42b80010031002600281b50336002400d819d0332002e00d800b032a01e432480c72456186c5968111103e216c44780cd00f602a400a85e70da21b547ea81e505f2093a004c01702da) (ReplayFast.packedGroup 2 0x7400080030762003c4e14003801a000c00281a503d5001600083b1000a000c19580070d1204bc80888df111e096c43c8371054a1a0c03f82391c8a26d2003c001019a05540524005800e05540028003003e002c0f5400782aa04b2001c005000e006c0378003162217ec56a80790012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39330 : (runProg 6 (evenMask 217) (s39330,get4 s39330 0) p39330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h114 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z5119 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z6150 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z7102 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z164,Z3809,Z164,Z164⟩,⟨Z940,Z5311,Z940,Z940⟩,⟨Z1911,(R Z6538 u28 28),Z1911,Z1911⟩,⟨(R u126 Z2813 126),(R Z7419 u44 44),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4172 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6786,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4595,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1384,(R Z5698 u100 100),Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z6895,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R (R Z5195 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1714,Z6242,Z1714,Z1714⟩,⟨(R Z2634 u52 52),Z7157,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3840,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5344 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1977,Z6630,Z1977,Z1977⟩,⟨Z2852,(R Z7469 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1189,Z5442,Z1189,Z1189⟩,⟨Z2208,(R Z6824 u104 104),Z2208,Z2208⟩,⟨(R u121 Z3048 121),(R Z7713 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4679 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),(R Z5826 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2404,Z6939,Z2404,Z2404⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z5237,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,Z6358,Z1779,Z1779⟩,⟨Z2665,(R (R Z7252 u28 28) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z312 7),Z3884,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6724,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,(R Z7528 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4296 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1228,(R Z5597 u100 100),Z1228,Z1228⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,⟨(R u126 Z3205 126),(R (R Z7750 u28 28) u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4945 u26 26) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1578,(R Z5990 u28 28),Z1578,Z1578⟩,⟨Z2435,(R Z7004 u104 104),Z2435,Z2435⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z877,Z5276,Z877,Z877⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6434 u44 44),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2745 u61 61),(R Z7322 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,(R (R Z5387 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u57 Z2097 57),(R Z6754 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),(R Z7589 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4423 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R Z5638 u114 114),Z1341,Z1341⟩,⟨(R Z2289 u100 100),(R (R Z6874 u44 44) u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3263 u125 125),(R Z7799 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5064 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z6062 u28 28),Z1604,Z1604⟩,⟨Z2463,(R Z7063 u104 104),Z2463,Z2463⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z5155 u84 84),Z758,Z758⟩,⟨Z1680,Z6178,Z1680,Z1680⟩,⟨(R u121 Z2547 121),(R Z7123 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨Z958,(R (R Z5318 u26 26) u90 90),Z958,Z958⟩,⟨(R u102 Z1956 102),(R (R Z6554 u28 28) u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2827,(R Z7440 u44 44),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4189 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,⟨(R u57 Z3020 57),(R Z7668 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4627 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1389,Z5756,Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6900,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R (R Z5200 u26 26) u90 90),Z799,Z799⟩,⟨Z1732,Z6294,Z1732,Z1732⟩,⟨(R u116 Z2640 116),(R Z7198 u44 44),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨Z1046,(R (R Z5348 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6650,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,(R (R Z7479 u44 44) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4278 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨Z2216,(R Z6834 u104 104),Z2216,Z2216⟩,⟨(R u121 Z3058 121),Z7731,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4710,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5846,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2409,(R Z6955 u44 44),Z2409,Z2409⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5242,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z6374,Z1791,Z1791⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),Z7272,(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3911 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1081 30),(R (R Z5375 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2038,Z6732,Z2038,Z2038⟩,⟨Z2876,(R Z7541 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4300 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1232,Z5614,Z1232,Z1232⟩,⟨Z2240,Z6857,Z2240,Z2240⟩,⟨Z3231,(R (R Z7755 u28 28) u44 44),Z3231,Z3231⟩⟩,⟨⟨Z683,(R (R Z4949 u26 26) u90 90),Z683,Z683⟩,⟨(R u93 Z1583 93),Z6006,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,(R Z7018 u44 44),Z2440,Z2440⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5282,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1883,(R Z6454 u28 28),Z1883,Z1883⟩,⟨Z2758,Z7370,Z2758,Z2758⟩⟩,⟨⟨Z334,(R (R (R Z4125 u26 26) u84 84) u90 90),Z334,Z334⟩,⟨(R Z1124 u94 94),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6760 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7593 u28 28) u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,(R Z4478 u100 100),Z545,Z545⟩,⟨Z1358,Z5644,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6880 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,(R Z7814 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1620 30),(R Z6086 u44 44),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2481,Z7075,Z2481,Z2481⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z5161 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z6198,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u114 114),Z7138,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5322 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1968 102),(R Z6582 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2836,(R (R Z7449 u28 28) u44 44),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4221,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,(R Z6802 u44 44),Z2186,Z2186⟩,⟨(R u57 Z3030 57),(R Z7690 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4654,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z5782,Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6918,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),(R (R Z5204 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1756 102),Z6314,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2645 116),(R Z7217 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1053,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R Z6686 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z7505,Z2860,Z2860⟩⟩,⟨⟨Z440,(R (R Z4283 u26 26) u90 90),Z440,Z440⟩,⟨Z1206,(R Z5482 u114 114),Z1206,Z1206⟩,⟨Z2222,(R Z6840 u28 28),Z2222,Z2222⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7741 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4921 u26 26) u90 90),Z652,Z652⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5958,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2426,(R Z6966 u104 104),Z2426,Z2426⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5249 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z6390,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2719,(R (R Z7283 u44 44) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1090 30),(R (R Z5379 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2052 u38 38),(R Z6738 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7549,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4305 u26 26) u90 90),Z512,Z512⟩,⟨(R u57 Z1250 57),Z5620,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2272 76),Z6862,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7762 u28 28) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z5013,Z696,Z696⟩,⟨Z1589,Z6026,Z1589,Z1589⟩,⟨Z2446,(R Z7030 u104 104),Z2446,Z2446⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5291,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1895 u38 38),(R Z6478 u44 44),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2767 u125 125),(R (R Z7388 u44 44) u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4131 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R Z5395 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),(R Z7607 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4490 u100 100) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1369,Z5651,Z1369,Z1369⟩,⟨Z2323,Z6887,Z2323,Z2323⟩,⟨Z3327,(R Z7827 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z6114,Z1640,Z1640⟩,⟨(R Z2503 u128 128),Z7082,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z788,(R Z5188 u84 84),Z788,Z788⟩,⟨(R u65 Z1703 65),(R Z6218 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7152,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,(R (R Z5326 u26 26) u90 90),Z976,Z976⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6610 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2848,Z7461,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4262 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),(R (R Z5415 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R Z6813 u104 104),Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z7698,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4667,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1439 76),Z5799,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R Z6927 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R Z6334 u44 44),Z1768,Z1768⟩,⟨(R u116 Z2649 116),Z7241,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1060 93),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2018 71),Z6716,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R Z7523 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4290 u26 26) u90 90) u114 114),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1217,Z5507,Z1217,Z1217⟩,⟨Z2230,(R (R Z6844 u28 28) u44 44),Z2230,Z2230⟩,⟨(R u116 Z3106 116),(R Z7745 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z657,(R (R (R Z4940 u26 26) u90 90) u100 100),Z657,Z657⟩,⟨Z1560,Z5974,Z1560,Z1560⟩,⟨Z2431,Z6985,Z2431,Z2431⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5268,Z859,Z859⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7300,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4058 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R (R Z5383 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2083,(R Z6743 u104 104),Z2083,Z2083⟩,⟨Z2908,(R Z7578 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z519,(R (R Z4310 u26 26) u90 90),Z519,Z519⟩,⟨(R u121 Z1276 121),Z5628,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6866,Z2280,Z2280⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7772 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1594 93),Z6042,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2451,Z7054,Z2451,Z2451⟩,Z3509⟩⟩,⟨⟨⟨Z157,Z3803,Z157,Z157⟩,⟨Z926,Z5303,Z926,Z926⟩,⟨(R u102 Z1900 102),Z6510,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2800 126),(R Z7407 u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4154 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5399 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6780,Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z7618 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4567 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,(R Z5679 u100 100),Z1375,Z1375⟩,⟨Z2334,(R Z6891 u28 28),Z2334,Z2334⟩,⟨Z3339,(R (R Z7845 u44 44) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6134,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2507,(R Z7090 u104 104),Z2507,Z2507⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z5120 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z6154 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z7103 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z165 u12 12),Z3818,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z941,(R (R Z5314 u26 26) u90 90),Z941,Z941⟩,⟨Z1914,(R Z6542 u28 28),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7427,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4176 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z6788 u104 104),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4610,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,(R Z5701 u100 100),Z1386,Z1386⟩,⟨(R Z2345 u125 125),(R Z6896 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1715,(R Z6254 u28 28),Z1715,Z1715⟩,⟨(R Z2635 u52 52),(R (R Z7163 u44 44) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z271 u38 38),Z3854,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5345 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z6634 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,(R Z7470 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1191,Z5473,Z1191,Z1191⟩,⟨Z2209,(R Z6829 u28 28),Z2209,Z2209⟩,⟨(R u121 Z3055 121),(R Z7714 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4682 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1490 93),Z5832,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2406,(R Z6941 u104 104),Z2406,Z2406⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z5238,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R Z6362 u28 28),Z1787,Z1787⟩,⟨(R u116 Z2697 116),Z7265,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1077,Z1077⟩,⟨(R Z2024 u104 104),(R Z6726 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2873,(R Z7530 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4297 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1229 u84 84),Z5609,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,(R Z6851 u104 104),Z2237,Z2237⟩,⟨(R u126 Z3207 126),(R Z7751 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R (R (R Z4946 u26 26) u90 90) u114 114),Z679,Z679⟩,⟨(R u93 Z1580 93),Z5994,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z7009,Z2437,Z2437⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u26 26),Z5277,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6438,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2746,(R Z7354 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z331 71),Z4094,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R (R Z5388 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u57 Z2099 57),Z6756,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R Z7590 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4442,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1352,(R Z5640 u114 114),Z1352,Z1352⟩,⟨Z2295,(R Z6875 u104 104),Z2295,Z2295⟩,⟨Z3317,Z7800,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z5072 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7068,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z761,(R Z5156 u84 84),Z761,Z761⟩,⟨(R u65 Z1689 65),Z6182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z7124 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5319 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1957 102),(R Z6558 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2829,(R Z7445 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4190 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R (R Z5408 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6796 u28 28),Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z7672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4635,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1390,Z5758,Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6910,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,(R (R Z5201 u26 26) u90 90),Z800,Z800⟩,⟨(R Z1734 u38 38),Z6298,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2642 116),(R Z7205 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1047 u29 29),(R (R Z5349 u26 26) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1990 7),(R Z6654 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z7491 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4279 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1200,Z5477,Z1200,Z1200⟩,⟨Z2217,(R Z6835 u44 44),Z2217,Z2217⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4711,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5851,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2411,(R Z6961 u28 28),Z2411,Z2411⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5243,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6378,Z1805,Z1805⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R Z7273 u104 104),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3915,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1082,Z1082⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨Z2877,(R Z7542 u44 44),Z2877,Z2877⟩⟩,⟨⟨Z493,(R (R Z4302 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1233 u84 84),Z5616,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2241,(R Z6858 u104 104),Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7758 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z685,(R (R Z4950 u26 26) u90 90),Z685,Z685⟩,⟨Z1585,(R Z6010 u104 104),Z1585,Z1585⟩,⟨Z2441,Z7019,Z2441,Z2441⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5286 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1885,Z6466,Z1885,Z1885⟩,⟨Z2761,(R Z7372 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),(R (R Z5392 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z6764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4485 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1361,Z5646,Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),Z6884,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3323,Z7816,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6090,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,(R Z7077 u104 104),Z2487,Z2487⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R Z5162 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7145,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R (R Z5323 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1969 102),(R Z6586 u44 44),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2842,(R Z7450 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z395 1),Z4223,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),(R (R Z5412 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,(R Z6808 u28 28),Z2187,Z2187⟩,⟨(R u57 Z3031 57),(R (R Z7692 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4658,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),Z5788,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,(R (R Z5205 u26 26) u90 90),Z804,Z804⟩,⟨(R (R Z1762 u100 100) u114 114),Z6318,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 Z2646 116),Z7220,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1054 93),(R (R (R Z5354 u26 26) u90 90) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,(R Z7512 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z447,(R (R Z4284 u26 26) u90 90),Z447,Z447⟩,⟨Z1207,(R Z5498 u114 114),Z1207,Z1207⟩,⟨Z2223,(R Z6841 u28 28),Z2223,Z2223⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7742 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4930,Z653,Z653⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5962,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2428,(R Z6967 u44 44),Z2428,Z2428⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5250 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),Z6398,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2731,Z7293,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1093 30),(R (R Z5380 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2053 u38 38),Z6739,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7557 u44 44) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4306 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1251 57),Z5621,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2274,Z6863,Z2274,Z2274⟩,⟨Z3255,(R (R Z7763 u28 28) u44 44),Z3255,Z3255⟩⟩,⟨⟨(R Z699 u94 94),Z5021,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1590 93),Z6030,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2448,Z7046,Z2448,Z2448⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5292 u114 114),Z917,Z917⟩,⟨Z1897,Z6490,Z1897,Z1897⟩,⟨(R Z2769 u125 125),(R Z7401 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4138 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6774 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R Z7613 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4494 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,(R (R Z5666 u100 100) u114 114),Z1372,Z1372⟩,⟨Z2325,Z6888,Z2325,Z2325⟩,⟨Z3328,(R (R Z7833 u44 44) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,Z6118,Z1649,Z1649⟩,⟨(R (R Z2504 u104 104) u128 128),Z7084,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),(R Z5189 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),Z6222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7153 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z982,(R (R (R Z5340 u26 26) u90 90) u100 100),Z982,Z982⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6614 u44 44),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2849,(R Z7463 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4263 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,(R (R Z5416 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2202,(R Z6814 u44 44),Z2202,Z2202⟩,⟨(R u121 Z3045 121),Z7705,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R (R Z1442 u84 84) u90 90),Z5801,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6932,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R u1 Z817 1),Z5218,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z6346,Z1770,Z1770⟩,⟨Z2655,(R Z7243 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1064 93),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2019 71),Z6718,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,(R Z7524 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1222,(R Z5589 u100 100),Z1222,Z1222⟩,⟨Z2232,(R Z6845 u28 28),Z2232,Z2232⟩,⟨(R u116 Z3117 116),(R Z7747 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4942 u26 26) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1571,Z5978,Z1571,Z1571⟩,⟨Z2432,(R Z6994 u28 28),Z2432,Z2432⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5269,Z864,Z864⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7302 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4059 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1106,(R (R (R Z5384 u26 26) u90 90) u114 114),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z6744 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2911 116),(R Z7583 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4322 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),Z5629,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),Z6868,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7777 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z5044 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1595 93),Z6046,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,(R Z7058 u28 28),Z2452,Z2452⟩,Z3512⟩⟩,⟨⟨⟨Z160,Z3805,Z160,Z160⟩,⟨Z928,Z5304,Z928,Z928⟩,⟨(R u102 Z1902 102),(R Z6514 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7413 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5400 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6782,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z7623 u44 44) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4570,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,(R Z5680 u100 100),Z1376,Z1376⟩,⟨Z2336,Z6892,Z2336,Z2336⟩,Z3341⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6138,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z7091 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z5126 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z6166,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),(R Z7118 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z166 u12 12),Z3821,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z942,(R (R (R Z5315 u26 26) u90 90) u100 100),Z942,Z942⟩,⟨Z1923,(R Z6546 u28 28),Z1923,Z1923⟩,⟨Z2825,(R Z7434 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R Z4178 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,(R Z6789 u44 44),Z2167,Z2167⟩,⟨Z3018,(R (R Z7647 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z588 76),Z4612,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1387,(R Z5704 u100 100),Z1387,Z1387⟩,⟨(R Z2346 u125 125),(R Z6897 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R (R Z5198 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1720,Z6266,Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z7195,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,⟨Z1023,(R (R (R Z5346 u26 26) u90 90) u114 114),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z6638 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z7471,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4274 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,Z5474,Z1193,Z1193⟩,⟨(R Z2210 u44 44),Z6831,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3056 121),Z7715,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z629,(R Z4683 u114 114),Z629,Z629⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5840 u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2407,Z6952,Z2407,Z2407⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z5239,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z6366,Z1788,Z1788⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),(R Z7267 u104 104),(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3899,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1078 30),(R (R Z5373 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2035,(R Z6727 u44 44),Z2035,Z2035⟩,⟨Z2874,Z7532,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4298 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1230 u84 84),(R Z5611 u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2238,(R Z6852 u44 44),Z2238,Z2238⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7753 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4947 u26 26) u90 90),Z680,Z680⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2438,(R Z7012 u44 44),Z2438,Z2438⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R Z888 u26 26),(R Z5279 u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6446,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2748,(R Z7355 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R (R Z5389 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z531,(R Z4474 u100 100),Z531,Z531⟩,⟨Z1353,(R Z5642 u114 114),Z1353,Z1353⟩,⟨Z2310,(R Z6877 u104 104),Z2310,Z2310⟩,⟨Z3318,(R (R Z7808 u44 44) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1608 30),Z6074,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7072 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3627,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,(R Z5158 u84 84),Z773,Z773⟩,⟨(R u65 Z1692 65),Z6186,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7130 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5320 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),(R Z6566 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2830,(R Z7446 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z387,(R (R Z4191 u26 26) u90 90),Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5409 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z6799,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R (R Z7678 u44 44) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4650 u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,Z5765,Z1391,Z1391⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6912 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1735 u38 38),Z6302,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2643 116),Z7208,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3862,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1049 u29 29),(R (R Z5350 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),(R (R Z6674 u44 44) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z7496 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4281 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1203,Z5478,Z1203,Z1203⟩,⟨Z2220,Z6838,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R (R Z7736 u28 28) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4722,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5870,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2413,Z6964,Z2413,Z2413⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5244,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z6382 u104 104),Z1808,Z1808⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7274 u44 44),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3923,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1087 30),(R (R Z5377 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2048,Z6734,Z2048,Z2048⟩,⟨Z2878,(R Z7547 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z506,(R (R Z4303 u26 26) u90 90),Z506,Z506⟩,⟨(R Z1234 u84 84),Z5617,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2269,(R Z6859 u44 44),Z2269,Z2269⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7759 u28 28) u44 44) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z687,(R (R Z4951 u26 26) u90 90),Z687,Z687⟩,⟨Z1586,(R Z6014 u44 44),Z1586,Z1586⟩,⟨Z2443,(R (R Z7027 u44 44) u104 104),Z2443,Z2443⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5288,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1893 u38 38),Z6470,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R Z7378 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),(R (R Z5393 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),(R Z6769 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),(R Z7596 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4486 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1363 u28 28),Z5647,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6885,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3324,(R (R Z7823 u44 44) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6098,Z1637,Z1637⟩,⟨Z2493,(R Z7078 u44 44),Z2493,Z2493⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R Z5163 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7147 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R (R Z5324 u26 26) u90 90),Z971,Z971⟩,⟨(R (R u102 Z1971 102) u104 104),Z6598,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2843,Z7454,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4254 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R (R Z5413 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z6810,Z2188,Z2188⟩,⟨(R u57 Z3032 57),(R (R Z7693 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4662,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1427,(R Z5790 u114 114),Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z6924,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R (R Z5206 u26 26) u90 90),Z808,Z808⟩,⟨Z1765,Z6322,Z1765,Z1765⟩,⟨(R u116 Z2647 116),(R Z7222 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u102 Z293 102),Z3868,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1056,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6714,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R Z7517 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4286 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1210,Z5502,Z1210,Z1210⟩,⟨Z2224,(R Z6842 u28 28),Z2224,Z2224⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7743 u28 28) u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4937 u26 26) u90 90),Z654,Z654⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),Z5966,(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2429,Z6975,Z2429,Z2429⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5254 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),Z6402,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,(R Z7297 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4050 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1099 u54 54),(R (R Z5381 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2054 u38 38),Z6740,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7561 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4307 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5622,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u76 Z2275 76),(R Z6864 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3256,(R (R Z7765 u28 28) u44 44),Z3256,Z3256⟩⟩,⟨⟨(R Z701 u94 94),Z5031,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1591 93),Z6034,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2449,(R Z7048 u104 104),Z2449,Z2449⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,(R Z5298 u114 114),Z919,Z919⟩,⟨(R u102 Z1898 102),Z6502,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2770 u125 125),Z7404,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4142 u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z6775 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7614 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4500 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1373,(R Z5672 u100 100),Z1373,Z1373⟩,⟨Z2330,Z6889,Z2330,Z2330⟩,⟨Z3335,(R Z7837 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1653 u94 94),Z6122,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7085 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R Z5191 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z6230,Z1706,Z1706⟩,⟨Z2625,(R Z7154 u44 44),Z2625,Z2625⟩⟩,⟨⟨Z268,Z3837,Z268,Z268⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5342 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1975 102),Z6618,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2850,(R Z7464 u44 44),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1183,(R (R Z5417 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2204,Z6821,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z7707 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4671,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1484 93),Z5808,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),Z5219,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,Z6350,Z1771,Z1771⟩,⟨Z2658,(R Z7244 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1067 93),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2021 71),(R Z6721 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,(R (R Z7526 u28 28) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4294 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1223,(R Z5594 u100 100),Z1223,Z1223⟩,⟨Z2233,(R Z6847 u28 28),Z2233,Z2233⟩,⟨(R Z3120 u128 128),(R Z7748 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z663,(R (R Z4943 u26 26) u90 90),Z663,Z663⟩,⟨(R Z1574 u29 29),Z5982,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2433,(R (R Z6996 u28 28) u104 104),Z2433,Z2433⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z868,Z5273,Z868,Z868⟩,⟨Z1825,Z6422,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z7313,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4060 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R Z5385 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2917 116),(R Z7584 u44 44),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z522 76),Z4334,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5631,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2284 76),(R Z6869 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7778 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z705,(R (R (R Z5057 u26 26) u84 84) u90 90),Z705,Z705⟩,⟨Z1597,Z6050,Z1597,Z1597⟩,⟨Z2453,Z7060,Z2453,Z2453⟩,Z3515⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3806,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z932,Z5307,Z932,Z932⟩,⟨(R u102 Z1903 102),(R Z6518 u44 44),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2807 126),Z7416,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4166 u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6783 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7624 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4575,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1379,(R Z5686 u100 100),Z1379,Z1379⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,Z3351⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6142,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7097 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R Z5148 u84 84),Z754,Z754⟩,⟨(R u1 Z1674 1),Z6174,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),Z7121,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,(R (R Z5317 u26 26) u90 90),Z943,Z943⟩,⟨(R u102 Z1955 102),(R (R Z6550 u28 28) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2826,Z7437,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4182 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6790,Z2171,Z2171⟩,⟨(R u57 Z3019 57),(R (R Z7648 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4623,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1388,(R Z5707 u100 100),Z1388,Z1388⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R (R Z5199 u26 26) u90 90),Z798,Z798⟩,⟨Z1726,(R Z6278 u44 44),Z1726,Z1726⟩,⟨(R Z2638 u52 52),(R Z7197 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),Z3859,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1044 u29 29),(R (R Z5347 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z6642,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z7475 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4275 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R Z5475 u114 114),Z1195,Z1195⟩,⟨(R Z2212 u44 44),Z6832,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3057 121),(R (R Z7723 u44 44) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4691 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5844,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2408,(R Z6954 u104 104),Z2408,Z2408⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5241 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6370,Z1790,Z1790⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),(R Z7268 u44 44),(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z5374 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2036,Z6731,Z2036,Z2036⟩,⟨Z2875,Z7539,Z2875,Z2875⟩⟩,⟨⟨Z484,(R (R Z4299 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1231 u84 84),Z5613,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2239,Z6856,Z2239,Z2239⟩,⟨Z3211,(R (R Z7754 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z682,(R (R Z4948 u26 26) u90 90),Z682,Z682⟩,⟨(R u93 Z1582 93),Z6002,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2439,(R Z7017 u104 104),Z2439,Z2439⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5281,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨Z2757,(R (R Z7357 u28 28) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z333 71),(R Z4122 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),(R (R Z5390 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6759 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z535,(R Z4477 u100 100),Z535,Z535⟩,⟨Z1355,Z5643,Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6878 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,(R Z7812 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z6082 u104 104),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7074,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R (R Z5159 u84 84) u114 114),Z774,Z774⟩,⟨(R u65 Z1694 65),(R Z6194 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5321 u26 26) u90 90) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),Z6574,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2832,(R (R Z7448 u28 28) u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4192 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z6801 u104 104),Z2185,Z2185⟩,⟨(R u57 Z3029 57),(R Z7689 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4651 u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1392,(R Z5776 u114 114),Z1392,Z1392⟩,⟨(R u126 Z2384 126),(R Z6913 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),(R (R Z5203 u26 26) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1743 102),(R Z6310 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2644 116),(R Z7211 u44 44),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R u93 Z1051 93),(R (R Z5351 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),(R Z6678 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,(R Z7497 u44 44),Z2859,Z2859⟩⟩,⟨⟨Z436,(R (R Z4282 u26 26) u90 90),Z436,Z436⟩,⟨Z1205,Z5480,Z1205,Z1205⟩,⟨Z2221,(R Z6839 u28 28),Z2221,Z2221⟩,⟨Z3071,(R (R Z7737 u28 28) u44 44),Z3071,Z3071⟩⟩,⟨⟨Z647,(R (R (R Z4905 u26 26) u84 84) u90 90),Z647,Z647⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5954,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5246,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R Z6386 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),Z7275,(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2718 u84 84) u100 100) u114 114) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z5378 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2050,Z6735,Z2050,Z2050⟩,⟨Z2888,(R Z7548 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z509,(R (R Z4304 u26 26) u90 90),Z509,Z509⟩,⟨Z1235,(R Z5619 u114 114),Z1235,Z1235⟩,⟨Z2271,Z6860,Z2271,Z2271⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7760 u28 28) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R Z4979 u100 100),Z689,Z689⟩,⟨Z1588,Z6018,Z1588,Z1588⟩,⟨Z2444,(R Z7028 u104 104),Z2444,Z2444⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),Z5289,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1894 u38 38),(R Z6474 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2766 u125 125),Z7380,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4130 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),(R (R Z5394 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),Z6771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),Z7605,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4487 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1364 u28 28),Z5649,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),Z6886,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,(R Z7826 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z6110,Z1638,Z1638⟩,⟨(R (R Z2501 u104 104) u128 128),Z7079,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z5164 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R Z6214 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7148 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R (R Z5325 u26 26) u90 90),Z973,Z973⟩,⟨(R (R u102 Z1972 102) u104 104),Z6602,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2847,Z7458,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4261 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5414 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z7696 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4666,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1430 76),Z5793,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6925,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R (R Z5207 u26 26) u90 90),Z811,Z811⟩,⟨Z1767,(R Z6330 u104 104),Z1767,Z1767⟩,⟨(R u116 Z2648 116),(R Z7238 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R u93 Z1058 93),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,(R Z7518 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4288 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1212,Z5505,Z1212,Z1212⟩,⟨Z2226,(R (R Z6843 u28 28) u104 104),Z2226,Z2226⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7744 u28 28) u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4939 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨Z2430,(R Z6982 u28 28),Z2430,Z2430⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5257 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z6406,Z1817,Z1817⟩,⟨Z2738,Z7299,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4057 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R (R Z5382 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2055,Z6741,Z2055,Z2055⟩,⟨(R u116 Z2905 116),(R Z7568 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4308 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5626 u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u76 Z2278 76),(R Z6865 u44 44),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3257,Z7769,Z3257,Z3257⟩⟩,⟨⟨(R Z702 u94 94),Z5032,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1592 93),Z6038,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2450,(R Z7049 u44 44),Z2450,Z2450⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨Z922,(R Z5300 u114 114),Z922,Z922⟩,⟨(R u102 Z1899 102),Z6506,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2771 u125 125),(R Z7406 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4150 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6779,Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z7615,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4555,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1374,(R Z5673 u100 100),Z1374,Z1374⟩,⟨Z2332,Z6890,Z2332,Z2332⟩,⟨Z3337,(R (R Z7843 u44 44) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6130 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7088,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R (R Z5193 u26 26) u90 90),Z794,Z794⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨Z2632,Z7155,Z2632,Z2632⟩⟩,⟨⟨(R Z269 u38 38),Z3839,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5343 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6626,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2851,Z7465,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5437 u114 114),Z1184,Z1184⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R Z7708 u44 44),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R Z4674 u114 114),Z621,Z621⟩,⟨(R u93 Z1485 93),Z5816,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2402,Z6938,Z2402,Z2402⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5235 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6354,Z1773,Z1773⟩,⟨Z2659,(R Z7250 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1072,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z6723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,(R (R Z7527 u28 28) u44 44),Z2869,Z2869⟩⟩,⟨⟨Z473,(R (R Z4295 u26 26) u90 90),Z473,Z473⟩,⟨Z1224,(R Z5595 u100 100),Z1224,Z1224⟩,⟨Z2234,Z6848,Z2234,Z2234⟩,⟨(R u126 Z3204 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4944 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1577 u29 29),Z5986,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2434,Z7002,Z2434,Z2434⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,Z5274,Z871,Z871⟩,⟨Z1831,(R Z6430 u104 104),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7316 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5386 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7588 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4342,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5632 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u76 Z2287 76),(R Z6870 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7787 u44 44) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5061 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,Z6054,Z1598,Z1598⟩,⟨Z2454,Z7061,Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3808,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z938,Z5309,Z938,Z938⟩,⟨(R u102 Z1905 102),(R Z6534 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7418 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6785,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7627 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z585 76),Z4594,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,(R Z5692 u100 100),Z1381,Z1381⟩,⟨(R Z2342 u125 125),Z6894,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3352⟩,⟨⟨(R u71 Z746 71),(R Z5118 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z7100,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39330 ok39330)
