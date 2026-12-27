import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566456180780) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1008926171754922074) (lf 26941055131661) (lf 26941055131661)) (lf 48934106505241) (lf 3162407)) (node (node (lf 647179) (lf 864791188308705334) (lf 647179) (lf 647179)) (node (lf 1482805) (lf 1130517865746268182) (lf 1482805) (lf 1482805)) (lf 123710025113761) (lf 3424633)) (node (node (lf 117659959230615) (lf 1035937872303685690) (lf 117659959230615) (lf 117659959230615)) (node (lf 14430052547) (lf 5460866824533992112136) (lf 14430052547) (lf 14430052547)) (lf 16175177901) (lf 83568521330712)) (node (node (lf 1008911880453030032) (lf 1053947874377547840) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 16040714443) (lf 8523800663) (lf 100064014286876))) (node (node (node (lf 1335443) (lf 8486322028001467220020) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1080990362862747750) (lf 1433647) (lf 1433647)) (lf 136904298930377) (lf 3309873)) (node (node (lf 2214731785) (lf 864791192469504054) (lf 2214731785) (lf 2214731785)) (node (lf 1581239) (lf 1130494776672829472) (lf 1581239) (lf 1581239)) (lf 15504007331) (lf 131950724382748)) (node (node (lf 10805780631) (lf 119855223881786) (lf 10805780631) (lf 10805780631)) (node (lf 48933166948361) (lf 7969714092754625363980) (lf 48933166948361) (lf 48933166948361)) (lf 110621361574202983892762670) (lf 9150485864056349065240)) (node (node (lf 55528894275589) (lf 963880279876485192) (lf 55528894275589) (lf 55528894275589)) (lf 15101206729) (lf 2105589) (lf 1035933474257109020))) (node (node (node (lf 13221601413) (lf 8265006135112823734324) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1130525561388253192) (lf 16040452263) (lf 16040452263)) (lf 1126020317460381850) (lf 3195211)) (node (node (lf 7674638256168252833928) (lf 8412697182392592056374) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523358263) (lf 1130496976098770982) (lf 8523358263) (lf 8523358263)) (lf 16577847527) (lf 981890277923356679)) (node (node (lf 10403070090) (lf 7896107289032050409536) (lf 10403070090) (lf 10403070090)) (node (lf 1663051) (lf 7969759136447480545306) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 8412724187497681911832)) (node (node (lf 88859811120685952352403462) (lf 1035945568885194836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14698569923) (lf 3293443) (lf 123151745450012))) (node (node (node (lf 106507) (lf 98964502904884) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1130491477332590612) (lf 12953460909) (lf 12953460909)) (lf 69825364418639) (lf 3309929)) (node (node (lf 46732801187861) (lf 1080963974583681078) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 1130517867491098672) (lf 1614019) (lf 1614019)) (lf 1630363545429098570) (lf 1117024658312331376)) (node (node (lf 6375596055) (lf 963875881829974080) (lf 6375596055) (lf 6375596055)) (lf 129756332376204) (lf 2023603) (lf 1008905279020367900)) (node (node (lf 1450121) (lf 1080989262411497556) (lf 1450121) (lf 1450121)) (lf 14564384919) (lf 3326223) (lf 1080987063388209180)))) (node (node (node (node (lf 155659) (lf 900814491930394668) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 8855491117547673960538) (lf 97318390292645) (lf 97318390292645)) (lf 53332287332377) (lf 3309863)) (node (node (lf 1187979) (lf 1035927976698921014) (lf 1187979) (lf 1187979)) (node (lf 9002857884217955877012) (lf 1130491477735243802) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1153045214564909216) (lf 3187075)) (node (node (lf 13745439023113) (lf 125351037141050) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843523) (lf 5903624713299868942348) (lf 15503843523) (lf 15503843523)) (lf 1957999) (lf 1080947480969297944)) (node (node (lf 2886000675) (lf 981894675970031688) (lf 2886000675) (lf 2886000675)) (lf 1712209) (lf 16577781975) (lf 117653516009500))) (node (node (node (lf 1089541) (lf 900818886352912436) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 1117024657439916144) (lf 7449485359) (lf 7449485359)) (lf 1117012018962432152) (lf 3473717)) (node (node (lf 5436088337) (lf 9150485880549023481910) (lf 5436088337) (lf 5436088337)) (node (lf 1482905) (lf 1130514567882424352) (lf 1482905) (lf 1482905)) (lf 6778560549) (lf 1116987274916986924)) (node (node (lf 14563877015) (lf 1053967664244621370) (lf 14563877015) (lf 14563877015)) (node (lf 5436416009) (lf 7969714097152671875092) (lf 5436416009) (lf 5436416009)) (lf 132507192058063) (lf 1026904284635758616)) (node (node (lf 15369281699) (lf 8855446071655795523656) (lf 15369281699) (lf 15369281699)) (lf 15101206673) (lf 2007229) (lf 105561572507676))) (node (node (node (lf 73735) (lf 8855301945472603127860) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 1130485979237498892) (lf 62126769446957) (lf 62126769446957)) (lf 794709) (lf 3293521)) (node (node (lf 1812127763) (lf 981884782781349942) (lf 1812127763) (lf 1812127763)) (node (lf 8523309087) (lf 1103500667102363686) (lf 8523309087) (lf 8523309087)) (lf 7584145509) (lf 1116998270033264704)) (node (node (lf 18143888236557) (lf 8486403099391829803072) (lf 18143888236557) (lf 18143888236557)) (node (lf 12175328513094792527882) (lf 8781623041275036631066) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1153054011731837136) (lf 8855473066865280729112)) (node (node (lf 15503646887) (lf 117656200593492) (lf 15503646887) (lf 15503646887)) (lf 5973385285) (lf 3383707) (lf 136347495596060))) (node (node (node (lf 1155211) (lf 981883683269722164) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 1130500273425743892) (lf 132503030833297) (lf 132503030833297)) (lf 105785658223678075989245982) (lf 3441003)) (node (node (lf 98966248267908) (lf 963875879145439290) (lf 98966248267908) (lf 98966248267908)) (node (lf 1663171) (lf 1130534361507938372) (lf 1663171) (lf 1663171)) (lf 131407411765419) (lf 1026904284635299864)) (node (node (lf 35736342732817) (lf 8855419045659984740416) (lf 35736342732817) (lf 35736342732817)) (lf 5436465227) (lf 1859763) (lf 1080962874132037660)) (node (node (lf 58827831877675) (lf 1080992560946430036) (lf 58827831877675) (lf 58827831877675)) (lf 14967038103) (lf 3277079) (lf 1080989262411497500)))) (node (node (node (node (lf 548899) (lf 8855491092258906521644) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1026943868799320160) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769417) (lf 3244331)) (node (node (lf 1695883) (lf 100064014319670) (lf 1695883) (lf 1695883)) (node (lf 12282388631) (lf 1130500273828397082) (lf 12282388631) (lf 12282388631)) (lf 7181475939) (lf 3383707)) (node (node (lf 18143619751945) (lf 8456405050) (lf 18143619751945) (lf 18143619751945)) (node (lf 126457663258818) (lf 6493920523659648335884) (lf 126457663258818) (lf 126457663258818)) (lf 69826572574823) (lf 8855301930079440338968)) (node (node (lf 11476967587) (lf 1053952271081701448) (lf 11476967587) (lf 11476967587)) (lf 12396716473473078771728) (lf 8121147481) (lf 126450682773532))) (node (node (node (lf 4630585349) (lf 1026919677798334516) (lf 4630585349) (lf 4630585349)) (node (lf 385063) (lf 1130491476527284232) (lf 385063) (lf 385063)) (lf 6376087579) (lf 3244351)) (node (node (lf 11879456909) (lf 1026920777310175286) (lf 11879456909) (lf 11879456909)) (node (lf 3959775259) (lf 1130534359092019232) (lf 3959775259) (lf 3959775259)) (lf 1099008066820260004) (lf 1080963973643681803)) (node (node (lf 14563877001) (lf 1080990361923141690) (lf 14563877001) (lf 14563877001)) (node (lf 13490495625) (lf 7969786154746709934100) (lf 13490495625) (lf 13490495625)) (lf 1080995317913796782) (lf 83571340115992)) (node (node (lf 15369347237) (lf 1026930674659786824) (lf 15369347237) (lf 15369347237)) (lf 132505178546321) (lf 1720444884563640414) (lf 1008916274136809500))) (node (node (node (lf 9739988966106397196292) (lf 8855337974269622157364) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 1130494775330652172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69825498701915) (lf 3490135)) (node (node (lf 12013723795) (lf 8634103147273783115830) (lf 12013723795) (lf 12013723795)) (node (lf 4362477601) (lf 1130500274902138922) (lf 4362477601) (lf 4362477601)) (lf 8121016393) (lf 126450682986507)) (node (node (lf 2214846491) (lf 981890277923520576) (lf 2214846491) (lf 2214846491)) (node (lf 15772377291) (lf 7969876233336327274528) (lf 15772377291) (lf 15772377291)) (lf 1153054011731607728) (lf 819749693805658140)) (node (node (lf 1368229) (lf 119855223881812) (lf 1368229) (lf 1368229)) (lf 12544182333624451366932) (lf 3293449) (lf 1080981565829988380))) (node (node (node (lf 1155085) (lf 1008905281033994292) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1130525562193559572) (lf 1466419) (lf 1466419)) (lf 123160269340878) (lf 3309935)) (node (node (lf 84023517546404981246148614) (lf 1035933474257109050) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 1130525565817438282) (lf 1613893) (lf 1613893)) (lf 9224435015574619766954) (lf 810731499703140376)) (node (node (lf 87046201075363972919820304) (lf 1008911878103760960) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7449731147) (lf 2007269) (lf 900819985864507420)) (node (node (lf 90068884532267570048622602) (lf 136347898544212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 53332287348821) (lf 3195163) (lf 1080992560946429980)))) (node (node (node (node (lf 1597573) (lf 819754092120686644) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 1035953267077333092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123709622509769) (lf 3178801)) (node (node (lf 1140957193) (lf 8412580088802280210486) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 1130522264061280282) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369789635) (lf 123154631229468)) (node (node (lf 10330573015638421454856) (lf 1026940568519524410) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1646665) (lf 7969660049559096819724) (lf 1646665) (lf 1646665)) (lf 110621361578709332567834670) (lf 8265042148516679974936)) (node (node (lf 12013887651) (lf 8265105225299742343240) (lf 12013887651) (lf 12013887651)) (lf 16174948559) (lf 2056411) (lf 105558753935388))) (node (node (node (lf 11074084997) (lf 98964502691892) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 1130500272620437512) (lf 11879702695) (lf 11879702695)) (lf 122610245001371) (lf 3440961)) (node (node (lf 14026940553) (lf 100064014532662) (lf 14026940553) (lf 14026940553)) (node (lf 105565801316524) (lf 1130514568150859812) (lf 105565801316524) (lf 105565801316524)) (lf 1892455) (lf 128649974464519)) (node (node (lf 50031738740763) (lf 128651317035066) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912455598217) (lf 7969687076654419230742) (lf 114912455598217) (lf 114912455598217)) (lf 1076488969238724782) (lf 8855401009271242670104)) (node (node (lf 1368103) (lf 1080973870188331080) (lf 1368103) (lf 1368103)) (lf 5839167571) (lf 17248952513) (lf 1117002666804314140))) (node (node (node (lf 9740205143287027277830) (lf 1026919677798547508) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702701) (lf 1130517865075179532) (lf 11879702701) (lf 11879702701)) (lf 52232909938767) (lf 3342687)) (node (node (lf 7748434236364146507923) (lf 8855473083357955145782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559265) (lf 1130525563669954602) (lf 17248559265) (lf 17248559265)) (lf 1621361844068073572) (lf 1117015860944044043)) (node (node (lf 2080595991) (lf 1080969471202066496) (lf 2080595991) (lf 2080595991)) (node (lf 13624713357) (lf 8191327243009885143088) (lf 13624713357) (lf 13624713357)) (lf 2056437) (lf 900818886352863260)) (node (node (lf 1368201) (lf 1080987063388209236) (lf 1368201) (lf 1368201)) (lf 12618104419557713788950) (lf 3211535) (lf 1117012562409111580))) (node (node (node (lf 11611021453) (lf 8855473082258443518004) (lf 11611021453) (lf 11611021453)) (node (lf 3959840803) (lf 1130494776001740822) (lf 3959840803) (lf 3959840803)) (lf 53332690018337) (lf 3391859)) (node (node (lf 118209782161559) (lf 105561572507706) (lf 118209782161559) (lf 118209782161559)) (node (lf 13490495621) (lf 1130534362313244752) (lf 13490495621) (lf 13490495621)) (lf 1941739) (lf 810731504266543128)) (node (node (lf 105563922038928) (lf 8634112159970596012096) (lf 105563922038928) (lf 105563922038928)) (lf 14966989007) (lf 8121147495) (lf 1035927976698888220)) (node (node (lf 1053936882281627786) (lf 1026938371241181270) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 53332287348809) (lf 3244321) (lf 8633895976193365557292))))) (node (node (node (node (node (lf 155653) (lf 864785692092792876) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1026940570264436826) (lf 24741897609229) (lf 24741897609229)) (lf 66526426882073) (lf 3211559)) (node (node (lf 647199) (lf 100061195747382) (lf 647199) (lf 647199)) (node (lf 169328347856932) (lf 1130522263792844822) (lf 169328347856932) (lf 169328347856932)) (lf 123709622460577) (lf 3449251)) (node (node (lf 117659959222418) (lf 1080973869248479290) (lf 117659959222418) (lf 117659959222418)) (node (lf 15503794371) (lf 7969660047360073564168) (lf 15503794371) (lf 15503794371)) (lf 1941733) (lf 981868287690752024)) (node (node (lf 1335331) (lf 1080969472141819968) (lf 1335331) (lf 1335331)) (lf 1827023) (lf 7986798679) (lf 105557411708956))) (node (node (node (lf 1597587) (lf 8633895980591412068404) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1117019159881777254) (lf 3288719403) (lf 3288719403)) (lf 123709622395033) (lf 3326257)) (node (node (lf 3288473609) (lf 900819986669961270) (lf 3288473609) (lf 3288473609)) (node (lf 1499289) (lf 1130496975696117792) (lf 1499289) (lf 1499289)) (lf 15772442819) (lf 136348770959388)) (node (node (lf 119307817394327) (lf 1026943867054456890) (lf 119307817394327) (lf 119307817394327)) (node (lf 4899512329) (lf 8781415867995595816972) (lf 4899512329) (lf 4899512329)) (lf 132507192090855) (lf 900803496814116888)) (node (node (lf 10773132750418740527108) (lf 981894678385999944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16174948553) (lf 2105581) (lf 1053947873035026460))) (node (node (node (lf 11074183301) (lf 8412580087702768582708) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082866342) (lf 1130534357481406472) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 794715) (lf 3293515)) (node (node (lf 1204243) (lf 8486484158687564480566) (lf 1204243) (lf 1204243)) (node (lf 8523358255) (lf 1130500274633703462) (lf 8523358255) (lf 8523358255)) (lf 16040911015) (lf 1053947873035026443)) (node (node (lf 14631002250) (lf 8043681241621995257920) (lf 14631002250) (lf 14631002250)) (node (lf 58829979639883) (lf 8781415875692177211418) (lf 58829979639883) (lf 58829979639883)) (lf 7583965233) (lf 9150593950447406153752)) (node (node (lf 15503515811) (lf 1053959967663112276) (lf 15503515811) (lf 15503515811)) (lf 14698569875) (lf 3318163) (lf 125351037141020))) (node (node (node (lf 221195) (lf 8855401024664405458996) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 1130494775867523092) (lf 11879686289) (lf 11879686289)) (lf 105784551419033653416149022) (lf 3342697)) (node (node (lf 810731505810817156) (lf 1116992771602710582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 1130522265537675312) (lf 13624713411) (lf 13624713411)) (lf 1630361895557480490) (lf 136348771008632)) (node (node (lf 778271) (lf 8265123235300205346880) (lf 778271) (lf 778271)) (lf 129755929673868) (lf 2056419) (lf 1026919677798285340)) (node (node (lf 96768164659336) (lf 125352782102612) (lf 96768164659336) (lf 96768164659336)) (lf 14967038163) (lf 3162391) (lf 1117015860944044060)))) (node (node (node (node (lf 286731) (lf 1008900880974118956) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1053962168028708954) (lf 97318390292621) (lf 97318390292621)) (lf 66526426865737) (lf 3326247)) (node (node (lf 1433745) (lf 1053942375476838454) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1130493676758532122) (lf 1499191) (lf 1499191)) (lf 1153045214564843680) (lf 3219847)) (node (node (lf 18143619768329) (lf 126450682986554) (lf 18143619768329) (lf 18143619768329)) (node (lf 15503909059) (lf 6051198665889813790732) (lf 15503909059) (lf 15503909059)) (lf 62129856929895) (lf 864774696976515096)) (node (node (lf 3422871587) (lf 1008916274136907848) (lf 3422871587) (lf 3422871587)) (lf 62128917192777) (lf 16577781943) (lf 119852807700508))) (node (node (node (lf 872488965) (lf 98961684119604) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1130480481410842632) (lf 3154468903) (lf 3154468903)) (lf 1117015867454455960) (lf 3522869)) (node (node (lf 5436219409) (lf 900819989488533558) (lf 5436219409) (lf 5436219409)) (node (lf 1581209) (lf 1130517866417356832) (lf 1581209) (lf 1581209)) (lf 1603336999258325028) (lf 100059450884103)) (node (node (lf 10805780617) (lf 1080989262411497530) (lf 10805780617) (lf 10805780617)) (node (lf 5973286921) (lf 7969732111551181389844) (lf 5973286921) (lf 5973286921)) (lf 132507192058031) (lf 1035911484024717336)) (node (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (lf 16174948497) (lf 1941693) (lf 109956800512028))) (node (node (node (lf 188423) (lf 900818887158333492) (lf 188423) (lf 188423)) (node (lf 62125695672337) (lf 1130488178260787212) (lf 62125695672337) (lf 62125695672337)) (lf 794653) (lf 3342673)) (node (node (lf 10134659219) (lf 8412724203990356328502) (lf 10134659219) (lf 10134659219)) (node (lf 11732417493144888000542) (lf 1130522264866586662) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 8121016421) (lf 109960491597896)) (node (node (lf 15944730714125) (lf 9150485886046581620800) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 7969732118148251156512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153054011731837104) (lf 8855491081263790243864)) (node (node (lf 127005875298467) (lf 1008926169741606996) (lf 127005875298467) (lf 127005875298467)) (lf 5973385237) (lf 3178761) (lf 8456405020))) (node (node (node (lf 1269899) (lf 8412724202890844700724) (lf 1269899) (lf 1269899)) (node (lf 16174817457) (lf 1130514567077117972) (lf 16174817457) (lf 16174817457)) (lf 123710025195735) (lf 3162479)) (node (node (lf 1237015) (lf 981890277923356730) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 1130517869235929162) (lf 1728707) (lf 1728707)) (lf 9224444023324234498250) (lf 1035911484024258584)) (node (node (lf 35736342700049) (lf 981890280339488832) (lf 35736342700049) (lf 35736342700049)) (lf 6376005711) (lf 1728691) (lf 98964502642716)) (node (node (lf 58827831894059) (lf 1117021358502264916) (lf 58827831894059) (lf 58827831894059)) (lf 16577650839) (lf 3293463) (lf 125352782102556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150638997438796218412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 8855473106447699329120) (lf 103915728511117) (lf 103915728511117)) (lf 53332287234073) (lf 3260715)) (node (node (lf 1695919) (lf 864791189650931766) (lf 1695919) (lf 1695919)) (node (lf 12282290327) (lf 1130511268944838682) (lf 12282290327) (lf 12282290327)) (lf 7181492323) (lf 3506559)) (node (node (lf 48929945329673) (lf 981902372551442490) (lf 48929945329673) (lf 48929945329673)) (node (lf 126458200129730) (lf 7231790286609372577804) (lf 126458200129730) (lf 126458200129730)) (lf 69826572574799) (lf 864774699795087384)) (node (node (lf 11476983971) (lf 1080973869248577608) (lf 11476983971) (lf 11476983971)) (lf 101553901350691461298454544) (lf 206716307161176) (lf 131948912001052))) (node (node (node (lf 2483200005) (lf 1035926877187293236) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 1130493675550572552) (lf 7449468967) (lf 7449468967)) (lf 6107521051) (lf 3277119)) (node (node (lf 14026940557) (lf 1035927976699134006) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 1130494776941264932) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1099004218327990436) (lf 105557411708935)) (node (node (lf 7969714099905612644488) (lf 126452293746746) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14564335817) (lf 7969903248337021779988) (lf 14564335817) (lf 14564335817)) (lf 8855513644349823500462) (lf 8265105198911463276568)) (node (node (lf 15369412773) (lf 1035937873914544200) (lf 15369412773) (lf 15369412773)) (lf 132506252353681) (lf 17249018097) (lf 1026930672914726940))) (node (node (node (lf 79791760533807327459983364) (lf 900818889976905780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91882494649641645491191824) (lf 1130496974353940492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 69825498701911) (lf 3162463)) (node (node (lf 14161207443) (lf 8855464076158700388406) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 1130514568553513002) (lf 175926222913568) (lf 175926222913568)) (lf 8121098341) (lf 131950724382804)) (node (node (lf 2214846487) (lf 1008911876090396736) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 7969903254934091546656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153054011597390000) (lf 94561892663324)) (node (node (lf 11208532105) (lf 1026943867054456916) (lf 11208532105) (lf 11208532105)) (lf 1761367) (lf 3178765) (lf 1008926169741606940))) (node (node (node (lf 24740152582149) (lf 8486529193584326639668) (lf 24740152582149) (lf 24740152582149)) (node (lf 3691421747) (lf 1130534358286712852) (lf 3691421747) (lf 3691421747)) (lf 122610177982670) (lf 3342703)) (node (node (lf 84023517546408279848181766) (lf 1053947873035026490) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907571876035) (lf 1130534361910591562) (lf 125907571876035) (lf 125907571876035)) (lf 9224444022773874507946) (lf 8412526029114077249560)) (node (node (lf 87046201075363972919787536) (lf 8486529200181396406336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 7449862223) (lf 2007221) (lf 100061195714588)) (node (node (lf 90068884532267569981440010) (lf 981902374967394390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 48934106603593) (lf 3244315) (lf 131949851967516)))) (node (node (node (node (lf 1204363) (lf 7084369478396991160372) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 1053967665586847844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136904298930391) (lf 3211569)) (node (node (lf 2214731789) (lf 8486367065097252634678) (lf 2214731789) (lf 2214731789)) (node (lf 12953510069) (lf 1130525562596212762) (lf 12953510069) (lf 12953510069)) (lf 15369789603) (lf 125353654517788)) (node (node (lf 10330573015638421438472) (lf 1035947767908483130) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5436416069) (lf 8191020978444014092300) (lf 5436416069) (lf 5436416069)) (lf 110620845065368920025317422) (lf 8412616101106624823320)) (node (node (lf 15235113123) (lf 8412679177889687191624) (lf 15235113123) (lf 15235113123)) (lf 123709085573321) (lf 2105595) (lf 981890277923356700))) (node (node (node (lf 13221568645) (lf 7379562419573154644020) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1130514566271811592) (lf 16040468655) (lf 16040468655)) (lf 1126021967331868874) (lf 3522881)) (node (node (lf 11879587985) (lf 8855401025763917086774) (lf 11879587985) (lf 11879587985)) (node (lf 4362559543) (lf 1130517866685792292) (lf 4362559543) (lf 4362559543)) (lf 7449927719) (lf 128649974464523)) (node (node (lf 85231410240267290920763402) (lf 131949851967546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119310502109321) (lf 7969714098252183502870) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 9150548914451132366872)) (node (node (lf 10846928735012479320070) (lf 1117002667207360584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14698602707) (lf 17248821441) (lf 109959619084316))) (node (node (node (lf 13490004101) (lf 1035926877187506228) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 1130525561656688652) (lf 12953460911) (lf 12953460911)) (lf 69825364451415) (lf 3514795)) (node (node (lf 29139004497941) (lf 1035927978309894198) (lf 29139004497941) (lf 29139004497941)) (node (lf 1153027620096835744) (lf 1130534359763107882) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1621357445350457416) (lf 1117021359777448042)) (node (node (lf 253979) (lf 1116998268757901376) (lf 253979) (lf 253979)) (node (lf 14027366541) (lf 8781623053369664536624) (lf 14027366541) (lf 14027366541)) (lf 2007267) (lf 98961684070428)) (node (node (lf 1450149) (lf 1117015860944044116) (lf 1450149) (lf 1450149)) (lf 12618104422856315822102) (lf 3244303) (lf 119855223881756))) (node (node (node (lf 774698310208405636) (lf 1035926878798266420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1130496975025029142) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3252619)) (node (node (lf 118209782145171) (lf 109956800512058) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571875973) (lf 1130525566756962392) (lf 125907571875973) (lf 125907571875973)) (lf 15906726061) (lf 8412535036313332006936)) (node (node (lf 123156108083344) (lf 8855473088855513284672) (lf 123156108083344) (lf 123156108083344)) (lf 16040730831) (lf 8121147479) (lf 1053942375476805660)) (node (node (lf 1053937981793255562) (lf 8855473100950141190230) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526963769431) (lf 3277089) (lf 864785690750566444))))) (node (node (node (node (node (lf 286725) (lf 8412580083304722071596) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8855473103149164445786) (lf 26941055082509) (lf 26941055082509)) (lf 53332287332425) (lf 3227943)) (node (node (lf 647215) (lf 981884780365168694) (lf 647215) (lf 647215)) (node (lf 169328347856916) (lf 1130525562327777302) (lf 169328347856916) (lf 169328347856916)) (lf 1153045214564909264) (lf 3506553)) (node (node (lf 1253401) (lf 119852807913530) (lf 1253401) (lf 1253401)) (node (lf 15503843529) (lf 5534689831825006821388) (lf 15503843529) (lf 15503843529)) (lf 15906676909) (lf 1008889885857628184)) (node (node (lf 2617548835) (lf 1116998269160849472) (lf 2617548835) (lf 2617548835)) (lf 1958095) (lf 16712130791) (lf 109955995090972))) (node (node (node (lf 1597603) (lf 8855256909476329340980) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1080992561886003306) (lf 3288719399) (lf 3288719399)) (lf 1008925627905540248) (lf 3375413)) (node (node (lf 5435957257) (lf 8265042165009354391606) (lf 5435957257) (lf 5435957257)) (node (lf 2039991) (lf 1130500274231050272) (lf 2039991) (lf 2039991)) (lf 1876069) (lf 94561892663303)) (node (node (lf 10268893321) (lf 1035951066443415610) (lf 10268893321) (lf 10268893321)) (node (lf 5973352521) (lf 7969669061156398088212) (lf 5973352521) (lf 5973352521)) (lf 132507192090831) (lf 963853888913047576)) (node (node (lf 10773348923200854310916) (lf 8486511190180933402696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14027399313) (lf 2105533) (lf 1080969471201902620))) (node (node (node (lf 13221798021) (lf 8486367063997741006900) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1103463281961631756) (lf 1450033) (lf 1450033)) (lf 745557) (lf 3178833)) (node (node (lf 1543675923) (lf 8634058111277509328950) (lf 1543675923) (lf 1543675923)) (node (lf 8523358239) (lf 1130514568285077542) (lf 8523358239) (lf 8523358239)) (lf 16577781927) (lf 1053947875249963072)) (node (node (lf 119857170497674) (lf 8265042170506912530496) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979607107) (lf 7969786158045244817434) (lf 58829979607107) (lf 58829979607107)) (lf 1657386792661942320) (lf 8855464059666025971736)) (node (node (lf 12282355879) (lf 1080981565829988436) (lf 12282355879) (lf 12282355879)) (lf 981902380672499858) (lf 3350935) (lf 126450682986524))) (node (node (node (lf 352267) (lf 8265123228703135580212) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 1130496974890811412) (lf 16174686381) (lf 16174686381)) (lf 105785658228184424664121374) (lf 3359083)) (node (node (lf 83572884127876) (lf 900825483422728250) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 1130525564072607792) (lf 14161584323) (lf 14161584323)) (lf 131407411962059) (lf 83566776254488)) (node (node (lf 1318945) (lf 8412697187890150195264) (lf 1318945) (lf 1318945)) (lf 129756332327052) (lf 2056371) (lf 1035926877187244060)) (node (node (lf 1400875) (lf 1080990361923141716) (lf 1400875) (lf 1400875)) (lf 14430134423) (lf 3211543) (lf 123153758814236)))) (node (node (node (node (lf 286739) (lf 94566456393772) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1080983765792981082) (lf 95119232770189) (lf 95119232770189)) (lf 48933972287513) (lf 3162411)) (node (node (lf 1695889) (lf 1080963973643714614) (lf 1695889) (lf 1695889)) (node (lf 3691307031) (lf 1130494776270176282) (lf 3691307031) (lf 3691307031)) (lf 1153045214162190496) (lf 3416479)) (node (node (lf 48930482233367) (lf 131948912214074) (lf 48930482233367) (lf 48930482233367)) (node (lf 15503909071) (lf 6124985642184786214924) (lf 15503909071) (lf 15503909071)) (lf 69826572574827) (lf 7896071238244798824472)) (node (node (lf 6644097059) (lf 1026930672914825288) (lf 6644097059) (lf 6644097059)) (lf 12396644407632502259728) (lf 16577650871) (lf 123151745237020))) (node (node (node (lf 1409359877) (lf 981883680853540916) (lf 1409359877) (lf 1409359877)) (node (lf 385067) (lf 1130485978969063432) (lf 385067) (lf 385067)) (lf 1794139) (lf 3359035)) (node (node (lf 9731940489) (lf 981884780365381686) (lf 9731940489) (lf 9731940489)) (node (lf 2040001) (lf 1130522264463933472) (lf 2040001) (lf 2040001)) (lf 125909316706469) (lf 100064886734902)) (node (node (lf 119307817394313) (lf 125352782102586) (lf 119307817394313) (lf 119307817394313)) (node (lf 14027399365) (lf 7969741118750436147220) (lf 14027399365) (lf 14027399365)) (lf 131407411994799) (lf 1080947480969510936)) (node (node (lf 12148121765) (lf 1008916276150272072) (lf 12148121765) (lf 12148121765)) (lf 132506252353737) (lf 1153058959936815292) (lf 963880277192015900))) (node (node (node (lf 319495) (lf 8265042163909842763828) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 1130491476795719692) (lf 62126769446929) (lf 62126769446929)) (lf 696349) (lf 3391829)) (node (node (lf 10403094675) (lf 9150593966940080570422) (lf 10403094675) (lf 10403094675)) (node (lf 11732696716321784971294) (lf 1130525563401519142) (lf 11732696716321784971294) (lf 11732696716321784971294)) (lf 8121098343) (lf 123154631229524)) (node (node (lf 1946378253) (lf 900825487046672448) (lf 1946378253) (lf 1946378253)) (node (lf 14698504387) (lf 7969741125347505913888) (lf 14698504387) (lf 14698504387)) (lf 1085498367919390896) (lf 1053925884144992280)) (node (node (lf 127005875364007) (lf 1026940568519524436) (lf 127005875364007) (lf 127005875364007)) (lf 48933972254741) (lf 3227913) (lf 1008923970718318620))) (node (node (node (lf 1400971) (lf 8486511179185817124916) (lf 1400971) (lf 1400971)) (node (lf 16174686353) (lf 1103496267847827476) (lf 16174686353) (lf 16174686353)) (lf 123710025162959) (lf 3260783)) (node (node (lf 84022336846697872777953286) (lf 1008911876090232890) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1859779) (lf 1103500669518282826) (lf 1859779) (lf 1859779)) (lf 9224444023324234498218) (lf 1080947480969052184)) (node (node (lf 53330676293657) (lf 8412724209487914467392) (lf 53330676293657) (lf 53330676293657)) (lf 7449747535) (lf 9224480056518695862450) (lf 100059450884124)) (node (node (lf 90067113590792198824411146) (lf 128651317035092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9076798002144061571222) (lf 3326231) (lf 1080990361923141660)))) (node (node (node (node (lf 1204357) (lf 1053936879261270060) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 9150639026026098540640) (lf 103915460010125) (lf 103915460010125)) (lf 66526963769369) (lf 3309867)) (node (node (lf 113261375783050) (lf 8043645207327418089526) (lf 113261375783050) (lf 113261375783050)) (node (lf 16577388711) (lf 1130514567479771162) (lf 16577388711) (lf 16577388711)) (lf 15504023779) (lf 109960491499548)) (node (node (lf 48930482233353) (lf 1080981565829988410) (lf 48930482233353) (lf 48930482233353)) (node (lf 126458200178888) (lf 7453151215494289850380) (lf 126458200178888) (lf 126458200178888)) (lf 69826438324327) (lf 900803493995544600)) (node (node (lf 12013854883) (lf 1117002666804412488) (lf 12013854883) (lf 12013854883)) (lf 12396716473473078722576) (lf 1153058410315284696) (lf 136347495383068))) (node (node (node (lf 4630814725) (lf 1053941275965210676) (lf 4630814725) (lf 4630814725)) (node (lf 909359) (lf 1130494775062216712) (lf 909359) (lf 909359)) (lf 52232909840411) (lf 3309887)) (node (node (lf 10805715081) (lf 1080963973643927606) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 1130496975964553252) (lf 12953559213) (lf 12953559213)) (lf 9003074083391570215076) (lf 119856096297018)) (node (node (lf 1269787) (lf 1080992560946430010) (lf 1269787) (lf 1269787)) (node (lf 14027399305) (lf 7969930269934786052116) (lf 14027399305) (lf 14027399305)) (lf 1080995317913600174) (lf 8412679151501408124952)) (node (node (lf 15369281669) (lf 9150639012831959007304) (lf 15369281669) (lf 15369281669)) (lf 8855446076609906933904) (lf 17249018081) (lf 1035937872303685660))) (node (node (node (lf 9740205138888510980100) (lf 981883680853753908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161333678096) (lf 1130500272888872972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 69825498701903) (lf 3277151)) (node (node (lf 12013756563) (lf 1026920779055136822) (lf 12013756563) (lf 12013756563)) (node (lf 12953559201) (lf 1130517867088445482) (lf 12953559201) (lf 12953559201)) (lf 8121000009) (lf 1117012563684425818)) (node (node (lf 270367) (lf 1026926274868314176) (lf 270367) (lf 270367)) (node (lf 14027415749) (lf 8191327234213792120864) (lf 14027415749) (lf 14027415749)) (lf 679987) (lf 819754091852234780)) (node (node (lf 1450151) (lf 1035951066443415636) (lf 1450151) (lf 1450151)) (lf 52232775720983) (lf 3244301) (lf 1026940568519524380))) (node (node (node (lf 80999653353768227677749252) (lf 8855464075059188760628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 1130488178931875862) (lf 3959857203) (lf 3959857203)) (lf 1843297) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 1080969471201902650) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369543875) (lf 1130522267685158992) (lf 15369543875) (lf 15369543875)) (lf 16175177963) (lf 8486313005409049673752)) (node (node (lf 123705863905425) (lf 8634103152771341254720) (lf 123705863905425) (lf 123705863905425)) (lf 14027448523) (lf 2023543) (lf 1008906378532012060)) (node (node (lf 783720904639398026) (lf 9150593984532266614870) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526426882133) (lf 3277083) (lf 136347898544156)))) (node (node (node (node (lf 1335435) (lf 819754093865517108) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1080989263351119972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123709622509721) (lf 3244337)) (node (node (lf 3288473613) (lf 8633941017687197483062) (lf 3288473613) (lf 3288473613)) (node (lf 1499317) (lf 1130534358689366042) (lf 1499317) (lf 1499317)) (lf 15772475619) (lf 126450682527755)) (node (node (lf 84122774184073) (lf 1053962166686400570) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120437257) (lf 8781316788803793485836) (lf 44535120437257) (lf 44535120437257)) (lf 110621361578709332567638062) (lf 8486403077401597247512)) (node (node (lf 1351717) (lf 8634040106774604464200) (lf 1351717) (lf 1351717)) (lf 132505178595529) (lf 2056429) (lf 1008911876090232860))) (node (node (node (lf 10000375941) (lf 864790090139303988) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1130517864806744072) (lf 11745452199) (lf 11745452199)) (lf 1126021967331868826) (lf 3547567)) (node (node (lf 14027071633) (lf 963870384271835190) (lf 14027071633) (lf 14027071633)) (node (lf 4362559519) (lf 1130525563267301412) (lf 4362559519) (lf 4362559519)) (lf 16040911075) (lf 128652189450298)) (node (node (lf 85232590831888008332066826) (lf 136347898544186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119311039013001) (lf 7969714100451206758426) (lf 119311039013001) (lf 119311039013001)) (lf 7584211025) (lf 8855419023669752184856)) (node (node (lf 10847144907794593103878) (lf 1008923970718318676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134467) (lf 3187075) (lf 117653516222492))) (node (node (node (lf 13490135177) (lf 1053941275965423668) (lf 13490135177) (lf 13490135177)) (node (lf 16174686383) (lf 1130534357749841932) (lf 16174686383) (lf 16174686383)) (lf 69825364451407) (lf 3391845)) (node (node (lf 46731190542357) (lf 8855491097756464660534) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 1130511270421233712) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 128651317035019)) (node (node (lf 6375596059) (lf 105561572671552) (lf 6375596059) (lf 6375596059)) (node (lf 129756332376260) (lf 8191327254005001420868) (lf 129756332376260) (lf 129756332376260)) (lf 2056439) (lf 963869282075574300)) (node (node (lf 11879620745) (lf 123153758814292) (lf 11879620745) (lf 11879620745)) (lf 14967054551) (lf 3260687) (lf 1026943867054456860))) (node (node (node (lf 253969) (lf 1053941277307781172) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 1130500273559961622) (lf 12282388643) (lf 12282388643)) (lf 53332287299617) (lf 3375481)) (node (node (lf 100065759912082) (lf 981894675969933370) (lf 100065759912082) (lf 100065759912082)) (node (lf 15369543813) (lf 1130534362850115672) (lf 15369543813) (lf 15369543813)) (lf 16175177957) (lf 8855256894083166552088)) (node (node (lf 123158188531864) (lf 1035933475868033088) (lf 123158188531864) (lf 123158188531864)) (lf 1695947) (lf 8121147447) (lf 1080963973643681820)) (node (node (lf 1417261) (lf 1035945570495938646) (lf 1417261) (lf 1417261)) (lf 53332287348761) (lf 3178789) (lf 981879282807029804))))) (node (node (node (node (node (lf 548869) (lf 8633941012189639344172) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 1035947769519194202) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526963769429) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 1026920777309962294) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347742228) (lf 1130534358420930582) (lf 169328347742228) (lf 169328347742228)) (lf 1013431976446263456) (lf 3539321)) (node (node (lf 18143619768341) (lf 123151745450042) (lf 18143619768341) (lf 18143619768341)) (node (lf 15503909065) (lf 5682263784414951669772) (lf 15503909065) (lf 15503909065)) (lf 1941677) (lf 1053925882802421784)) (node (node (lf 2885984291) (lf 963880277192114248) (lf 2885984291) (lf 2885984291)) (lf 16040845519) (lf 16712130775) (lf 5637619740))) (node (node (node (lf 873787397950750852) (lf 864790088797077556) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 401455) (lf 1117021358905032810) (lf 401455) (lf 401455)) (lf 1117015867454570648) (lf 3391797)) (node (node (lf 3288604689) (lf 8412616117599299239990) (lf 3288604689) (lf 3288604689)) (node (lf 1581237) (lf 1130511269347491872) (lf 1581237) (lf 1581237)) (lf 6778806309) (lf 1053936880133685292)) (node (node (lf 119307280507017) (lf 123153758814266) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933703852041) (lf 7969687075554907602964) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090799) (lf 1008889885857841176)) (node (node (lf 11611185315) (lf 8634085142770878251080) (lf 11611185315) (lf 11611185315)) (lf 16175079633) (lf 2007277) (lf 1116998268757737500))) (node (node (node (lf 7231862348606289805445) (lf 8633941016587685855284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605713) (lf 1130484879725854732) (lf 35737416605713) (lf 35737416605713)) (lf 745501) (lf 3244369)) (node (node (lf 1812111379) (lf 8855419040162426601526) (lf 1812111379) (lf 1812111379)) (node (lf 8523309111) (lf 1130517866820010022) (lf 8523309111) (lf 8523309111)) (lf 1108016365720846502) (lf 1080969471201902599)) (node (node (lf 18143888236565) (lf 8412616123096857378880) (lf 18143888236565) (lf 18143888236565)) (node (lf 12175256455500754599946) (lf 7969903251635556663322) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507191877809) (lf 1026904286380720152)) (node (node (lf 15503581351) (lf 1117010363385823316) (lf 15503581351) (lf 15503581351)) (lf 5704933397) (lf 3514795) (lf 131948912214044))) (node (node (node (lf 614411) (lf 8855419039062914973748) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 1103478675661520916) (lf 132504104607917) (lf 132504104607917)) (lf 105785658228184424395685918) (lf 3391851)) (node (node (lf 98966248267922) (lf 105558753935418) (lf 98966248267922) (lf 98966248267922)) (node (lf 15235326147) (lf 1130534360165761072) (lf 15235326147) (lf 15235326147)) (lf 131407411962027) (lf 981868287690506264)) (node (node (lf 35736342732825) (lf 8634058116775067467840) (lf 35736342732825) (lf 35736342732825)) (lf 1695823) (lf 1859795) (lf 1053941275965161500)) (node (node (lf 32438747504683) (lf 126452293746772) (lf 32438747504683) (lf 32438747504683)) (lf 16577716439) (lf 3227927) (lf 1035953265466703900)))) (node (node (node (node (lf 548883) (lf 8634103141776224976940) (lf 548883) (lf 548883)) (node (lf 103915460059277) (lf 8486529217773582450784) (lf 103915460059277) (lf 103915460059277)) (lf 66526426865689) (lf 3195179)) (node (node (lf 1433739) (lf 1116992771199549494) (lf 1433739) (lf 1433739)) (node (lf 12282388647) (lf 1130496975293464602) (lf 12282388647) (lf 12282388647)) (lf 1859683) (lf 3359103)) (node (node (lf 48929945346057) (lf 136347495596090) (lf 48929945346057) (lf 48929945346057)) (node (lf 117661570236610) (lf 6272559594774731063308) (lf 117661570236610) (lf 117661570236610)) (lf 62129856929871) (lf 8043645190834743672856)) (node (node (lf 11208532131) (lf 1035937872303784008) (lf 11208532131) (lf 11208532131)) (lf 12396716465226540187664) (lf 2039929) (lf 125351036928028))) (node (node (node (lf 2483101701) (lf 1008905279020417076) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 1130488177992351752) (lf 7449468971) (lf 7449468971)) (lf 6376087627) (lf 3211583)) (node (node (lf 10805715085) (lf 1008906378532257846) (lf 10805715085) (lf 10805715085)) (node (lf 1116998272919437464) (lf 1130525562998865952) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 1099008066820260036) (lf 1053942375476805643)) (node (node (lf 14563942553) (lf 1053968763756265530) (lf 14563942553) (lf 14563942553)) (node (lf 14564270277) (lf 7969759133148945661972) (lf 14564270277) (lf 14564270277)) (lf 1080995317913796814) (lf 1116976278525345816)) (node (node (lf 11611185285) (lf 8486529204579442917448) (lf 11611185285) (lf 11611185285)) (lf 123709085524113) (lf 8523735135) (lf 981894675969933340))) (node (node (node (lf 1122313) (lf 8486403092794760036404) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 1130493675819008012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1826911) (lf 3359063)) (node (node (lf 10403111059) (lf 1008906380545622070) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 1130534359494672422) (lf 1581121) (lf 1581121)) (lf 7584145481) (lf 125353654517844)) (node (node (lf 18143888187405) (lf 963875879145603136) (lf 18143888187405) (lf 18143888187405)) (node (lf 15772246211) (lf 7969759139746015428640) (lf 15772246211) (lf 15772246211)) (lf 9445818464107209818288) (lf 1080947481909264408)) (node (node (lf 1035927981531652258) (lf 1080983764853276756) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5704818709) (lf 3260681) (lf 1026938369496236060))) (node (node (node (lf 1663115) (lf 8855446060660679245876) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 1130517865612050452) (lf 132504104607889) (lf 132504104607889)) (lf 123160269373646) (lf 3285391)) (node (node (lf 84023517438318590189256710) (lf 1026926274868150330) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 1130522267282505802) (lf 14161633475) (lf 14161633475)) (lf 9224444023324234301610) (lf 83571339657240)) (node (node (lf 87045020344130017658339344) (lf 9150593972437638709312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6375989323) (lf 2040053) (lf 864791188308672540)) (node (node (lf 90068884478223274941366282) (lf 131949851967572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1777753) (lf 3490073) (lf 126452293746716)))) (node (node (node (node (lf 1335429) (lf 1080958477025542188) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1117015861346893920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526426767385) (lf 3375405)) (node (node (lf 1187857) (lf 8265006136212335362102) (lf 1187857) (lf 1187857)) (node (lf 16577388695) (lf 1130517866014703642) (lf 16577388695) (lf 16577388695)) (lf 15772459235) (lf 9328820252)) (node (node (lf 10330573015638421454868) (lf 1008926169741606970) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 126458200178882) (lf 7674512144379207122956) (lf 126458200178882) (lf 126458200178882)) (lf 69826438324303) (lf 7896107267041817853976)) (node (node (lf 15235080355) (lf 109959619182664) (lf 15235080355) (lf 15235080355)) (lf 14027448521) (lf 2056427) (lf 8456192028))) (node (node (node (lf 9463472261) (lf 1080962874132086836) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 1130496974085505032) (lf 11879702699) (lf 11879702699)) (lf 122610245066955) (lf 3350935)) (node (node (lf 11879456905) (lf 1116992771199762486) (lf 11879456905) (lf 11879456905)) (node (lf 12685058221) (lf 1130500274499485732) (lf 12685058221) (lf 12685058221)) (lf 1099008066820014244) (lf 123154631229498)) (node (node (lf 50031738724379) (lf 1117021358502264890) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564270217) (lf 8781623037976501747732) (lf 14564270217) (lf 14564270217)) (lf 1080995317645164718) (lf 8486466127796380549144)) (node (node (lf 8412526040113556504708) (lf 1053952272424058952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 17248952545) (lf 1080973869248479260))) (node (node (node (lf 9740205143286557491204) (lf 1008905279020630068) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124835161333661712) (lf 1130514566540247052) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 69825498701855) (lf 3318163)) (node (node (lf 14161240211) (lf 8634112154473037873206) (lf 14161240211) (lf 14161240211)) (node (lf 12953460897) (lf 1130522265135022122) (lf 12953460897) (lf 12953460897)) (lf 8121098313) (lf 119856096591962)) (node (node (lf 6375612447) (lf 1035933474257272896) (lf 6375612447) (lf 6375612447)) (node (lf 14027415693) (lf 8781623044573571514400) (lf 14027415693) (lf 14027415693)) (lf 1666396739890462770) (lf 864790088797028380)) (node (node (lf 11879637129) (lf 1053965465221333076) (lf 11879637129) (lf 11879637129)) (lf 12618104422856315822162) (lf 3162383) (lf 1080983764853276700))) (node (node (node (lf 9887652990688889487364) (lf 1026919679543509044) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1130491477466808342) (lf 3959873587) (lf 3959873587)) (lf 53332690018385) (lf 3539313)) (node (node (lf 118207768879251) (lf 1116998268757737530) (lf 118207768879251) (lf 118207768879251)) (node (lf 15369576645) (lf 1130525566220091472) (lf 15369576645) (lf 15369576645)) (lf 15906726117) (lf 8855247886883911794712)) (node (node (lf 123708011454617) (lf 1026926276613275712) (lf 123708011454617) (lf 123708011454617)) (lf 1712335) (lf 8523817079) (lf 1026920777309929500)) (node (node (lf 1053937981860438154) (lf 1008923972731666518) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 48934106603545) (lf 3178785) (lf 8043600165833586163756)))) (node (node (node (node (lf 1597579) (lf 8412535051706494795828) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1053968765098475622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119311441666201) (lf 3260721)) (node (node (lf 5435957261) (lf 9150449851752004452406) (lf 5435957261) (lf 5435957261)) (node (lf 12282405017) (lf 1130493677161185312) (lf 12282405017) (lf 12282405017)) (lf 15504007363) (lf 126453166161948)) (node (node (lf 88520954929289) (lf 1080983764853276730) (lf 88520954929289) (lf 88520954929289)) (node (lf 5973286981) (lf 7969687071156861091852) (lf 5973286981) (lf 5973286981)) (lf 110621361578709332299202606) (lf 8855337958876459368472)) (node (node (lf 55528894341157) (lf 9150548940839411433544) (lf 55528894341157) (lf 55528894341157)) (lf 132506252353743) (lf 2056381) (lf 1026926274868150300))) (node (node (node (lf 11074117765) (lf 8043645206227906461748) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 1130522262853320712) (lf 16040452267) (lf 16040452267)) (lf 1126021967331803290) (lf 3162443)) (node (node (lf 14027202705) (lf 8265123229802647207990) (lf 14027202705) (lf 14027202705)) (node (lf 8523358267) (lf 1130534359360454692) (lf 8523358267) (lf 8523358267)) (lf 15504007335) (lf 136348770959418)) (node (node (lf 85232590957989897410068490) (lf 900825484228100160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972891882211803272) (lf 7969741122048971030554) (lf 972891882211803272) (lf 972891882211803272)) (lf 7584210993) (lf 981868290106933272)) (node (node (lf 10847144912193109417990) (lf 1026938369496236116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14430134419) (lf 3260675) (lf 119852807913500))) (node (node (node (lf 900803498022609028) (lf 1080962874132299828) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 132504104607919) (lf 1130488178797658132) (lf 132504104607919) (lf 132504104607919)) (lf 69825364451359) (lf 3457381)) (node (node (lf 46732801155093) (lf 1053942376819408950) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033730115) (lf 1130514568956166192) (lf 5033730115) (lf 5033730115)) (lf 61030076604459) (lf 128652189614186)) (node (node (lf 253975) (lf 8412679173491640680512) (lf 253975) (lf 253975)) (node (lf 114362766885004) (lf 8781623064364780814404) (lf 114362766885004) (lf 114362766885004)) (lf 2023651) (lf 981883680853491740)) (node (node (lf 1351817) (lf 1035953265466703956) (lf 1351817) (lf 1351817)) (lf 122610110881943) (lf 3293455) (lf 1035951066443415580))) (node (node (node (lf 647185) (lf 1080962875072053300) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 1130514567211335702) (lf 12282388627) (lf 12282388627)) (lf 123710025179345) (lf 3408249)) (node (node (lf 117657945956498) (lf 1008916274136809530) (lf 117657945956498) (lf 117657945956498)) (node (lf 1026930679425286276) (lf 1130534363252768862) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974509) (lf 864774695634288664)) (node (node (lf 123158188531856) (lf 8855491103254022799424) (lf 123158188531856) (lf 123158188531856)) (lf 14966972619) (lf 8523800679) (lf 1116992771199516700)) (node (node (lf 26941055131685) (lf 1080981566769725526) (lf 26941055131685) (lf 26941055131685)) (lf 66526426882121) (lf 3195173) (lf 1053936877918699564))))))
set_option maxRecDepth 524288 in
private def p23196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67c41a82a7053a23cc35cc2c1111509de5df82768c87165c35e8bb88c4f189c14142779522079c2cb86bd03fa190c0458277151607fc1028a8f149607e400b807a84ef079c54886430b2e1af40fe81d103be28bc0518277151a024c54882270b2e1aec35c8939151e090c0c481f30c22183c33d868b0c0a186c5dd8c07058212e4411c2550a7614ba321c2270b2e079c35d86bd0d7224e40fe81f7151e07fc6298a8b145e07440518a8d031207cc308860f0cf61a2c302861b1776301c16084b90976095454e853b0a6109e613a828284ef06440fc41e783fa165c0f3827705160b1c15d86df13022efc54781f90042064c546828d055603f453a427784ee18b4348862504f2190c15f88228c87079c0fe85970dbe287c5db8a8f0c86060c0fc48238ab2158c2ce859710460a8414e8847050606742588c5e904715642b1859d0b2e22744118283033a315a13cc1e704f2234213bc1e7056609e413b88d184ea190c5db8a1f057e165c4118597108e0a7444e464383fa16642cd859d0b2e2a3c03681f903ee00940c881930126088411b823f06a62a2c5468a91153a2a54102804d0376019c1b88a4b0c12195c2ef864306920b7c549835b152e153c0558541010e0b2451241e783ce2efc62d8a1b057e234462981d103b628bc5468a910092028c5dd82010c12180452586570d12174430c82550a862a5c1ad8a93064600c402a48d1951615642b1859d0b2e12c462f889d11a2067c4114c5f85420a74423819f12e9286e2ac85630b3a165c46f8c5f15160a7450d4c5f8b2e166c2ce81db05420a8c5488981040209241688a4b144a2a240578553074e060262dcbbf03fa167c2cd8597058e0aec4c08c5b03b60a9c1558a9105b621f43a6820114962eb462eca5f13db037c4f64c5b8ab2158c2ce859715160a9c50dc87d033e12c450d4c5989a6286a62bc19f0962234250fc5590aca158c2ae859d0b2e237c14c82a503a2072451384b1143e31562658a1a98a707840ef8a9103fe2a2a411c2a1054e208a5d6c0af17592dee54784df1529117e5bd8a2e82730d9c1c0837b070e04e45da80ab15ee2bac21a8a96827304e422f8a9a98a3154c29a4c4f86f60252626c36f1859312e0568c0e94c329846258a47028e292a625c14f0292297a530ca611512052c5264bd7810e2f5c3074c418d12183246ecc4111ba294a624c5990b2e2e645694c47859e0952622c67b0c09310e53d8a65146e042608480ec988308141008ab4987f17e42e6c67b0b9900b6026802c987b137c5624c3b8b32165c1b88c2c9873012c0438bf101e930de198805e986b02f4619c483030130c61718364985f165c5cc4c2d97322b12615c0a7014628c2527c60f17f2094246ec1ff149d235e2cb88df11ba144446b402d805a01425d9cbb304a130a62cb85991731309e1458bba984b2ffc57b4c238a22142c5054c2181662f4a60fc011068d3076032804d0312301c60dc1ef0c063066345860e982f00dc5e34bef97de181260ac04d180d304e059807a9823175c34485d2981f01a401b807a981b165c499850d125d171604385c50bc1302e2ed80869813060c0fd4c07831206f2602c02103f5300e2cc859706e230065cc8ade976f01ac5db4bff870616641f4847297fb2e6454a4bfb80a2000c076425381560db41294bf98d16186a5fbc06f06ea0252310c621010d2fd633d85e692f7165c4c1897f0a2a25ea5f9c59d0b36152a5f8c5e717df19ec2ed46218bba2e440764253810e15042ef82530b87170c3104bed80c601945474beb8156028c51e4bad80d22eb25f4c6890bc52ebe0288087175e172a5f3c53f04a92f9633785f497c7165c0c981fa972f2e5c1274bc9979218025f0c15901d92f7e344860097bb1a2c2f84bdb843e06440fd4bd9810e17c45ebc68b0bb12f560438baf0bed2f4e01f807a97a306ec5e7c5e90cde181a5e6c0ed00a22f2e2f18bc98d12172a5e3c33500bd2f161bb80949787170c3044ba98b32165c5d446678d1a199a5e0c609010e170c2ef4bb78b322eda5dfc599028701ac0a14bbd80d62eda5ddc18903752ee62cc8142976f033c0a24bb5849e2ece0438bb18c322ebe34485d68b7b16642cb80ab049e18642de85d7010e0da45d44bad807a01ea5d5c5990b2e0dbc5d4cb9915e52e9e227848a974b158c2ae81c9098d2e8e03581448d1f0e0c2424197874215220cac195032e15b22cac5950d1d2e8613a8b9f8b260a14313c67f0b931a3431345958b9219f42c9456f8ade16cc2ca4b9d8aee164a2f7c2730509171e2e385ee8c9f15bc2ca426f8d22193a12fc26f04be02525cdc3e907c603625ccc06f06fa0ba41a94b978c022e56344861897270c442c4830e972319bc2f44b8f8122009a5c6c58906fa0c425c5c37d061d0cf605e812d067a017a08fc0b5023e05e25c4c55f0ace0fb25c3c36907212e1605a811f02f50cee05a812d0676017a5c1c42d16e62dea329c6890ca52e062408b7f86f20ed249cc59712712df6344864496f728ec21a8a4096f315cc0d984b696ef05e40bd85bb0b592dd61bb832d05c20c425b5c37716d52dce240837908dd2dc61bb833506212dbe05c83398672017a5b6c377066a0c3a5b5c33507691976346865c96d3130c5b0439b87360ebc04a4b678d221a3a5b2c57b0806164a5b1c57d0b252d860c9823d039d) (ReplayFast.packedGroup 6 0x10c42198af098c701242cb868303f62b340c8823118c62af2647c0a30132295235bc47b0d6d323656f8ad30b3e166c2ce80bd01662aa416d8c8b94ae0874644c2010ff5320e2cf859d0b2e01b40fb81fb012a06446414c538092314a643c53b04a932161d58094990702cc10f4c818a7231fe25c88de98c7021c0178c6298fb2b645298ad5086a0d5c5694c7b95a2151c56a4c79950e0324158813e98ef29fc63acc59069531ce1a38c48944b16bc51245e18bc2021a638ca8706e229fa637c6c5144e31aa636c6c5144e27b2635cc4906e22b6a634cc49086a2b62633c5af059931960438c638bae1a242e5805494cb2a8c0a38a6498c3012408580ee98bf04e45bd8a9c8697137c1a549ed845a27b23a6c47b0e9931763448645071d316e2e68646944f165c5134c59845a0ac40078011027e0d140f94c578b5e032421a813d089611924c0c4331239144e2cb850f0a2626020b7c10b02dd31562eb808698a7001402a47fb85a20ac43fd4c4d97da2a3c0c488de97fb16642cb836f17f9306e04382d117632ec412a4c098562245a5fdc23504622b3a5f7cb9915e12f8e168896a8cf3172c33c4bd5898e0c525e0c4df1239237e5e081bc91a316642cb837111bd1a3646880868cf30c4418c80548aaf1a3433c85569253166449482bb0582248244ac599112a25ac16388ea972b01245ca4bd385620b2a5e6c5cd0c392ee6170830e9757012402c4b95805e01425bec10b014208944ba4a8395b61b0c55f4a27898614e2512c4df15e1287e02480310646014a50dc5990b2e31324f6c23515b525fe168825492f311ec1c94975809224e432b8609037600340028bcc927301242e885eb17f524de1b98baa925f2fbc0df49298b32232415f888491bf2e6455448d18bba2276337863290fb16642cb836f173229fa423c36f010d20d61468a7c8d7303240ac806505620a3409d86b917ea17ca40ac1c511e5204e2ef81ed0c2b195c30a4811847614e2407c80f15391b0e0c886c2901f0ac456d420b80d2165c10581f6900f304404347f98bb2021a3a6c08707262df42eb46df8476152236ec2b115a11b1603686828c7318e416946c38b2e01b410481f88c5b190c31646bb91b20b1c51046b9819203b2357c06503d91a9e32680868d07165c341416f809202840a9816f01da2fd42fc421180d202c41088bd28c730b2431c45c58b8a192a341c193047a07ea2e0c6570b811a065ea81708c9b19bc2ee46438c8629dc08a8a2c8c87043c0868a308c5b2a0c556810b147d18362a385348c032fd430842c98d061a02159c5df010d0966346864c83cf09d4142413983ce096409c8601177107161678597056504e62cb81c502720b3c159c2770d7224e209cc1e7038a190c12c8a91044e167c2ce8139151e2fb43628219151a077c0c48a2f03de028c129c60d172a093a09cc59b0b3e09640e282b305b60aac15381391522079c2cb823d047e2a3454e804d0c5a094c43e874d11be0a3453a80fd01963172129c2270b32165c16382c90b5e1abc54d825316e62a5a159c5970d4d071609c82591522089c0f385650aba165c14581c5151a0a6402682a1053a0a8c35d81e5047e2a741598a8905a226042d787f885672a7454882270b32165c31682b313020b242d78a9b16e62a5c36182528c5b2a7454885990b3616742cb89390b5e2a6c5b98a970a9e18962a089348567165c15f887d0e9a09d4159862d0d2218944f682848d7701345478bed0312306c5dd413984b2079c35d813915191aee300859717c61b1435d87ff102a0afc15088068d77167c2ce86ba8d8b167c2ce86430d77074410c46a784ee23ca321c597101e1ffa09cc1e704b218042cf859b0372190c16782db05420ab415581388c03167c2ce859700da01a410e86a68273013412c8a91044e079c2cc85970d761b1446f86af118a204430086890c32093c04b80ab012a2a5c09c8b73153a16bc54d46c58d760964548822703ce167c2ce8597058e0a3440a8a2714ea03f401081fb151e086460e81b118a91aee12c8a91044e079c2cf859d0b2e1ffc4458937051a29d407e802103f62a3c10c8c1d0362132c4944643951a0964548822703ce167c2ce85970c862a2436289390ffe1af435d88f30582222c4088605054619ec30881f1151e07ec0c8821f015e05e2362c64315122a3412c8a9103ce09dc15186c5012e05e2362c2770516013411385970d8a0afc15e86df1022182430086570d12177c30c82510a76204c36e80869027165c1b380950a6a02f454e836d152d2046026859710211b1602685970d8a093c30e867b0c0a20465dd81bb18122a3a321c643151a013412c8a91044e079c2cc859702aa0b4405386c312ce26045da845d0ff32ffc54d4643951a15942ae859714ea0a641468277111509660f386430b2e1fe4132826104ee096415f8a250ab2158c2ce859703b60a942588c59144d1fe63218597102a0afc163880705421fe2407c815058e1fe213bc59704ee0aec163898084ef165c46f82bf113909662cb85630ab2076c2ce84b1101e07542ae880712ea099412c897f099209dc4bc480f84c20ab41358811101e134c40946438b2e1ffc13282590b2e24d42ac85630aba16740ea81db096224a4264892f04ef131c1c2853483cf09dc0f389390ab2158c2ce85970c86076c54584b11252)) (q (ReplayFast.packedGroup 6 0x2ec63dc06d046e0252639c5990b2e08ec5cc8ca918f629e615886b494cb0e0c00848fd99620d1a008c011027b16642cb836b06d22fba008c15b027a04ec03180490b3223f45fd80870bba19bc32a8011159a2b3c2d789210dae1194158847b15822a8411b82dd81760252008c5970b322e64031815b0092021c2ec868b0c8204ec639832700220b74158892114f2056c031813b0bb21a2c2f882b1027e030c6048c7915fa048c1f080fe85bb176434586410276018c53240118632018c0ad804905ba004463f831098e7165c2cc8b990bb21a2c32085f10bae1a242e5815b0276018c0248cc918e60ac4490813f0006014c0828cc514f30d2c53c4cc5998a3022639c5970b322e642ec868b0c82056c09d8063150631cc11b83470cf1331605d8cc691fb056c09d8063009216642cb823b0a6a14e429d84b918c633145668ac1065208b41588087124223f42eb83070d12244c3228453072533160ad806304620ca4661c049010e175c34485cb00aa001446f4c638b2e01b40fb8269012904f61b3813b00c601242cc859702b60e145fd80870bb21a2c3208b99159604f453282b10696248453cc5af15e129961c4859d068e2994624413d809204ec1c2836700c6056c5fd80871596176434585f10bba19bc32a85970b322e6453c8c63064e0c642ed867b0c0a0b740078011027e0ac409e83d3062612e40de413d82b60d9c04980910b2e32542348a8515b22bec0fd83e1198a04f2565c5d90d16183c2f8815b00c62ea45418c59199529e60ad836700c62b345628acf0b5e119423a847b08ee315c5508acb14f2048c6614c638b2e16645cc85d90d1619041c4813b0b3616746648ccb18c616bc50589a3060a281c28585491419318e0ad83670126024409d806318c5332e2ec868b0c820d9c09d8063068e2ea2631cc6315e20d2c56c44698b5e11a2664c5d70d12172c6584cc785ae05e2604c3890b36122c09d859915fe2ac4541847b18113316010812301fd330e04682d7030129961058360827b04f409480fe827b056c049809100c6165c01080c3019607ec09f813d05622992660c379012932fe2fb81729973021c5f880ee98a332a4606c06906c12bbe2cc859706a701bc1a94431981a24c209dc4310b3215942ae85970276025c05080a30132029449a86bd05622bbc034838315ea30a46288b7315522a845ff8c3f053229dc5588cb3851a137c4454c51889e15942ae859715d630945408ac705320a3461f888b09be2be257ac23901292bbe2cc8a5916e6293249ac599154a2dcc57046bd8b320ea45b98aa3041629321d4ca5904162b52124cadb0416297209dc5990b2e2e6409d41f18b3616742cb838906da2ea40b7c24118a104ee0b782b102b610c403180490b3232e41b3847308de0f4c23a81f117fe0f7453f8aef0192043c07785e30bce1a2433d85f70be604ec1248ca315e60db45758b73155205cc0a482d114ae2b7c03482391951092653f822d193a2b120f8c43102de32e42cc836708de11d423982b1045a056c031804f0b2e0dc41b483430d7a2bd46518cb715f22ffc1ee85e30bd22dcc1d383a90d1219bc558862d126a02542fb8613047205cc0f8824915cd2bd62cb86bd0b320d9c23784730aca157457a8c3f19662b3c5ff828d0532222a57ac44f0b3e16642b2855d0b36165c5ff83dd0532071447982db02ee2dcc3838a81021e2bd265ec2d111e532ee1d38552987f08ec654405980b230fc0b94cb982de08b40ad843100c601242cc80870bb619ec2f3843317fe0e0c53f847301920f4c1ee80ef021e2bba65bc599070611cc1e9804919660f7406480ef021e2bf2540cc25150132d60248c7e99672ffc5434c9582b6018c64a4c818092165c6404cb18092001c02a4ca586f20e1c57c416f8b32165c5cc815b08621664650816f194a0db41b88c6b17fe2bac036868318e22dcc61d828d15522df456f8237195132960b7823502b610c403180490b32021c2ed867b0bce32943628bff070629ec23980c907a60f74077810f15ad32960b7823500c6056c02480870bb619ec2f384310b3232bc2198bff0706329453f4caf809216645ff838314f211cc06483d307ba03bc0878aca995b012441a8ae314fa043c0794cab8306237a654c5990b360e0c239846f012a0f7405f80bb0919329e11a806302b616645608bff0706329453d416f886232842cc85650aba165c56d8af300da1a0c5678ca706d20d0c5ff8af905322a1c5b981c501920a34558888b026e05ba653cadb00da1a0c5678bfb02b6018c2cc8bff07062a1c652c47301920a341e98c389507176c33d86050bae1a242e58adb00da1a0c5678bfb0092165c5418237030a2e540fd81bb020a0084145828d01fa2a1a650c3871942328e1208a26994316641c3847302b631ec64d8bff07ba325c5608ad714f6327e0878c9d851a25d264dc22704622b0a64cc599070e11cc1e9815b00c62ffc64b8ac1192a29ea64bc59b0b3a165c11f85351906154a63dc599070e11cc1e9846f02b6018c2cd8597048a08ec29a854717fe0f7424680bb012a01b45698ac118f629ec1188369192b03241468c389927145449a420b846e082a648c06f06ea02fc04a4ab9805601da33cc0490b2e01b434181fb158a00940c1819104662ae4043802f0bae237c34484b90cf110c62cc85971732) (q (ReplayFast.packedGroup 6 0x2b1c56a823100da08fc0fd81f702b6177e0c181fd144d07c6007801115c204ec031804902b607c45738235010e17642ed868b0cf617c430786410bce048c2ef86c518ea2b422efc37715ce056c09d859b0b3a2b0c2ef8ae513db16bc2a585990b2e282c2b1855d11fb283428588c5898e281a0f8c011001e2b841bd8ca3001e0044570837b02b604ec03180491936021c2ec868b0be2183c3208123192e3164568400f8022166c2ce8389001e0d9c1b481f10aa60db41b48ba9027a0d9c09d85990aca15742cb8535047e31245cc8bff158a0a6453f838b85620a3444241238b32165c600400f871200442cd859d001e153c09d8063009216641c5812314121b144f6815b010e176c33d85e711fa1504462891f0c5a0ac4321847291fb003c50486c513da018c024813b02b6021c2ec868b0c82183c2f888fc9413056c0078bfb00c6012404385d70d1218641c583890022166c2ce854f027616645048541141a247c616c2bf04a928260078bfb00c6012404385d70d12172c0918ba9159e001c02a8319064e0c7457e8ae905c20c3c1a3c3d307c23254543400780c6012404385d90d16190409d8007068d048e0078a090d8a27b40ad80630092021c2ee866f0caa176434586410c1e17c4362808d001e04ec1c1862d024623f2504c15b001e0e2c5fd813b001e0e24008859b0b3a153c1c180930122165c50481fb03ee060c0fe8a27159e23145664a2780c6012404385db0cf6181409d8bb503760a2c4944a0980c6012404385d90d16190430785f1071200442cd859d001e153c09d862d118a23f65d48c5915b523162cc85410b5e28321c5c3890022166c2ce800f0a9e04ec03180490b32165c57388c502b62e6411a806d0d062b7c0438ac30bb619ec2f38a270bbe2b942d78a090715177e2cc847307d20f4c1ee8cac8717056c0318049046a021c2ef86570ce2177433786550bb21a2c32085d70d12172c09d85af08ca147c1c588fc944f00440368683158608d40ad813b00c601242cc859701260e0c0fd8ae5030616bc46f8a099416142c506400f87120044007838502dd003e0ad83890022166c2ce855300c601241c48a09044e021c2ec868b0c8217c41c2813b0b32165c2978a27056204fc007800d196a0d1c6164a27871228241c285970a6a08fc1948a0494130044031859b0b3a165c0ad8385192e328c5688ac31936062465a85530a5d05be2cd859d0b2e05ba502c0630092021c2ed867b0c0a176434585f10bae1a2430c85cb0276165c5608cc300aa12e400180050a5e04fc0dd853b05760952462c5990b2e1b74573891d124219e6286891e8c1b16642cb8a0d14121454502454795962b9a008c0110d8a08e42a3836718de289c49b813b0b3219e4316454782b6151c00882390d8a04ec03180491782289c63680870bb619ec2f388c5181216643064c098b322b6c56a85af017e1b5c04a4bc187060e144978a250c5a2b2e2cc82b10b5e2482512c38506ee2be2497c37715a9183615889210d6a16bc04a80bf15f1151e0ad8547002208e4031804918da021c2ed867b0bce183465188c584721b1409d85990c5a11cc321867985621ad4654464387a601241f483dd14f62b5c064810f01dd18b62cc859715b22bfc5cc82b117822bc2306c0630092151c008823918da021c306854719460042306c547002208e4362813b026a166430680bb012a1ad436b85af101d18362ee866f0caa113c00886c50276166460485af12421194158847b154517f6034806f06c1178e2cc8921122e114c489454782b60044362838513da018c02480870bba19bc32a85d90d1617c40468389027616642cd859d0b2e2b2c091854705622474490850d0a92247a2a3c38315b1048e36280630b3216bc4908465056211d423d84771892315c5518ad714f6048c0bd41a3925e021a071c22b177501d62cb823b0c190046008813b0b3215942ae859702b601d41b380e308e611bc639847517322ffc1ee829918e224a40d18c3b051a232428b88c48347013c2cc8af9196e2bf45b985e30c862ac43448cbe81c716642cb80e3126e2bfc1b88bee81c70d9c2cc8597047614d45cc854715ee0dbc575407582b604ec031804900ea31cc5fd80870bb619ec2f38caf00ea00441c1815b00c6012409d8c7317f6021c2eb86890bee1664237847508e60f4c227804f0aca157464a8a8116e611fc5ff829914ee18b4494817280eb056c0318049002201d40718bfb010e177433786550bb21a2c32085d70d12172c09d85990b2e2e640d185fd0562247451289208bfb165c2cc8b9902b6018c5ea85fd189208dc33c4bd595ee2b64541c0bf18f517f6031815b01c604ec2b1855d08d20f4c2fe831917a917f609d806311f9068e0ad80630092021c2ec868b0c82183c2f8813b150631645d440e38b2e08ec29a854718c62b1c56a82310312320203ac15b002204ec03180490b32165c0488093070a2fec04385d70d12174c2e585fd06ee2bdc57c85af12420ac456a83a90d8607ec0fb802b1576005c010818303fa2e540d18075020a0a0406d80e314dd316662c834694cb1a2c3204011802204ec532836d06d231cc5d44a6582b600441c4813b00c601242cc859b0b2e2994239846f07a631cc5fd80870bb2176c345867b0be2183c32085e7196e32bc5cc8bff07ba325463b848d194e) (ReplayFast.packedGroup 6 0x1242cc8597153a2e645bd8a950d86082c0fb80671516292c0fe8087005e304403b43a989be29ea084c28d021109262ce85fc827b08c4560413b80ea001c124859700ea16642ce8b99181a165c03a82d3070a08ec29a813b045a01940038049187e004409e80870bae1a24322853b00ea0b4c194838e8643021c62e85d685a7001c0528249977e2a5a09dc075000e04ec3628bbf151d01d61bd8074827704ec11d80070b2e0e1429c85350972318c6248ad5151e2b04033836900d608c41948ca90022330a09dc099014a0ea2021c0070b32165c54a8ad3180a0512008c15f02c62a145db8a9a800f001c05280a3014204ec0088249008624d42a38ae4808709240f2813b000e028c04c80a50022010c05085990b2e0ac448e8b9905a62b2c26f862d16e62aa2169c599000e025c09d824905621ad405080a50022028c04c804306ee025412e825b123e23ac2a286770c7a18ec16942498276001c05180a5002202842cc8249191e24d45738ad100d22b9434185af15860c8425d8a068643001c05182490022323c0348ad10d06158c2ae84c6849304ec00380a301320294008804301421af412486c504722b641bb8c088493001c04c80a1014a1af400882490276025c2cc85630aba165c1908bd50b5e282c36b809504ba23f2190c13b000e028c04c80a500220ddc021c5990b2e2b8457c83a90562247426f85de8023001c05280a3012e04ec2cc801106f601d40218c8f00d20ac404a824115860c8433c8885106a0aac080870301fa0f840658ae3022629a2190c01106f601d400380a3012e323c03480950482028455285650aba0a64150812102f1004600380a50132028c04b8ae114b208ec034800f870a0252003c007002204ec2cf85990b36165c190800f126e0d1c32182b1123a248428b8aff16e60b6c558812385a223aa007c00706ce328c00780110276167c2cc85650aba166c3878122905b19e422acbff0531048e22a859902760c84158800f02462b3441688850cf20a3454282ab02021c0c07e83e101962bec0898a70905b0ac409d859905420a8c47582d1155e02f40bc4455801e30a419082b102761664490800708aa245c230891306de286c22781e50022167c2cd8c8d11a2221433c828d05b605dc153887d0f161c0c41680fd01b6032c53548d18aca15742cd829901f20f8415081790911225610087fc801f0c840038367001e004409d85990aca15742cb816f05622b1c5cc8aeb06de2a04612828d05322212091c00706ce328c008800f15c2001c09d859f0b3215942ae859b02460dbc572870f96e62ffc16d82990cf324a444a4321800e0d9c008813b0b3e16642b2855d0b360c8449b83470c8619e41b88c6b00da1a0c3878b7305b62344502cbff053227b616888948e1f16642cb8bee8cf3167c2cc859b15fe11bc5b9847f05b62ac457e82d1022a2254151870e8c87001c00785990b2e2be41b885df97322baa1a3cc0315cd0c86003801103e231241a0836f19422b620f8c367192d010e5708ad1047e320a003c1f1001e004409d80630092056c00386c5044e021c2ec868b0be2183c3208321068e089c0ad80630b320ac435a813f0bbe003406380c903da07f410081ff1852010c63b8acb17fe18b2021ca7314ba2afc0218c128bbf16644908597123a166c2ce854f0cf22be21a3c321001e056c031804903e2004400386c5044e021c2ee866f0caa176c33d85e7027616642cd859d15b62f041a384730c5a14462d7854b0a7e28321a3cadb02760f4c32184690c590c86007815b00c601240f88007044e021c2ec868b0c1e17c41a3800f002204ec031859905621ad409f800d018e07b40fe820103fe0c845378a59157605bc021808d00f50d1e3628ad506430dec651400782b607c40318049140a2fec04385d70bb2176c344868b0cf6172c30c85f10c0a001c09d8bfb0b32165c158891d18520c8461e8ace8643056c031813b056204fc00180c30b3224840248bbb180e01441458321020a03f463c400782b6018c0248a0517f6021c2ed867b0bce004409d859b0b3a001c5678caf13da2b32003c00f02b6018c0248a0517f6021c2eb86890c3207c4008813b0b32166c2ce859715662f8c2ef8a27012612e400383211416142c2a58a0c864316642cb85150a2230b448e400780c6012404385d70d12172c5d4800716ea0154574831906420c541a38afc97c728140f8800f002204ec2cf85990b36090c56d8bc1194e18b42d786d7012a02f416d8be315452ace2cc859b0b3a165c56a854f15f2289c25c8c230c19289e03680870bae1a2430c85970346237c1458183125207e40fe824e8bbf01b40f885970bbd28260fc81fd1765177e0fd85df03ed28160ad8a05045a28240318049010e1764345860f0be20e140f8813b0b320ac449086b5027e00340f681fd040207fc51388238092021c2ed867b0c0a175c34486190b2e2eec65a82c110452826007815b00c60124502822d010e176c33d86050bae1a2430c838503e204ec2cb8ac703122eec65a828b0a5e24a46434a059412056c1c281f1002204ec03180490aca157411380870bae1a2430c8c9718922b045028ab30a7609544bf82cf12522a8c1958299017a04846198ad69567018c02480870bb21a2c32083850276165c2978c1f1969289e5288c21156528260f8800f0b2e)))) (q (q (ReplayFast.packedGroup 6 0x18c2cc859715a2294c5518149013a0b440b887a30f3617ec1a186a680e317740434043809a166c2cf807305b6326c0ad80630b2e048c2f380710562190c31d8435155e0b4405388f30686021c2ec868b0be2183c02181ff03be2af231dc0370b36167c16d85590b3215942b1855d0b3a19e4475829905a204945b781df096a2a9c31d8a9e8c8700dc2ac85990aca158c2ae859d15ca10d433c8299024a2dbc0ef8add096a2adc31dc4a9123101c601b80710172166c2cf82db071215942ae8ad1154631f44f68299024a2f1a2f3c59f0b3a08742f382b10c76190421a8aaf1912296a320c59911d61ff41688201149918ee2cc8aa514aa2b940a484350f15179e2cc8ad114a62a8c56c814905a210d43cd4123800e166451b8a391462117c1588122822701cc2cf859d0226179c03b85e98c6618ea2f3c5e915820ac40398ac30226167c2cc859b05b601dc55080ad006e0b4447584350bce2b322f4c07302260d142f4463b816a303a319c1df04310d1603b8037016a1674095834500bd18b62cf859d043a166452a8a5b086a1ff42fec1df11b917a603981131936167c2cc859b05b601dc056803707be179e1c3846f08e612342dfc41d0832017a1efc0ad009a056c03182d3056206241ef85d90d16183c0f6854583fa303a1efc3df15c22aac57b80a7108d0f7e1b48087015602a4552434586620d72169c59b091616645688aa315b22b54168843508f6258a089cc9b02b6018c0038a35147a28dc51c804d01560da41588189010e17642ee868b0cde183c31981ed03fa08040ff8a2b146601a401f8113015e01ea089c2b102b6001c2cc859b1462044c168838708de11cc5e9848d051a0f7c516420b89be20520a2c0070b3228d45168a4308be2904146814483bb10d4565854482df108c24641138b36122c003859908be290451e8a3108f6245a039c07300da08dc1058077022302fc5e24109817e330203bc59d06c101d6403807680e701cc0ad811080e72fb4089807518be05bc2b2855d053204242cc8597056201cc5628a7f15e601340c480c9051a224444585af0a2a2bc40e0838308e618241e986570bd603d2039c2b10aca157414c81090b32165c0ee80b700e610cc48e82d309be0a345674073856216642cb86ab0d5a22144458343086a0b4c26f834501922b3c57f8383031211cc1e98c9501ea17a433785bf0c26004c0f6802900e607f403d8a5c8bc71db42efc2c10f0507760038597146a28b46598a4282df01d462f85650aba044c14c8109000e166451b8ac114f62b6c02680c9051a05bc1c1847307a603d42f4866f0c0e077455a8185037505be2cc8ad918d205162d788c880eb001c11d807502de01d411d81130b3a177c1c28c5100ea08ec2ce838b016e05121c5c5650aba0a640038599146a28b422f838a8bbf01d411d80070b3a28dc05b8385028b303404a4113828a044c62f454595fe166c2a2454784ba02522a2c48b0a8a2be2089c145022607841d445458b320ac4565891708f62ac21d4c0070b32165c51d8a430562137c48e8bff08bd051608980070476051405d8385012a2ffc0f08a2f000e166422f8a788493190430785f1086a31620a2c0750476001c0a2816f945e02dc1c282490129051603a823b022604245f68597070a14e45ff84b9028a2b345788aaf15ee01340c483690152237a0a2c0750b362ffc245823b000e051422f8435016e0ac45758aa90d6e02520a2c0750b362ffc24582b100ea08ec00385990d6a245c2f1809507c202dc51f8477147904f62ee866f0caa04f45ff8ad8827b001c51b8ad315b60dc454785af086a119423a8b848227001c0f08a36821308b409e404383da00340c4813f158a10d4566402d870e05ba003c5990b2e2e640a280070d8a2efc0844007828a2fec0218bbf000e2a740848a91152a2a340338371005a04460af801101972ffc53a402d814601b400381390092165c04385d70bb61774344867b0cde172c30c86050caa00b453a828d034606ec2858183141100b6051806d000e165c5ff8a9b0b5e0ea401080cb03f207ec52f81fd011600b4128824f020a04440898541059e2a2454c8c33152d0ea6036800700920ea45ca8051151600a40188191004e0b8454943a9800e2ffc54d8049020a03f407f828b07a60f840dd846715320014209805485a70ea4543426395be2b4426f8ae6828b0e14651838500862efc64d80070b322a4454a8a8d0146051423983e907ba29d454c815f193d05160038c97151e062409c80671522028c02485990b2e004454d8bfd196a208c297853b176607a42178920827708b41138ad0808716642cb8b990276010c5df8597021201b411b81f704c60252084c00718bd010e00381390b32165c08480430d8a289449784df17320ddc5754043800e04242a280110126024409d85990b2e2fec2a38bb7028a008406180cd03f62e64021837705a5151e1bb8a968a8b024c0488007027216642cb8379194a0dfc54b8aeb028a137c01081fb15a904260ea80070706004409d8bfb014a024c04885990b2e15145db81450042030c06681fb1732010e1b38007027201240218065010e176c33d85e70a8e137c5628a7f021229aa2a3c049150e29cc0848ace80870d9c04980910092013c0218ac114f6019c146808717e2310a2a2c0a506ce024c04880070272) (q (ReplayFast.packedGroup 6 0xd1204dcacf009a2ed2021c59b0b3e01cc16d803d1936056c03180070b32010c51d8ac515be2bcc554804d05a2029c04d811315e2047401b80ad02f611bc23985bf091a07742fd866f0bba187c043851312fd05ee1b381f0823b2b7c55480a700c616642cb8a57038a052404987a90f4611bc28b84750d01044e57985990b5e25ac47c81370f51026e56f8aa905a2001c51d8af30b36167c16d859d0b2e090c5698113056201a401b80ad11e623e408e80950a1a0de42a788f48087166c2cf807305b600f4021809b02f615942ae8bff053210cc33c41f1809a01b42cb809303ee07f45da41dd88ea02b401b8173020a1a9a0bdc59b0b3e01cc16d803d0b32077410682d103e22b3c61d8acd086a1b040bd420d8b3616642ce8ab1155e10d428841f18b36167c16d85990b2e0b440f8843312ce25ac2868bf312d107c6053804d1936056c0318aff126e10d404389ed0bb60a2c33d860503be06ec0c28abe83bb001c2cc8a431462117c52082d10b5e25aa04dc59b0b3e0b6c64d815b000e166451c8ac3154a0d1c573804d02f62b9404d838308e60f4c0ee8bff14fa20d40648bd101e907760368597030606140fc820d156d06f602681bc8137166452a809b038a024c23983d30c850716036859f0b3a165c5ed81f682f7326c0ad80630b3215942ae84350b5e19e44b58299024a1cfc0b6816b08ca021c32686548087166c2cf807305b600f412181f10086048c0bd8069015a0e0c04a417b80e600f42cd859f05b607c40bd82b10b3a0874219864082f7326c2cc8ac11546294c02682d1029217c4221879a8247001c2cb8a43146e28c426f82b11979010e039803d0b36167c16d81f102f6048c2f382b103ba010c0e241dd8bce048c64d83df03ba2b320f8c5990b2e098c36e8980807b01cc2cf859d0b2e00f4036823f03ee07ec0c8821f03e202bc00741f1807a08fc2cb806d03ee07f40398c9b02b6018c1238ac515be2aa402682d1014e07c45da424780e600f42ce859f0b2e01b411f81f703f6064410f81fd1936056c031800703e2091c1c38095015a092451c42478b36167c16d8c9b02b6018c1238249015a003a124c007146a28c4615804d05a22ed2123c0070b32166c51c8aa515ca02b421a809506f6122c570847b12c6245c15f8a0080ef01cc123817102d201da123c59f0b3a08742b2855d0532001c2cc8a3715a22b0456c8a7b086a0a342fe87f6838b2b3421a863a82f7166c2cf807305b62b0402182d2807b01cc64d815b00c6001c2cf859d007a28ec5628ad3009a0624158817b0bd20712100c0b5178d07b6055836b010d07165698adf0b3e16642ce821d14ae080404e87fd03da2004307868b0bb2021c22e8af116e60d820bdcad305622b14026800714762b7c64d815b0b3e16642cd82db15520b440538113015a00dc08e838708de11cc23a85bf091a0cd4472805f020a05cc2fc85fb0cf619bc302861f180e133c4bf411d8b3223ac47c80071476166c578845b08a223a447685bf0911044e5698adf0b3e1674645403d80e61664089803d16e602f408e816902e205ec01b81c4840700dc05e81c582562f1a0bdc59916e601cc64d815b00c6001c51a838b08be2904026818906de0924090868b0c0618bc0bd8c270cf105ee158815b00c6001c2ac85630b3a0b3c5e9828b01fa008400a80c3027e17d4337861303da07f40ff8a3306b60a9c25781b682e30ac40398c9b02b6018c2cf85990b3a165c10e81710c5a080404e87fd0d4a1ffc21a8343159a021c0c4881282e3001c2cc845f112a28aa0b4c2b10b322dcc003859f0b3a28e457284350256077c10c8ab70ffa080c52a8037175a2dbc19e8a6915ba2b8c1e68904823b02f42cc8b731936056c0038a3715a22b0456c804d06de10d40958c17000e28dc095859916e62b6405e806314a6027404385dd0cde19540bd84750906118c56b83d307aa29ec07f802316d900f6089837b00e6326c0ad8063000e167c2cc859b0b2e0b6c08e8a3515822b0c55080b905620b4405386b311e623ac1a18435010e2b342eb846f0d1211d41d085f702e205cc0a38149020a298c528803d00bd04762cd859f00e60b6c089837b1936056c03185990b3a0134021846f08e611d423f83d3023a09dc158818902d21a0c22a86ab155a07143568677048e07b4308867b0c0a06ec1608633100119de1ad83a10cee2a9a356cc9517fe29da355c04d06f6165c16880a711e60d0c1d38c7f0a5d1a0e00385990b2e28c461582d111e623ac1a18c9517fe28b20b4c073022601340218c9b0b36167c16d837b0b3211cc2378475023a09dc15880b307a611fc0038a39154a2b8c01b8455038a190c341816b02d21ae453e81250d4f0e8402f468386b60e8456e8677863e23920e2c5650aba165c1a188f317fe0a640e24643992a2ffc53e42778b320dec23784750b36167c16d8c9b0b2e2b4455182d1014e115413b88f30686326222ac5650aba20b213bc15b00c615942ae813702e217ec33785dd010e0d0c22a8276823b0f4c026815b00c6167c2ce8597043a17c415881890c86190408e8a4d040202743ff81ed06862f5a08ec677056219042ce859705a2029c3fd88f30f06080446e834314c200e464a8363149204745b74677800e28c46448a2a8c870ac40038a39154a29540a487530406077c55b45f182b6) (ReplayFast.packedGroup 6 0x8062cc843a80f701a403d41f78ae212ba0f8c571096d07b62b884b283bb15c425a41d78b2e13ba0e2c59709e505ee2cb84ea828301ac0a041718b0a15ba0b4c2e91715051612981ee8277048407e405988fa0c9c02c41398b6e154a08fc227023d048e09280fc823f029c168824e823b2fe4307411396ee0ad40bc40cb819630e407a845d0bd601dc16640cb88b6116434682cc8137120c1da408788de11c41dd844080ef195c31a403d8462056c1588bbb059a181433d8630805b2eec0f48b968027004c2e086088023031408380ec800f2efc0038011005a0764517402d8022076404382b100ee00f400886c5013600b40e880071472167c2cc859d1466086408e409d852603f2016c00708be2e0c016409b800e28e451d85990b361674521817b16e6153c089408780221b1400381d9146d01de0ea8010807b166c2cf807705b60044362859d0b2e021c56f8aa915a60b4415888f911e600f4579850d0a9623d2043c59b0b3e01dc16d80110d8a167404d8087013a02e406581d30432303c362859d023e0d8c0ee81c916e9047e2cf859d043a2b9c55888dd0ff5032e0ad859b0b3e0b6c362813b17da16745688adb15460dc405382d10a9614fc3638c1a813b004403b859b0b3e0b6c04d85590ac6167404e81d3096216741ae833105c20bfa04ec59d006e00ec1b1409b8d8a001c51c803d024501de008800700ee021c00881d70d8a001c2cc8597148628dc26f82b11301021e01e801080ef075c51d407397ae07ca01ec38519450046039803d152a021c0088a8d193601dc0038145145d01de2cc8a9116e62a5c0558369000e28bc05a804d00ce0b3c0ef8a8b00ee057c0654077800e28bc5da817103fa303c5254011810e00f4546804d152a019c0398c9b00222a6c04d8a9d0b5e027454e8a91000e28bc2ac85630b36167409581df00ee2a2c2a584b1152614fc2548a1c813b2a7454a80671522001c517859d152e02ac0f685410bae1a241b0835d0c8a00dc19d8b8708ee2a6204dc09b02d22a34548837b15362ff40088007145e326c2ac85630b3a04ac0ef8077151612c454984a9023e04e404e8a4b006e080209cc185009a165c46f8bb3097207fc09c8538823f2a441bd859f0b3a165c29d811f0a6a0934125823f043220120b4ca8d15222a6c5fe8011000e28bc05a804d19360b3c09581df151605c460b8a4a81372a3464d8007145e2a5c04d8144827308fc547409b80222a440268a9b03da175c344861901560b3c2a18254810f00f4546804d152a019c0398c9b152204e42cf859b0b2e0b6c544815505a2029c04d816918be2a740368371010e175c3448619176a25fc0fe850b195607e20b4ca8d027215942ae8169068628120b4c0a702aa019c0b4853b0a86047c54b4169814e05540268c1a813701cc01e8a8d19362a4454480a7152a019c0aa804d15362ff404385d70d12191430c809b12fe14ec08f853f1539047e026859706f614d4297823f0972313204dca9b1512029c54a8a9708f6150c5c3407780762dba021c23f0a7100f60318073000e16640ad8c9b007a010c03b8b73013628ec5628adf15e62bac026836d0156150404385d70d1218640a28c4715bd026e039803d008601dc04d8007023e051451a411f80e600f4021859900ee2dcc2cd859d0a9e026c0b4811f03e2158c2ae84c70a7e12ec0e241f18ac61574263853f12f507762cb82b1041505a60038a43028b02d409581788137166c2ce859916e6153c64d815b00c6158c2ae82cf01360dc408f8145098e14fc2b1855903be167425882ad054205a45148a1d099628820b4c59702d20b1c649843082d3236428a88d6828b001c51a8beb147a013409ec0870a822ec208fc59b0b3a16645b9854f02ca158c2ae8935098e14f4219860c8227001c2cb8a37147a0ac426f862481370b3c2cc8b73000e290c5738af9016a077c1b480ab027a026c2a28a5c80ef00f4039807715e62bc42d78af315be2b142b1855d0b3616740a2407780ee010c01e8073023e044c0b48acd0ac615742cd859d0a96131c29f84bb12f6071621882bf144105a62b1855d0b3616740b4417b800e28dc22f8acb1481047e00385650aba290c57f84350cf2047c14c4077807a01cc2b1855d0b36167403b8ac515be2bcc57885af028b152c263853f0976288203bc59b00e6010c01e85630aba167403b814502f62b340b4c54b098e05a20bdc1450226158c2ae859b0b3a0a842a584c70a7e12ec35d843082e3081404e8bb482d316642cb84350b5e1834505850b140d051608982cf1936056c03180070ab216642b1855d0b3616745218acf15fe04ac0ef804d126e10d409e8a5d006e0a842a584c7096205a41468145150d05a646188c7099223020a2c007148602d402f806d0b2e03f401081f903fa16f419a8af8827b2afc04e82050135044e5738ae5086a16bc5738ac30b32158c2ae84bb118901de0398043000e044c03b8a3515820d14101817080ef01cc01e8043022605a41b882430aca157403b8069015e04f414c8145178a0d1209ec04306e201dc0578069007a01cc1218095027a0ea41018344827b001c51b8377068901de02680730086044c01e8c9b02b6018c03b817114a6027409e808682d3001c2cf85990b3a290c56d880f15fe077c21a8219157e04760ff87fc8227001c51c8ad102d2))) (q (ReplayFast.packedGroup 6 0x16ce139828289c316cc2a444938926145427048fd84ce154a1bac3750702153a476c3810a710a16139862683cf079c1428273110d1c0e3818592874b0e9404a46398c72164a475c5b709092396132821e8d271a4c2d848df880e102c4d342fb85ee0bea46ec0e101be1bba46bc3fb0822261a381c7030cfd23461df856c864302ac19048c78b6e122a3d1c7a316c523160d881f091871ee426987b6918306c4126489580ba04ca0c9c193047a07ea35cc405080e0fc44cf467187f61c92039c15b00e5016605280588c8702ac321466f809a19c2330c36b0cdd053e2bd814e82bb057435c44cf89fe133a237c0a908dd11a6053846886970dc41a5446582c6119222cc2410cc1026604c8458911708fc04a487d87060f743074847892e13dc126411f83fe047a2a8c1890aa1053e1fa83b907b1052e0a7814b1679160e2c1857b0b02288a38ec721099a1c7241acbcf01e520b60c282310375027e04f836d00c1208e2b682e7102b128401344a385c213ca1a7c4f909460d3c0bd4531831e073a297c52f012614c2020c04100f50ff61fb83fd0806276a106c20d06a516562ca85b09027054c0538650901f0f4c22f414f829e051c58f4807851a1172402c5cb00a120061b784b08fff13f417d45c584b20f421c8c5c507211ff62bd85928ff7062425847f78456305230dc2890c351e8e33f85c90bdd1d4e24a824c8e1f08c464e47038b920a1a379c5770b611b761a8817a8d830614360467782b219da368c4fd03ed1b1e5e682508d8b07045e780f48d871724142460582aa1812360c2250961049e1f0812701fd13ae0c28233037902b62758646806f00dc056805e8d7b0e1418846bb811a022c29c46b9886a04fa35bc163046a319a2d1c159019203d22a8c22b038115362a685a30aa11ad606983e5020511560af80f48497019c26f8189096206f422a860b04960ea428d46b386821382356c6ad0d661ba406f87c28d67036c07087288d5b1bcc3b180dd10b11aae2db83a709191a9e2c6856c8d4b0eec31e820085f712540fb42f385e60bec013455980de01b42ac45d78bae015234ec4470d451a4627e85ac8d1b09ac2a9468b83660932344c40f0cf7037c5cf462989fe19ea1efc3df0c511a0e1b8851f067a0aca340c67f0b9209e233dc06f00d20e9c1b0419b8a0e0ad4034806d04c208720a5c14b164106660cc819b0ad919e60328223056519de06486508ceb03a41a9467380ce0dbc21f46718462058c605466f88ee119a18ac3850629082611b82090cd706440fa40398072017a332c445140d12ae24884aa8c97161c325410f9632043c5824663817a02bc58b46618986073a325c41b0c95197e62d838e8cb7140c0fb465989be147232bcb99048f13e41234655818a03245834651809632e2326c045004d192e2da864e823b088c127811d0d5d07be111818703fe07ba321c54104a9190606781028c7b0df431e40e987760832073c0e9002a039a31fc4f50b5918f617483108c7713f42a9463786a217c230fc61f0d3918d612085388c6716e4135854a8c5f01e41b0462d80ba0cfa315c67f0b25189624d8499004d187e22686d086f30de41d980948c27019c1b8843e8c1f0b84197830e8c1b30c41a944ef817a13ba304c0bd1981181611382d10595180601880a3064601522ffc49d02f517f606781408bf703540a045f781fe0a8c08145f582be0a3407645f1877611ac10040cd819a0502288c2e107d2144229dc4f70a7517a60a0814301ae0802264c1ff030e13222f3c02f00a9130625e84c10ad917760c4822b056207cc3088c45051a038a175c2ed05d615b22edc32900a9176605d817880e7019411682b100e5175e5e481bc8b830ddc1884011851a00422dfc28b01f916f630081f28b3b06145ca8bc90375166e1c183168ae712040c0456f89f2082a2b2c49703ed004602680110bd62f0c071455d89fe16b22acc49d0415149629280948a8b03fc011830e8a77125c1054513979e06fa288c383061d13ce1bb830e89e3086c0de44ef890205fa276c2e1062d13ae2e6805484370f4c25c831682730e8409c4217843616ac10b44cf8746154a264c223149e07ba25bc4f90b5912d61958baa80eb01940ff818700e90b9e17382e50ad909de08582768967150c1ca414586320c3a065c163019500b6026802c80b3012402c407584460512030c06100e912c602688de834701340d144af971a0fb201ec04d007911be1b5897888d3089c4bf434b80ce0d2a232c37308d1118e1188c948023054c008445f82a6318222ec15316f911660308ab888ab08ac60e405580920152028c04900a1015e024805680a7012402941bb809a06ea0f7c06503dd04fe031813e8693019c1a441c1809a07020dfc04d037d03d602580f481df012c07740f1809603c2079c04b01e503b602580ec83e701940f944418242027221fc68918a910f6344866a88771a2431f44338c7a18aa218c65b0ca10f7e33a865e879b1a4433243a98c6e19ca1c5c6370cc50d1e31b8658868b18dc325433d8cae19c219dc6570cc10bfe337865485a719bc2fd42898d1617fa071c04d01c509de064804b17c1098e05c8b6a84a702f45c0424d8ae212c2124c5730511091e2cb84ec83f701b40fd41f580da07d20fcc06d03f108362cc843c8417165c27842058b3210fa101c5990881) (q (ReplayFast.packedGroup 6 0x1a4036806b09ba07a428685351686053459146c98d921afc15f86e28ab313e42ac469d8122007c035831714961a7436a433989fa0ce254ac5030ea52a4e0ff8b10920f2c2c2548b128f1b241c3c684490f0d241e225844d120d080e01183c10282080a3f1c95308961e623e4c7e30f91258e22584490f8524164828447088a1e1a482c78b089a241248bc963122e112c3c54963888e110c3c6479d8f3a112c223896285070adc0d68218831706140c582829523099426747bd88961ef2547c4cb131e1ed622687b4951b2634269899295170b742a44735881e1cd209ec0ab02792a262c58298950f0f740b442ef85de10dc1a940cd819a080a126c1b10a0a0932466c8cd004d0b761c382dc91e713f42a446f3870e0dfc2ff44518b3216b20b5c4510de501ce158837109be01cc479816b0e0d2a1646b82e3000d07c628181f09503148c2ff497d80da08fc4ce48f1846206fa44dc97d11e20b1c44d4a7f847e07ea53ec485017a12220a4cb19164e05245944a7b86aa12320ccc19903e929e619684a294ef170c234413d845204f208ec18703fe047203acb11161601d458745dd960a2c1c58685dd161d29d61be82e9062d29ce25d84eb0c160e2c26d4a7189fa18ca537c3730a4129ae2d585528d87037c36146c781461b1c02a438f86d20e3a534c1c70129298e24e84c6867309ac2dc8a2d0aa6152c12681f106f6125c29c86bb0482078c155803b06710b6e15a82670b720b6a530c045147d297e224895494bb01246324a5b868a188a52cc2e91732195c24e831694af01b411e809494ab0cb42884a5381460152528c57b1741293e2e78052943703842f7482d8a1216523e9c49709ee286a3dfc5010b72099c2a54013830a004c41646438452190a341c7d30f7d06ae28281aa8197012c065462180ce1a0a0f5c04b0c4100b60f5802c93db181c2e78051000a06f233bc0630ced275e0fb84ab05e5267605e8c4e932309d44a5c0db173d0b7611d82dc902320442a4468b892a1a2a46fc99d08d6237a13ec27f04fa125418182f313da26ea46fc8df132210444eb449b929625bc160849a930b074414c48e387d615b2466c9bb11a1097612e852b0a990bf627e82fd144d22962c581c912fd126e45288cc8357126c0d5824c87330e64642458391c626121dec58d077910062c18400949b1aec2a749ff93fe0fd42058940949711ac0744a498d76153251fc06f147d1a9e2cc89bb0d4d290e5ae85af16bd1a9e1dd86a694831c841874087810e081251fc2e3004d28f60778009087d235e5778006914b235c20888a494770ee42ab4a3387060c42471c93d0576238a50bcb5505a22d62505c093062128162e086bd0a9922a61df80d8818b019c1b880c4914b228c4528407115126ae2c589bb0ad9223e44789aa9403281450049db81a615b2468c58d11a126ee13e827f004d1c6638c8715082a262a38cc40f080e1c62125c233049516562bb8594935723dc163889e8d7326ac35c8a3313b526662c683bf04fe15b24b7c9bb1476282a466c8cd116d252e4cc894b12b610144b749999332102c2038944937726ec4f88405142d28ee2058407135927f64ae844512d5270e47382c71125223e16082bf111d267e04681809183125c27d88c0881b062403944018af227f21fbc4030e590fce20083f3081a0fdc4cf45858b0a0d82392c40b082e1c924cec9c308160fd44ce49c393220ffc4e149ff927e0ffc4a747218b12131a200c9c70e5e10044ca43f38e420fcc39d483b8aee15ec4ff48158aee15f4470468d82ca2e9a327c3a10b6b0174211833e8b0b0dfc30644218b0a16d4210864e82df0e840b7462b89aa20ea24fc49f10290f260cf83c887bf13fc1d1868c879f13fc1b2436389fe0d8a1e5c57d0c550f261e783c907960f7a51cc40f07ea1cca51bc44913c50e96221883e872f0e5c1d24a3585d60c5a519c41313290ef61de856c94630bcc0fb4a2f892a07b2516c4fd0ea528ae27e81f0945300ec0f14a27836a07c24d5c9ab0d712896203840b081e1c62511c41113a922fe2228449117d286e17b81f69357102420689aa941727742088996919b233420288a89333254c208893e91af22bc20588a48d731d0c39084050e5d0fe64cc86b911ae0fe24ccca1b1332282a50dc9bd13b60ffc4c5499987ea102c4cc4a0b93560fcc4fa43f9938e0fe44ca48db8aee15f42bc88da9413135c4274a05882a0fec20887169403280420184171331280638c83ff0e6527b60da81ec939715dc5cf49a78b16072424a84c69303116c379497f898e0e1418742fb8a060bea432c44b0ed51d864bf8761088e21924bfc44308961d7a4bdc273173d1e763cd84430f3912ae24d81a904990f7e1ef84aa9047162c4114855888e2152270c4fd09c11a362dc868c915b22b422188ae8f7f1efc22184470f811efe4e5844b0f7d25e6226879e8fa7113422284490fa515fe28a857f0b6118ae13985570c551be606e86f891db1b7c476496988a616c23bac4490ee9259e22589da87bf0f7c143493789aa262a49ac44b13b91b7e36f8552902320442a9481388921f923f1c4490fc503160628812925f067c142c28516c51976224879c879f164c33f865d0b9212ac1e78286925311243b0448b874e122a48fc3a7090924761d385489233102c5b1454784da151a489c1770911) (ReplayFast.packedGroup 6 0xe0c01a8b0914660c3c1e983dd07d22c64582861b161a130c58e801f0cda1b1458b80b914d11b161b686c48cdb0884114866c8d8b054c02580a508fa14f419286c9072519b605b8b108c3700d45848383061e0fa4582815307a628cc25c8413851a20d447840a9821a2c62052c0a50152104a275cbcb17551366119843688af127427484c685130ca414440a3814e028c209cb09006a2c021c5c22917cd0a261b58a5c84570dcc1b6837116362c5c58a8333150d06960ec8b00825b0754588412b80ca2c3a01dc23306ce0e0c1bb837d0a3e2c6c58b8b15065202941e28457072500e61c28316806b076401a8b17066a00e201ac03b025a007c05a838508262c3c04a812d161a08ec58880ab0a86077c0c4822b16262c2c483803503fe196430d81a480732c340968413161e062401d80b5025600e402f8b0b120e006401486bd09721fdc3018289034a0784549412d825a00ee095803b016a30da096cb0d163a2c4c336812d16320c7c0ef8654825b2c743368b13161a12ec09686c51616241c32a84eb06320c6c3058b170716120c26c87f98b1e10aa362c12d016a0cdc01c466d8a7e1aa232acb0b120e29ca289c51301e510e618c832306220b845894413870a02d4036888a872308f4587806504722c441208b1d0096088404980ab06da15042f087f907522f7428d851f09be16bc58a8b1b08e610b421c8b070caa104a0b8cb1d0a820db405584b90442024c1e9830707222c14025815f080a2c3411e84bf161e19e419e851b0a3e137c2d78b151636195c1ee8170880b057c025828d0012302c61c8c45001a0702004c00900161b121c8c30b0cd905c60f28247163a0f4c1f4846b160a12e421c8b07080a2c440ac8655085a2c64032822101160e4458b8b7f02e21a7c08280ef0bca2f74209c2b1027d10161108239161a0624146840487230564025854101560c841c884130ced10160e08bcf0b450c862a08320848f2c74045836d06e60dc458b8b1b162a0f7458c8405093a091a202c3dd060e2e642358b7f02e225bc28b88df136a285420289ea84970dc4125488981a2276a402c3d314691fee5238a4506d20dac58a8b1b07c629d23a6c105021603f4582471987a62c2420f8b19026611f41f48b1b06d6055c23346f98656028c2e5864517560454584866306d611dc35146e387d22c6a370c36b0e991b6e18c8097162e198c05c833316122c0458c86d5822a2eaa369c1d116151b3e0ef8b0a8d9b00340de46c98c8e19145fa8a3c85bb049409486c880df01fc041836906d60db458a8b1b163a01bc53a82dd01922c42365c22504562c445418b0e8d930a4c5868b0101f20414145807f06ce2c645238a45052e0a443658b17064e2eac51a85cb09721b22365c0f9020a0a2c03f8367148e29140928b0105260a5c1488b0d146a0bac25c84f3065a2c4c50f85cb0d932f7c478464d85d22db2173c2e70c991afe1b68b1c8d73029402a46a983c22c42351c0ab0a860e4a32cc1ff04a118261bf82ee8baf01943fd4511837e068c5ef8001100912f621c8b98886f12ec12986588663058c0ad8b1b08722c1a17ccb17097208941298a47148a330c1b6836b163a2c6c0648b09100e2c141f4833102d1094e000800b0bad032625c838309862c34112801f04a6182404a8b17016a2c0419483c5162a032417c43c580ce0da466140c9962e02d4580832909862c3425c8a47148a0cc458280c9051a2c4c4788bc90c010cc61818307003e12f425c86a3051623c45ef85cb17560154082802901fe034c4d542f98706007c1298095016a2c042618b0d044a2a1c0b483e90d41094e2618b0d044a12e411f852b161e01940c487f70962182c62283450c3a0be41298b170a860da41288b1503fe2a1c0b48b0b07d2077c3508b0085f30e0c18c830708e211d424084b3162d032658284c3161a007c16e8b11044a12e41aa8b170156057c03784c3161a21f4171837f148e29140648b0708720d4c17c852d0d42025405a8b008193130c586887d05c60dfc5238a4505f22c1435080c9051a2c04478803b016a0cc4303830f00be2e441e9810501dd0be628884bd05c601bc17c83070d4626ac069843707891a8e08186b501a21302350cb05021e32720a8c151161204ec320c0cf02b62c1a0a8c15102ae2c1c58d83e90c8119b611a836d061e0c441e983e907c212e458d8b190b5e058c28f866105fe19b234fc6b90d3b1c64512841708221c9a141c50104ca0a0a34dc8d512ee0aec49641e983d2132c1f3c3e711320b1c47743e785820afc44341e991360b040f443e387c60f9c0ca4583911e160a34ccb6311a91a5e28687308d2b16341f6465f8cbe0152056c0a5015a0e3a32cc233198508be11786588d17148c53145598dd61f1406f87648a1b237437c876a88430afc3c642c99172244415d895c83d30afc44440b7816e02520a5c5030d1505260a58148810f06cc516401f803e021c226844b0c521b32043c697089218a434c401f803e07a426b84cd05921084226844b0d961b341d0808688431a5417d869e8593007c0f484d30d9e113434d41e98da61134350419b85922d92043c06f00d20bdc1af401f803e0244037806b0d061664043401f8122007c0cd864b061e108418b419b8c5207a4354819b0d9107a635186bf0d3a07a42ac86da83d31b843718091011e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ca09fc4dd0a2e18d458e413586fa032c58380cf160a057c032804b025a030c0118189051a034c3088631181607cc16684dd097a038c58d860708c22e4422a40d397ea311407a821b0aa1032e0678b0502be0794061813501a604fc2168183028a032c58a8b9909ba1772065c0c3019e2c140af80d3027e04b4032842d03060514586828d01962c6c0c48023038a0c5c1e98c390b460d0c2de41c58972092c2a88b1d0c0e032444e86051611060e1c1837d163610d458a414580ca04b40678b0502be012c0f28135028a01c45c88679067a008c010815d163a05d425c84bf0cae2c5429f84df0a3505d60678b0502be012c0968c0b0b9a008c188831903b2074458085e71615057612084c302010516067802300420d9c0a28459098609fc4548316828b0d9c58e837306e22c6c58a8a590cae15a45cd40d3819e2c140af81e500ca012c09680230be62f942e68bf500e2034c586814504822c741b68b1702ba2dd45b88b130c022c020aec241163a0db458b822b06ce033c011824716da0c3c5808319021e2eaa0a2c367019e2c1406180230036008404a810109862c741b68b170cc61b6c2998b09061e203c5804101839e0c5c14583d30b45034e2f98c450312034614681ba819f04b40618023148e291406780d101a62c1c03181750c82040458e823b047e09045888b0f161a028c158804d028a11cc58d8183162a05741b78bd8828b04040fd8b1c820305d40808b11046e08e45878b0d028a180c0e284b90fed07160ba8101162208e458680cf160e08dc58782b101a2024c011831717362c6c2d784bb126505160678b0702ea04045888237161e0ac411c8b0d03121904049812d0186008c60c8bdd03e604fc26e84df085a0d4c58a410182022c340a28b010092033c583817501461904049808b00c604b401181c7038a0c5c18882b3181603dc1f083190b86173458c8bab03a6045416781791611074e051838a828b033c583817502022c3411e8b0f056200d458482d1014604740e98b0a8203028c32080cf160e018c0808b1b06e6051458084bb01461b0436741458c8201340678b0700c604b460585cd02ea024c0a284d9063215141f081b786562c620a2c023020a03dc0a28baa8203028c0968023002a0084106836d06e2071458b8b1509720fa42798a550c9a0c645898b010a7e180432a85cb0ba22f7c2e1833b037e094426d828b03fa129408082a9036d083602680a30c82033c5838063025a0acc2e1820d160200d41bdcb0906c714fc234420d8c82033c5838063025a05d4049802307d20c5c18784b90632330a0fdca45148e034406984c082eb05d41c2817501a603445238a450982008c0ba847302ea0dec0678b0706c62c3401180d101a613141d48be5018600845238a451636083458a815d05622c3c0fd84e70ada0fac01c420d960e083402684dd09d2103458744c5948e29142398b1b06de2c540c1c0390306238a239c3e900710ea60ba837b019e2c1c0ad8363161a013403180d301a204b4011801b148e29142e7807106ce02542398b1b07520da458a83e9098229d21d4c02301a2034c0ba85cf019e2c1c0ad8063025a0d8c586804d06f601c400d8367012a291c52283a888e7291c522836b0753130436d86bc86f7006c04b80a5012a0dec58b4175803605d41cdc097014a02541bb8b1682eb2c740678b0702b60d8c586804d00c604b40ba81c500e20bfc1cd83d3019e2c1c0ad802300360fa41f08b1b163216bc3308b17072e17021cdc0cf160e018c096815b06c62c3402681c505660cf41cd8b1b097616bc0968a6f09ba0ea21cdc0230b35071606880cf06e60dc458d8b15173629d20bacb1d06c62c3402680cf0046006c25c84c50abe16242c58101075205d41b3837306da2c6c58b8471073613ca0bac4dd09722c74583815b00c604b401082b300e20cf45f282d30a4216bc58d817506fe1bcc0e284fb03e905d6082815b0186006c04a847308e210b423a8175027e2c2415f81728753033c583815b06c62c3409680210751131625c8b1d019e2c1c0ad8363161a034c068812d0042291c522856d093a0ea60fd8b0f0bae0344067802300360dcc1b68b1b162e0e5c5cd84f286c70a4c06980d10042291c52281cf046b12fc262856c825b0ea41b18a47148a08d458a84b3025a2c72259c0230042116426184e504fe182a096c12d06c508d6259827f07520d8c0118a47148a08d41168b1d161e130c273860b91a200e2299c01b01722f12259c34107520d8c1108021039e116423fc4f90bfd0ea61b183a9163a04b6114812c87530e141b182210036008404a81fb161e088c58884c3070309b4299436384622c320e1c233163a0dec36541838702139433a403b897608cc0de860b068a0ea401d401d894214240128021148e291400e8b0502061ad41868589060e0654520401d897200740e18b0c803b057c0528183003a08cc1b1806500ce2c3c58a823703220df458580b7012a2c0405d8b09037a042c5ef85cb17290d8e119836d014a060c258435f86da0dc458b8c9116290c7e1b6823518150bb618c847d014a12ca131c3850476007c05b41ed8476313a0f0c0a1022a014a00cc61b05d20b841af861b05c22c4c174826316320c7c05c801900be0bb401a8b0903be0784155890703da2c44168894684c711fc1b182628c37) (ReplayFast.packedGroup 6 0x5ca03bc01f072d01c600d81e304820e5a00dc0bf03d9005600f80150476042200acb0916022c440048367012a201c586801506f2130c29b401596122c0400480eb06ce291c522847109860f741f181cf0a6e2c6409983b1054a1a7a004c241100e2c32000c0cf160a012c0968a47148a002400084b9002a01dc58684c3163a01c4583806302b2006c15985c3067a0754588853f07160b0428f401b800201dc58681c700360e6a038c0d501ae08d200ac015160200240678b05051a014e0ec8b0c802b002414580cf160a0084029810f04562c7422c801480a7014c03f808306ce000425c80cf160a04b4061802317560c6418783d301de2e444f68b0d09862c7411581b680a70d9c00480cf160a014c58b8369162a036400a405380460d9c0618083019e2c142e58be901de0f4c187800906662c641ea8b1b00a62c4403883af08e101c62e885c300fe0d9c000800900ee2c342618a57163a2c3c1c582bb00e101de00480cf051a2c12029c0cf160a006c0544001819e2c14061802300a60c5c18883d300ee2c5c19983351602043c000808300fe03bc5e581c4800301dc58b80530012033c582801b00022c44054c0bf15ea0052000c02300a60c4403b8b17066a2c040678b050146057c0004077819e2c140af802300a60c5c03b8b1b07ba033c0548b01021e0294188831907a62c1406184eb01dd02a60118053062e01dc58d83dd16320c441e980cf160a04b4061803501522c240a986c501de2c742f68263068a0bb45884077814a0e24011805306220c6418b83bf07a6033c582804b025a030c227816106d600045808035066e02a45848b1907da121c32886c908de11e42c3861f099a1b62000c02300a60c4418c831707a6033c582812d018601dc07786511722000452740778046014c188831900120a2c0678b05021e0cbc5898031002a04b45b08b0f00ca2972029c0090516033c58280210126073c00ac28d161900260678b05009604b4061802300120d9c1c1837d06ee0e1458d8b15162e2c740b08067014a178461c834507a6005418983190a7a0e3a00ac00907062c6c0678b0506ce05841bb8b17014a030c096837d162a019c61c81eb020a012c2f0834505660cf41c28b1d011a005425c830500be2c04194853d0726114c28f4009819e2c140968023002a034c187831107a612e40048b1700a62c0401a853301722c2402f8153038e04142898b0c80a7014c5888009162e008c069830f077e0f4c18880cf160a030c5238a4500ee0f7458d816101ea2e44078810502162c243318483186a0ed416a82d90ab903c605184b9019e2c140968a47148a27b458682350986035458e8b0706e619da03bc0531622028c01180d3061e0efc5c980cf16320fb408780f11722173c25a405380122c5c01180d306220c3c00d8077017e04440f68c7b048d002601180d3062212e418780cf160a04b4052800916360f7458c801916020514078810f064e2c442f58b91026a2f0c2e78b0d00a600140e04019806a00640868b08828b008c069830f00122c6c1ee8b19019e03c45c8810f064e173c0e94009814a008c069831109720c3c1df83d3019e2c1409680c3148e29140b0836b1872018c0048b07161a035411a40d3819e0c640698b910b9e060c5808145161a04d458881d3021e0cbc0f2c6011625074e0518baa838b0ccc196810f143e2c4a06cc0cf0042291c522836d06d62c7458d8459096609fc25e82ef01b104d600d8a47148a01dc11c8af502220d7c09a8b16828b060c58080d31722173c2f58bc3063204b40ba8145162201fc03b418381a617b41a28035066a0cdc5848b1716320bb4588807704c61afa0a2c319025a051402a417594a6051600281ba81e3033c58280c307a60f7408780f081a70c640678b05025a030c011815f08aa03b41e98317097202a4580810f0216183c1998b0916262c5c0378031014a01dc05b8b11161a150c2618a5d0a9a072435840b784a6068a054c035066e02a45844077819e2c14025812d0186008c03b823b047208dc58e8b0d161e057c03280d31816029458b80b7066612ec2a88bc3066a17ac580810f0be902de187831107a612e422a8bcf0aa101de0678b05025a030c00d8095022202dc04b80bb162e2c04584810b02a603b40f58b910002173c194805280e301dc5888071027f0754586413586d22c7458a84c309660e02038c0cf160a057c032804b025a0a3409a836707060e140388b1b163a227435b4135819e2c14146818900ee2c440af8065009604b406180230036034c3088631181607cc1668517163a08ec13180951602032e05d8b09021625d203bc0cf160a057c032804b025a030c0118135162a032c586828d00ee034c3188c0b059618141b4836f059e2c2458b84ef163501de1b38383070a19e458d80771639032e0658b0701ae03540678b0502be012c0108a47148a08d409f809306ce0e0c1c281cf0cf22c6c58e828b00ef01dc35b413f948a291c0658b0701aa035c11a8135162a01940118021062e0c440ba83d306320dc409f8b1d0516116209ac0cb160e035c06a8065004600845238a4506fa04d45868235062e0c440ba83d3063204fc1458459163a07441b98b0b163614fc25e84dd099104fe0678b0502be04b406184550bca17ac5c88c1900ee173c1668605161200d4580813f18a6)) (q (ReplayFast.packedGroup 6 0x3c051801910fa0f74589804d162e0ccc00a80c90629013600c8b010106003c0168b0d06d20c7458a807f14e900f600c8b01001e00b45868001148e291401e80fd01fe0a2c1f283e107d22c6458d836b06e60dbc58b8b1d162a007c1748bf7065608fc58780e317be172c529860100522c4c4dd882316e900f604180191602003c0168b0d0146000408282dd02060f841f48b1916360cac05085f9024202a4584402d805a01341208b1d001e01dc58b823d161e0884051801916020ca401e81c7161618f402b402d809a090458e800f00ee2c5c2a0836d047a2c3c0328221011e028c00c8b0100020c6401e8b0b031e00b458d808509720c1c0e68103160a057c1c8402d80322c04024800102c60a2421f80290c8a00b201ec065009200bc0ff818700aa172c2e88c410b8607bc357803d049e0af4287843e80ef013411e8b0f04822c7400780a300322c0429f81d11616132401e84df0c3a2c542e6835503c9015e0c7800f00322c0402682210126023c0008b1500ee1804589804500a70b84013404d809a2c5c1bb801f012901360078245003e030c04a403d84461962007c00f162100ee18e80ad05be1ae428585cb08760d2200ec74d1611003e09f801d003e12ec0078b1c803b013458e801f00322c0400e8b0d046600ec63d8095161e015c03287f70c0e31145ef82ff0b96014c5d58105007a2c14087815f051a08ac05b405380322c04191832b16262c6443e822b0cde2c6a00ec053009a2c7400f801d15e901d608280fc803b0d9c11c801f000204441848b1700ea00a45c781cb003901d600c8b010472007c0888b17065214f4052865e80a704fc0268b1d003e006401d8c7b012a2c3c02b87f70c0e2f7c17f85cb00322c0421c801916022eac02a8105006200f4589810f05c20cbc188403b803e0064580809302222c5c29e803b03122c3c10481851615013600f800f8476003a01ac6e3160900b601382e105d22c4c58a831b071d006635481df005a2c7400f8019162e02e41bb80951616014c29f8221006a2c2425d8185037a311430e8468805b007c00c8b1701720ddc04a80a3048a00d45848001048208fc5868b0f05a2077c5858075023a00b4145828d02462c1200cc0530a8600d4584800100322c140268623068a049c58c832508de2c6c1f4812501fd013601a84691611006606780351612054c112804d0a86028c040801916320cdc60d836906d62c545438b1a8033020401a8b0902a60894026854301460c943708b1b00320bb453b8648810300d45848153044a013405180670102002c58a82e906fa034c58c8325021a1a8c32386c9188a13c2069c067162a020411280a3066e05a431e83d309721012067c035161211f458c847b163611d409883dd066e1092061cb1106fa2c541c18b1b070a2c740b181a506520124033822906ce0c82042c1d5019e2c6419383830092291c5228b1101860c5c1f483e3160a043c0e985cb0b9a2fa40698101160e01ac042809481a7029411e8241161e2c740af8065063d030e1708b1300620ba458a80cf16320c9c06140cf90fa0ca41ee8b1314ea00c458a81d51622030e2a180ac810b033c1f7800116220214082809d021d02160e88b0b0ba2170c00080d3160a0a4c22080850185034e2e581d1161617442e18be9011a291c522815f01860a2c14a828f100a03ca061c0970116030c0e78b610ff62c3c331811f1611033e369802f012e0152050c225014600042e68c45175605d408285bf021d01fe1c48225014612e41e282f9162901f6582815f0d41015e58080a3162208e4586823b163a12ec11b8b0f0fee181c17f80a11612015c090803d800203fc07e83d307d20a2c58d85af08ca00f4216807e80af028458480a31622029458b8b0505ae015c0828c35021d015e0518b1104722c34146823b163a12ec11b8b0f0fee2f7c2e586071722029458b807d082603b41e9800300ae0c6419184a31625030e0248b610a622c3c5858065045a00bc5d7407f97462c1a03bca57161e17442e185cb087a012400f809515ea09045888b1d014614fc1b8861307160b14117401b803e0cb458983331602000458681c300ee2c5403f8b1d00362c4430085cb17be030c584897d161e038c145828d02762c12061c0a3009200040aa80c30d422c6c1f485f68187055c339407f80ee2c5458681c316020cb4589801f06660c641bb838906e201fc04a80970cc61364042c155161101fe58684bb06e20b7c580803100fe2c3c11b8b110146180426c85cb02be2f7c58281bf0516054203fc1890fee137c3018bdf183229942e581f30696015c158842d021e2ef45834077961a070c580832d162600c41998b19063200041a08085163a12ec03b808b01862c4411b825b161e1fdc3038bdf05fe172c0f0805500ae2c2403e807f020a043c2b980ff03022c6c1e984750b5e119a061cb0d09762c0412280a30c0214fc0f185cb0ba206745ef843d0b861fdc0de81bf071609440c682070c2e0b041e684e30a310216174801f072e2c041968b13003e006c58886010b962f7c2e680a3047e2c3c03287f701c612e41468b0508e62c6c3378071960201fc1968b1300620c6402a85cf05a6172c5ef8083010a007c1998b1900020dcc58e801b162201c40e88b0d00ee08fc58786a101c60a2c09d80fd16120414054c47905a2) (q (ReplayFast.packedGroup 6 0x2c1400c8b010216007400280c1002a025c028800f038a000c5898b75094612e41e989ed1722117a014c6d300122c1400c8b01021600745888005012e2e542e885c30052047c58740298ba2170c00e8b11002a2da41b18b1c803b00040418009160a001404b8019160202fc05d8b1716120034085870f16190056000808300122c14002809700322c041458015161a032c000828b002a2c3400e836b16360e240418009160a001404b801916020304037897507ba043a00ec009160a001400c8b01162e198c05f8b0908ba2c4200ac28b010600245828005012e006458081d11616003458b86631612042c5ca89390b96170c5f480f307a6007458e84c3002a0c540388b1a803b00140068b17017e2c44331837a801b0064580836b06da2c6c58e84c30109002e58e801516350006002809700322c040248009160a057c0168c0b188a2fd421f85cb001602340078b1300022c3414681a301a212e4006845507a613b2000c00b00122c140af8019160201240028097005a10fc2e5800f16260074014802f1616063c00280890002014a00ec00b00122c140af8019160201240028097005a10fc2e58001175e1d3458480350cc5003e00c8b010062001404b80191602000402a80510cc60072005c00b001e2c3201ac0191602001404b85da801f003c016c063160e00040a0400f85160024582815f000a025c00c8b01009210fc60585cb17ea00b40078055162500b60048b05000a006458080010cc62c2413b8141160d003e0048b0502be00645808005012e02240008a47148a0a3c14a800f161600bc1948a5c801f063c173400b80122c140af8005012e0064580870f05160024582815f000a025c04680191602043c0858b090cc6003c005860f1625002e0188055063a29742e5800b17be06ea007c019160200140048b05021e06e40af8097011602240008a47148a0f4c2c68463080a0a6458384b90ad62e8c1ee82010d4a0ba418c832f137600a402381af14ba06640954009800a00645808009001e02ec584802d022a00d2016c00f027e00b43298005001e02ec58480bf162e00241e9809700322c041f083e916322c6c0ab866103b6016458582c305821672016c5cb000a003c05d8b09017e2c5c004809700322c04016803587c22c62016c3270da9003e00483e116320064580832b00120fa458d83e1163200645808b11001e2c340028097014217e4323802d162e0dac23b838c805b00241f48b1b07c22c6458880191602001404b80bd161204540ab80a8801f000404e8b110012001404580191602291c52280f907c20f941f583e91632065458d81cf08b212e458e837304521be429f843d0b5e147a004c00101fe04a4000810301fe0b74082828b000a025c04680191602291c5228009162e198c05f8b0916220a4c14b8291161a28d4112815509721442004cb190002040c07f82dd0516001404b808d00322c045238a45064e002458880bb1612075414b8291161a28d41188155097202da004c0190712000407f8005048a0484060400580ae00141c1804c800b015c002815f1609001601a803d162e0024007802d161a089400c8b010002040c07f828b020a01942e58bdf01c606ec0df8b0f000a12e40368a7509da025458a8b13047e00ec58e4065806a00f458b80191602003c051805517562c4c18c8bb8806b015c0af81630069015e01e8b170012003c0168b0d044a006458080a300020194587806d00ae2c4c018831d00aa297412985cb0ba2019c00584b917be194c2e18b150c7a29d40dd837d0516025411f828d163a2c1432180fd02760b0438c405780ca2c3c036803d162e0024007802d161a089400c8b010146012417080571816019c58a837d012a08fc58e8075097205c4129831902d101d60168b0d0976187a02bc065161e01b401e8b17001e01d402b8311012a0c3c11f817080af01d41be8b1500ce01dc18984b900ad01de1e9800f005a2c3411280a300322c04024800906fa2c5403385e1068e0e0c58d86730c3200f458b8385163a150412a82cf0b5e11a4330846716122c6423a812f133d019601e8b170012003c0168b0d044a006458080a3009201940c485d70cf2302c25c8615067a173402a8b1305c201d431e86bd162a2c7426f8541027a07cc15f851c80eb0064580800f005a2c3401e8b170b9a01545898319065e028202ac031063a1ae201ec009001e00b4586822500322c04051804906ee00f400f8095047e2c3c03280551816175c2e684b90c022dd458940578012003c0168b0d044a006458080a30092000425881a3000a0a2c1468baf00ea2c1201ec03d162a019c58e8009001e00b4586822500322c0405180490a7e12ec02a86210c26068c1608619071501561bb815f02c605545828b1b16120fa42408470807b2c74004800f005a2c3411280191602028c01e8a750c7a0c64199807d086e0fa4026c163163500f60168bf7001e091458e824300122c3411280191602028c00084b9007a0c64199830700fa040c26c858b0662115c5cc403d805a003c58e8009161a089400c8b01014605a41e98405160a0f841f48b191636058c19584368013003c0168b0d044a006458080a3007a01f401e8b0506ce003c00c8b0104562c740268b1b06d60dbc58b8b1506662fdc31e80090a56026c584404d84562c7401e8b050106) (ReplayFast.packedGroup 6 0x125c0308074816b0ecc2a7401387ea0fda001c01300061e5a059ca33171102be1dd83ec80ef007437680e10ded01462db83a70aa60d840588032808315842b484c680670d84020835c8037111c4334001800202f434140018036000415d8032809706c41328a2b0a9606ac423863b06b601da000c01b000202f40258050813f265c22687ba81331694535406982120342000c2a3000202f4152806902121bbc3e5840f0fe901ce28686970f96036c430406980660afc00d4063928613544b240618a5a17fa00dc2b5017a006c3cd844d12a1006e15a844701dd000600d82a3000100ce05e8904803702f415b82b50c96006a015c8190eda0384441401b803600cc3c18881104e23dc47c82730afa00aa019c03300a32214223876c80670b0441c893d0f2e09cc2be8033173d006e00d82bb0036012e15f88c9088e1e02019c0e10591006e00d88a1113e1dbc40d857704ea00ae5cf80e11385006e16389fc8027000c2f14011834e06bc013400381e61ea4163876e800303b41f480bd01da050c23682b701ce0404081801b07a60ad42d4859f0b4a16ac0fe8003091a044c04b80b5015e02ec0158b27164a2c0c0008011165a0a342d18be9002500ae01582bf0066036c06b4033888e20fa015c0dd01aa1bc2008c5a90b3e2c9c5928b31166a2c0c000815b0096089c01580611666027c04c8b370baa2fd41f182e902b9000e05e8143056e039c1e982b50b562dcc0a4806906ae083c10a821306b602cc04a8221000609040eb801116522c9c5928b3716562ccc597804b030e01ca008c011028e2d4c5a78b570562137c06e870680232cf459c8b47168a2d2408380c4800701440018b3d16722d040088b3e8007018c0a380c716762d4c5a58b51169a012c16f8033000501465948b2716562cbc0288b3081db006c07640dd81b6037441541018216040c00d80bd056e0ad40a1811102020454223873e822b059c06d896b026e039c59341018222006c08080bd0286042c08182b7167a04dc39f80db01ce2ca2088c0bd0222040a030c36900c1040608180bd0b56167c2d482b70036042c08980af0201044622389208203050c073810100020534593410b820602f415b844710d1040e05e82b501a2042c08140d181a21f6a087c7bb09aa1faa068c4450f95006e00d80d1017a042a086c2bf1055042e15f8904803702f400d8109889a111c4e8401b817a0adc00d802d8ebe11143ad401b856e106c05e87cb088a1f64373878b005a006c5d040d1883602f415a89fd056a0adc06881038f3603be222879881a31134385883d11ce03444ad40ed8b52167c2d285ab14fa044c24440bd81de03b405e841d056e106452585fd08d60ad4157858d0d4a072414c80ed0bf6292a05ec5a5017a03b2080c0db0d2d03b607680e881fb2434266890a81db0ad407640f981f203f449389710576233a07ec78d057e0b1c44b40f9889603d407c879705761ea207cc44b058e177a07ac76d0f020afc3b740f3857e0aec3c040ef856a192c3c680ef089a112407687e481e3113449440ef81c603bc15f87ca81df112c15f89dc81db108407140e981d2204c3e540e9889a24d2067c3bb019d0396436844b0ec9038e3f1844d0cb903662b4827f1461035e070870a81ab03543c380df0dc9035607080db0e01033e0678200817b02f42f8846b090a0e8406740d39212286c3c740d18aee2642067c3bb01d217f425740cb93c6032622687ea81870f9c34d40c18afa15dc45e40bf8b0225a205ec34d0405026e283809a8153163c05440b989ee159205bc4f5150102b62cc8c2f000d02a62bb840080e301c41f9407f880e28e2012c1f5004a01fc0498a410621029e28183a105ee0d72052c5b7123d028e2b886908143064453f409d89da0cfa04dc2f7118902263b3844d10b902162db848a810716041dc83d708621a4a040c06f091901fe0fc81f5093a282a03ec5e9040901de53f821680eb082c0bd823f0a6d01c603883ff0e4901c60388403081e261a038c71507ea1c5a037ca8b0aa501b6151829d01cd01963408b9c80b30fec3fe4057931a103c38d405585ee07c2010c2eb061d005e00b802101c9014e2ac805301ba038437a40538e56036c42d4051814e0b44158811c808f16dc023404d89f21b72012c02503ea07e411f834e809314040d788e4808f165c31f403d93ae12ac31282f3144d00ee2dc850111f900d62938524805f171c342402d8af615e42be85770aea27cc4648a070dae00bc0168a2d0ffe01140d4830b004e26ec018c0fb130900b62bb8a030aee15e4503857b13e61354016402f8aee28342bb8579140e15ec4f984d7005b0c1c4d14029889a1eba00ec01d01ba037c3b4401d8f8e036c42f401b81ba037c3af401987fa00642078415137900661fe89f507fa10244e34015802a1d0c39783f10e75005600a8a390e4d005620386708027174c04c400f84e6252a006c2730d8619fc5b2400b86a215ba004c7c9089a259a002c50503621d4a001c28d002500060008b0d03aa000a000c2310001000e588822700030024002809700322c0400080030cc601bc1b5800d16362c341ee807c8007000400c801d000a03040058b15161200245828b0100522c3400185cb17d22f7c00d81690c7a0f4c25c86cd08bd002e0048b0500320dc41b7800a80072c240148b0d0012)))) (q (q (ReplayFast.packedGroup 6 0x14a42db8a4b023a09b4035402580e2046c151858f0856162c0e48015020601c4087804101d60c3439084a10ace04a400f83ed01f6151c24f844300c615342b3820109fe0d5c1d58bf70a96090c2d280490049043e0388129020600541518b9d0cfa2d9c2c785090b2a05ac227806308560eec294830b11ae14ac2c5801f07da151c04a8291027d019e0338015061a056c08140978b6e0472033c01500e2162c0e480670082043c04b80eb87d20a6204bc103003e00540e4830d0e42159c151858f0856151c2c583ed01f6127c06d80eb148604cc5ce86850b8e0afc04b81170232037c19188fa82670afc09984490e52135447d413391fe13543a0409782ca0b4450b85af16b5019e0818015054601c40e4830b0b1e007c28485290a56043c2ca8b9d058a0b0c33f88d70b9204cc54480950a8e0f9404b85290616162c34584b90856130409f835315922bb40c58067100104fe1dd84c10b4e16841d585528267005415180710a121654227858f0ad60a442158694821f01c4099844900d9036e0228a2880e30c1c00ac2a102ea005414e8071011b18ac4214071802a05d414e802f80fe0afc010c82909aa20c200ac175054200bc4ff8103054205d4017811b002a0724151807101b61424046802081b72e7433e826f16ce05542bb898100c604fc0b4820080e3113c2ca850907060082017c1750b1e00bc1518070805f05d408182a1002a0724151802f01b614240108383011b0e7c04688c681b7040c2ca844f0b1e10a4052402f809e043c0a2857b0ffa00bc06d40218392162c5d28041098e156c01040bb84ca02ea0bac103060a0a8400a815b8b6e007c2a3811c817f213426a886a80ff214c26a8876802b005405f807f053a215a05fc015017e0a74225875c817f02fc00a815b053a21c20adc015053a21920aac95f09aa2502094c96d09aa251200ac01500fe253c094801500fe254c05fc1c907f602fa094c01500fe257200ac2a300fe00540948155137e13544c34155940201fc0e480bf126e01fc4e940bf973a19f41378b670aee02fa0a2c9f909aa2682099ca1109aa26b2094c01500fe01b64cb84d513c5013e3a384d50e450056151858f002a0a8c0278b9d0d0a171c2bb807f039205f403687bd0f9a1ccc06dc0db1296059c08b8271026501b65ce867d04de2d9c2bb807f0b1e04a421387c100da1c9c06d8167165104a60e480bf817e114c2848041151203ac1ed4123833a189a027c2a300fe27244ee87310ffa013c33f819d0b9209e4488411b929a13544bb407f8542046c03f829d0892210203fc11b02520a8c03f81230aee2e7433f814511d2035c3864145877205140aa86fe82471c4c0a28960823704a4151829d0236048c22482bf105d048e22488708237112403f811b0e6627dc2bb815a823715ec0a281530e09040e09181030996134c4f284cb09a6055a081c11b024613542698307132613542c7810282db134c0b6817393b2112c3e34171889a1da20b6c4d302c7112422687e082c31134376415f8fda057622689e482af11343f6415387720fd43fe81550cfd046e08d81570246134c14e814e82370a8409184d302360a8c39c815f09a6057439c411b8246134c15180130246055c26a84d3054620ec0a9844d0ffa1cb434280db02ce171c3818639023606840cf82270d8d055e09184d302ae1f420afc40f1389057641d89c502b7037c0acc5930e062e7c33f84a90aaa17120abc12309a60a8c0ab829d0ed1055e26986ed080605143e341558b9209d413c84a70aad054e3888959028b0ee406f857b0ffa19fc12c81450e050546509844913c9053e226885e829b2714431873901ae24520a4c13710bd051625483d0826f11244374123828e133409181450291048e09b814909ae048a0a4c4cd0fce135c3d98137860e04dc0a3c7e9089a278209bc4cd026e1f9c2668145889a277a09bc2a1026d050e20183f50e51050606b878e826f04dc3e7844d137d04fe2c583b70ad60a6407583d8827b113422287d4826f07242c582a3053a04dc42c89550e521ab43e189e302ce100c5b289cb0d0a09c42e3829901d6045a09bc44d026e1d8a09dc44d0ec504de1fa857b05021ff4356867d173e09bc138829901d6053a09ac3050129016e3a080d71245016622489de809f016434285c70af60c0c0e4801f02da18e412281e3009e016c08c89bb026703ac544413188922422093c12713bd04b64b1812b8fba11344e9412992c611343ee4127889a1f9a092c9a90892264a083c109020d048e2268a8c8217042c3dc41218a4618ca08fc26b023b13fc65d4115813e044c1638113013e045422688fa822b0b1c3c240af88d602ba089c771089a228a088c1650221035e20780d68223113c0424103889a230a080c10311f500a60148100821711344ca408b82161eaa02fc08b0482017c0f1408d811a05e200bc0170491042e3dc83f50f59020627f83a701020292083c1071315042622684490f61041e22587aa820711343c241018f56111c4c440ff889a1eda014c445005103ce455892f101103be281836481db16dc0cb40dd911203fa06bc0df174103562db83a70c7503462018b9c818f05ec105823f033103160ce80548183064c10c406b80d6025205ec57b018102ee280813880330ef446640158032005203ac5990ada0f0c1e0802680c3) (q (ReplayFast.packedGroup 6 0x19426682a30251019602f8015003200f403284d101061bdc0d980d881070a7c01e8019004e017c00a806509a2020c063813681070a744284065853a21e201ec065020a00f426b84cd004e006400a805f0152044404180fd099a26443e240a78cb6029c24786b28107041408880a901be035c381819d00aa2402032c065007a017c03ac4cd05461caa023c4950072011a032c03d00be0054032807505ee1334327812880eb00f402f84cd00e3112422687de80cb133426b87b480bf009c00a805f00730724056801f04fa0a8c01c405f802a125401380478062229201ec0270032005441d803d108e0674023805f13de271420180651219017e06f8051881e1c0a023c015007a02e400c8051008e279426882f71325011e0138019008e0fd422687d0808f00f400a80b90032011c268805f05ee26e202fc01501720bdc00a8847033a00640328902808f00f40238051802a02e442381b509ee12ac24b8027003215c400f858b134e142417089bb00ea0a8c39e87390e5a1d3c22d83f5010500f601e801913de0a844ac82bf121900f602f803d004e006441d801501be103c0388051018a1c0a038c40f01be20ec51089fb01a20ee438180710cfd017e01e8105004e006441d8281002a15c400f84950392269c05683850a6a008c138827d00be05340918b64818f29d4053405189a2006407f40478032055a01ec01905461d3c1508709057e1c42018c2e10cb5009e00a801900a200c4013803d008e019e26b84cd1366213c14d8949057e240201ec019004e00f414e885e807b005400c803100a2057c268844d008e1eda013c0150032014401384cd09ae00c403380c707de103c01e898e818f019c01384d7099a00c400a801900a2031c023898e818f005400c8051018e011c4d940c781be15dc5ce89cb0e0619fc2aa8071833a096406d4067802a0064028802709ae00c4151858f0e3a011e20c803c804f00c400a82a30032014406384d1004e0fbc033840f132600f62c6801f0a06011c01e80fb015d019e0b0872c804f006400a8051004e0a8c01880c70af21344038819d0a5e019c2c987030cfe037c2e4827901f9019e140806680e300c400a80270546006402880c709a20364038840f00aa264a038c5790b2619fc33e866716ce03744f789e9092615fc1a0842f00e103762c9867f04b2037c5cf855501b70f4417881f081b3015438f40c793ca28843a480df0aee103c5d0893080e317c44e740678e5a1d3c3a5871f0a2a10640738077166d00c600a80710352019c2c6801f0a060364018803c80e3019c02a8014804f16342b8801f0b2e125c27b8847017204ec12684ab004e298417280c680cf006400a805100ce133426b80711349019e0a884d1024901462b8801f092a07244d38307061602b418689990546014401384f700be14d2013c1b50352009a02fc23b145e036c02f4051803e1d4c25581b5004d011e17b80a701722e6201cc4950ae2008e2c580dd1511006600a84fd0032011c09c83ad01da007c01e80230b6e1b7c0288039075a16dc27e8419077e04ec07d869508da2042028c26d0269011e00a80190b6e13f40258015003201442db8571023a045c1358847008e06cc15c40518b161ffc24a81c905ea25fc51684fd0b6e0e9c2a9821100ce1ffc0228495061a15c400f86a70c1a014200cc0190256005209dc5710b2e125c4cc412b85ee13f41d182fb00aa02e417e88c50232046e27e8364823301ec1088a48821f102c51140b38236279a040c6bb02fd006600c801509fa020425582fd0166008c18940b3803e043a040c0b30032005427e801f09560bf404080fb021f009c31282f50da1020627e80808207113c41640b385461fe2040c0810da200ce17a80328103126405940338c7a2dd4502826d04ca00ca00cc0190102005200cc015061a1ffc5168045003e0bd44dd8a85008a12542b8801f03520062040c7ff092a0bd445240418276216200ac0410206020408c80bb05420054095810e827f050c39a89be821f02a42db8049004a047427f811700a214241f7824506a204fc08780ca827f2554222896482671ba42268728826325e44aa411182662704201872a821f18e408885948083132c0818081023202ec00a810f025604c402089e7057e242a099c40f07ea1cda020c0a9099616dc0248025023a13fc08b80510a120fbc12283510cca04a431c8595057e059c0204131875a16dc211862d0d1e13b2095c1030102046420c802482531134375411b889a1fba087c4cb054200540874119823204ac26889b101020054150811b020604a41f78024825700541508119023602040818a19135e277c2058129973a19f45b385770b6e012408e83a70a1209142d8868d0c71046e4b984d1128d046626a8015151d045e2db804909fe0e9c4768050821f255c22687a0810302040958081146e043c15f8130821f0a8452f40eb88961f12040c4cb002a02043ef844d13a902062658015089611243e240718892263a035c9cd088e1f0a02cc059141d019e27a85230a91018e27f805080831e2422d878a805f266c1fa898c802b0a840388015053a00bc0464025803e16dc040401582060054012830d02b50096012807105461a72012c10300ce009402080498b6e13fc48e404180ce0094081801500e201040318445127e13544aa40418a56) (ReplayFast.packedGroup 6 0x4414181ad002e29fa008c00507be000400a858f055d00060008019000a017415483df01760994280801515220e8c2d28011033a007c04e83ef006600da00fc0050746007c12e8094802303040f14001800a0f7c00c800500020c1c20f80bb04ca140400f83a30a9a0c0431680810086087410c835900220efc07b8895019a1a0a01bc05700cd00ce00a81e88033006408b8019000a00cc01f80b30996258c5084033806e0054019403f8746015417b803f023500ce0198020807f00fc08c403787be001200cc005003e13fc00c8049027214a42a340198032005407c40338582038a010c02100bd00661538018802f09ec00b4019800a0bec002801507be00cc00c881d10c20b0441e4019802a00141ef803300321dcc3e582c10f31006600a800507be00cc225803700320a141f7802501c60b044ee40198896012c02783ef003200940cf880a809f0b044f1892f1019012e401819f12a900de1ef805a806700141ef8015089a00cc01b80478eaa1dac1608756806f005401b828504e615f4226897b0b260f1c33f8557094e009a01bc44d0eee1dec3c087510aee0f22019c30707de0fd420380250f9900a61f7833e803300940964005803200cc00280288067135c00c84d1000a1fb426b84d102b900660028019006e045c0838019000a00cc01bc015056e140414181ad04ca2d8410f81e3055200da019c4d109aa006400284ff008e01640198b78808f001408b403d8a02012a018c0eb13a900a603687b5099a03fa00cc019002a045200cc029000a135c268801907de102c01289e4803300c42688029000a005400c8833104216dc15d811f108900c626884d7000a057c002803109a2135402789df007a011a027c7a3009e038401e87e68063134400a803080db263c26689928053041c00284d1021e134400280e5000a00a426884d7002a00c40a8803d008e013e3d180e10f220aec3d04047800a255c15d890a807b0a140ce8338806322cc22687788053134426a8126804f009c3f5400d8fd60b1c3c74005800a00a400a88a3009e265a002c00d0296001401484d710be005445a800d0f8e2a540ce81a9036a112c4ec8495050a0fbc1ff8417088e271439689cf0b1217c4057865b01ee28fa014c029001a06cc0364029801a011c2c78015007a0fbc24a8109089a00a4045803108d6033a01ec03d089a01fc3b84047802a003400284d7008d01fe03f8284808f05c4205804700ff067454a406d952a0032023c285004711343be4005801a001402383ef00460054012858f0935011e0068a2d0366011a033c861050a22e202fc8af08961dca023c023001a28b4023819d002a017c430810d1079017e142805b9126220c15f88b8808f0034043804680af11344094047808e16dc02b840b020d015e00680470b6e28b40ce801500420a140784047801a008c15c87ff09fa016c023852900ad016e15c87ff061a015e54280a2809f0b1c47d404794f21522011c00d0b7229c42958529004500862268774801b0054006811509aa135c0548a1c801b00842c7800d07de00941fc403987fe102c4df400d80ce02b4153800c804f0b043cf400d80ce02b403380210556003400a8b9d0cfe1724013808904d616e405e84490072047405f40398892047402d402780be207a006c01513f201b403f804f001a2352010c0270042000401c8057035a019c4d884d7143a14040234057802a045403384d700ae005405340578072009c01080010a0206b4023c2650506087c01b819303c500e61548027804e00e4036807f009e015c00a804711a9015e00a84d51156011e2be803b84e61a2201cc02700ae15dc0138021002a019c01d811509ae00e201dc047007615dc3948859001e1f0a01dc047007602341608842811b0b04061403b803e1efc01d852b133a0b6a023c0150aee207c37d88b101ae221a013c015004e01b403f804708160452023c0c9002a13544db88ab092215f40ac83c70795009e00a804700ce009c16080670556009c4aa808d01872e7433f85c914361e7a013c015114e22c426b88d3002a009a010c02100ce0a9c056c015018502a600a811509ae029e46982c7125502261638908804f112401388ca80430054010806d00fe02a4053804f01be02243d188d481130224054c591081626c44db83c91011029e03f80891362135c50e8449004e2842044c01509aa03ca02bc06700ca015a041c8b100eb11343bb4067802a135408a4021802a008408a403d889a1d62010c03d09aa0084032c41708161ca2010c4d5004100e643a88d313c200e43a24021802a019440f82c70041019600a806504e615dc3568b9e80cb2e7433f85c900bf1bec45880df03cd011e08a83ef09aa135c205841113c200944e9403d802a045426a80150556030a01cc2730cf5009e20e80248047007c2a383990c75006600c84cd1411006642884d110f1005600a8039017200f400c805f05ee019a00cc065002a00e405c88470366041400c803d004e008c43c84d105ee2142011c015108e06d405c84970b2e15c400f81c905c226ec0114039807a009c00a8047099a135c03a829d10b600e44254075853a011c266803d00be11343b24047853a005400c8027007a0194023887910c6134442882f710fe21e404485150292029c0cd866880cb006402f806500ea0a8c396406580be))) (q (ReplayFast.packedGroup 6 0x12007c5b304f2003a008c015007d0036008801f0032135c0064019800a0674008804f003e135c00c8815050a1c0c45a80df0df9001602e800480230074002c005002200d40414011803e0a9c01d8011000a0194013867f0b921ab403885ef00e9009e5ce8698802300c400280110012009c0174011854e00ec01e857d000a1e8c2c980110cfe0b1c2e4802a807b0014041403b854e00ec002801f09ae21d201dc2a7000a007c000807f09a221ca01cc4d7006f1f4c00f40358516001409882c1051600140654033889a00a200fc01f013e0b1c080402b81a600aa018c005007100a60258029054a256a014c0150095009e235806a804b0bdc02f40219182000200fc113054a0054085401d800e0022007c02b050d001e00386ab010a0e9c01284fd0b6e003c32584e10dbe0e1c00e8538801f003c51683a7004a13f42db801f004200dc17e807a803f003c00385b7074e021401284fd145a0d841bf8810801f001c04283a70c52009427e85710b6e009c2cf801f06c2003c171860906fe12b402280971022097c4d58052803f0e9c27e85b7003d009e0038085074e009427e85710b6e019c2c2801f8422154a003c5b709fa007c241855303b6001a00fc4fd0b6e0294240862900dd001e00f83a7000e04bc475401f874e28b401284fd0b6e007c013806e803f0e9c2db88f2800f001c2ec826b000f007c01284fd0ae216dc16a8067074e028c2b1800703ba0d641ba860c804f023c0488538803f28b401284fd003e05e2012c5710b6e012406a804f04ca09ac15c40218162293200ec4950c1e07da004c0e900120084163878c8013005415280088037005400240178a7601843354013892e0132008c7eb10ee03844f14005809e0044002801309a6005c15d82c11275005e47a82c71305004600284d5022a004c00080110a461274028804d00ae1e72008c01309aa0454000801100360014265801d002e009415d891b08862492012c02507de108c3d182c100e5005e2658031002e018a00ec4cb00b5001626a81150996134c00280268023004c001400589aa129408a84d3000a00ec4468307117601b400840058026132c26a811501ea00040148351000a014400e40298996000405b801d889a22ca00dc01309a613542658115004e011c000801d0036000400e802900660aec160883880670e94420402989aa0454265800100a221ec1608844803b132c269801d06a202dc0144027800220944108523093a01440268760803b212415d8836802f18a41d385b709f20d44013836100f2084c01a854e8027013c26984d50002004c00b811502da0ad40fe84f90b2e0b3c23a85bb00860e842d680e7003a29b41308a670156095c52d8394802f16e413384cf0229004e00984d3002e0f7c26a81068027135408a8043006601a400084d3094a018c31b887f002601da019c4d5094a045402184cb09a600cc1ef803c80670004031863706a20074009803300fa040c23f40278a0e0d44013855b009a149c01a83990c5d018e1a8806280ff13d40904077902e24bc470407190b217bc458406189ee0182036c57b02a50186049806080d716ec20e8912806727ec4988a5110f10036019800d081e264a033c5b708a1014627a805080bf02e4000405d908e000202dc44d12ad00f601e844d088a1f5a027c29d009d007e35d801e80b31dfc22688b680af0aec48b40538002160a027c2a7009d004e00984d3027d014629180ec809f000c226804b8592270c15f82c1110501262cb84b6807f236c2c9403d939e111c3e3402d805a113442a4039827a01aa017c039005d006e00d8768806f16dc01e4033801a1c7a00ec077003a1cb2013c599096d007e2db80b4801f0e9c1e7400d8816105c3964005917e22b2000c00f000a009c00a801f09a600340008048801b00cc00f84d3001a02244f1400d889a003200fc01f0067003c00280278366015200fc001003e004448682c713dd007e00a8001089a1df43c982c70fe5003e0078027003e13343b28029889a216a013c00505f6003c00f84d30081007e00780010033053c3b4400f803200dc0028015003e003c26684d3004e277c45982f700aa026c077819d189600a41424027889a1de43f3857d05ee01542da819d00a60144375400f803200dc0008005002a205401387c713ca132c0a382f7013616d4077800f189600a2013c001002a006440a8037000a113401f82f700aa16d40ce807700a21bb200fc01f05f6001200fc001002a007c26980270d5a00cc3d180498eee11340084033803e134c0138005060e04fa013c01f00320004002804309a6005401980270eed00ce269844d0022255416089e2803f00640008005002a2054019801f001e0c1c009400f889a22d4007872c80670c1c021804b009200ca025c8150b2619fc02487c70efa1fc43f487d104e6124451d4049889a22d44ac82c113dd010e2dd817702dd004e00989c5081e1ce201fc7ed09961fa201bc005074200660008005006e005c17d80188077005446984cb11b100de00b84cd006301c401840338f8e0fd43e8401f802a1f1c3be803b0dd90066269812c802f058c0b94011802a22d426988b080030064280800500020ec413480990a9a01e410f80a1043900060008019000a0e7413283850a99000600c800501360064132800500020e8c2a68a910b4a) (q (ReplayFast.packedGroup 4 0x422680050005001e002804b00030a940004005855a000600380010009001e005844d000d0006163800105420afc0198008800b003422680048003000402c400d800227c2005c001121d002600087a6800f00043ca40058fea000600080210025000600480010026003c150800d000e006c00f84d7004500060098001001e0a84002819d001a002c00c8284801f003c006801300220054003844d0f4a0b043be400f801e004a008c00d0026002c00a8005033a00444488285081600dc0004011802e004c00a8005033a002c13c84330d0e00742c98011017a135c183801e803b004c000800d0033102c01b40178002004c00a8005033a002c00388e10b6610cc343800d123200da006c00d0026001c4f7800f80720002006c013000e002c0278019005200041508005033a003c219868700be2e741f780170b76006c006817714f5006e0128012803300040098007058200dc00a84d71169001602a80048027005400d80131162242400d82c713c5004e00c8013002a1134005801b0f461dda009c0130016038400a801b003a1dda00cc4070026006400d82a31196007615580348033102c00f8013008600d400d844d05461dda009c00b0036032c22681330aee0502005c04f0036010401080150002125c027802d00261f4c005823f0cd6) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23196 : (runProg 6 (evenMask 217) (s23196,get4 s23196 0) p23196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s23196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5234 u93 93) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R Z5822 u127 127),Z1079,Z1079⟩,Z2251,Z3498⟩,⟨⟨(R u7 Z310 7),(R Z5418 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1288,Z6216,Z1288,Z1288⟩,Z2489,Z3860⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5527 u93 93),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u99 Z1793 99),Z6713,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u126 Z2813 126),(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R Z809 u79 79),(R Z5649 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,(R u71 Z2019 71),(R u57 Z3030 57),(R (R Z4965 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5867 u127 127),Z1129,Z1129⟩,Z2285,Z3550⟩,⟨⟨(R u7 Z339 7),(R Z5442 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6300,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u121 Z2548 121),(R Z4112 u78 78)⟩,⟨⟨(R u92 Z578 92),(R (R Z5565 u93 93) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1833,Z6942,Z1833,Z1833⟩,Z2851,Z4847⟩,⟨⟨Z884,(R Z5679 u127 127),Z884,Z884⟩,(R u102 Z2067 102),(R u126 Z3200 126),(R Z4986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5345,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6020,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2346 u110 110),Z3663⟩,⟨⟨Z386,Z5482,Z386,Z386⟩,⟨(R u31 Z1560 31),Z6404,(R u31 Z1560 31),(R u31 Z1560 31)⟩,(R u99 Z2656 99),Z4437⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5589,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1871,Z7339,Z1871,Z1871⟩,Z2888,Z4883⟩,⟨⟨Z943,(R Z5756 u106 106),Z943,Z943⟩,(R u121 Z2126 121),Z3325,(R (R Z5014 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5381 u106 106) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),Z6112,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2418,Z3799⟩,⟨⟨Z459,(R Z5507 u127 127),Z459,Z459⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6516,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R Z2740 u54 54) u61 61),Z4724⟩,⟨⟨(R u7 Z723 7),(R Z5624 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R u102 Z1974 102) u110 110),(R u121 Z2957 121),(R Z4945 u78 78)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5776 u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u99 Z2224 99),Z3390,(R Z5039 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5257 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z5832,Z1103,Z1103⟩,Z2255,Z3505⟩,⟨⟨(R u71 Z318 71),(R Z5426 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1339,Z6236,Z1339,Z1339⟩,(R Z2503 u110 110),Z3866⟩,⟨⟨Z548,(R (R Z5545 u93 93) u106 106),Z548,Z548⟩,⟨(R u99 Z1803 99),Z6886,(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2825,(R Z4823 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5664 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2030,(R u121 Z3058 121),(R (R Z4970 u78 78) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5328 u93 93),Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z5872 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2292 u106 106),Z3568⟩,⟨⟨(R u7 Z343 7),Z5452,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6328,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u52 Z2576 52),Z4248⟩,⟨⟨(R u92 Z582 92),(R Z5573 u93 93),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u52 Z1837 52),Z7078,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2857,(R Z4862 u106 106)⟩,⟨⟨(R u84 Z894 84),Z5690,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u102 Z2071 102),(R u126 Z3206 126),(R (R Z4990 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5349,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,Z6036,Z1197,Z1197⟩,(R u62 (R u46 Z2360 46) 62),Z3694⟩,⟨⟨(R u1 Z398 1),(R Z5487 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1569 31),Z6434,(R u31 Z1569 31),(R u31 Z1569 31)⟩,(R u52 Z2667 52),Z4464⟩,⟨⟨Z654,Z5593,Z654,Z654⟩,⟨(R Z1894 u38 38),Z7394,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2925 u116 116),Z4895⟩,⟨⟨(R u84 Z952 84),(R (R Z5760 u106 106) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u46 Z2147 46),Z3341,(R (R Z5019 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5396 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,Z6128,Z1224,Z1224⟩,Z2427,Z3805⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5512 u93 93),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6628,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2761,(R Z4745 u78 78)⟩,⟨⟨Z772,Z5629,Z772,Z772⟩,(R u7 Z1981 7),(R u121 Z2962 121),(R Z4949 u78 78)⟩,⟨⟨Z1032,(R Z5783 u106 106),Z1032,Z1032⟩,(R u99 Z2233 99),Z3427,(R Z5044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5842 u127 127),Z1114,Z1114⟩,Z2259,Z3521⟩,⟨⟨(R u71 Z326 71),(R (R Z5430 u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1370 92),Z6252,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u57 Z2512 57),Z3881⟩,⟨⟨Z557,(R (R (R Z5550 u93 93) u106 106) u127 127),Z557,Z557⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6890,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2830,Z4835⟩,⟨⟨(R u65 Z843 65),(R Z5668 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2054 u38 38),(R u52 Z3079 52),(R (R Z4974 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5334 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5972,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,(R u46 Z2299 46),Z3609⟩,⟨⟨(R u71 Z363 71),(R Z5467 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1461 31),Z6348,(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R Z2608 u116 116),Z4359⟩,⟨⟨(R u92 Z592 92),(R Z5578 u93 93),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u99 Z1848 99),Z7124,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2873 u127 127),(R (R Z4867 u106 106) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5697 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2075,(R (R Z3232 u61 61) u64 64),(R Z4995 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5360,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),Z6052,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2404,Z3722⟩,⟨⟨(R u65 Z427 65),Z5495,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1614 31),Z6452,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R u52 Z2674 52),(R Z4571 u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z5609 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1905 102),Z7464,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2929 u116 116),(R Z4922 u78 78)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5767 u106 106) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R Z2160 u58 58),Z3357,(R Z5026 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z5402 u127 127),Z247,Z247⟩,⟨Z1235,Z6160,Z1235,Z1235⟩,(R (R Z2452 u79 79) u127 127),Z3824⟩,⟨⟨Z517,(R Z5516 u93 93),Z517,Z517⟩,⟨Z1712,Z6664,Z1712,Z1712⟩,Z2770,(R Z4785 u93 93)⟩,⟨⟨Z782,(R Z5637 u127 127),Z782,Z782⟩,(R u7 Z1993 7),(R u126 (R u121 Z2996 121) 126),(R Z4954 u78 78)⟩,⟨⟨Z1047,(R (R Z5788 u106 106) u127 127),Z1047,Z1047⟩,Z2243,Z3443,(R Z5051 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5313 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R Z5856 u127 127),Z1124,Z1124⟩,Z2273,Z3545⟩,⟨⟨(R u7 Z335 7),Z5437,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1393 u95 95),Z6280,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u121 Z2541 121),(R Z4096 u78 78)⟩,⟨⟨(R Z571 u28 28),(R Z5560 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1818,Z6897,Z1818,Z1818⟩,Z2847,Z4842⟩,⟨⟨(R u65 Z854 65),Z5673,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z2059 102),(R u126 (R u121 Z3156 121) 126),(R (R Z4981 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5339 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z5988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2336,Z3616⟩,⟨⟨(R u71 Z367 71),(R (R Z5472 u106 106) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1547 u78 78) u93 93),Z6380,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,Z2613,(R Z4405 u93 93)⟩,⟨⟨Z615,(R (R Z5583 u93 93) u127 127),Z615,Z615⟩,⟨Z1857,Z7184,Z1857,Z1857⟩,(R Z2877 u127 127),Z4873⟩,⟨⟨Z917,(R Z5706 u127 127),Z917,Z917⟩,(R u57 Z2086 57),(R u126 Z3305 126),(R Z5000 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5376 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1209 84),Z6084,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2412,Z3757⟩,⟨⟨Z436,Z5500,Z436,Z436⟩,⟨(R u92 Z1651 92),Z6484,(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R u52 (R Z2688 u20 20) 52),Z4667⟩,⟨⟨(R u7 Z716 7),(R Z5614 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1957 102),Z7727,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2950 121),(R Z4940 u78 78)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5771 u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R Z2213 u35 35),Z3384,(R Z5034 u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5409,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u57 Z1253 57),Z6184,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2461,Z3835⟩,⟨⟨Z529,(R (R Z5520 u93 93) u127 127),Z529,Z529⟩,⟨(R u102 Z1751 102),Z6688,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u126 (R u102 Z2806 102) 126),(R Z4798 u127 127)⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z5643,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,(R u71 Z2012 71),(R u57 Z3020 57),(R Z4961 u78 78)⟩,⟨⟨(R Z1074 u93 93),(R Z5806 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2247,Z3471,Z5218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5237 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5827 u127 127),Z1082,Z1082⟩,Z2252,Z3500⟩,⟨⟨(R u7 Z315 7),(R (R Z5421 u93 93) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6220,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2498,Z3861⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5529 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u99 Z1794 99),Z6744,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4818 u93 93)⟩,⟨⟨Z811,(R Z5651 u127 127),Z811,Z811⟩,(R u99 (R u71 Z2021 71) 99),(R u57 Z3032 57),(R (R Z4966 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z5868 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2286,Z3551⟩,⟨⟨(R u7 Z340 7),(R Z5444 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6304,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u121 Z2550 121),(R Z4116 u78 78)⟩,⟨⟨Z579,(R Z5566 u93 93),Z579,Z579⟩,⟨(R u52 Z1834 52),Z6981,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2852,(R Z4848 u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z5686 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u102 Z2068 102),(R u126 Z3201 126),(R Z4987 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5346,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u95 95),Z6028,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u62 (R u46 Z2351 46) 62),Z3668⟩,⟨⟨Z387,Z5483,Z387,Z387⟩,⟨(R u31 Z1562 31),Z6408,(R u31 Z1562 31),(R u31 Z1562 31)⟩,(R u99 Z2658 99),Z4455⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z5590,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1885,Z7342,Z1885,Z1885⟩,(R u52 Z2897 52),Z4887⟩,⟨⟨(R u84 Z947 84),(R Z5757 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2128 121),Z3326,(R (R Z5015 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5387,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1220 84),Z6120,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2423,Z3800⟩,⟨⟨(R Z487 u78 78),(R Z5508 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1692 65),Z6520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4732 u127 127)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5625,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R (R u102 Z1975 102) u110 110),(R u121 Z2958 121),(R Z4946 u78 78)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5778 u106 106) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u99 Z2226 99),Z3422,(R Z5040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5270 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5834 u127 127),Z1105,Z1105⟩,Z2256,Z3506⟩,⟨⟨(R u71 Z321 71),(R Z5427 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z6240,Z1341,Z1341⟩,(R Z2504 u110 110),Z3868⟩,⟨⟨Z551,(R (R Z5546 u93 93) u106 106),Z551,Z551⟩,⟨(R u99 Z1805 99),Z6887,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2826,(R Z4828 u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5665 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2047,(R u121 Z3059 121),(R (R Z4971 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5330 u93 93) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z5956,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2294 u106 106),Z3570⟩,⟨⟨(R u7 Z344 7),(R Z5453 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6332,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R Z2585 u54 54) u58 58),(R Z4313 u93 93)⟩,⟨⟨(R u92 Z589 92),(R Z5574 u93 93),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u52 Z1838 52),Z7091,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2858,(R Z4863 u106 106)⟩,⟨⟨Z897,Z5691,Z897,Z897⟩,(R u102 Z2072 102),(R u126 Z3208 126),(R (R Z4992 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5353 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1198,Z6040,Z1198,Z1198⟩,(R u62 (R u46 Z2364 46) 62),Z3696⟩,⟨⟨(R u65 Z415 65),Z5488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 Z1574 31),Z6436,(R u31 Z1574 31),(R u31 Z1574 31)⟩,(R u52 Z2668 52),(R Z4476 u106 106)⟩,⟨⟨Z657,Z5596,Z657,Z657⟩,⟨Z1897,Z7407,Z1897,Z1897⟩,(R Z2926 u116 116),Z4898⟩,⟨⟨Z958,(R Z5761 u106 106),Z958,Z958⟩,(R u46 Z2149 46),Z3351,(R (R (R Z5020 u78 78) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5397,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1226 84),Z6148,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2428,Z3818⟩,⟨⟨Z493,(R Z5513 u93 93),Z493,Z493⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6656,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2766,(R Z4746 u78 78)⟩,⟨⟨Z775,(R Z5631 u127 127),Z775,Z775⟩,(R u7 Z1986 7),(R u121 Z2963 121),(R (R Z4951 u78 78) u127 127)⟩,⟨⟨Z1038,(R Z5784 u106 106),Z1038,Z1038⟩,(R u99 Z2235 99),Z3428,(R (R Z5046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z5844,Z1116,Z1116⟩,Z2260,Z3522⟩,⟨⟨(R u71 Z332 71),(R Z5433 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1375 92),Z6264,(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u57 Z2518 57),Z3885⟩,⟨⟨Z561,(R Z5551 u93 93),Z561,Z561⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6893,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2833,(R Z4837 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5669 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2055,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4976 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5335 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),Z5976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u46 Z2304 46),Z3610⟩,⟨⟨(R u71 Z364 71),(R Z5468 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6352,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2610 u116 116),(R Z4369 u93 93)⟩,⟨⟨Z594,(R (R Z5580 u93 93) u127 127),Z594,Z594⟩,⟨(R u99 Z1849 99),Z7159,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2874,Z4869⟩,⟨⟨(R u84 Z905 84),(R Z5701 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2076,(R u126 Z3301 126),(R Z4996 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z5362 u127 127),Z163,Z163⟩,⟨Z1206,Z6056,Z1206,Z1206⟩,Z2407,Z3750⟩,⟨⟨(R u65 Z428 65),Z5496,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6472,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u52 Z2677 52),(R Z4580 u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z5610 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,Z7475,Z1923,Z1923⟩,(R Z2930 u116 116),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨(R u84 Z999 84),(R Z5768 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2189,Z3372,(R Z5029 u78 78)⟩⟩,⟨⟨⟨Z259,Z5403,Z259,Z259⟩,⟨(R u57 Z1239 57),Z6168,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2453 u79 79) u127 127),Z3825⟩,⟨⟨Z518,(R Z5517 u93 93),Z518,Z518⟩,⟨Z1741,Z6672,Z1741,Z1741⟩,Z2771,Z4793⟩,⟨⟨Z783,Z5638,Z783,Z783⟩,(R u7 Z1997 7),(R u126 (R u121 Z2998 121) 126),(R (R Z4956 u78 78) u106 106)⟩,⟨⟨Z1049,(R Z5795 u127 127),Z1049,Z1049⟩,Z2244,Z3445,(R (R Z5055 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R Z5859 u127 127),Z1125,Z1125⟩,Z2274,Z3546⟩,⟨⟨(R u7 Z336 7),Z5438,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1421 92),Z6284,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u121 Z2542 121),(R Z4100 u78 78)⟩,⟨⟨(R Z572 u28 28),(R Z5561 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u52 Z1830 52),Z6898,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2848,Z4843⟩,⟨⟨(R u65 Z856 65),Z5674,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2061,(R u126 Z3195 126),(R Z4983 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),Z6008,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2342 u110 110),Z3619⟩,⟨⟨(R u71 Z368 71),Z5478,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 Z1554 31),Z6384,(R u31 Z1554 31),(R u31 Z1554 31)⟩,(R u52 Z2620 52),(R Z4407 u93 93)⟩,⟨⟨Z620,(R (R Z5585 u93 93) u127 127),Z620,Z620⟩,⟨Z1859,Z7198,Z1859,Z1859⟩,Z2878,Z4874⟩,⟨⟨(R Z938 u20 20),(R Z5707 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2121 121),(R u126 Z3306 126),(R (R Z5001 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5377 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1213 84),Z6092,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2413,Z3763⟩,⟨⟨Z452,(R Z5502 u127 127),Z452,Z452⟩,⟨(R Z1656 u95 95),Z6492,(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R u52 (R Z2689 u20 20) 52),Z4716⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5615 u106 106),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u102 Z1963 102),Z7729,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2951 121),(R (R Z4942 u78 78) u106 106)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z5772 u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R Z2214 u35 35),Z3385,(R (R Z5035 u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5411 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1270 121),Z6188,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3854⟩,⟨⟨Z535,(R (R Z5522 u93 93) u106 106),Z535,Z535⟩,⟨Z1754,Z6692,Z1754,Z1754⟩,(R u126 Z2807 126),Z4807⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5644,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u71 Z2013 71),(R u57 Z3021 57),(R Z4962 u78 78)⟩,⟨⟨(R Z1075 u93 93),Z5808,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2248,Z3472,(R Z5222 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5241,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z5829,Z1088,Z1088⟩,Z2253,Z3501⟩,⟨⟨(R u7 Z316 7),(R Z5423 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6224,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2501 u110 110),Z3863⟩,⟨⟨Z546,(R (R Z5543 u93 93) u106 106),Z546,Z546⟩,⟨(R u99 Z1797 99),Z6884,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u126 Z2816 126),(R Z4819 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5652 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 (R u71 Z2022 71) 99),(R u121 Z3046 121),(R (R Z4967 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R Z5870 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2290 u106 106),Z3563⟩,⟨⟨(R u7 Z341 7),Z5447,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6308,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2560,(R Z4197 u93 93)⟩,⟨⟨(R u92 Z580 92),(R Z5567 u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u52 Z1835 52),Z7049,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2854,(R Z4859 u106 106)⟩,⟨⟨(R Z887 u20 20),Z5688,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u102 Z2069 102),(R u126 Z3203 126),(R Z4988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5347,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z6030,Z1182,Z1182⟩,(R u62 (R u46 Z2354 46) 62),Z3689⟩,⟨⟨(R u1 Z389 1),Z5484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 Z1563 31),Z6428,(R u31 Z1563 31),(R u31 Z1563 31)⟩,(R u99 Z2659 99),Z4456⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5591,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1888,Z7349,Z1888,Z1888⟩,(R (R Z2902 u54 54) u64 64),Z4891⟩,⟨⟨(R u84 Z948 84),(R Z5758 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2131 u106 106),Z3328,(R (R Z5016 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5390,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),Z6124,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2425,Z3801⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5509 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1694 65),Z6524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2757,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨Z758,Z5626,Z758,Z758⟩,(R (R u102 Z1976 102) u110 110),(R u121 Z2960 121),(R Z4947 u78 78)⟩,⟨⟨Z1023,(R Z5780 u106 106),Z1023,Z1023⟩,(R u99 Z2230 99),Z3424,(R (R Z5041 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5276 u106 106) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5836 u127 127),Z1108,Z1108⟩,Z2257,Z3517⟩,⟨⟨(R u71 Z322 71),(R Z5428 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1358 31),Z6244,(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R Z2506 u110 110),Z3875⟩,⟨⟨Z553,(R (R Z5548 u93 93) u106 106),Z553,Z553⟩,⟨(R u99 Z1808 99),Z6888,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2827,Z4829⟩,⟨⟨(R u1 Z827 1),(R Z5666 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2052 u38 38),(R u121 Z3060 121),(R (R Z4972 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5332 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5964,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,Z2295,Z3589⟩,⟨⟨(R u71 Z361 71),(R Z5465 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6336,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2596,(R Z4316 u93 93)⟩,⟨⟨Z590,(R (R Z5576 u93 93) u127 127),Z590,Z590⟩,⟨(R u99 Z1845 99),Z7103,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2864,(R Z4865 u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z5692 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2073,(R u126 (R Z3210 u110 110) 126),(R Z4993 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5356,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,Z6044,Z1202,Z1202⟩,(R u62 (R u46 Z2367 46) 62),Z3708⟩,⟨⟨(R u65 Z418 65),Z5492,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1579 31),Z6440,(R u31 Z1579 31),(R u31 Z1579 31)⟩,(R u52 Z2671 52),(R Z4564 u106 106)⟩,⟨⟨(R u46 Z661 46),(R Z5597 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u102 Z1902 102),Z7419,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2927 u116 116),(R Z4900 u127 127)⟩,⟨⟨Z961,(R Z5762 u106 106),Z961,Z961⟩,Z2151,Z3353,(R Z5022 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5398,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1227 84),Z6150,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2432,Z3822⟩,⟨⟨Z514,(R Z5514 u93 93),Z514,Z514⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6658,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2767,(R Z4748 u78 78)⟩,⟨⟨Z777,Z5632,Z777,Z777⟩,(R u7 Z1987 7),(R u121 Z2964 121),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z1044,(R (R Z5785 u106 106) u127 127),Z1044,Z1044⟩,Z2238,Z3430,(R Z5048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5309 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z5848,Z1119,Z1119⟩,Z2261,Z3524⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z5435,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u92 Z1376 92),Z6272,(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u121 Z2535 121),(R Z4076 u78 78)⟩,⟨⟨Z564,(R Z5556 u93 93),Z564,Z564⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6895,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2836,(R Z4839 u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5670 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2056 u38 38),(R Z3118 u116 116),(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5336 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5980,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,Z2310,Z3611⟩,⟨⟨(R u71 Z365 71),(R Z5470 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),Z6356,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2611,(R Z4392 u93 93)⟩,⟨⟨Z599,(R Z5581 u93 93),Z599,Z599⟩,⟨(R u99 Z1851 99),Z7163,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2875 u127 127),Z4870⟩,⟨⟨(R u84 Z906 84),Z5703,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2081,(R u126 Z3302 126),(R Z4997 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5374 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1207 u20 20),Z6060,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2409,Z3754⟩,⟨⟨(R u65 Z430 65),(R Z5498 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1644 92),Z6476,(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u52 Z2680 52),Z4644⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5611 u106 106),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u102 Z1951 102),Z7483,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z2947 57),(R Z4937 u78 78)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5769 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2196,Z3375,(R Z5030 u78 78)⟩⟩,⟨⟨⟨Z268,Z5405,Z268,Z268⟩,⟨(R u57 Z1242 57),Z6172,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2454,Z3830⟩,⟨⟨Z519,(R Z5518 u93 93),Z519,Z519⟩,⟨(R u102 Z1744 102),Z6676,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 Z2800 126),Z4794⟩,⟨⟨Z802,Z5639,Z802,Z802⟩,(R u71 Z2007 71),Z3018,(R Z4959 u78 78)⟩,⟨⟨(R Z1070 u93 93),Z5800,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2245,Z3446,(R (R Z5056 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5317 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z5861 u127 127),Z1126,Z1126⟩,Z2275,Z3547⟩,⟨⟨(R u7 Z337 7),Z5439,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6292,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u121 Z2544 121),(R Z4103 u78 78)⟩,⟨⟨Z574,(R Z5562 u93 93),Z574,Z574⟩,⟨Z1831,Z6900,Z1831,Z1831⟩,Z2849,Z4844⟩,⟨⟨Z864,Z5676,Z864,Z864⟩,Z2062,(R u126 Z3197 126),(R Z4984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5342 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),Z6012,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2344 u110 110),Z3620⟩,⟨⟨(R u71 Z369 71),(R Z5480 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u31 Z1556 31),Z6392,(R u31 Z1556 31),(R u31 Z1556 31)⟩,(R u99 Z2651 99),(R Z4408 u93 93)⟩,⟨⟨Z621,(R (R Z5586 u93 93) u127 127),Z621,Z621⟩,⟨Z1862,Z7303,Z1862,Z1862⟩,(R u52 Z2884 52),Z4880⟩,⟨⟨(R Z940 u20 20),(R Z5754 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2123 121),Z3318,(R (R Z5012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5378 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1215 84),Z6100,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2415,Z3776⟩,⟨⟨Z453,Z5503,Z453,Z453⟩,⟨Z1659,Z6504,Z1659,Z1659⟩,Z2719,(R Z4719 u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5616 u106 106) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7812,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2954 121),(R Z4943 u78 78)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5773 u106 106) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u99 Z2220 99),Z3386,(R Z5036 u78 78)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5414 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z6192,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2472,Z3858⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5524 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u102 Z1757 102),Z6700,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 Z2809 126),Z4810⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z5646 u127 127),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,(R u99 (R u71 Z2016 71) 99),(R u57 Z3022 57),(R Z4963 u78 78)⟩,⟨⟨Z1076,(R Z5810 u127 127),Z1076,Z1076⟩,Z2249,Z3488,(R Z5227 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5243,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5831 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2254,Z3503⟩,⟨⟨(R u7 Z317 7),(R Z5425 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6232,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2502 u110 110),Z3864⟩,⟨⟨Z547,(R (R Z5544 u93 93) u106 106),Z547,Z547⟩,⟨(R u99 Z1799 99),Z6885,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4822 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5663 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2023 71),(R u121 Z3047 121),(R (R (R Z4969 u78 78) u93 93) u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5327 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5871 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,(R Z2291 u106 106),Z3564⟩,⟨⟨(R u7 Z342 7),Z5448,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6320,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u52 Z2564 52),Z4240⟩,⟨⟨Z581,(R (R Z5571 u93 93) u127 127),Z581,Z581⟩,⟨Z1836,Z7064,Z1836,Z1836⟩,Z2855,(R Z4861 u106 106)⟩,⟨⟨(R u84 Z891 84),Z5689,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z2070 102),(R u126 Z3204 126),(R Z4989 u78 78)⟩⟩,⟨⟨⟨Z87,Z5348,Z87,Z87⟩,⟨Z1196,Z6032,Z1196,Z1196⟩,(R u62 (R u46 Z2358 46) 62),Z3691⟩,⟨⟨(R u1 Z392 1),Z5485,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1566 31),Z6432,(R u31 Z1566 31),(R u31 Z1566 31)⟩,(R Z2661 u116 116),Z4457⟩,⟨⟨Z653,Z5592,Z653,Z653⟩,⟨(R Z1893 u38 38),Z7384,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2914,(R Z4893 u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z5759 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u46 Z2143 46),Z3337,(R (R Z5018 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5394,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,Z6126,Z1223,Z1223⟩,Z2426,Z3803⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z5511 u93 93) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u65 Z1695 65),Z6532,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2758,(R Z4743 u78 78)⟩,⟨⟨Z770,Z5628,Z770,Z770⟩,Z1977,(R u121 Z2961 121),(R Z4948 u78 78)⟩,⟨⟨Z1025,(R (R Z5782 u106 106) u127 127),Z1025,Z1025⟩,(R u99 Z2232 99),Z3425,(R Z5042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5299,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,Z5838,Z1110,Z1110⟩,Z2258,Z3519⟩,⟨⟨(R u71 Z325 71),(R Z5429 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1369 92),Z6248,(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2507,Z3880⟩,⟨⟨Z555,(R (R Z5549 u93 93) u106 106),Z555,Z555⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6889,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2828,Z4830⟩,⟨⟨(R u65 Z840 65),(R Z5667 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2053 u38 38),Z3071,(R (R Z4973 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5333 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z5968,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u46 Z2297 46),Z3608⟩,⟨⟨(R u71 Z362 71),(R Z5466 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1443 92),Z6340,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R Z2607 u116 116),Z4355⟩,⟨⟨(R u92 Z591 92),(R Z5577 u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u99 Z1846 99),Z7114,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z2872 u127 127),(R Z4866 u106 106)⟩,⟨⟨(R u84 Z902 84),Z5693,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2074,(R u31 Z3231 31),(R Z4994 u78 78)⟩⟩,⟨⟨⟨Z141,Z5358,Z141,Z141⟩,⟨(R Z1203 u20 20),Z6048,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2401,Z3716⟩,⟨⟨(R u65 Z424 65),(R Z5493 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z6448,Z1606,Z1606⟩,(R u52 Z2672 52),(R Z4568 u106 106)⟩,⟨⟨Z663,(R Z5608 u106 106),Z663,Z663⟩,⟨(R u102 Z1903 102),Z7430,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2928,(R Z4902 u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z5765 u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u46 Z2154 46),Z3355,(R Z5023 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5400,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,Z6152,Z1228,Z1228⟩,(R (R Z2451 u79 79) u127 127),Z3823⟩,⟨⟨Z515,(R Z5515 u93 93),Z515,Z515⟩,⟨(R u65 Z1703 65),Z6660,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2769,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z779,Z5636,Z779,Z779⟩,(R u7 Z1992 7),(R u126 (R u121 Z2992 121) 126),(R Z4953 u78 78)⟩,⟨⟨Z1046,(R (R Z5787 u106 106) u127 127),Z1046,Z1046⟩,Z2242,Z3437,(R (R Z5050 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5311 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z5852 u127 127),Z1123,Z1123⟩,Z2262,Z3527⟩,⟨⟨Z334,Z5436,Z334,Z334⟩,⟨(R u92 Z1377 92),Z6276,(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R u121 Z2538 121),(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R Z569 u28 28),(R Z5559 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6896,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2839,Z4840⟩,⟨⟨(R u65 Z853 65),(R (R Z5671 u106 106) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 Z2057 102),(R u126 (R u121 Z3155 121) 126),(R (R (R Z4978 u78 78) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5337 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z5984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2332,Z3613⟩,⟨⟨(R u71 Z366 71),(R Z5471 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1544 126),Z6360,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2612 u116 116),(R Z4396 u93 93)⟩,⟨⟨Z609,(R Z5582 u93 93),Z609,Z609⟩,⟨(R u99 Z1853 99),Z7169,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2876 u127 127),Z4871⟩,⟨⟨Z915,(R Z5704 u127 127),Z915,Z915⟩,Z2083,(R u126 Z3304 126),(R Z4999 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5375 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1208 u20 20),Z6080,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2411,Z3756⟩,⟨⟨(R u65 Z431 65),Z5499,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1649 92),Z6480,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u52 Z2683 52),(R Z4648 u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5612 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1954 102),Z7485,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4939 u78 78)⟩,⟨⟨(R u84 Z1002 84),(R Z5770 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2210 u35 35),Z3382,(R Z5033 u78 78)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5407 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),Z6176,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2459,Z3832⟩,⟨⟨Z523,(R Z5519 u93 93),Z523,Z523⟩,⟨(R u102 Z1750 102),Z6680,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 Z2803 126),Z4796⟩,⟨⟨Z803,(R Z5642 u127 127),Z803,Z803⟩,(R u99 (R u71 Z2010 71) 99),(R u57 Z3019 57),(R Z4960 u78 78)⟩,⟨⟨(R Z1073 u93 93),(R Z5801 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2246,Z3469,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5321,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R Z5865 u127 127),Z1128,Z1128⟩,Z2277,Z3548⟩,⟨⟨(R u7 Z338 7),Z5441,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 Z1423 92),Z6296,(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R u121 Z2547 121),(R Z4104 u78 78)⟩,⟨⟨Z577,(R Z5563 u93 93),Z577,Z577⟩,⟨(R u52 Z1832 52),Z6928,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2850,Z4846⟩,⟨⟨Z882,Z5678,Z882,Z882⟩,Z2064,(R u126 Z3199 126),(R Z4985 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5344,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z6016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2345 u110 110),Z3661⟩,⟨⟨(R u71 Z370 71),Z5481,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u31 Z1557 31),Z6400,(R u31 Z1557 31),(R u31 Z1557 31)⟩,(R u99 Z2655 99),(R Z4416 u93 93)⟩,⟨⟨Z625,(R Z5588 u106 106),Z625,Z625⟩,⟨(R Z1870 u116 116),Z7328,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u52 Z2885 52),(R Z4882 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5755 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 Z2125 121),Z3323,(R (R Z5013 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5379 u106 106),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1217,Z6108,Z1217,Z1217⟩,Z2417,Z3780⟩,⟨⟨Z456,(R Z5505 u127 127),Z456,Z456⟩,⟨(R u1 Z1666 1),Z6512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2735,(R Z4720 u127 127)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5619,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7814,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2955 121),(R Z4944 u78 78)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5774 u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2222,Z3388,(R Z5037 u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5416 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2485,Z3859⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5525 u93 93),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1762 u106 106),Z6708,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4813 u93 93)⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5647,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,(R u71 Z2018 71),(R u57 Z3029 57),(R Z4964 u78 78)⟩,⟨⟨Z1077,(R Z5815 u127 127),Z1077,Z1077⟩,Z2250,Z3489,(R Z5231 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23196 ok23196)
