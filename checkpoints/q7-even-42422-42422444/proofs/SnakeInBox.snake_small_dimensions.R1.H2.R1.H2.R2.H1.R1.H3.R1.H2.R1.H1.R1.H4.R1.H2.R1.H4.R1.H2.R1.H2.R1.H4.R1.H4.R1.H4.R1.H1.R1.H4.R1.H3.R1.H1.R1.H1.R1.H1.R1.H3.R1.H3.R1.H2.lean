import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s18089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130525565012131902) (lf 155653) (lf 155653)) (lf 31339638464533) (lf 1067481769849749676) (lf 125352782102552)) (node (node (lf 9887652990688889487364) (lf 7453340366678639755276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 125908377182403) (lf 3195139) (lf 1035927978309894198)) (node (node (lf 32437673615379) (lf 7453250307880231714852) (lf 32437673615379) (lf 32437673615379)) (lf 1695947) (lf 3522871) (lf 1053962168028708954)) (node (lf 15637717129) (lf 69825364451415) (lf 126452897726522) (lf 137998776074262))) (node (node (node (lf 1335435) (lf 7453151213295266594824) (lf 1335435) (lf 1335435)) (lf 105015642841239) (lf 2023669) (lf 900814491930394668)) (node (node (lf 1695879) (lf 1044916484390191124) (lf 1695879) (lf 1695879)) (lf 1468229559387799624) (lf 3178765) (lf 1053967664244621370)) (node (node (lf 6375596059) (lf 7453340380972290916390) (lf 6375596059) (lf 6375596059)) (lf 14295916739) (lf 3293511) (lf 1117021358502314090)) (node (lf 1053937981860438154) (lf 15772442819) (lf 119856096591962) (lf 1130514567479771162))) (node (node (node (lf 9463472261) (lf 6494019600652427411464) (lf 9463472261) (lf 9463472261)) (lf 32439015923739) (lf 2007253) (lf 1035922480751755308)) (node (node (lf 14161207443) (lf 8191120063133374562326) (lf 14161207443) (lf 14161207443)) (lf 58829979639883) (lf 3227927) (lf 1035937873914544200)) (node (node (lf 15235080355) (lf 8560199070791429079082) (lf 15235080355) (lf 15235080355)) (lf 6376054867) (lf 3375461) (lf 1130525561388253192)) (node (lf 792728653582860428) (lf 61029942616103) (lf 1026915279751708696) (lf 1130511269750145062))) (node (node (node (lf 40133852274697) (lf 7453151215494289850380) (lf 40133852274697) (lf 40133852274697)) (lf 13624713411) (lf 2056429) (lf 98964503134260)) (node (node (lf 1237015) (lf 7453277323980437848090) (lf 1237015) (lf 1237015)) (lf 14832738507) (lf 3309863) (lf 117655261151318)) (node (node (lf 161631833481250) (lf 999906875724562488) (lf 161631833481250) (lf 161631833481250)) (lf 1558297154224275530) (lf 3187075) (lf 1130488178797658132)) (node (lf 62125695672337) (lf 136904835899593) (lf 1053952271081603096) (lf 1130507971886301232)))) (node (node (node (node (lf 286739) (lf 1130534361507938372) (lf 286739) (lf 286739)) (lf 134152566751396) (lf 69826572574799) (lf 8456634392)) (node (node (lf 11610988677) (lf 8560199054298754662412) (lf 11610988677) (lf 11610988677)) (lf 125908377182341) (lf 3260675) (lf 100064014762038)) (node (node (lf 85232590957989897410068490) (lf 999889283538419748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 16040714443) (lf 3473723) (lf 125352782102624)) (node (lf 127554490237064) (lf 105785658223678075989245982) (lf 9329049658) (lf 1130514567211335702))) (node (node (node (lf 7158066364012550996100) (lf 693629113164054536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220161190) (lf 2023651) (lf 8486466138791496826924)) (node (node (lf 3288473613) (lf 7453178242589612261398) (lf 3288473613) (lf 3288473613)) (lf 7047028745) (lf 3162383) (lf 128650377510970)) (node (node (lf 1335331) (lf 8560199068592405823526) (lf 1335331) (lf 1335331)) (lf 14430134419) (lf 3244363) (lf 1130480481410842632)) (node (lf 26941055131685) (lf 1603338648727339076) (lf 136348502524000) (lf 1130494776941264932))) (node (node (node (lf 10000375941) (lf 8781415865796572561416) (lf 10000375941) (lf 10000375941)) (lf 1432179320012849182) (lf 7986798647) (lf 94566456623148)) (node (node (lf 46732801122309) (lf 999881586957025302) (lf 46732801122309) (lf 46732801122309)) (lf 99740291233317385788735498) (lf 3408153) (lf 112158642536524)) (node (node (lf 10773132750418740527108) (lf 909823886718599216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 122609976631447) (lf 3506533) (lf 1130488178260787212)) (node (lf 1062946280693858444) (lf 1108016365787996386) (lf 94566456066072) (lf 1130531060959739942))) (node (node (node (lf 1188989885655097348) (lf 7453160222693544607756) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1017928978064244931) (lf 8523735135) (lf 100063074795574)) (node (node (lf 10256777044239291965458) (lf 1044919782925074458) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 14832738501) (lf 3244331) (lf 1035945570495938646)) (node (node (lf 11745419427) (lf 1071967769371164728) (lf 11745419427) (lf 11745419427)) (lf 9224362949183415074970) (lf 9060483096) (lf 1130500273425743892)) (node (lf 167133284016144) (lf 1925227) (lf 117654187327512) (lf 1130525564072607792)))) (node (node (node (node (lf 1138821) (lf 1130531064717836382) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 13503584176538450182222) (lf 810742499382820908)) (node (node (lf 139275) (lf 738671706507608084) (lf 139275) (lf 139275)) (lf 8412670172895966150788) (lf 3350935) (lf 1026940568519524410)) (node (node (lf 1269901) (lf 7453250308979743342630) (lf 1269901) (lf 1269901)) (lf 13826097352) (lf 3277119) (lf 128651317035104)) (node (lf 32438613270563) (lf 14967029966) (lf 117657073090646) (lf 1130493676758532122))) (node (node (node (lf 2483101701) (lf 6493992579054663139336) (lf 2483101701) (lf 2483101701)) (lf 9076653868811560468630) (lf 2056403) (lf 8634058105779951190060)) (node (node (lf 1812111379) (lf 6493992586751244533782) (lf 1812111379) (lf 1812111379)) (lf 13490495625) (lf 3293455) (lf 963880277863219272)) (node (node (lf 3422871587) (lf 792726996664057898) (lf 3422871587) (lf 3422871587)) (lf 186922681647172) (lf 3424597) (lf 1130493675550572552)) (node (lf 1351106279510458404) (lf 128108474425509) (lf 126452897923174) (lf 1130507971080994852))) (node (node (node (lf 13221666949) (lf 882780298319167496) (lf 13221666949) (lf 13221666949)) (lf 12819292335) (lf 16577781943) (lf 8634058110177997701172)) (node (node (lf 12147925139) (lf 8191237156723686408214) (lf 12147925139) (lf 12147925139)) (lf 129206375243971) (lf 3277083) (lf 116556689047636)) (node (node (lf 12148056227) (lf 8191264192615101841456) (lf 12148056227) (lf 12148056227)) (lf 16711868617) (lf 3309935) (lf 1130500272888872972)) (node (lf 16040468655) (lf 1908841) (lf 1026920777309929496) (lf 1130507971483648042))) (node (node (node (lf 221195) (lf 747674507715854348) (lf 221195) (lf 221195)) (lf 55531042021443) (lf 1040505) (lf 8486484158687564480566)) (node (node (lf 963870385950048390) (lf 8560199061995336056858) (lf 963870385950048390) (lf 963870385950048390)) (lf 130305886822541) (lf 3522861) (lf 119854284406874)) (node (node (lf 11879637157) (lf 8191264200311683235902) (lf 11879637157) (lf 11879637157)) (lf 14832804045) (lf 94567329153068) (lf 1130514567077117972)) (node (lf 3959857203) (lf 9224444023324234498250) (lf 119854284357656) (lf 134703730999352)))) (node (node (node (node (lf 1204359) (lf 6272523563778688778248) (lf 1204359) (lf 1204359)) (lf 31339772698647) (lf 131407076245678) (lf 819749698637578284)) (node (node (lf 1216014782356914186) (lf 7453250299084138692628) (lf 1216014782356914186) (lf 1216014782356914186)) (lf 6912860227) (lf 3227913) (lf 119855223881786)) (node (node (lf 1810573) (lf 909818389160460326) (lf 1810573) (lf 1810573)) (lf 5839167571) (lf 3162439) (lf 1053967665586847844)) (node (lf 10994736881380184383498) (lf 7181475939) (lf 119856096346202) (lf 137999044509722))) (node (node (node (lf 4630618117) (lf 6272640657369000624136) (lf 4630618117) (lf 4630618117)) (lf 1405154423445291032) (lf 1728691) (lf 94566456492076)) (node (node (lf 12013707411) (lf 7453232285785140805654) (lf 12013707411) (lf 12013707411)) (lf 15638012041) (lf 3227925) (lf 109958679756872)) (node (node (lf 12013838499) (lf 1044928579018096682) (lf 12013838499) (lf 12013838499)) (lf 14295916693) (lf 3440987) (lf 137997836550152)) (node (lf 95119232770189) (lf 9003074085041039229124) (lf 136348770959472) (lf 1130500274633703462))) (node (node (node (lf 1237127) (lf 7453340364479616499720) (lf 1237127) (lf 1237127)) (lf 1597507) (lf 16712130793) (lf 8634103146174271488052)) (node (node (lf 14295408773) (lf 747682204297248794) (lf 14295408773) (lf 14295408773)) (lf 8634058124478159274122) (lf 3162407) (lf 981902374027870294)) (node (node (lf 12148056197) (lf 909831583300042808) (lf 12148056197) (lf 12148056197)) (lf 16644751560) (lf 3424627) (lf 1130514566540247052)) (node (lf 12819226791) (lf 66528037642341) (lf 119852807700504) (lf 1130525563669954602))) (node (node (node (lf 1269899) (lf 7453250294686092181516) (lf 1269899) (lf 1269899)) (lf 112713432342723) (lf 991329) (lf 100064014630966)) (node (node (lf 31337759301641) (lf 747687701855387684) (lf 31337759301641) (lf 31337759301641)) (lf 7449731147) (lf 3309873) (lf 8634112174264247173210)) (node (node (lf 15637815463) (lf 8781695136252470034526) (lf 15637815463) (lf 15637815463)) (lf 53332690034775) (lf 100064887177270) (lf 1130493676490096662)) (node (lf 12148170899) (lf 15906726093) (lf 8456503320) (lf 138004682096696))))) (node (node (node (node (node (lf 286725) (lf 1130531062570352702) (lf 286725) (lf 286725)) (lf 1387139475112869924) (lf 62129856929895) (lf 126452293746712)) (node (node (lf 9887797105876965343236) (lf 7453367388276404027404) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 125907840344261) (lf 3219847) (lf 1053942375879884854)) (node (node (lf 50031738740763) (lf 7453277329477995986980) (lf 50031738740763) (lf 50031738740763)) (lf 1827023) (lf 3178809) (lf 119855224062042)) (node (lf 15637815433) (lf 69825364451407) (lf 128651921014842) (lf 1130507970141470742))) (node (node (node (lf 1335443) (lf 6124994647185017716744) (lf 1335443) (lf 1335443)) (lf 105015642742935) (lf 2056437) (lf 954857685445673004)) (node (node (lf 1695919) (lf 7453340371076686266388) (lf 1695919) (lf 1695919)) (lf 1468229559387799618) (lf 3195149) (lf 1053968763756265530)) (node (node (lf 4228112407) (lf 8191210143922015158310) (lf 4228112407) (lf 4228112407)) (lf 14295916691) (lf 3342663) (lf 128651317084266)) (node (lf 1053936882281627786) (lf 8634112179769926238370) (lf 125353386082400) (lf 1130525562596212762))) (node (node (node (lf 10000343173) (lf 765686707202113544) (lf 10000343173) (lf 10000343173)) (lf 1414164371814629418) (lf 2007221) (lf 1053936878321745964)) (node (node (lf 7748434236364146507923) (lf 7453277321781414592534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99739700883462732043010058) (lf 3277079) (lf 1053952271484534856)) (node (node (lf 8338730055520019054755) (lf 8781559999676346351658) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6376054807) (lf 3391845) (lf 1130531058946473992)) (node (lf 1062946280693907620) (lf 65427989127207) (lf 1035922479140667416) (lf 1103492970520854566))) (node (node (node (lf 1188963496839159812) (lf 6051207673089068548108) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 14161584323) (lf 2056413) (lf 918834384642457654)) (node (node (lf 47832447000599) (lf 882790193923817498) (lf 47832447000599) (lf 47832447000599)) (lf 15906480331) (lf 3326247) (lf 117656200675414)) (node (node (lf 161635054706722) (lf 1071964470836232248) (lf 161635054706722) (lf 161635054706722)) (lf 9224371956933029675210) (lf 3219847) (lf 1130493676355878932)) (node (lf 167129056116752) (lf 16712016101) (lf 112157702848536) (lf 1130511270421233712)))) (node (node (node (node (lf 548899) (lf 1130525565817438282) (lf 548899) (lf 548899)) (lf 134152566751380) (lf 69826438324327) (lf 6715425585324827770924)) (node (node (lf 13758472325) (lf 6124994653782087483412) (lf 13758472325) (lf 13758472325)) (lf 7822338331541218279556) (lf 3285391) (lf 109957605818426)) (node (node (lf 14698111123) (lf 7453340379872779288612) (lf 14698111123) (lf 14698111123)) (lf 16040845519) (lf 3522875) (lf 126451354222688)) (node (lf 127555161342088) (lf 122610245099727) (lf 109960223260744) (lf 1130525562327777302))) (node (node (node (lf 1089541) (lf 7453178234893030866952) (lf 1089541) (lf 1089541)) (lf 1107989974220161174) (lf 2023635) (lf 8634040091381441675308)) (node (node (lf 3288473609) (lf 8191048005539336503318) (lf 3288473609) (lf 3288473609)) (lf 57729259970569) (lf 3211535) (lf 128651317035066)) (node (node (lf 2617548835) (lf 8781559997477323096102) (lf 2617548835) (lf 2617548835)) (lf 14698569923) (lf 3260747) (lf 1130484879457419272)) (node (lf 26941055131661) (lf 1603338648727339044) (lf 136348770959456) (lf 1130496975964553252))) (node (node (node (lf 11074117765) (lf 792708304966385672) (lf 11074117765) (lf 11074117765)) (lf 1432213954964701214) (lf 16712130791) (lf 8633895980591412068404)) (node (node (lf 10182836929063844724740) (lf 1044917583901818902) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 113813212455107) (lf 3162395) (lf 981901275455766612)) (node (node (lf 10773348923200854310916) (lf 999895880608186416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1108007568553951382) (lf 3441003) (lf 1130493675819008012)) (node (lf 11879702699) (lf 9076870068535266394278) (lf 1053941275965161496) (lf 1130534359494672422))) (node (node (node (lf 1188989885655154697) (lf 7453178237092054122508) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1613893) (lf 8523735103) (lf 100064014319670)) (node (node (lf 118209782145171) (lf 7453340374375221149722) (lf 118209782145171) (lf 118209782145171)) (lf 15906480325) (lf 3260715) (lf 117656200806486)) (node (node (lf 12282290339) (lf 1071978764487606328) (lf 12282290339) (lf 12282290339)) (lf 14832853205) (lf 9329164312) (lf 137998641856532)) (node (lf 1450159) (lf 61030076604459) (lf 117656200593432) (lf 1130531061630828592)))) (node (node (node (node (lf 1204357) (lf 1130534363252768862) (lf 1204357) (lf 1204357)) (lf 31339772796967) (lf 131407344877774) (lf 8486322023603420708908)) (node (node (lf 253969) (lf 7453223277486374420500) (lf 253969) (lf 253969)) (lf 6912811075) (lf 3547567) (lf 1035947767908483130)) (node (node (lf 1810587) (lf 792724797640802342) (lf 1810587) (lf 1810587)) (lf 1687756) (lf 3350935) (lf 136347495825504)) (node (lf 58827831877675) (lf 122610177982670) (lf 1035945568885194763) (lf 1130494776270176282))) (node (node (node (lf 4630585349) (lf 738665109437841416) (lf 4630585349) (lf 4630585349)) (lf 31339772813337) (lf 2056371) (lf 981879285223211052)) (node (node (lf 1812127763) (lf 738672806019235862) (lf 1812127763) (lf 1812127763)) (lf 128106595131529) (lf 3326223) (lf 963880279876485192)) (node (node (lf 6644097059) (lf 7453277332776530870314) (lf 6644097059) (lf 6644097059)) (lf 186922681647124) (lf 3473749) (lf 1130494775062216712)) (node (lf 1351106279510409228) (lf 125909316706469) (lf 126452293746699) (lf 1130514568150859812))) (node (node (node (lf 13221798021) (lf 909801896486043656) (lf 13221798021) (lf 13221798021)) (lf 12819284142) (lf 16577650871) (lf 981883683269722164)) (node (node (lf 14295408787) (lf 8560289131788860375062) (lf 14295408787) (lf 14295408787)) (lf 120410416439491) (lf 3195173) (lf 116556689178708)) (node (node (lf 125906229436579) (lf 8560199074089963962416) (lf 125906229436579) (lf 125906229436579)) (lf 16711852233) (lf 3342703) (lf 137998104985612)) (node (lf 11745452199) (lf 62129454243941) (lf 1053942375476805656) (lf 1130511270018580522))) (node (node (node (lf 352267) (lf 7453232280287582666764) (lf 352267) (lf 352267)) (lf 55531042054213) (lf 1040497) (lf 8634058111277509328950)) (node (node (lf 117659959222406) (lf 8781559990880253329434) (lf 117659959222406) (lf 117659959222406)) (lf 1695823) (lf 3178801) (lf 8486529214475047567450)) (node (node (lf 11208532105) (lf 8560199081786545356862) (lf 11208532105) (lf 11208532105)) (lf 1810645) (lf 98965106982964) (lf 1130525562193559572)) (node (lf 3959873587) (lf 9224444023324234301610) (lf 119855223881752) (lf 138002265882680)))) (node (node (node (node (lf 1335431) (lf 6493884492663606050824) (lf 1335431) (lf 1335431)) (lf 34638307581975) (lf 62129856913457) (lf 1035922479140782124)) (node (node (lf 1433739) (lf 7453277320681902964756) (lf 1433739) (lf 1433739)) (lf 1468220762757857346) (lf 3260681) (lf 128649974775866)) (node (node (lf 120956615032972) (lf 999890383050047526) (lf 120956615032972) (lf 120956615032972)) (lf 6107603027) (lf 3211591) (lf 125352782200932)) (node (lf 10994736881380117200906) (lf 7181492323) (lf 1035947770391609434) (lf 1130507970409906202))) (node (node (node (lf 2483200005) (lf 747672308692598792) (lf 2483200005) (lf 2483200005)) (lf 1405189058262908980) (lf 9224480056518695862450) (lf 8634103141776224976940)) (node (node (lf 14161191059) (lf 8191102048734865047574) (lf 14161191059) (lf 14161191059)) (lf 15638012041) (lf 3293461) (lf 109959619280968)) (node (node (lf 15235063971) (lf 7453340383171314171946) (lf 15235063971) (lf 15235063971)) (lf 14295802005) (lf 3277151) (lf 1130507969201946632)) (node (lf 97318390243469) (lf 9003074085041039229092) (lf 9060728944) (lf 134701314932774))) (node (node (node (lf 1368199) (lf 7453367386077380771848) (lf 1368199) (lf 1368199)) (lf 565315) (lf 136905708437736) (lf 8634112153373526245428)) (node (node (lf 14295670933) (lf 7453232287984164061210) (lf 14295670933) (lf 14295670933)) (lf 1679437) (lf 3211559) (lf 981902374967394390)) (node (node (lf 15369412773) (lf 999903577189630008) (lf 15369412773) (lf 15369412773)) (lf 16644735176) (lf 3539315) (lf 1130525561656688652)) (node (lf 16040452263) (lf 136904835915977) (lf 128649974464536) (lf 1130531061228175402))) (node (node (node (lf 1400971) (lf 7453277316283856453644) (lf 1400971) (lf 1400971)) (lf 117111478853827) (lf 925793) (lf 8634103147273783115830)) (node (node (lf 31337759285257) (lf 7010510435711887654948) (lf 31337759285257) (lf 31337759285257)) (lf 778319) (lf 3375413) (lf 1035947768579670106)) (node (lf 15637733513) (lf 69825498701915) (lf 119855827861562) (lf 1130494776001740822)) (node (lf 12282388643) (lf 15906726061) (lf 1035953265466703896) (lf 1130511271360757822))))) (node (node (node (node (node (lf 548869) (lf 1130534361105285182) (lf 548869) (lf 548869)) (lf 1387139475112869908) (lf 69826572574827) (lf 1117021358502264856)) (node (node (lf 81000834017446539126980612) (lf 8781532961585907662860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 117111478853765) (lf 3227907) (lf 9150639002936354357302)) (node (node (lf 10404224882845061103626) (lf 855774093315080228) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1958095) (lf 3211577) (lf 1117012562812010586)) (node (lf 96768164659336) (lf 69825364451359) (lf 128649974464523) (lf 1130511268676403222))) (node (node (node (lf 1597587) (lf 7453160220494521352200) (lf 1597587) (lf 1597587)) (lf 135802505322647) (lf 2007267) (lf 8043744281021662281772)) (node (node (lf 113261375733894) (lf 7453367392674450538516) (lf 113261375733894) (lf 113261375733894)) (lf 1646665) (lf 3244301) (lf 126451354222650)) (node (node (lf 6375596055) (lf 7453367402570055188518) (lf 6375596055) (lf 6375596055)) (lf 14698602707) (lf 3162443) (lf 1117021358905032810)) (node (lf 1053937981793255562) (lf 1876069) (lf 126452897726560) (lf 1130531060154433562))) (node (node (node (lf 11074084997) (lf 7231889363602151653384) (lf 11074084997) (lf 11074084997)) (lf 1564735) (lf 2023543) (lf 9150638997438796218412)) (node (node (lf 1220629) (lf 882787994900561942) (lf 1220629) (lf 1220629)) (lf 99740291179273090748661770) (lf 3293463) (lf 1053952272424058952)) (node (node (lf 1351717) (lf 8560289142783976652842) (lf 1351717) (lf 1351717)) (lf 14430134423) (lf 3424613) (lf 1130534357481406472)) (node (lf 1062946280693907596) (lf 7047274535) (lf 1053936877918584856) (lf 1130514568285077542))) (node (node (node (lf 9740205143287027277828) (lf 6272568601973985820684) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 15235326147) (lf 1941725) (lf 981884780365168694)) (node (node (lf 10256632915856673923090) (lf 909811792090693658) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 13758980237) (lf 3162411) (lf 1026938371241181270)) (node (node (lf 161635054829607) (lf 999910174259494968) (lf 161635054829607) (lf 161635054829607)) (lf 9224371956933029675162) (lf 3416479) (lf 1130494775867523092)) (node (lf 167133284016172) (lf 15638241481) (lf 116555749425176) (lf 1103492971191943216)))) (node (node (node (node (lf 9518817198302440800260) (lf 1130531063375659082) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 1098977826827436180) (lf 13503521126143666995278) (lf 8486313016404165951532)) (node (node (lf 13758734477) (lf 8559964871516177481748) (lf 13758734477) (lf 13758734477)) (lf 8412634141899923931268) (lf 3293443) (lf 109958679560250)) (node (node (lf 119857170497674) (lf 8781650068370359042084) (lf 119857170497674) (lf 119857170497674)) (lf 13893214409) (lf 3211583) (lf 126452293746784)) (node (lf 127555161325704) (lf 14967062742) (lf 116557293027412) (lf 1130531059885998102))) (node (node (node (lf 872488965) (lf 8191047997842755108872) (lf 872488965) (lf 872488965)) (lf 1107986125593821334) (lf 2023603) (lf 963864886713696300)) (node (node (lf 1204243) (lf 6125057705276382412822) (lf 1204243) (lf 1204243)) (lf 1646789) (lf 3244303) (lf 8456634426)) (node (node (lf 2885984291) (lf 8560289140584953397286) (lf 2885984291) (lf 2885984291)) (lf 14698569875) (lf 3293515) (lf 1130485978969063432)) (node (lf 24741897609229) (lf 1603338648727093284) (lf 9060728928) (lf 1130500274499485732))) (node (node (node (lf 13221601413) (lf 7453277314084833198088) (lf 13221601413) (lf 13221601413)) (lf 1432213954964668446) (lf 16712130775) (lf 1053941275965210676)) (node (node (lf 10182981044251920580612) (lf 7453340372176197894166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 120410416455883) (lf 3195163) (lf 1026937269984690260)) (node (node (lf 10773348927598900822020) (lf 1071953475719856176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14430150857) (lf 3457387) (lf 1130494775330652172)) (node (lf 11879702695) (lf 1108013067185963174) (lf 98963563118616) (lf 1130500274902138922))) (node (node (node (lf 109960357789828) (lf 738667308461096972) (lf 109960357789828) (lf 109960357789828)) (lf 55530236715075) (lf 8523604031) (lf 8486421108292781178934)) (node (node (lf 100065692762246) (lf 8191237158922709663770) (lf 100065692762246) (lf 100065692762246)) (lf 13758931085) (lf 3309867) (lf 1026940568519573594)) (node (node (lf 15503646887) (lf 1071984262045827128) (lf 15503646887) (lf 15503646887)) (lf 14832853197) (lf 1035922481624170540) (lf 1130507970007253012)) (node (lf 1450157) (lf 1630363545429098538) (lf 119853210615832) (lf 1130534360165761072)))) (node (node (node (node (lf 1335429) (lf 1130534363923857512) (lf 1335429) (lf 1335429)) (lf 34638441930791) (lf 131407344877742) (lf 8633895976193365557292)) (node (node (lf 647185) (lf 747678905762365460) (lf 647185) (lf 647185)) (lf 6912860233) (lf 3178761) (lf 1053962166686400570)) (node (node (lf 1220749) (lf 7453277330577507614758) (lf 1220749) (lf 1220749)) (lf 1687752) (lf 3547567) (lf 8456634464)) (node (lf 10994520700901422022666) (lf 1859683) (lf 117657073221718) (lf 1130496975293464602))) (node (node (node (lf 1409392645) (lf 7453223270889304653832) (lf 1409392645) (lf 1409392645)) (lf 66524279136309) (lf 1859795) (lf 1053936877919010860)) (node (node (lf 10134659219) (lf 7010501420816051503126) (lf 10134659219) (lf 10134659219)) (lf 1908937) (lf 3178773) (lf 981894676372734024)) (node (node (lf 11208532131) (lf 909820588183715882) (lf 11208532131) (lf 11208532131)) (lf 186922681532436) (lf 3490133) (lf 1130496974085505032)) (node (lf 97318390292645) (lf 130307766132901) (lf 128651921178730) (lf 1130534359360454692))) (node (node (node (lf 7231862348606289805445) (lf 999873890375630856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1564849) (lf 2039929) (lf 98963563479092)) (node (node (lf 117110136283283) (lf 8781650060673777647638) (lf 117110136283283) (lf 117110136283283)) (lf 8043708269824413548682) (lf 3227941) (lf 8412697199984778100822)) (node (node (lf 12148121765) (lf 8781560002974881234992) (lf 12148121765) (lf 12148121765)) (lf 14363033800) (lf 3482023) (lf 1130507969470382092)) (node (lf 12819226795) (lf 66527500755045) (lf 100063074762776) (lf 1103492970789290026))) (node (node (node (lf 614411) (lf 765688906225369100) (lf 614411) (lf 614411)) (lf 55531042086981) (lf 1040481) (lf 981884782781349942)) (node (node (lf 13745439023113) (lf 8560289133987883630618) (lf 13745439023113) (lf 13745439023113)) (lf 647243) (lf 3211569) (lf 8634103167064992415834)) (node (node (lf 15637733541) (lf 8781560010671462629438) (lf 15637733541) (lf 15637733541)) (lf 1810637) (lf 100064618610742) (lf 1130534358286712852)) (node (lf 12282405043) (lf 9224435015574619766954) (lf 126450683084824) (lf 138003608223800)))) (node (node (node (node (lf 1597575) (lf 7453115184498247565320) (lf 1597575) (lf 1597575)) (lf 93696104730989123407855638) (lf 7584210993) (lf 1053936877918699564)) (node (node (lf 1695883) (lf 909808493555810324) (lf 1695883) (lf 1695883)) (lf 1468229558850879554) (lf 3293449) (lf 7516979258)) (node (node (lf 2080595991) (lf 1044926379994841126) (lf 2080595991) (lf 2080595991)) (lf 5704933443) (lf 3227975) (lf 1053968764158951526)) (node (lf 783720904639398026) (lf 6913024067) (lf 119856096477274) (lf 1130511268944838682))) (node (node (node (lf 4630683653) (lf 7453232278088559411208) (lf 4630683653) (lf 4630683653)) (lf 1405189058262908952) (lf 2040053) (lf 8634112148975479734316)) (node (node (lf 10403111059) (lf 6494019608349008805910) (lf 10403111059) (lf 10403111059)) (lf 1663051) (lf 3162391) (lf 8634112164368642523208)) (node (node (lf 11476983971) (lf 7453367404769078444074) (lf 11476983971) (lf 11476983971)) (lf 9003002017000365523092) (lf 3318163) (lf 1103492968507588616)) (node (lf 130304007577741) (lf 1892455) (lf 9329164400) (lf 137999849816102))) (node (node (node (lf 1122313) (lf 8781532959386884407304) (lf 1122313) (lf 1122313)) (lf 5033730115) (lf 2056427) (lf 9150639001836842729524)) (node (node (lf 117110136283269) (lf 8191102050933888303130) (lf 117110136283269) (lf 117110136283269)) (lf 42336231399437) (lf 3227943) (lf 1026938369496318038)) (node (node (lf 125906229436549) (lf 1044939574134423608) (lf 125906229436549) (lf 125906229436549)) (lf 1794139) (lf 3252619) (lf 1130534357749841932)) (node (lf 16040583343) (lf 16712016103) (lf 7516667928) (lf 1130534359763107882))) (node (node (node (lf 1663115) (lf 909804095509299212) (lf 1663115) (lf 1663115)) (lf 117111747289283) (lf 3162371) (lf 8634112154473037873206)) (node (node (lf 1261038683667218452) (lf 7453232293481722200100) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 909391) (lf 3473717) (lf 1035947769519194202)) (node (lf 11879620745) (lf 69825498701911) (lf 119856096297018) (lf 1130496975025029142)) (node (lf 12282388627) (lf 15906676941) (lf 1053967664244621336) (lf 1103492972131467326))))) (node (node (node (node (node (lf 286731) (lf 1130525565414785092) (lf 286731) (lf 286731)) (lf 1387137825643986964) (lf 69826572574823) (lf 128651317035032)) (node (node (lf 9887797121270329483274) (lf 8191264172823892541452) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 117111747289221) (lf 3252619) (lf 1053942376819408950)) (node (node (lf 10404368998033136959498) (lf 909817289648832548) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14966972619) (lf 3277113) (lf 125351842578528)) (node (lf 127555161342116) (lf 105785658228184424664121374) (lf 128652189450298) (lf 1103492969447112726))) (node (node (node (lf 1597603) (lf 8191029983444245594120) (lf 1597603) (lf 1597603)) (lf 855784546461073558) (lf 2056439) (lf 963864884700430380)) (node (node (lf 1140957193) (lf 693636809745448982) (lf 1140957193) (lf 1140957193)) (lf 4899512329) (lf 3293453) (lf 126452293746746)) (node (node (lf 6375858207) (lf 8191264187117543702566) (lf 6375858207) (lf 6375858207)) (lf 14430134467) (lf 3195211) (lf 136347898544240)) (node (lf 1417261) (lf 57731139018789) (lf 9060614240) (lf 1130534358689366042))) (node (node (node (lf 13221568645) (lf 7453250292487068925960) (lf 13221568645) (lf 13221568645)) (lf 69823216705591) (lf 8523800631) (lf 1053936879261270060)) (node (node (lf 46732801155093) (lf 909809593067438102) (lf 46732801155093) (lf 46732801155093)) (lf 99740291233317385855918090) (lf 3326231) (lf 109959619412040)) (node (node (lf 55528894341157) (lf 882802288551723056) (lf 55528894341157) (lf 55528894341157)) (lf 14967038103) (lf 3457381) (lf 1130485979237498892)) (node (lf 1062944631225090188) (lf 7449927719) (lf 94565516541976) (lf 1130525563401519142))) (node (node (node (lf 1188989885118226436) (lf 6493929530858903093260) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 15235375299) (lf 137455329968348) (lf 1053942375476838454)) (node (node (lf 10256777031044749778962) (lf 999883785980280858) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130305886871693) (lf 3195179) (lf 1035945569556414550)) (node (node (lf 1324114369164140578) (lf 1044946171204288568) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 9224371956933029609626) (lf 3383707) (lf 1130496974890811412)) (node (lf 1369155862660481040) (lf 16712016073) (lf 981902372551442456) (lf 1130514568956166192)))) (node (node (node (node (lf 1106053) (lf 1130534361910591562) (lf 1106053) (lf 1106053)) (lf 134152566636692) (lf 13503584177088541540430) (lf 8633886968994110799916)) (node (node (lf 918828891447050372) (lf 7453178241490100633620) (lf 918828891447050372) (lf 918828891447050372)) (lf 8412670170696942895236) (lf 3318163) (lf 116554675683386)) (node (node (lf 1269909) (lf 765703199876530214) (lf 1269909) (lf 1269909)) (lf 13826097352) (lf 3244351) (lf 128650377511008)) (node (lf 1400875) (lf 14967062734) (lf 117656804655190) (lf 1130534358420930582))) (node (node (node (lf 1409359877) (lf 6272631650169745866760) (lf 1409359877) (lf 1409359877)) (lf 1107989974220062870) (lf 2056419) (lf 8486484153190006341676)) (node (node (lf 1543675923) (lf 6272631657866327261206) (lf 1543675923) (lf 1543675923)) (lf 13490495625) (lf 3260687) (lf 8043744296414825070664)) (node (node (lf 2886000675) (lf 8781650069469870669862) (lf 2886000675) (lf 2886000675)) (lf 1744981) (lf 3391829) (lf 1130488177992351752)) (node (lf 26941055082509) (lf 128108474425541) (lf 9329164384) (lf 137999715598372))) (node (node (node (lf 11074183301) (lf 8191147077034557440008) (lf 11074183301) (lf 11074183301)) (lf 11732696719070832541726) (lf 16712130743) (lf 900818889976905780)) (node (node (lf 83418980840614172431630340) (lf 8191210135125922136086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 120410282221763) (lf 3244315) (lf 116555749523540)) (node (node (lf 11611185315) (lf 7453367408067613327408) (lf 11611185315) (lf 11611185315)) (lf 16711868629) (lf 3285391) (lf 1130496974353940492)) (node (lf 12819243183) (lf 1108016365720846502) (lf 98964502642712) (lf 138000118251562))) (node (node (node (lf 106507) (lf 7453223273088327909388) (lf 106507) (lf 106507)) (lf 46734412128323) (lf 69826438225983) (lf 8633995060882726027318)) (node (node (lf 117657878806662) (lf 8191264180520473935898) (lf 117657878806662) (lf 117657878806662)) (lf 15906480269) (lf 3375405) (lf 1035947767908532314)) (node (node (lf 8486322024707295297670) (lf 7453367415764194721854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1810651) (lf 1053936880133685292) (lf 1103492969312894996)) (node (lf 3691421747) (lf 1630361895557480490) (lf 1053962166686400536) (lf 138001460478008)))) (node (node (node (node (lf 1597573) (lf 6051162634893771505672) (lf 1597573) (lf 1597573)) (lf 34638441930775) (lf 131407344681134) (lf 819749697698054188)) (node (node (lf 647199) (lf 7453232284685629177876) (lf 647199) (lf 647199)) (lf 6912925769) (lf 3211529) (lf 1117012562409111610)) (node (node (lf 1810581) (lf 882796790993584166) (lf 1810581) (lf 1810581)) (lf 1671368) (lf 3342661) (lf 136347898544224)) (node (lf 10994736873683535806474) (lf 6913040483) (lf 119855827910746) (lf 1130500273828397082))) (node (node (node (lf 2483134469) (lf 8191093033839028895752) (lf 2483134469) (lf 2483134469)) (lf 66524279119897) (lf 1859763) (lf 94565516967980)) (node (node (lf 10403094675) (lf 747680005273993238) (lf 10403094675) (lf 10403094675)) (lf 1646729) (lf 3195157) (lf 981894678385999944)) (node (node (lf 11476967587) (lf 999892582073303082) (lf 11476967587) (lf 11476967587)) (lf 14295916741) (lf 3539285) (lf 1130500272620437512)) (node (lf 97318390292621) (lf 128108474179749) (lf 128652189614186) (lf 1130496976098770982))) (node (node (node (lf 1122439) (lf 1071931485487300616) (lf 1122439) (lf 1122439)) (lf 1556656) (lf 8121032761) (lf 98964503003188)) (node (node (lf 12147925125) (lf 7453223280784909303834) (lf 12147925125) (lf 12147925125)) (lf 8634058124478226456714) (lf 3309861) (lf 8486484176279750525014)) (node (node (lf 11611185285) (lf 8781650074967428808752) (lf 11611185285) (lf 11611185285)) (lf 16644751572) (lf 3359091) (lf 1103492968776024076)) (node (lf 16040452267) (lf 66528037642343) (lf 100064014286872) (lf 1130514568553513002))) (node (node (node (lf 1155211) (lf 7231889365801174908940) (lf 1155211) (lf 1155211)) (lf 97926090784102505085681668) (lf 991345) (lf 100063075106870)) (node (node (lf 31337759301653) (lf 8781650062872800903194) (lf 31337759301653) (lf 31337759301653)) (lf 6375989323) (lf 3244337) (lf 1026940570264436826)) (node (node (lf 11879637129) (lf 8560289153779092930622) (lf 11879637129) (lf 11879637129)) (lf 1826911) (lf 100064887046198) (lf 1130488178931875862)) (node (lf 12148170915) (lf 9224444022773874507946) (lf 7516979224) (lf 138004279394360)))) (node (node (node (node (lf 1204363) (lf 8190984947447971807240) (lf 1204363) (lf 1204363)) (lf 105015642841255) (lf 1666396739890462770) (lf 900814490990870572)) (node (node (lf 1433735) (lf 999880487445397524) (lf 1433735) (lf 1433735)) (lf 1468229559387750466) (lf 3326217) (lf 8456503354)) (node (node (lf 4228112411) (lf 1071947978161717286) (lf 4228112411) (lf 4228112411)) (lf 14698586323) (lf 3260743) (lf 1053968765098475622)) (node (lf 8633859947400709554314) (lf 15504007363) (lf 119855828156506) (lf 1103492969715548186))) (node (node (node (lf 4630814725) (lf 8781397851398063046664) (lf 4630814725) (lf 4630814725)) (lf 34638576050203) (lf 2007269) (lf 1035922479812231212)) (node (node (lf 12013723795) (lf 7453250300183650320406) (lf 12013723795) (lf 12013723795)) (lf 58829979623499) (lf 3211543) (lf 1035937872975020104)) (node (node (lf 12013854883) (lf 8191264189316566958122) (lf 12013854883) (lf 12013854883)) (lf 1761367) (lf 3514795) (lf 1130514566271811592)) (node (lf 130303739076749) (lf 7449944167) (lf 819749693805658136) (lf 1130507971215212582))) (node (node (node (lf 40133852209157) (lf 8781650052977196253192) (lf 40133852209157) (lf 40133852209157)) (lf 614467) (lf 2056411) (lf 1053941277307781172)) (node (node (lf 954862087049461892) (lf 7453250302382673575962) (lf 954862087049461892) (lf 954862087049461892)) (lf 13758980293) (lf 3260711) (lf 1035945568885276758)) (node (node (lf 8412526040113556504708) (lf 909834881834975288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232909840411) (lf 3449251) (lf 1130485979774369812)) (node (lf 1450033) (lf 15638257865) (lf 8456192024) (lf 138000520904752))) (node (node (node (lf 1155085) (lf 999876089398886412) (lf 1155085) (lf 1155085)) (lf 125907840311491) (lf 3187075) (lf 1035927977370370102)) (node (node (lf 1269787) (lf 765702100364902436) (lf 1269787) (lf 1269787)) (lf 7449862223) (lf 3522869) (lf 1053962167089184858)) (node (lf 15637815461) (lf 52232909938767) (lf 9328918586) (lf 1130500273559961622)) (node (lf 1482805) (lf 15906480301) (lf 125351842578456) (lf 1130514569895690302))))))
set_option maxRecDepth 524288 in
private def p18089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76416580770b92016c2958253014a088c088827f034e1d0a27cc48f09f11d0e22f87430ef3260c3b1c7630f4604943bb4763823a04843c5474385e608443a187970efe02cc3ef817302ea1cdc3f580f9077e0aa407284bd098611fc24584950a3e01a4002c00505391d0e30882f3135602ac22f817302ea05b439787430602261420d83bf0df5184603880730f2909fe09a804b00ee11842198431085e108c04781150416030c0af813b02ea09fc1dc42cb83b201dc2e4805b0a56118421984310846070c4e082530422088c10480a5022204540618763059618444f482010f021f7c3bc879893d310cc21880c30ed21d7c3b08779823a1de2308c45d0c22183c0b6840b0c191de603882f300ee10c421780b3135602ac4f489c70ef21ce24f4c077086210bc395877980820c04047813b05da09a2165c7910ef20b2a3b1c7630ef227a40d489eb8f2e04743bf49e98f2a04743be47798ef204743c84763822a10cc211820913d21d8c3c882cb80e20b2a4f4c7970f5a1dfc3ef87690166271e10080f7047203943d9c9e70a051d8e0d4877d0f9e117408a8767040203dc2e585cd080a173a165c2f308c2070c03b843308621eb43bc87910f561ebc05989c7011e0b6c08a80c30ec604ec07b8259059603943d984bf07d6120c29382c4938f00ac02480410ec61cc407b89c693cf158425e49a780c602644d38494938307640b582528b9311744f3452b88c2117429589c100ee17244da81d904aa070c4f3c13d034926d62e487b50f9604ac29581a708c226d404982550fda070c0ea8253132f08444cb49b58a5626d40f687ec936b17244e080770a56069c230845d03be070c0ea81a5002a008c28087a700e2279c4d580ab1369279e0ea845d138201dc0d2801b05e60292313c62709b1278608e80e48b93270408887a70b92084429581bb0fda27843a280ab03721f740398077034e09444e989e7014a11fc17984d9135626cc08e87cb04461e3a4f3c0ab09e6078a2e4c9c10a5606ec3f689e10e8a02ac0dc87dd034e172412981d90ff21f2c09781e309e613dc23f848709b212640b082190f1e03b405a877513cb00bc07d806293c3270429581bb0fda06e43ee804b034e05cc3e5812f00ae01b41528181102a279426c84e108fe123c279852103c602544c0880904b627824f2c3c502c5278e12880a493c30f1414e499783c6265c0b049d58ac21362266c5630999270629581ed0c33118422e81c5039201ec0ea8137034914ae4e587dd04aa1fb430c81ab0eba06a43da87f9022a1dd408887a70a56012c07d89b5931a1d12295c61913961f7412a87ed03561d7408a877500e6117c05889c10a561e3c08e89d501ca130424384ad01320bec4da452b8c32272c3ee82550fda06ac3ae807703521ed4025808f0a560b94407835f10260d1c22f838c93bf158428c452b8fda06ac3ae852b05ca203a4eec563095514ae3f681ab0eba04543ba80b100e614aa4edc107099a120c4ecc4ab013114ae16d845f13060bb4409880905f6048429549c184aa186422f89c1101e260c409835f08be1fb40f085f09383270403e89d304a2275e18080a4938301f430c89cb0fba117c22e825304aa028c3f682d7035627024eac7f90422086412981d90f9514ae12e8107058613442a7852a93a710cc213805900b608b42e449d1816a03b24e4c4c30a9e137a4e3c0ab1387039403189af897a189e2b08494896f158c25b461993961f7422f89af00e618640e787ed1306204c17d89ab015202ac3ae87450c4b01044c646198c32272c4e487dc8c331e3c22f86190862109c4c1881306960d0c3124619935e272c3ee807308be189c4e381d904a21f2c30c898310261fe44e182190f1d273e2198427045927362b38556938f272c3ee862704aa272c3ee8073135e1fb422f8431084e260c40982fb1356271c3c7834b068618b24e5c45d136f01ec4db462788be189c4da49c984a6084411187cb025e058426c847f09e609543f689c703c5189e0398627135e0bec4e182530422088c3e5812f02c2137424384ad013209544e3c0590fda02a4055875d0e8a01dc020806d014a0c3404749c385f6117c22e809b0146073c4d687ed0f4e26ac1af80a91386203a4e2c2e505ad270e16b89c185ca1d72313c627102626fe22f8982937b04443ae49bb891e1382313c37b07020ddc21884270696189a4dcc4e10132123c25849ad88be26b24dbc1d5034126d64c18812936301e44d649af936202744d78303102526ce09781609363117c4d887a7023a04843c78813068e0e4a4d8c45f00f226bc1c78812935f117c09281210f1e1e9c4d6c0bd021926ae0f189a9813213cc4d3c5610951172604f82528b8f172423985c68a03117c249c079021905062498500827f04fc0a0843a934b110c0fa820a934704e401449a186360cca2acc559083d14c62af8530933f008c01283a2884b10bc212897e933b004c012828a9337110c104499983ce265e26c89958ac213ca4c9c05700d926462a784c2827702740508028827304e409d843a931f11341c6498d80ae0adc036498b861602924c2c35d130626124c4c3030629261e22e86aa930b1cfc1af874085ab01f413082d493070c0c1c7498180ae0abc03642d585be0c0416a497f86ea119a2a1c5650a8525f61908323005125ee09e81d302dd) (ReplayFast.packedGroup 6 0x170c38e449188c61464039827f0ae214ac2488793025e0b1c26d848309ce065c1f586130f4112462308519031e15b40e1846300e6124413f8427085e0f3c2b8852b0022184c17e861b0f8a04bc16384db0906139c0cb81950c521eb42cd462988be106c202880d0dfa0604081873f015626aa30dc45d07d6107438e459b8f8a1cfc16380ab133115b613f8427085e0f3c2b6852a88c71244008852b0b360bf4231459b8ae202ac05487ad0e51118e30c851904fe109c21783cf0022118c295456d88ba18f432084050c51118e039857108be260c2cd81ab08c615b22cdc0730e9a1d243ad89ef058d15b622f845d0c5e186c31e8641080a15b228cc27f084e10bc1e785710a56004422f89fb03721edc3ca873505fa02ac4fb874f0a320a9c3e982d50fae260c23189f50fb20d7c2cd44638ae20164231825113a2046a4fec099010612a42b084a093ef27f44fd827f03721cd403b89f7054e1f4c176804d011d27f600889fb04fe06e439a80ab0a560bf43db84910c3201dc4fb82a70fa60bb44fa80a3061d06e622e807b03aa06840dc861893f712442b887ac93f3117435384050d451eb602c806d08c618fe02080430235124613f852b00220a942488619139618fc3a787b701520bf428c82b70e691466016800500ce058c24a800b08fe146414e463f89221864152827f084e10bc1e7852b002211743d682b713f206ac31e8641080a18fa4fcc74d0e520b1c17e80048f5b02ac05482b70e511246152827f084e10bc1e78571002214ac15b81b90c2227dc248861386021eb2248c45f08ba0bf424880ab0e5e1cfc4c283eb0df1124624882c709c20014247873f0a42184a248c45f08ba1e4c3e283eb04be1a8c37c829d0206148c04c84910965001626c84e108fe123c24a8521000927de13f81b900ee14ac00887b70e6a0bf405589f501461eb43eb825f053a1464290847f091e125427080670006058a4fac5710f2a184402c8253014a084418181650fb227be26e812113d7121c4e7c4ad013106e603b845d03aa06840dc8184938b026425484ad08fe121c24a851d000b0014033456d8ae2094c10881e909e611fc25484d9013205942b649a784b60b1c3f1c29d0c93138429e85208adb040c3c9448b82520692163c12f02c5004613f852b0f720bf4008856d091601644d387cd025e0b1c020806d054a0f1c0b184e1091e148414e825b13021f8a309c25f05390b1e3dc89a70f9a04bc2b887970122117c4c181850fd2012c163848309b6184a163c07705fa139c29386490f5a1f9c1f5835f032e0b1c0d389ad85b6023a3d6c07708be11744e2448b84fe1ee42958011134e1f34097877f0ada024c22f8433084e1f7c116821904a604440b080a30f2e137c059848b098603a419f839306861fa22e1c1930d4915b6008807704fe1ee429587ad134e1f344d680a3139e15b42e149cf825e184c2b8879705fa137424384ad0132048427a87e8935b09fc3dc852b0022269c3e6812f00ee1eb417e845f08ba10cc217842704a608444e9822d02c202942b884dd0f2e121c256809902421fa418383cf0fce0f1c1f586a302061be24d3c07705fa1ee422e81d5034206e412981a50422005400d8129030a061c0b084e100da123c15282b30a421f8c12d83c705391eb622e807100e61e5c3e6850103aa18ae01181a48b871dfc17e8099095a121c26e85c308ba05844d981290f9a07540d245c384321f7a2b6c11113d5004629582fd04fe1ee422f86190ea2272c03787cd0022170c315809904a6028c2b6877f024a0e3c3f4456d88be15b2315c12f095a121c26e8613878e058a2e1c0110c32272c3e6875104fe1ee429580a70e6e18ac2e1860d808a26322e1c7df0ea210cc21182090f5a06b41e386130c1a08cc2e1462b885e109c1e7401184fe14ac3dc861913961f34097821102c2137424384ad09b6120c2938433084e18ac11685710f2e016430c89cb0f9a1d44037845f13061fa417f8099014e1cdc3248251014a00444c6464985fe0c043f383eb04be0d7c164462b88be273c2b6c5710f2e04842b6457180f226b22b7c25f058913d622f838e84ff14ac22f81d904fe18644f7856f04a6088c0b684f50efe04942b6c9830fd113d6049807300b6117c2b881ab0ada078c27984f508fe120c27284a313061d8c052810f060202040018035032e0fac3b8462988ba18fc32486428ae3117c3a381250c5515be29589ef00e609fc30c81d900b6117c1298211044605b4314856f0ea61d1c2b881a90e9605cc39489e905fe18ae4c1875a8ae31d1c22f845d0862109c2b689830eb60294180875906960fac1a1862a8adf06ac4f982f3014a15b622e85710ade102c2b6462988be1d444c186288c93102c32446298efe1f7c03987e905fe1fac31487368fd700b405380f9134d18a63f4877f0862109c0b9817b0f5a1fac0d6834b06860efc31449f380e606ac4f8c0a9135527be13f8619139614ac3e6874f13de02a403781d913e2094c3e7821104461df44d589e9035e1cd40b987aa93df09fc30c89cb03b2117c12982230efa04944f749f188be0bfc4f7c9830fb127b605680b30a021e524f4c0ab01f2026425484ad08fe121c24a84c11383018c00080e48cd302040f184a30ac613d230bc45d0cd2185c0c986828e87157426045c989820b2e2ae84ac84ff)) (q (ReplayFast.packedGroup 6 0x108c219842708ba1e641ec825702e205fc114845b0d0a08dc2e943d984ae108c219842708ba05c40bf822908b61e94325868502b6185c1ec867a8cb3108c219842f084e118422e8791035206b43cb874904121c84114816d02f2116c3d283bb0e02196432d83d50cb91c0638087988e431e6422e864b0e030804380471d845205c412b465f8c0e091c32f8719848a095c3cc8171042a1e4a32fc423086610bc230845d0f22266c32f81470e320eec1f18799046a1c92303c2450866117438e82470e42266c32f845d0222181c1198753035a1eba390c45d0846109c12b817f0e46116c23b87248e3b0914343c5710d0e069c2198427045611cc30b46878866109c22e822b0d0d1c0608a87608ce706b40d587b102fa1f82335c1dd039e0042328c4070a55123e2b88433084e11740ef801103ba094c247822c8c830774318c305082d18a63ca83eb0f4118660ef80110c1f07742f7c3050b37117420b4521860a029224cc1df0022077422e8253091f05b420a4483816e140223fc09913ba139a231c56109c9102603d81d508ba06841c2c1a7135509e61e3816483cf157426e41b98efa1d9c39a818f81ea03920a7c55d093103a604c85c901d1030e22f81b8802309fc2958011029e09e4061818f0f8906e619f834307261f1a0c7c2fd0ef6064405181d508c61edc4f9862e8187063c0a7852b002209fc22f845d086610bc21389d3045a064404d80a303aa030c16c83cf002e009412c82610a0206e43c2877d05fa0f1c16384e1091e148414e82a5054e01b439641b983721f3c3cc82fd023a27cc3098752837308641e38681080a19fa061c27f029e06440ea809b084e10cc11689d3031e09e4295801108c210bc3c487f303ce0864097816109b211fc27981b9070a02ac054873f0eb206040e1814301850e160f181e90326101433541b9885e109c1e586291019063e0a7827f031e0e140dc877c870b063c0a7827f0a5610bc21383cf070a06e43db438588ba10cc213822d04a607543e783c7043219f20f3c1b90fad063e13c814f002209fc22e8433084e01cc116818f0f121f143f9812f043226cc26d848309ce065c0d58759022a1bfc3b8418f84fe053c0c880a30136109c219822d031e01cc295801108be117421782d9079e0094280838508121dec0f387bd08c6060417e859b0e651026213842f079e11742f783c70e3a124420481ab0e8d17be2138433045a186c22e82190f320bf41e3811d13e61c7424884090ea50e162138433045a117430d860f0bde0e1410c87f68c1f11743e4841b077e1c722f7c45d085e109c1e5878d070b106c1e0871c84f314ac17c814f002209fc22f845d0866109c11681910146075413c877d0f020fac1c289f30e8e04443bb838f0f160d7c339845f08ba10cc21181150bde082c1198650870b14ac0a7827f0322075413c877d07d6028c008845f08ba183c08886190e8e0e3c0d5878b0c8e0e14318460f829e117c3bc427984fe053c0c881d50146109c219822d0c1e14ac22f8279024a190410c877908be117428080b7071e1f643b983eb0dff03dc2e9464188be0e3c3fa427984fe053c0c881d50a560be403a801108be09e43e789f30ea604443cc80b313061fd41af89db0156189439c427984fe053c0c881d5084e10cc116860f0a560be415e80750022117c22e821913d2190413c873507d627cc33987290222261439742798322075404d8427086608b44e982f9057a118422e842f0302070c0a180c305721a0c13c83eb13e618540d4874a8d07010c4c9427993da1eac4e38766818710cc218842f0222010408a808f018600a4036827904d1190621784270796186c1f587db0c53106c1e0867e8c3711743438683080e19f2307c52b05f201d40a7801104fe1174219842708461dec0dc87b707d608b43de81910146079c231859b0e6606043e4845b0836115c390459b815603e404c87eb09521d3423f8115092a1d9428cc02f00c5118e22f8125071e1f1a0f3c7bd0f6e118422e84330846070c3d482090352183c30a82330b8906e60ea81918866109c1168252829f09fc22e819100f607540d081a50372053c0c382bb0a3106661e387c48323118c2b8852b002209fc308859b0322079430d87c505fa19040cc84030816079a251c5630945079e22f87030d5a064c08189a903cd066613f80110c8214ac1df87c90c520662320c0a90c5d0666295827f08ba117c17e80110c82079c279847f03321bfa320c1ab0c5f184c3a6462988ba101c30986190e9a06ac32345c3842226ca0c8c57108c609fc295819103cb0f1c3c941918a56166c231801104fe186c2b88611083a0fac22f845d077e1f2437f841d07d60be40c8819908fe13cc0f24199895213940cb8199025a040c3d48099030202ac3994191883a0fac17c845d03521ea40c08733015607a4279847f0b860644354461b8a560f1c23145c38952139404c81030335150620f89cd0a8111a623487008b37118c295827f0adb0f1c3db45198c320164020806c892301cc09782c7032e136c243c56309cd0b2e16584dc88c715c4295801104fe10bc21383cf0a32118c248856d081306a40d3807308be11744fc81e103261c7c37c84090c26121c04c8103070a260c3d1448780ee01cc25584ad0906121c29384dd058e1f143d4825f058a012c4d6456d88ba) (ReplayFast.packedGroup 6 0x203a3e7c45d0d5610bc21386ad02f2100c1e486a68c6318c4407419582060d7c40782fb024201c40ca80ab014e1f9c32287588f5f19ac3ff47ad901e11bc11f8631885e109c1e781990d4d185e12a827e8707170c12942c1824208fc237824a832b117403d84ed034a1f1409481990d09040e038845f08ba040c1c182c100fa0c243c282d90fb209844038033054e184c3ad80a70c6207440ed87e90f8e06ac097819500ce17be0a784e885830e0c081807108ba202c18285ef03a2076c0ee81d70fd21f1c40087d9015604bc08f87ad0582185a3d6c30508ba16da3d5c4f303d10e0e038845f08ba04841af85ef0136028c0e881db03ba075c1c187d10ffe1f8416b82df05b202ac12c87aa870717bc0eb81db03a2028c04d835f0242040c038845f08ba0e0c16b861305be0b6412c87910f5211743d5c413077a1e9617d89eb0f491ea605580a70ea11e9628e84dd053a0a9c16387c08f230484038874f0fa6029c01682fb0f210e0e0eb81db03a2028c3eb87e70f8a02ac1c1472181560bec1e28720870704bc22e8413077a058c34284dd07061574287824a8f230a9c3a94783854e27122dbc5b70d091c6605987188ef30a6c19f80ee803b007405246318612166a081c45d020618c432088008c63117411f87d903ae18c2081c77906be040c038845f08ba0bec182860f0d421e0c3ff478d8612105a3c2c07b08ba075c0d2802708be0c2416c4779847e0d7c081807108be117417d83050ef21f5c3a7878380fa0b5c053802d05b627f23bcc3050ee711740eb84168ed7204c1a1878e8ed3184c3ad47618c261d72350c8010eaa0d7c350474f8fb21d3c1af86130fad11a623487fe896712cc04c446b847e11742354753813212a42b0849500cd1d2e16d82d68e8f03d40734729841218a43d342c987d60b22392c033054e019a235c3eb08d61aaa390c2a913891c661a180e88e030bf417a880e8dff12a404c46a18c261ffa34dc12f0d091a1e22f87d10fae11bc1af86fc8d0b26e40b1446987d611a233dc03100c518ee3ee863b0f69197e1f5880a8cbb197429e84e102c2002400189c28cbb127426289c085970b2c0b2465b8fc2086c3bf4659839e094a328c0b3023a01cc11f821b020a16d43a184ce8c9b02d4325463b826e18ea325c059068e03ba323c1cb0f6d148e28985228c8b01dc22e81b70341190e0e884168c7b01ec276463b88ba01ec0da81a28c3b10bc21383cc8c2b03d43b545c5829e12922dac0b301c9071e230845d0392071c2c2c1cb034913b622e858489d7153c27544a789da14f42534585827a074c0d245838a7a12322b2c4b1013114be3cd85710f0514b63bb84830ebd13963c085710f3112662b2852e87b307c410243d789ca26540f1420987ae095c1eb820907b218643cb449180ee004433589d30a410f663358433084e118422e80790ae216d42418501004608b40d28111093207142e2877f0ed203dc3ef43d7841210cc213845d07b219ac29683d70ae216d411681ed02da190c20a86510c790f5e10483d90cd6094c104852d07b219ac211842708ba07b44e586430f2a12440bc816d08b61e9431e83d70c89124622e879309220ef42038415136914b622e81ed0c8d0f660f6852d0f360f642118433085e109c230845d0c8e091c30a8643045205c40bc816d0f4a0eec31e83d30c7514b62b8807907b2117c219842708ba08ac0f686470c2a091c08687830fde02dc3b680f70b890f6622e81ed0c390826219842708ba0f644c385830cd608242b885b5045a05b435486a3082a1942104c5830cd6069c4e5852d08ba0f642c2879504121e4c097819b04a613a42edc2110b0f157426e89b28413108c219842f08c211740b881790f2208241dd864b0c99160e29683d90b061e6c22e8587034e108c21981eb03421e542ed87190f2208240d6864d0e021d222edc45d034e161c0f581a10f2a10cc21386670cb205c4114458388ba10cc21385710456199c2c1858708be1a544c3842303d6043405280b704161a6c2ed864d06f608cc18187f48c97051c350452d87b214b412b4617833613a42ae84dd0ba70b1c2dbc3bd082514b6008866b08ba161c2c1852087b310cc213845d07b219ac29685710b6a08b40b682550ba514b60d383d913961e5429681a90adf09543cb452d834e0f644e587950cd616dc3c8861704a6088c3c989b309c214f42968255034e272c308879513a619ac008879703561d2403b804b011e029416d82f3061215bc3d046178cd610cc213845d04a608b40b681710ba71054008420383e2080a1ecc5b707b21e6c0d386070d0e1f422dbc3d9042216dc2b885b50ba61e0a303c07908ba185a2e9c2110b6a01e40d3845d0fde086412b87bf03d605c408881a10f621d540d687d08b6f08441ec879b0b6b19ac12943d9834e11741ec85d30422091c2db85b50c0e1e540d18023027a1e4c10d80ed0eed181e22e85b7034e15c430386178346008c28046078efa085c3e745d387b209140d3845f0866109c22e85d300f215c4115825703d604340d080b70efa1f3c37f87668ba7069c22e87950ba601ec09481a28ba7069c22f845d0f2a01ec0d181a1002a009c09b813d0146072c0eb82d90f221e4c3cb87a70f4206bc0b0807505f21d24270808f0a7a0b6c29682c504ba0bb43ce43d9848a181c32f8659034e))) (q (q (ReplayFast.packedGroup 6 0x6c11f857d01490e1e03883870132139c181880089cf12ac2b18527060a059c31e830301090e1e0b381cd0c7a021c0388305013212ac2b18527070e11b63e886ad003a0b243ff438780e20264043845f08da006e257854f0a76021c22f801b08de0e1c23d8702810b021c03888130fb2021440582c984be0b22207c40f0fb10e2608f81211001059e12a816685970b2c04c416782ce021c1c481030d5a1efc245c45f085e109c22e848a8713059c3df808708be10bc213845d060a0f3c1c486ac82cf059c273859f05f60bf4409459f85e6040a0b3c9bf02cd122e1e7838882cf021c22f81670206122c3e387cb08de1a642cf85a1014a08fc323448b823e01c40b381030132021c22f842f084e11741e7869b07130f1c37c86fd080a1bea0b3c305023e01c404c84af0a9e14ec043845f085e109c1e781670f8e1f2c23783890dfa0a5c1df86b7056a1f220b3c11f00e20264256855d09ba028c04e808708be117435083c70d261bf411f824708de1f6424581668d43047c03880990d37021c22f8813003611b611f846d0d311a162b185268c8b02642548561092a019c0018684871311bc1c446438f6e093c3a6463b8132172407346318446094a317c45f08ba01f416c461793f21a922c0c05b039a0292288c7dd049e1d72279c1030e01139e22f82f3071d065622e8194882f066434d424b86060e4a043c9bf010d073e19f80e8803712b42ae84dd0fba01ec27687cb08ba18ec0e5812b034a058400d80230422086c076878e832b076c20b410388ba190a043c103010e06540e7808504962002207c813081e0bf4038812f05830f1c3424085858201c408f823f01090b060538768810b204c22e845f05fa01f404c84a90ac2128416087e90c260c04042875a85ab102c35442c185aa204c17e8099095a157428e84dd0582204c17e842f084e1f1c1e7812f078e059c2c082a10422086c19f80f30f15073e08180871026065417e807d00e21f6427687c7078e13cc0e78801023e139a279c0870fb2065405587af03961fa2273c9c505ab117c15382d5100d06560818087102601c4217842708ba202c0ca80ab014e1fa43ad82551002093c3ec83eb047e139c0bc83c910220efc35144e788ba1aac05587e9014e1d6c12787d910261f1c097819b09d2157426e82c7080e1aa2258c7c7102610bc213845d083b0f3c1e386a2849f072c3224195810e202c0ca824f1001103e30b87c6849f040c125c2550021073e22e807b09da07544e587c7034a094c0d381290422058426c856109e6078c12a87e8832b040c0438813032a18f423587d8832b040c043881305f201c408f80990956158c27387c7032a1f641f5823f025e066a0cac0870206204c17c8071023e02640ca87e9083a026425485610f55065603d84a90ac21284043807108ba072c32281a10eb6069c0168080810f040c0ca8087039e092c12780a70c2e1a82127c087020606540e7824b00fa0bec090807108be117404c84a90ac21284207827f0fc2093c350408583560212207c195039e0b060e6801c84970484038823f003a0734160801d039a0bec04c840f095e11bc125440f85f60264254856109421fb403e845f08ba1d84127c1ab060202163a58084839f021c0ca81030962093c20780a70d42073c160440f8206065404384b1049e1ab403e845f08ba028c16c826104b20bec0908071013212a42b084950f4a0f1c39287c0849f01f422f845d01460b641308259084e10bc1e782fb024201c411f824f0132029c3b0846f0d4e0f1c317424f884e10bc1e7812108ba103c257854f0a2212b42ae851d05f61f2c404824f054e0e0414d44b1803a0652207c46f0961007622e845f00fa0c0400e82d8849f093c10a87f8810f065417d812100e2021c207863d0fa2076412987af0422088c38c877c881f040c04386ad032a01f417d812100e2117c22e840f0c62028c0ea81cb05b21efc3f08261078e02ac3c187fa8c63103c0ca845f08ba01f431846ad8a562012207c087032a040c17d812100e21f743db87d10d5a1ebc4f5840e8d5b065403e845f08ba028c16c82610f21103e26e8253042209e2043c19500fa0bec090807108be117435680a305b20984043863d039a1f4c3e68033054e0b5e0558752810f065403e845f08ba1ab405182d9004e103c0e581a3010e0b0630987a8810f069c081845d08be065403e82d904c20bec0908071013212a42b084950e9e11bc3098071013212a42b084a108ba01f422f82d705b6021c3a68751078e0b023a7c7251011103e20780a70e9d1ab60ca86ad0f5f01f422e80a70e9e069400d89d68d5b117422f819500fa103c318c1a5004e154618082d889631aac35384030d5902160168084881f0bec0388121013212a42b084a108ba117c0ca807d0e9e0c04016874b010506561af81950f5e0d7c20787d7032a040c40782fb024201c411f846f096207343f380ab013212bc125c54f0a22092a258c10306be203c237840f0fae08fc318440f82060bec0388121032a0d7c0e587e70156026c276880f03aa1ffc237819905830264258853d0aa21074207419582060d7c40781950fae0bec09080710582026405587e704aa1ffc11f846f0f9e18c23efc17907910b06081835f032a1f5c256855d09ba0b043ff8253042226cc30b87c4858312bc2a785110582) (ReplayFast.packedGroup 6 0xa9c14d833f06860e4c3d1418f803615c43cb86110f4e02ac17e8099095a157428e83010c5e009412c82610f3a0a9c3bc410986120652002c0c300360014043c087060e0f22002c01d0186117422f807d000a001e08680250aa10016074801b0f4e1e5c3c981e505fa02ac180862f04c21e741538645000a001c0b140e988ba006c18487850c5e009413085010f3a1e5c3c9879500660a9c0558067092a158426c85d28187075c00e801b0412030c31e822b0ae20b2423489bf0456117c03c810d016e02b42b88701003608240748075013212b42ae84c10212063c1f5876b0e8e1dd20c7c76707761f62084c40f0f1d03a63eb87890ee2202c03980f5068618ea061c01b0186021c18183c8818700740eb82c108be01e408680b7015a008c2b882c9031e0e3c0eb801d058201e42b882c908be043401180ad016e063c3808199013212b42ae84c10186075c00e82c10ae2066422f8079021a02b4219842704620b24380810901d20e1430341998862109c1a5842f079e01d44078789101606641a1859281d31f9c32d877f039e01d40744109858201e42b882c908be043401180ad016e063c3808109049e0b640398416831f117405181a5031d0b06380801b08be1e9c3d087930582260c04342c1878e01d400d879701560b2c10a879883af0c140ca8305058215c41e4801d0592117c03c810d016e166c0eb81090f8a1e243b8821b01ea19721e4c01b08be0e3c04342c982221ea2084c25f05ea01d422f8079021a02dc0568571013212a425584ad0ac2158c2ae84950902130426e81090592030e3bd876501861d1a164c45f00f2043405b80ad0ae204bc006802f0ebe086c4d9410988be01e408680b70ae21d9c084877c85830c1400d87a1032a007400d879708be0e3c00d87930b36075c3ca812f05ea01d4055845d010e16da084c0f50a31007600d820908be1174081801d0f361ab403c810d004a04241f581b98aa21ffa084c01d0212072c3e8401d820606e4160863d039a0b2400e42d98036021c22f8079021a02dc05685710fba204c236807305f6130c2a784af09160262160c1b908be0e3c2138103085e0f3c0dc801b08be117404382c100fa0b64012825904c214043ce87a70f46079415382fd08de0a742d9851d0aba12b404c80a70c261d22160c427020610bc1e781b90036082421984310e020f242b882c904620d2c0e5824f00e612441f5819910161e2423782c08923117c03c810d015a15c400d80870f1e1dac3e5821b01d2122e05389bc8793109c21783cf00361e9c3c987a3045611bc1e3807b039616c405242c988be0b22115c01b0e5106e60dc80a30142040c31e801d0ae2117c04e810d004608ac21784270fbd007600d82090f4e007431441b98606028c00e81b885830d0c37441b98036021c08180a3013a082422f8433084e11740dc8571021a08c401180ad016e06940c780a7049e26f41f581110eb1093e213842f079e1f641ea83c883730bcc051809d0036082422e87a70f261e843148075049e06943a48129014e0b020c7c2f3003608240dc8073013212b42ae84c108da0fac3e28789031e1dc2236c78f0eea063c3e541b985e6028c04e805d02ce1edc3be8075043602642e481b888d3048c3c78789081f0fac3be418f8436063a1eac56d0fb90f263ee87b70efa11bc10d868087770d0c3a3422b8866109c115816e859301e408680190149076e4ef849482070c1408141098036117c22e879b0fa201e408441678036117c22e87a10fae0426315810c810f048c093878b0ae21e8a00dc01b010e042424887a882130954043c01b0156021c08481db059226fc0b387e88593076c043810908be10bc213845d0592073400e83bb0d5a1ffc1f5817910060f241df86f88777021c16481cd003a076c22f845d047e1a542be858106060eec042865e8777021c08482c908be108c217842708c205c40bc83bb102a0f2422d86910d260f5434b42c983b6021c00d80a70212117c22e82c9137e1d5435688010c2611a21c4c7bf0d5a117c217842708ba0f3c1e386f88593021c0ed823f0212117c34c845d0d2a10cc2178427079e1a4c20587cb0452103c3fc41db803602ac0ed8109137e021c3d480770f9a13b416441db8036029c084842f084e14444df81db0c7a07343ec801d02f21f6c1e483bf0d0d076e00d80a70c8604242888087091604261828103003602ac3d4807708be021c1c487e1047e15ec05281db0f72184c3f38095012601c412f846d0cca196c07985d901da0cfc03080ad05360424266851a88db0c14081801b01560e243f0823f010e117c3d480770af602940ed8433084e08a2207c2150cc90e263b987cc8037006c1c480110c1e0e2600d8256870f069c0f142c9884e10bc1e7845f0fc21ee43f687e908de0f1c37e41cf8fd20d0c3bf41678fc202143f6401b82ce006c17981cd003a13ca00dc01b04aa26fc1c4408588be08fc23786988037059c0e6863d00e2117c00d825304220e1c2cd852b059202cc042840f039e0e4a1c3c01b02ce073412982110c7a0c1429582c9010a0c0c20742c98036059c0e68253044618f404380710efa00743c4809905921a14255408580e21c6200dc167039a18f4043807108be0e1c2cd80990956158c293846d00360e3c042401b80e2059c0e683870b36026402d808708be)) (q (ReplayFast.packedGroup 6 0x41c19f835d06fe092c49344bd895a05da25cc04101da008c05f820b096309fc257c1bf08cd09fe13f808e895b06a401d8149825a08040cb8149095711b427444a985f624fa248c0a9006e04ac0d7816109b6128c040448f8446045444c448d8336121c286448b81f62392244c0b1020508be0cd84e903ce0582113c227085a08ba242c2a5012a063c15c893d1282120e12d83c50fc60592240c1a70592023a23fc2bb030d01be0378668821301bc08440e980b203a2003c0a3000d04160388104832f01cc0cb410780e2041a040c06f01010b1603a82c4858701d4161408380de020a0cdc073033511f62af855888df157c2a243d58aba0f52236c55d09a911ae2ae84b888d3158437f43cd8ac20f3222dc5610a4910be28a850a8847145427f441f8a2a13c220ec53f0a69106e2aa854c882f15542a343df8ace0f7a207c5130aa51026289851687ef14f426b43f58a9e141a1e7c563079d0fce2b184d287e3156c20f43df8aae107a006c48d00190f5e244800c87ab121400643cf890200321e6c47d0019092611f811f049102ce05989e0811f01dc047420d888608320b7c05b02dd069603d81a4833b01ec0ce419f80f6067a0d0c07b0341068e03d81a286cb117c1b243cb88ba0fd21b3c45f06cd0da622f836886c7117c1b140f380b203ca078c05901e103be02c80ee877310fc1dc433d88820cf21e4c45d07e50eee22e83f6872711741f8420b8886082a107c443041d0e3e21e845a8713016c4bd4385800a1d021c1c0050e7d0c26002873885b3001439b42d5800a1cc2164c2ef08cd0b0620d892b057f077429042938462228a13fc1e502bd093e1e289a6849b04bc0e74231816a03b2115c3f908cd088e055851884130a4c16341e587fa119a076c05901d9075e0d581cf87ae065a0e3c05901da004c4c64127824e0d1c477410380e6047c11f81030209048e10d812f00e608fc09140e59366138429e84c501ca02bc0b341b9818626ca0ccc11f043616d20bbc115112d059e08a888e8247066c2c384e88207040c0cd410d871e0e441928368820713ac26840ff823a086432e40c3818622e410b89188187086c10a88c6816f095403640998ac2132a036c06d04ad0216006858309c101b6061857100f2001422f806d02e205dc39d872d0e721cc40918217021a043c05689c70e5501b6061857101fe01e4002842308be10cc2138231022204340878023033201b4297873b0f7e1d543b687d102fa19cc3f7820b0f62071c10c81b880db108c2b880ff0412044403c845f021a008c0cc810f0206060c0be81c7010a10cc10580ad002600640f580a5000e1874036816713060c3412780b70132064c3da87750ff206e6100860a82cf02143f987890ee203dc0b3419988ba1612042c1990109040e002873f0e6a0fac081874482cf048c21784270796039426184c10a9e157426f850f049a059c3e589b30fb9059e20281668333085c10d87bc8187095c0cc80c3000a05dc3974199818606e412b8005033106e612b80c3020606e40bb80050e7e11ac3a241b9818618f400281770e6906660bb873a832b11fc0cd418f808e26020b3c45d02ce091c16a861682cf19fc205861a821306bc4f840e987be01b2003c42f084e117400340c38036095a05bc45f08ba199c33282bf0cc5026604c861b0816100c344409988be1174338867d057e19b200dc01b08ba01ec0e581ed0341021e23b8702810b1dec10a87808037040c00d8728803b07ac052401b8206006c00e845f1306060c04287ff0f5a202a042c0851002204c11f83eb09610216213842f079e0d7c042838907d61ab2042c45f047e021434987cb078a205200ec005085e109c22e87330e761cfc3a2823f07d6107200dc7950036117c4c187d90fba10bc21383cf07aa1a1a00dc1d1000a1cd4217842708ba060c003c3cd0829001600282550132001400e848f00360014003827f003a01e40ec805b04a602941858223010e1dfc09287e8803b001400d81d904a6088c31e80870ec60074115401b800e006c04cc0050022001422e81dd0f19006e00d8007000a0044002857103ba064200dc007010e024c002801b08ba1e4c3cb809900f6272c0ea81a5034e094c09489968133001422e86410455021e00280870132001c084827e8133021c003800501d20042043c005010e030c12a82c8810f001404381d900b6117c05b8079021a120c05680a505e6063c04c807300ea059a0c7c00503b2094c10884a9095a15842ae84950982063c07280f90c29063e00281d904a6088c00d852d13ca139205bc005010e07641298223042218f400d87a10c221e643bb80070f2e02dc4f44087800a10cc2138087018615c4164822d0cb1030e0558005003615ba043c005010e19ac2b881910009021e003801b0f2e1e843c98087016f0bcc17b84f50f45021e00d87a100ea001404c8409095a08ac3ca855d03ba13741c1400784aa001600d845f08ba00143cd8079021a009400381b8803b0c2c0ca4007803600142978007024a26fc4004007803a001400d852f0f36117c03c810d016e1db407a82c90a3212542b084bd095201d4056809901ce0bcc17b833f07262002002c01d0036030c002805b0c7a0424043845d08be01f40c780070036117c3cb87770c221e9c05582fd013212b42ae851d060218bc12c82610f3a) (ReplayFast.packedGroup 6 0x3de43c893501ee22fc0e38491120206044a088df00e21f5c1e282cb05e60bec49f810d1305071e10881c681ef03dc2788898805701bc02e802b015202ac43c8847019f01041118485132500ae12b806f00ba237c122802b10f208d4090893f126a211c07f88bf019e004c32540cf926a211c0168063092e12dc251849513aa03fc45f80cf02c204a4004812b120209343268898849b211c01680cb010207fc0d3815f03160f944c44235926a211c0168063092a275407f88bf00e211a4126801301da08d41088164849b01c449a8847005a018c24a846913aa03fc45f80cf02ca08d61de82f305fa075c4a140cf908e00b4031849d09f2125c25b8935042203b411880ad1132032c10080cf120100ae02e806f11be0914015410d86de0432015c935108e03fc45f802b0fae1f542478115092a125c24e88990232275425b84f9016200bc06581ff040224040678161025212c2101c1dd1315033e0ff8211046a0e1c101402b80e200ac024804b009a018c44c8901127a125c058812b040212dc1f983cf019e09c40a6424580ba24d446f824510f226340158043008a226448080b1035e080404080cb08d61292122c25700de017446f87d70faa010408a8223048a048408e893f117e264c08c847f097201dc02b830313c5091608a8899016201dc0388245049a05840b28003026604c409589010592276425b84cd030225040838105019a0f0c121831b07050b2602b82f3014a07740c0894307822502126c0571376159417980a503ba0bf44a142238faa1f5c08a8041126a084410c88bf13260464072c4b908fd0176037812f00ba06ac05484ca80bb017443588e501ca045444780fb0c4a20aa072c05d10d6045402e886b00de095c072882b098a235c025812f111e088c24a8463032e069c04781190f3e1e8416440e581ca024c4728073022a223c25688d7049a01043cf87a1025e08644d984db090e065c0d3808f02320b22072c11511ca1e7c3d0888f095a235c26e80ab1056060407288f1023212bc26b44dd911e239403b807309ba20ac111849513aa11a44d982f3043222a402c80a503ba0bf447944dd91ca223c25688d700e60394126c18111e2137412640e584320392253c4ed136510be0d684a680df236c037891087af039c4c883d6884b009c14643cb887a119a1dac0a503ba25521c1c42f07e1078e06881510051075e0ee8418839f0d1c079405d83c60e0c037825700ba02ac097807303ae073c43e80f910d208c405a82110c9626cc2408886839f04bc0eb875701560014262886f009e13ac11880b5044a088410880ef136626ec24e806300d600cc152888304c60d1419d843b07660a3a02ec1e3070601bc09781d710c2017410889b3137612740e7822280bb01bc097838303ae078c0e7805c83af02ac03981d6839f218407d887c80bb01bc055805d025e01cc0e784e5034e06ac43084eb10fa088c0768495002602fc21289d504160584101818b046a0ed41d883cb0b95120609089bb09b1080e076802302be062c1f183b507620f2c30241e3870601bc0f1811501560014097848101f61fc40f489070096046410144c38272057a240c0ab03d2224c002876f00960464055812f040701cc24081ce83c700142708203022a04640f189bb093a088c273876f0985078e02581e3034e0464047811509aa0014097816104220bbc233843f0f0e109407644e78156088c03180331149078e05581e2840713140978073022a080c44e44e180ba0612262c0ab03521312101c0b1044600bc24a849713aa118c1e684b702c20b1c0cd839d01960334224824104060c741ef84fa870701bc1c184e1012a02a440e818f1106139c022818113262224152824e89cf21f443784ad10c211fc34144e1825e01cc27381d710390e0e3128382810b00f41e2825b010a0b1a1c1c4f70e7a0e0c08c8467037e138227bc4f709ff045441044f7906a12b442944f585de023a279c0a304a513c6021898c89db137c1fa823889cf183427344eb90fa135443444e7825e139603981e9039e06ac43744e180960464047873d07060b2226ec1a709ad136617d856489af06040208993054a0464047805700ee135c141842501da03bc1088251067e26cc05284e305e6148c150c3c50541109601180bf0416057a141c28307fa10941dc44d78f121e1c16444d5843226cc4e480b289a7077405244cb80e6073a0f1c07303c6073c27b8003029e018a262c12d0062065c2f78062894f00dc0968081094e065a0f4c07303521312037c1e910e602a40d584cb112e00d403744d181f62462265c873099620f401680a9035601ba265c4cb11fa013c4c644cb815206ac03984c5825a073a160c11908cd07a616081e904ad130e1bf846684c70994131843a86ff012c0df82f1011d07a648c8115112e12b447e84c3107a02ac01780fb06fe018c45c8495093a088427c820b044a01643e187c5023201dc039825103d20294011813905e603bc23483490242249a261c919022a225c25688fd00962632260c12108d112f603189af01650b06312883d04ae246425e817711fa246401780ab01f6018c24e84f9092e12dc0588119019607fc1bf88b900b203b401181e9809601dc3e287c303d2078c23382c1034e24a41da815e86ff00bc07d80ab00c602c424a809913ce01cc08e80e708d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac0b089bb0aca0854095816109be26440cc88bf07ea08e41008899016a192c25440ed816202a2056c17d1201000601582550001007e00f80ec812f11ec2dc4001815a0004004809711d621ac0168063092a27544d9821511c9025e47588e5042a26cc4dd849d00c600bc0b3406b8b8a020a000c0ad001204bc039802b00020384035811f012e22040168063092a125c4ea8463094612dc4d982c70336065c1088101035a08c404183cd1216228c16d8259019a0cbc137896f00a60a441e283b712e5025e08f812f00e6077c03f8115114602c40178063092a125c4ea8463079a12dc4d982c70336065c1ce84490482033418e83df07e213bc0a0821d015206ca035c009015a00040978073020601ac0cd823f110200b4031849513aa11a44d982c70422025c149406b80e601aa081c009015a040c0978073022a228c058802f00c612544ea8469079a0a641634103825e01cc11f819b00d713a4243814f03ce27640358295058d025e05882990799000604b80011199025e07f80970cba086c4ac40ad80560954004802b015a23ac41580f710d610bc0be88d681ef045444788e5042a05f446b89b3040213b2056c009005603dc09780ad10b208fc24486510336208441284e90bb608c2056c42f027204bc11f8103033602b427481e70372170c07640f7801204bc07b8859103a040c05884fe81ef002409780f7110208fc0818651033602b443484e90bb603b207bc057001204bc039802b00ee010407b8115021a2564451814909d2065c0d3808f014a05f4179820f1216273c10081210b9625c41fc830b079103de015800903a20454086895912ea228c058817d0306242c4b980a9078203dc25a41498162256423580a9027305f4485410d825e08fc081819b016213a444e81e7042a26ca065c12f032e13a40f3818313660854483896712be0e9c01f8084818701640524097823e0474466400980560954004405d814e00b4031400980ba20f40658873014e244446d80011241000e12482110462030a000c009092a018c00080030205002611f809908c6025c004819a819700ac02e891111b6032c082c2551241032e41e8115112e02c40178103012e04b426788fd029e012c0dd8069011e0bb40bf8925055624a204bc23f023e0412042c12d032e12ac0a5406f84b60a6a02ec02b04aa017201ac0350195017648888db0056248402e887300de05f447e406f847e04b401b81ad0912066c44b84e90d0611b40c1814b12520e9c157892480bb244446d8921005605f447e8177025a1222015c02b122a2384499894900e20174037884d01f203ec461889b022a08c405a887b0422192c05389b309022542037c949122a021404a893300de025a042c915126601bc43d8139131901be0208993126604bc0388115113602c40c782bb129e02144a9405d8056238448a894904ae0174037884c81cb02d4078406f92661354461806f021a0254053887b00ee03944aa83c7058e138c207840d08e61042086c12f00e2043443d802d00c6125424b89d508c6128c25b89b3032e08440d682311206226c05883cd019a020c12c832f05b609bc4a780530515043602c8077021a05244a88203078e25520a4c07700e204840a482f305fe0ed20a4c469092a018c01781151135043616389bb022a127428c889a81ef2754163406f89aa230c152806f014e21ec03b80e512aa0f1c16389bb022a127444d802f00d1039602c82be80df0a9426a88c300b204bc038806b092a125c4ea84a3096e26cc16382110462226c058802f079a0964037887b085e03340418903065e0b6c137894f00a60a441e283b712a501be038807700de0f1c23489550242080c4a8406f85e6043202ec02b126624544a4806f012a017404bc87b031e253c01c80970d06264c44d80451206032e0d68148812f0a9415c824f12a501760378095005624cc4a4891511c213544618257025e1f943f38041022a01744c9889b0232084411082a50162082c4d984db09c612dc24385230152065c48181a7030209fc4a98023038d01be01589331292245447084d51186095c097807100de21ec09c899301ca0a9404b812112a203dc0c08953039e08444d984db09c626ec25184b7090e148c0cd81010196226c05a81c781de0cfc15040cb806a032c0064139808a03de217890281cb015c09780711326039410889b309b6138c4dd84870a4615940cb82f3035a240c0c0895301ee03bc00f810d814a077417e895481ef0a9419f818f129e096c1e2829e81cb04bc03880ed046202b444d8035085e240c0c08953078a0b1c26d84a3096e0f3c065c083019a063c137894e80df00ac4998949122a238426a88c304ae015c09780710fca1f9c020811511360464058805d0422089411089b30416136c4dd84b7090e065c0d3806f0aca04844a880a9120609fc0118139069203ba054c03b0402032a037c07705e6278a02ec0410fce1f9408c811501ca264a015c25700de01743ea87d711be24d4038802b0152211c05580f901f622fc44c8115046202d443c8211044a0884077864b005a0d1449f843b02420bec390856508d225044dd849502c2019c09582a5054e240449e804f07620cec067c263051d02a607b80a9019e21e207bc8df0c4a21e407b8097023a22fc0e38491120201144c9818112820a940c784831279) (ReplayFast.packedGroup 6 0x1c1a0e9c71108e61c3a09ec13d03a606920f1c15903c508861818390809b0f4c026421d8096057a104c5ff0bc609d42f2420584061b0420186c48407101c20286bc83bb0c7c1b241cf87f20e841688392826b04d40b741c78826028c20a41bd808e0acc4c941b986e20cf20dac31b066106ce4b5896507d624da0d8c1250686039a0a5c2a50295069e2d484770b4d066e221897e8333097c1614197828e0eb20cac3970751063e4ef829a82ef11341c74167818e0cd204fc09f0295058e42a88c901ea227a04fc0a106a20e4415a809f025e058a04fc0a1013e016c1de841902ce24b41df892e82cf0f141e3897882c716c423a85a482c3113c1c7414d86de119a066c0c7007e03341ec414b81420c5201fc0c7007d050e21a8439028501060208992829307643184141864e099c21d413986da0b34001413384e604c61cc83a8825707e406a820c811b0ffc04681c4824f258c1538856823f20ec1538916820b243c48c83eb123d03fe22583db071d007e00f857f08f6162204dc21711f5007e07f8097003e113404d401f803e041204dc09b071d04162c8847b0b29026e04e802187ce0c5200fc01f06ee049c03e807906de0d9a00fc105067e008400f809d0136094c1c8812a8043026c010816f023e04be225838e825701ec03c812b025a091c11f856b01c62302096c95b119e0864491412b91ce22ac10c88dc824f049c2cc83810b5d049e1bc847b0b39047e04d802107ba05ba086c09d0629041e1f3838e820b15dc23d857881ff11c423b85bc81ef105c27e40ed840a033621185368197106c2844097812e16aa058c417075102b6221846681530be412f83c7054502660e581b5026e0672022c045132502561af82c281230fac1624085873e114421d408185fa0efc14e4063822e119a026c397075500fe18c833280770c7c19e403788a60d2a01ac5390a620cca015c0d90679006e18f8362801b036c106400b83da095a002c1db00cd000e1c5832506c50006015800100062444002884711be01c449a80f901f622fc44c80b50c9624fc09082fb022a21e4016800b014e1d4a005c7d70faa0a94153893d062e00261ba800c800b05f4480812b09e224d40be8901031e24f401f88df00e22264058820102fa24040c180051281000e000802b0012000c00580a7003621ac472811501f6223a00dc04d022a21f401b80908017002c00d84f11055006e00580090056095407f400b8056002c415888f11ca05f446b80350075002e004802b04aa02040be801a8007002c00480010056000c245888f00e6095447588e501f2085445489b3016a26ec32580ef11de049c26c400380560004004800b009a04bc03982550006256407c88cd016a08c4325821112e212044d9404d84aa04344ac80fb114500de097806280170024097802b006e13c4005882a806f04bc01b882b04aa026201bc17d006e235c217803b8c4a21aa01bc17d04aa006e31280cc8017095442c8003847e12340014009801220f4000800b014e21cc26881768017002441e87c50f860004268889700160a941538925062e045c006c2eb08cd002e0008009107a246407c88b90056134444b80b50c96249c07782fb11b6048419f810500e60034259800b0a460a6a004c02b02fa23f40048897022a060c4398929006e06b4042818f074e2492004c02b02fa002447e400d80e608fc0ca400991b602c4096807302fa23f401d891903060804494818f124a00161d3825b029a0fdc0064001805600240008005009a211c0538879022a237c3eb87d50036032c480401b84aa04ac44c893b126a085400d404d800a000404a800900560134341817d031e0a9415c8901127a250409583c504b61f8c0b1404d8056095400288df11320024015893b126a08540be89010256006e076816113aa12d2002c001001200ac00d80a7009a21ac0b3825511d6001447282150f3e129c10080cb11ad0136000801b014e0024015804d01520244097823f033613a43a181e7033202b443440a9821a024612a8880809b045401582550002006c0488009005603dc058802f020e2564017812f023e012c026890b12de080405484b5097612dc1e683f7092e05341368068823f040c3fe80050581041e097823f033613a40a781e707aa082403440f7825e228c031889c8197012c08182c080370024015801b1056032c12a88ea819703dc435817d031e235c0d680ca803700ac12a801a820706f427a401b803600ac00480ff822a02040be818301fe22044858973006e06b404283a7031e25ba07fc12f047e066c27481e7037202b64d982110461006e004812f0056026400d80ad02fa033608688a31102256401a890a815b04bc020810d0ffa228c4ac814909d2065c0d3808f023205f4485820f040208ac2e5409990b212244104081825e21644298063847e0854117400180560954056800111be0024015893b126a0854081890100c605fc4a04063927624d410a80811132045443c802d00c6126c1fa84570479020610a810301fe22fc08f807103be02c40178063092a125c04c89d508d2128c25b816102ca0bcc099813107820f0c4a181d1027221e40838081019a0c6c0d8841f07e104e602c80770149040e095867b0c4e0582056c02b04aa02b2080c1f5133502b6000893b0056211c46f8009126a02b410a811f00e2)) (q (ReplayFast.packedGroup 6 0x6b40c54239879a0dec11c427b81b60fbc105828504f60a021d4c0d702b205441d440d79336083c06b82808753069c140820a845f07cc117415382a60ea21fcc6f706f21b92106c26904190fde051831287e70de438641438286003a1c3c99f070d0a4e14986ec81bb010c19e40d581ba0352145c31f0515035606a80288517110422f828b098507c60f883bc87e306bc1bd83810d6108be0c9822e80431104010432d8926046a163c2c7001f003c196432b801e0caa027c00f009d074600781d0875b003c269401d801e0072001c00f00050a0600782808257003c095420d801e0832164c00f05910c76007831c83c7003c0f140a5801e0292014c00f00510ea6007897c813f0dd404f427788f61a2a0d3c00f01ae0eb205fc0bf01dd026e1d4809b034e22d2138c25b04ed089e12a8226801b036c00684390521003e007847b08ea16ea058c19304e1024e1e980b080cb024c03240b1872e02c21f7c0db052210e41054275872e09d2196c97d06790cae196832b00510ed6120870e85a301c4260429385261c2210cc37b06f21aca04dc21901350a1e153806f00660b4213ac27501da0a1a1bec8cb11660e9c462432782f204f40e0419985ea066210ac371064d07f6053821480cf00b4033401b86d6006a07dc3e301f507c60fe83b4835f1abc35b837d0d69013e02789a281ef0eac07b81f0802f0cec00b41a9835e06a4432420780a20cec4ce80de83e307c410343ed87c605821f2c18507bf07640b743a991f2241410d88b285f30d4412742f7856a0c5a048c2f90121005e0288017051d06be03f81a9115e06bc45e41ab80fe06ac0e54005854e001204ac2f70129090e027804b02350016002805681970fb4065824284931bdc12486f4850f09d41d441b9850e06e21edc101009e269211fc95d127208fc47443d982aa04021eac1f50e3a04021e7c3790dd50f3636b837d0ddd0ec637882ff0e050d860bc8256863710dc2148228812309740484311856a0c1418a4031806203e425e41d183a2148216fc2df062102fe05f83b085fb0c141c8403b86e600ea151c3c704b60bf415141ad826a06320d4c31b035a06a4433431b90c606ac4584019803204b201ac31b006a0d8214fc0db06e60a7a1c4c38908ee0e2423885bc87930ffc4bf4389812e0f440b0801e86ef0ddc1c488170352206a1c4c1ab035a20c21c1c83907d620fa1bbc819105e06bc42041db80d2076c02b436d8b9a11cc2e74341887a093a168c1db00d10ace168836d0bf10a6e00a842485230dcc19e428988560e0a033c0a700cd084e2388212842f097c17a829c842b00b403241dd80260772109c4770c110776012828c80e701cc0d489aa834f22cc10a88ac82970f9c0204145817a03ba07dc15b0566266a050c0db1349027e22e83f90795016e0ad810080b30a540b08389030d015e17a825f053501361b581dc806f0f9c0b0402186e6119a00cc217042a22ea007c1a70042006402d8059001e027c1bb83510b1e15a402b882307ce22dc07d85ad11160e0408b838f0b2e043c148401980420f9c0b080190ae900860a5858a801f027c1bb805b00b2003c2ba844f02c208b41ee83e7087216942c58037052e163a007c00f0296162c00cc3510b1e038c2b4400f8ad2003c0508020801f027c02d805702c215d40078573031205140ad85ad0b46111c00c8213071e0a5422685a50b4e163c1cb804d0682150200cc05911960f1409785a4801f07fc007814b06a6162a007c5730032003c2c680df018e016444683c5052a16920b2c3c7015219240b2400386de000c052412b851204aa1e1c31f0646124a1e0c05101bd0afe22982be85b3186416c41cb926223fc0d788748347072c0ce4137826e068a073c0af01cd06960ea81a4877b03bc11643b785560da21dac22d0763030421d43ad81a200a2140c1f703f200a2095c281025508360fd820c873f0c941a4439d8c7218cc1bc862c841b07f4014412b81b604ac10681f700510e2e06d820e870f114c19481fd08750e0e21c822885a30b442f683810bd10db62f9836786f217aa05dc44f06cd02e605c80bb08750d9e0fe822886930dbc1b1434588e6187a199c2e308cd0cc60a2899a864f09f419e431d82a205640144085864e0212166c45b094109c613882cc855f088c23a847b0e3507be33c84730ced00fe36585f303de08cc01f424184820abc38a42ff86f60df436c42d186f60df42f342cd87320fb2165c0150046037a164c30d01490b1e131828c858717dc23985f88093012406f42bf864e10ea15cc38f089a0d52159c42d071d00fe063803e855f100c38642ab860e0e42150c0ef044d0a7e03c80770235067e0e5819e853325944b082dd10fd0a561ee812e84ff0dec13f429387021b72145c36b063e014c027833c81db0a2c2a4403f81da00fa148c42b06c90a2e20e833484cf099c1d1427f86fa1b52015c371050e00aa138c54b08de04c2137c26f08e611d4367426f8da611ec368424f849e09bc23984710e2509be127871508ee1c5a127c47508f611e439341d3849e074a136c4730e21093e23a847b0e450936126865508e6195a126c47508f6198200bc025002e037a124c40b0de50916202840b0d7d0906202840b0e1508e61c086de846b1084233422f88fa152c1f7420384061b0a112c47108ee1982111c70908e6) (ReplayFast.packedGroup 6 0xdc18b824f069e113c06d8371010a0dc4127844f069e036c080812304a200dc14a800f014a00ac4c982f3071a071c06d81a5088201ec1d2821104aa004404680bf019e039410f843b133e0e8c24980ed04ca045401882b300be03ac1ce4031838e00c40e68063024e047405980f9106e213c084881e816708f43d980b2824f23b4153882c8247093c1a780ba817f03bc4cf80be80bb01742fa410b8bba11cc2ef4101849e00dc07ec09f062d02ee0b0836101760a8207dc14500c103b609581b90275003e19183370672003a018c85f121a235447b8957015600c2075c37701f206a2042c31f00560214030827d0215003e007808b06590396113818481c7113c21e8435087207c2042c03b063e00ac06980850051038631081470c9d02de1ba811a80f7000c05b407780f601dc0e240c3822a030a06dc02303f605ac1de40d78272007206ac0d5114e049447340d5823a048446440d1884e08d205bc225046e084a036c06d016e0b62067c0030985030e0ba8326815304c40ca871e80ab0cf402a814281430dcc00980d90659026609e81a50451023e0f680108097012c0474091806e0d52042c32b059e08841a4407d85d61002031c8d1054e209a00ac01500b5011e023899280bf11cc099405b831a05b40c4405188f61822002c45d0455000e00080050006082a002c001000a00d601b824e800b0144002801f02a2056401a836f0656043c030403580a2039406d800502aa007c0a881a700be016c062815b00020d5c1f38107072a095c2158429088a0ac4279826903ae0af403181cf006a11ec04284730dc61a7c38886d10cf218e418c8399045d00d61c6813300fa11d413780350e0501f633b85f7076a1b8407188d480c7018c239847b00fa1c22042c7090d9a1bb4142803480fb11cc36886c903761c32031c13304de00d437884750e0501861db836480bf000407f824e80bb11d4301405b80a2007c00281e3000203ac0f5817f06ae0e3c215805b06de029408782d306d1016e002817f000203ac0288357071e056c07f80e502e2263c02d865900be0174096847b08e619e202fc133025a1a2423a867680b700140bf800101d601441ab838f131e109c07f80e50132007c068817103d603140ad81550886018c000805b0592100202dc3e9013e1964249805f026609bc23d84730446016c0dd86c880bf25dc469892d11ea048c4a2405d80ba017c1e9827f07f1017e11c86fd06f21ba202ec05b07a60a4a02dc2390e19014617c8000808b175c23985d4801b0c14189400593360004001c42d020e093a000c001008a0eac000c00d01420404000835b00a20582000c00d07b2003402d810d001a0f6c0fa807d08a6028422180cf134a03140808211067e07fc1d4808504b20afc0a083a1026e071c1ad845502c20f541e8817f02ea09441168115022e043c23380e101860d1c001840105e60b6c00081cd000a08ec0c78502800b253442b896312d202ac0024001838e07fc02f823b0436049c08f800100c203f402e852903ce09e202ec12700ba2144421809110a501760d9805d0156125416889df01522392030c4c90a8612640a98249134209ba000c1650001017e282850307ea1a1425189df13aa126c06a805f00ba0e0c1c882a301d9017602e80fa80bf035c02f838305460e4202fc05f00c2020c07dc2a70431035e06b80ed870626cc42440d780be018404182a711090356162800080a305fc029400d803e00341d4815503da009c1c580d4801b014407d8051001a0d6a028c051042a095a06ac3b106b502c61a7824e80a3007c058805100fa05fc0bb835a80a301f41b980db07de082c02880d5051a09840f581f9011e000c19640b1933610b403e801f0716035c107835b071e07ac14a83d103ee068c21b8439018a08c4052834b060e0c2c1dd826904d603b41988321016103b60ae847b01da11cc38440ed83be0904076827482bb02c414881d301da09ba058c707076a1a7431b80b10e1d02b613b868c804b0094147407d80fa0d5414f815d07dd01f61ac835501420dcc06d83ef04a60e2c006820b03ba0a6c219807d015a0dfc196801b02fe09ec12b40d5853e057203ec05100fa098406a4253871e10b419d820a840b076412941cd840a073206ac28101a90efe1e283bf123d0ec614a831c87571a0c107421b928e0a9c425412d803204b4464821b1235086643b888307d622120d7c3f1035e086435d424588e611ec35d4205840a09121c1c38310790e560c583df04ad0e46422885d07d6216a18ec3e504ad014e16c825680a30144029820e82bb0cec13e815c85ff0c7435c413385fe0e4206ac0d5041503b613980ed0265091612286c687231b8438a838107610cc623d831c85ff0bfc1e783b0864311cc35d431d88ea1b1a148c4750e3509ee279839084eb188c36680b10d1d09b648f83c512d9085627983148407088400d41df88f609b20e6c2030d8906ee1e982748217042c014414d88be05320aec15d041506ae07a88a082db07340b7400d82b600320aec43902b903ae14f827a801b03ac14f800c82570c8410a400580660012078c1df0355039607280f103f2082a075c29f025502160fa845102da08b422180eb010a0c720aec1f701aa06e41404153872a10dc19883aa801b036c006829102ba054a047c1bb011d0a1613f8292835b))) (q (q (ReplayFast.packedGroup 6 0x182002c3410009013e1a080ce80930d04027404386820f2201fc341027d00ce019847308ea1bc201ec24505fd00e6121815e805b00b437440338006194c01c8675010e1c1401986b706a20d4c01f86da8073000c32980870e0a00cc35b801106a60d4434c86cb0db603342f940338e0600cc23b8704806700cc36d8295052e1bf2019c5f3069e00cc37b80030ca61b2c1398167052a14cc38180930df900ce226807a801700e400581ed006601640e0403382ae2632005c38f084e058400581ed087a00cc10281868073058409781ed035a0e540b4818a806b005c119824c806706fc160402f85d60c5a016c4730dcd003e001800e805711340834025802e006c11982c28037000c1264017802e00440f74017802211d423d8688802707640c5400d8736102c0c981f300e5002600483c704d9002600b802500120adc312801a80131eec3de883b001a047c004883b001a0aa417b891c801b005c44a802f0056004c48c800d03b500ae19f802501de0514060803500590096012862500e1009645b80131232005c44a800d107600bc01580250066015a012c02b002e225441d802f004a22dc05780131232097c17a8075001a0a94154891d0622262448d812503620f5c25f81290d0a0b141f481050c7602ac053891310e206dc0cf402b805620ec01288b7067e0d0c48d8039054a262201cc01312320034125803d06ba0bb40cc88710a52053c0fe402b802e225441d802f004a22dc057801312320bd40068917023e00ac01c891b067e092c1ae81990a52053c0344025802e225445b80af0026246417a800d05b6009448b82dd10e2189408f802b123600f61818312807300f403780338a3e148c4c8849f00ca039a012c2db055a0c5a009c01310e20c041728312802701fc01280170026047c00b802500fe2254009883b122e00f4006803305b6019a009c98d056e004a015c1b10686131c291806e804b0ab418082de802f003400b82a50086245c012802b05b60b944388039006613c441d403383fa029c035402b80ce0096021891700560204012883b0066246400b82a5001a012443881fd014e0b740354049810202d401580030091020600b82b5116e24640218917001a13c441d82f5050e0cfc1a1891b002e010c48b84f1107600cc48e82a5010212544ef821705fa0efa040c83b001a01a2021c2ad002d009605a80430121005e040802b06aa0cfc01289170d0620ec3dd87bd002e12544ef806f00ae0bcc48c8061061d005e006801681031a0c08f8025862e009401587bd05d6066c1e04025810200ac012835b0f761ef4226868301720ebc1d9818881030d54015c02b062e02041a6820300590206015806786020c4a016c00d071a0acc48d402b85b60cbc00684f1067620ec48b8033023e09c4204849f002f07f408a8870801b00ac4388095107600b405387bd012e043c08b88d9002e245c04582a5056a019c48e8495092e096c4ef84a30102020c48f82db0019022e0158871012a20ec01680a713120c5448d83010115005e00182ad0676005c103835b07fa0f2a04bc097055a0c5404a883b112a03d445b802b0f7a0274181830101320e7c05089b10235028617483168133000c00780f2812f025441d889501ea22dc0158871122e006c15282b500ce24740c584950712074400e825b13be0efc179829c8037006c18b80bd016d02560158071856e13c44c680138026006e4c48315062e0c041ba811b0926006c1cf8354805700ac17781190f761ef4233402b862e189415a802b00960622015c115112a189441d82a5023203d445b80950056044446c8097005e01c416b8912812f048448d80958c960d1c06080fb0719022e04589188123000c06f408d87c20a0a045c25d05ba02541668082810b0d741c6407b87c60e3a039c2470195018e429885506be20a2030c2e1066500960098024801f0214007403586de0182007c035001d017e011801302bd00ae17d891a801f0d64227829502c210f41aa80bb001e038c01083730062017c0e380bf005605841aa8373006201ec072405f86aa0fec03d8255030900c64c981bd01b9003e05d825106aa058422780db052a10f410f814902f605d40bc8373014a03f40e38099001e018c0e080c301120b1a007c099038e0bcc0108373002200c4200838d001e10ec1d18267133e04ac1318493022a035404581af0266017c10d839d03c203c40e5807310d9022e42a894b015606cc4a5893703d22422042c3ed049d014621f805080230044127407b889e0d3c14580db02be0874050405186ea0792008c01107da0aba01bc47500a100c61b9814d010a1002008c07b0022025c008803702190046127801102020a5401b81c70057018c18b4011849e00dc18b802b02020a5401b816106ea00c40628091089e10f4001807b074a0844126826f0402031c064823d07ea126c00880d702f205fc0c182d508ce0e1c196808b05ce0bc412a831b04520a241064011800609341ba816107a20a540e38037087a0e9412b8251136e00442e380a5070e04e4196814b011a09cc0e680ad0bc201a40c98848811b065c2a4841d036a17c423985f280630f44001824d04de00c419a8533082e02a4098819708ea18d2031c00b011e0ffc1ba83ca806300c41398399072e1af2018c24d04de09cc05680f701c2051c1a2402b849e) (ReplayFast.packedGroup 5 0xf4c006401f849e004415a806b022e00ac110816101e60adc07f8015805a058c02e4007849e004415a838f02c20adc07f800301a200541898007011a0bbc08d801f0072016a00ac24f00220ad41c7842b0056088401980d10852058407982ad01fe000c051830d06020c1400d80150236007c0b780050012002c016819d03660a6409683bb0cdd006e12780a300220ad40b082b701fe19640d64015849e004418682b502c20adc07f84f304ae040c02580148023093c00082b906aa0c5c4c4831508b20dd418080670042004408d804105de01b41e54011849e00041aa89890572116418b831506ea0c0403380210146001c04f801b00061a0c00f806d00a20f2c03e80390076004401a84f30462042c14a800d02de01d4022402180e20ca405e834a803f000c00082ca8033093c213838e802f008c02f805a800b00d400b806900310006127800501620dcc017838f08560cf427880d106a6000418b82e3044201cc087803b001f00d401b8024800b093c1b98353000a00c44c983c30c7d00161278047004200bc1b98353003e2624013800f00520c5c18a82ef000a010c17180a309e6068412b817902fe0154087803b807a0162014c24f06a60432007c24f008e0d4c058810d001d007e017801f00c200ea013c02f0076043c026401f849e0d4c023802106e6007c1918339062e0bbc038811a803f093c1b9802f067a03640698353000200d40588069010a0db400880f3008e0f7400f8027049e0dcc017833d01b20d4c0008035016201a4042836d002203cc22c807b008e0f7418b83150086028c279804f02de019200fc24f0022007c22c807b009200a4037803f03da01940088658803b007412b4065825a01dc0224047849e00bc1b98353000202c42188065067a02143418080805f093c1b98353000202c401783cb00ca0214023808186120e1401a806880ef16fc0a385d0808b026c022402f849e0d4c017406f80ee0c72034c06906ce17e2034c38100d100f601e806280d30dec2f4406180c201a4058810f009a0aac037407380c201ca03fc833116603d4448402d805a0e041f94077807e061203ac1470b8d00362fd85c10bfa180400685d080cf019c029407380d2014a01ec2a7007901c61ae849280670d94019406f86d200ca035c36f006501a61b5803280cf0c94019406588be00ca018c2bb0061018618f8032800f001c021403b807600ca002c3750009014e1b18032809b01340194007800e11840f681c30c7a0724044845d00a6095c0c381d50322023c07481c6800f1184029817d02e601dc12b808f0302001c1d6405383da014a02cc96112be0d7c47140578682)) (q (ReplayFast.packedGroup 3 0x4401580ff056a0adc0b0838f01e608842158001021e044c002800306260fdc180830500a601c4011816f00120052001c24f00220ad4005800102260e3c215802b0442058400c82b701fe000c046805700a6005c0384005800201e400882b7056a0014164830d03d6004c00e4005849e000c000811300220ad41c7842b005608840b080f3056e03fc18983f7060206b40298255000a05bc01180708003000c007824f00220ab415a838f0852001c23283b906ea0c4c18083050726006c1fb811700d600ac110816101e60adc07f800100c6016400581a1003e002409a800d00fe0abc1be83a7035500360858209047e) (ReplayFast.packedGroup 0 0x49e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18089 : (runProg 6 (evenMask 217) (s18089,get4 s18089 0) p18089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h40 h64 h76 h79 h80 h84 h92 h93 h99 h104 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u104 (R u80 Z2498 80) 104) 108)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u78 := (R (R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80) u112 112)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u14 := (R u78 Z652 78)
  have good : Claims4 f s18089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6592,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1302,(R Z2821 u120 120),(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R Z268 u14 14),Z7003,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1746,Z3319,(R Z5502 u127 127)⟩,⟨⟨Z611,Z7506,Z611,Z611⟩,(R u104 (R u71 Z2007 71) 104),Z3579,(R Z5834 u127 127)⟩,⟨(R u84 Z1012 84),Z2413,(R Z4402 u93 93),(R Z6196 u92 92)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6742,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1379,(R u121 Z2949 121),(R Z5257 u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z7135 u92 92),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u35 (R Z1790 u3 3) 35),Z3372,(R Z5573 u93 93)⟩,⟨⟨(R u7 Z720 7),Z7599,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2117 121),Z3649,(R Z5869 u120 120)⟩,⟨(R Z1073 u93 93),(R u121 Z2550 121),(R Z4648 u127 127),Z6272⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6818,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1464,(R u126 (R u121 Z2997 121) 126),(R Z5306 u127 127)⟩,⟨⟨(R u65 Z428 65),Z7235,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1885,Z3425,(R Z5701 u127 127)⟩,⟨⟨(R u65 Z853 65),Z7676,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u35 Z2200 35),Z3775,Z6020⟩,⟨(R Z1123 u94 94),Z2620,(R Z4778 u76 76),Z6420⟩⟩,⟨⟨⟨Z159,Z6895,Z159,Z159⟩,(R u65 Z1692 65),(R u126 Z3197 126),(R (R Z5416 u120 120) u127 127)⟩,⟨⟨Z493,Z7347,Z493,Z493⟩,(R u104 Z1952 104),Z3505,(R (R Z5799 u112 112) u120 120)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z7745 u92 92),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,(R (R Z2316 u46 46) u61 61),Z3866,Z6108⟩,⟨Z1198,Z2706,(R Z4845 u76 76),Z6500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6628,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1336 u92 92) u94 94),Z2833,(R (R (R Z4902 u76 76) u120 120) u127 127)⟩,⟨⟨(R u78 Z290 78),Z7025,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1758,Z3323,(R (R Z5507 u120 120) u127 127)⟩,⟨⟨Z625,(R Z7528 u92 92),Z625,Z625⟩,(R u71 Z2019 71),Z3594,(R (R Z5842 u112 112) u127 127)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2427,(R (R Z4412 u93 93) u120 120),Z6212⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6769 u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1389 u92 92),(R u121 Z2955 121),Z5280⟩,⟨⟨(R u7 Z337 7),Z7182,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u35 Z1828 35),Z3382,(R (R Z5581 u93 93) u120 120)⟩,⟨⟨Z811,Z7621,Z811,Z811⟩,(R u121 Z2125 121),Z3665,Z5956⟩,⟨Z1077,(R (R Z2581 u54 54) u58 58),(R Z4666 u112 112),Z6352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6828,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1574 u23 23) u32 32),(R u57 Z3033 57),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z460,(R Z7254 u92 92),Z460,Z460⟩,Z1897,Z3433,(R (R Z5737 u112 112) u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z7691 u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2228,Z3782,Z6040⟩,⟨(R Z1128 u94 94),(R Z2660 u99 99),(R (R Z4783 u76 76) u127 127),Z6444⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z6911,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R Z1706 u99 99),(R u64 Z3219 64),(R (R Z5428 u93 93) u120 120)⟩,⟨⟨(R Z519 u3 3),(R Z7360 u92 92),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u104 Z1961 104),Z3521,(R Z5810 u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z7758 u92 92),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2346,(R (R Z4022 u76 76) u112 112),Z6128⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z2719,(R (R Z4869 u76 76) u112 112),Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6704,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1341,(R Z2851 u23 23),(R Z5207 u127 127)⟩,⟨⟨(R u7 Z302 7),(R Z7085 u92 92),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1763,Z3328,(R Z5560 u93 93)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z7572,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R (R u104 (R Z2079 u72 72) 104) u120 120),Z3610,(R (R Z5849 u112 112) u127 127)⟩,⟨Z1028,(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z4596 u112 112),Z6240⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6795,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1393,(R u121 Z2959 121),Z5288⟩,⟨⟨(R u1 Z392 1),Z7204,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u108 Z1859 108),Z3388,(R Z5673 u112 112)⟩,⟨⟨(R u1 Z825 1),(R Z7633 u92 92),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3710,Z5976⟩,⟨(R (R Z1098 u30 30) u54 54),Z2590,(R Z4706 u127 127),Z6368⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6840 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1584 96),(R u121 Z3059 121),Z5393⟩,⟨⟨(R u78 Z472 78),Z7269,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1903,Z3446,(R (R Z5773 u112 112) u127 127)⟩,⟨⟨(R u84 Z892 84),Z7720,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u108 Z2276 108),Z3824,Z6060⟩,⟨(R u71 Z1165 71),Z2666,(R Z4807 u76 76),Z6460⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6961 u92 92),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1720,(R u64 (R u62 Z3265 62) 64),Z5483⟩,⟨⟨(R Z543 u76 76),Z7386,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1969,Z3534,(R (R Z5820 u112 112) u120 120)⟩,⟨⟨(R u84 Z997 84),Z7784,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u126 Z2391 126),(R Z4252 u127 127),Z6148⟩,⟨(R u57 Z1242 57),Z2766,(R (R Z4880 u76 76) u120 120),(R Z6546 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6719,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1349,(R (R Z2876 u120 120) u127 127),(R Z5221 u127 127)⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z7112,(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,(R u35 Z1777 35),Z3353,(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z7591 u92 92),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,(R u57 Z2086 57),Z3642,(R Z5859 u127 127)⟩,⟨(R Z1047 u23 23),(R u57 Z2512 57),(R Z4624 u112 112),(R Z6256 u92 92)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6806,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1415 u20 20) u32 32),(R u121 Z2963 121),(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u65 Z421 65),Z7221,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u104 Z1863 104),Z3415,(R (R Z5690 u112 112) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7650 u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u108 Z2166 108),Z3737,(R Z5992 u92 92)⟩,⟨Z1108,Z2607,(R Z4724 u120 120),Z6408⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6850,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1659,(R u108 Z3105 108),Z5404⟩,⟨⟨(R u78 Z484 78),(R Z7322 u92 92),(R u78 Z484 78),(R u78 Z484 78)⟩,Z1923,Z3498,(R Z5793 u120 120)⟩,⟨⟨(R u84 Z904 84),(R Z7735 u92 92),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R u108 (R Z2293 u76 76) 108) u112 112),Z3837,Z6080⟩,⟨(R u71 Z1172 71),Z2677,(R (R Z4818 u76 76) u93 93),Z6484⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6976,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1739,(R u64 (R u62 Z3276 62) 64),(R (R Z5493 u112 112) u127 127)⟩,⟨⟨Z554,(R Z7491 u92 92),Z554,Z554⟩,(R u7 Z1993 7),Z3550,Z5828⟩,⟨⟨(R u84 Z1003 84),Z7852,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2402,(R Z4360 u120 120),Z6180⟩,⟨(R u121 Z1271 121),(R u126 Z2806 126),(R (R (R Z4888 u76 76) u112 112) u127 127),(R Z6568 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6596,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1310 u30 30) u58 58),Z2826,(R (R Z4897 u76 76) u127 127)⟩,⟨⟨(R Z269 u14 14),Z7010,(R Z269 u14 14),(R Z269 u14 14)⟩,Z1750,Z3320,(R Z5503 u120 120)⟩,⟨⟨Z615,Z7516,Z615,Z615⟩,(R u104 (R u71 Z2012 71) 104),Z3581,(R (R Z5836 u120 120) u127 127)⟩,⟨(R u84 Z1015 84),Z2415,(R Z4406 u93 93),Z6200⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6751,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1384,(R u121 Z2950 121),(R Z5270 u112 112)⟩,⟨⟨(R u71 Z332 71),Z7139,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u35 (R Z1791 u3 3) 35),Z3373,(R Z5577 u93 93)⟩,⟨⟨(R u7 Z722 7),Z7602,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2119 121),Z3651,(R (R Z5870 u120 120) u127 127)⟩,⟨(R Z1074 u93 93),Z2556,(R Z4650 u112 112),Z6284⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6819 u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1469 u30 30) u61 61),(R u126 (R u121 Z2998 121) 126),(R Z5307 u120 120)⟩,⟨⟨Z436,Z7242,Z436,Z436⟩,Z1893,Z3427,(R Z5702 u120 120)⟩,⟨⟨Z859,Z7677,Z859,Z859⟩,(R u35 Z2207 35),Z3776,Z6024⟩,⟨(R Z1124 u94 94),Z2622,(R Z4779 u76 76),Z6426⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6903,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u65 Z1694 65),(R u126 Z3198 126),(R Z5420 u93 93)⟩,⟨⟨Z503,(R Z7354 u92 92),Z503,Z503⟩,(R u104 Z1953 104),Z3506,(R (R Z5801 u112 112) u127 127)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z7747 u92 92),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z2342,Z3868,Z6116⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R u84 Z2707 84),(R (R Z4856 u76 76) u120 120),Z6504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6664,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1337 u92 92) u94 94),Z2836,Z5193⟩,⟨⟨(R u78 Z291 78),Z7040,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1760,Z3324,(R (R Z5525 u93 93) u112 112)⟩,⟨⟨(R u78 Z632 78),Z7533,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u71 Z2023 71),Z3596,(R (R Z5844 u112 112) u120 120)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2438,(R Z4486 u112 112),Z6224⟩⟩,⟨⟨⟨Z35,Z6773,Z35,Z35⟩,(R Z1390 u92 92),(R u121 Z2956 121),Z5281⟩,⟨⟨(R u7 Z340 7),Z7185,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1834,Z3384,(R (R Z5583 u93 93) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7622,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2126 121),Z3666,Z5960⟩,⟨Z1079,(R (R Z2582 u54 54) u58 58),(R Z4668 u112 112),Z6356⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6829 u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1577 u23 23) u32 32),(R u121 Z3046 121),Z5323⟩,⟨⟨(R Z461 u14 14),(R Z7255 u92 92),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1898,Z3441,(R Z5767 u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z7694 u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2241 u99 99),Z3805,Z6048⟩,⟨(R u71 Z1158 71),Z2661,(R Z4795 u76 76),Z6448⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z6926,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,Z1712,(R u64 Z3220 64),(R (R Z5430 u93 93) u127 127)⟩,⟨⟨Z535,Z7364,Z535,Z535⟩,(R u104 Z1962 104),Z3522,(R (R Z5815 u120 120) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z7767 u92 92),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u126 Z2380 126),(R (R Z4048 u76 76) u127 127),(R Z6132 u92 92)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2735,(R (R Z4875 u76 76) u127 127),Z6528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1343,(R (R Z2872 u120 120) u127 127),Z5217⟩,⟨⟨(R u7 Z304 7),Z7089,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u35 Z1768 35),Z3339,(R Z5561 u93 93)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z7578 u92 92),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,(R (R (R u104 (R Z2080 u72 72) 104) u112 112) u120 120),Z3613,(R (R Z5850 u112 112) u120 120)⟩,⟨Z1032,(R (R Z2453 u79 79) u127 127),Z4603,Z6244⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6796 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1397,(R u121 Z2960 121),(R Z5291 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z7205 u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1860,Z3390,(R Z5679 u127 127)⟩,⟨⟨(R u1 Z827 1),Z7637,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3712,Z5980⟩,⟨(R (R Z1102 u30 30) u54 54),Z2596,(R Z4707 u127 127),Z6380⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6842 u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),(R u121 Z3060 121),(R Z5396 u127 127)⟩,⟨⟨(R u78 Z473 78),Z7290,(R u78 Z473 78),(R u78 Z473 78)⟩,Z1908,Z3489,(R (R Z5787 u120 120) u127 127)⟩,⟨⟨Z899,Z7721,Z899,Z899⟩,(R u108 Z2282 108),Z3825,(R Z6064 u92 92)⟩,⟨(R u71 Z1167 71),Z2667,(R Z4809 u76 76),Z6464⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6965,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1726,(R u64 (R u62 Z3266 62) 64),Z5484⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z7387,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,Z1977,Z3545,Z5823⟩,⟨⟨(R u84 Z999 84),Z7785,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u126 (R u78 Z2393 78) 126),(R Z4286 u112 112),Z6160⟩,⟨(R u57 Z1248 57),Z2769,(R (R Z4882 u76 76) u127 127),(R Z6548 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6720,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1358,Z2885,(R Z5230 u93 93)⟩,⟨⟨(R u71 Z325 71),Z7122,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u35 (R Z1787 u3 3) 35),Z3355,(R (R Z5568 u93 93) u112 112)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z7594 u92 92),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u57 Z2089 57),Z3644,(R (R Z5861 u120 120) u127 127)⟩,⟨(R Z1049 u23 23),(R u57 Z2518 57),Z4632,Z6260⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6808 u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1416 u20 20) u32 32),(R u121 Z2964 121),Z5299⟩,⟨⟨(R u65 Z422 65),Z7224,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u108 Z1864 108),Z3418,(R (R Z5692 u112 112) u127 127)⟩,⟨⟨(R u65 Z847 65),Z7654,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u108 Z2177 108),Z3754,Z5996⟩,⟨Z1114,Z2608,(R (R Z4726 u120 120) u127 127),(R Z6410 u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6857,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u35 (R u1 Z1663 1) 35),(R (R Z3119 u92 92) u128 128),Z5408⟩,⟨⟨(R u78 Z485 78),Z7326,(R u78 Z485 78),(R u78 Z485 78)⟩,Z1924,Z3500,(R Z5795 u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z7738 u92 92),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R u108 (R Z2294 u76 76) 108) u112 112),Z3841,Z6092⟩,⟨(R u71 Z1174 71),Z2700,(R (R Z4822 u76 76) u93 93),Z6488⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1740,(R u64 (R u62 Z3278 62) 64),Z5495⟩,⟨⟨Z560,Z7492,Z560,Z560⟩,(R u35 (R u7 Z1995 7) 35),Z3563,(R Z5829 u120 120)⟩,⟨(R u84 Z1006 84),Z2404,(R Z4390 u93 93),Z6184⟩,⟨(R u121 Z1276 121),(R u126 Z2807 126),(R Z4889 u76 76),Z6572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6600,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1311 u30 30) u58 58),Z2827,(R Z4899 u76 76)⟩,⟨⟨Z270,Z7015,Z270,Z270⟩,Z1753,Z3321,Z5504⟩,⟨⟨(R Z620 u14 14),(R Z7522 u92 92),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u104 (R u71 Z2013 71) 104),Z3582,(R Z5837 u127 127)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2417,(R Z4407 u93 93),Z6204⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1386,(R u121 Z2951 121),Z5277⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z7146,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,Z1818,Z3375,(R (R Z5578 u93 93) u120 120)⟩,⟨⟨(R u7 Z723 7),Z7606,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2121 121),Z3661,(R Z5871 u127 127)⟩,⟨(R Z1075 u93 93),Z2560,(R Z4654 u112 112),Z6288⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6821,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1553,Z3018,Z5308⟩,⟨⟨Z440,(R Z7249 u92 92),Z440,Z440⟩,Z1894,Z3428,(R Z5704 u127 127)⟩,⟨⟨Z864,Z7685,Z864,Z864⟩,(R u108 Z2219 108),Z3778,Z6028⟩,⟨(R Z1126 u94 94),(R u35 Z2623 35),(R Z4780 u76 76),Z6428⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6905,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u65 Z1695 65),(R u126 Z3207 126),(R Z5423 u93 93)⟩,⟨⟨(R Z514 u3 3),(R Z7356 u92 92),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u104 Z1954 104),Z3517,(R Z5806 u127 127)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z7756 u92 92),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,Z2344,Z3875,Z6120⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R u84 Z2708 84),(R (R Z4865 u76 76) u120 120),Z6510⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z6668,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R Z1339 u94 94),(R Z2848 u23 23),Z5203⟩,⟨⟨(R u78 Z293 78),Z7051,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1761,Z3325,(R (R Z5529 u93 93) u120 120)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z7565,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u104 Z2057 104),Z3608,(R (R Z5846 u112 112) u127 127)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z4562 u112 112),Z6228⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6776,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1391 u92 92),(R u121 Z2957 121),(R Z5284 u127 127)⟩,⟨⟨Z387,Z7202,Z387,Z387⟩,(R u108 (R u104 Z1855 104) 108),Z3385,(R (R (R Z5585 u93 93) u120 120) u127 127)⟩,⟨⟨(R u1 Z817 1),Z7630,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2128 121),Z3668,Z5964⟩,⟨Z1082,(R (R Z2586 u54 54) u58 58),(R (R Z4670 u112 112) u127 127),Z6360⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6833,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1578 u23 23) u32 32),(R u121 Z3047 121),(R Z5336 u93 93)⟩,⟨⟨(R Z462 u14 14),Z7259,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1899,Z3443,(R Z5768 u112 112)⟩,⟨⟨(R Z888 u20 20),(R Z7696 u92 92),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u108 Z2270 108),Z3806,Z6052⟩,⟨(R u71 Z1161 71),(R Z2663 u99 99),(R (R Z4796 u76 76) u120 120),Z6452⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z6949 u92 92),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1715,(R u64 Z3221 64),Z5459⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z7374,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u104 Z1963 104),Z3524,(R Z5817 u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z7768 u92 92),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u126 Z2382 126),Z4236,Z6136⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z2741 u54 54) u61 61),(R (R Z4876 u76 76) u112 112),Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6712,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1346,(R (R Z2873 u120 120) u127 127),Z5218⟩,⟨⟨(R u7 Z306 7),(R Z7097 u92 92),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u35 Z1771 35),Z3351,(R Z5562 u93 93)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z7582,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),Z3620,(R (R (R Z5851 u112 112) u120 120) u127 127)⟩,⟨(R Z1044 u23 23),Z2507,(R Z4612 u120 120),Z6248⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6800,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1398,(R u121 Z2961 121),(R Z5294 u112 112)⟩,⟨⟨(R u65 Z415 65),Z7206,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u108 (R u104 Z1861 104) 108),Z3412,(R Z5680 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z7646 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3713,Z5984⟩,⟨Z1103,Z2599,(R Z4718 u127 127),Z6400⟩⟩,⟨⟨⟨Z87,(R Z6845 u92 92),Z87,Z87⟩,(R u96 (R u80 Z1640 80) 96),Z3071,(R (R Z5400 u112 112) u120 120)⟩,⟨⟨Z476,Z7291,Z476,Z476⟩,Z1919,Z3491,Z5790⟩,⟨⟨(R u84 Z901 84),Z7722,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R u108 (R Z2290 u76 76) 108) u112 112),Z3830,Z6068⟩,⟨(R u71 Z1169 71),Z2668,(R (R Z4810 u76 76) u120 120),Z6470⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6972 u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1729,(R u64 (R u62 Z3267 62) 64),(R Z5487 u127 127)⟩,⟨⟨Z548,Z7395,Z548,Z548⟩,(R u35 (R u7 Z1990 7) 35),Z3546,Z5824⟩,⟨⟨(R u84 Z1000 84),Z7786,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u126 (R u78 Z2394 78) 126),(R Z4342 u112 112),Z6168⟩,⟨(R u121 Z1265 121),Z2770,(R (R Z4884 u76 76) u112 112),(R Z6560 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6725,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1364,(R u64 Z2887 64),(R Z5231 u93 93)⟩,⟨⟨(R u71 Z326 71),(R Z7131 u92 92),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u35 (R Z1788 u3 3) 35),Z3357,(R (R (R Z5569 u93 93) u112 112) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7595 u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 Z2091 57),Z3645,(R Z5863 u120 120)⟩,⟨(R Z1070 u93 93),(R u57 Z2521 57),(R Z4640 u120 120),Z6264⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6812,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1419 u20 20) u32 32),(R u126 (R u121 Z2992 121) 126),Z5303⟩,⟨⟨(R u65 Z424 65),Z7227,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1871,Z3422,Z5698⟩,⟨⟨(R u65 Z849 65),Z7661,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2187,Z3756,Z6006⟩,⟨Z1118,Z2613,(R (R Z4728 u120 120) u127 127),(R Z6412 u92 92)⟩⟩,⟨⟨⟨Z141,Z6862,Z141,Z141⟩,(R u1 Z1666 1),(R u126 (R u121 Z3155 121) 126),Z5413⟩,⟨⟨Z486,Z7329,Z486,Z486⟩,Z1931,Z3501,(R Z5796 u112 112)⟩,⟨⟨Z910,(R Z7739 u92 92),Z910,Z910⟩,Z2295,Z3854,Z6100⟩,⟨(R u71 Z1175 71),(R u84 Z2701 84),(R (R (R Z4823 u76 76) u93 93) u120 120),Z6492⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6995 u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1743,Z3317,Z5499⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z7495,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,(R u35 (R u7 Z1996 7) 35),Z3568,(R Z5831 u127 127)⟩,⟨(R u84 Z1008 84),Z2407,(R Z4392 u93 93),Z6188⟩,⟨(R u121 Z1277 121),(R u126 Z2815 126),(R Z4890 u76 76),Z6578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6620,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1313 u30 30) u58 58),Z2830,(R (R Z4900 u76 76) u127 127)⟩,⟨⟨(R Z271 u14 14),Z7024,(R Z271 u14 14),(R Z271 u14 14)⟩,Z1756,Z3322,(R Z5505 u127 127)⟩,⟨⟨(R Z621 u14 14),(R Z7525 u92 92),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u71 Z2018 71),Z3585,(R (R Z5840 u112 112) u120 120)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2425,(R Z4408 u93 93),Z6210⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6761,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1388 u92 92),(R u121 Z2954 121),(R Z5278 u112 112)⟩,⟨⟨(R u7 Z335 7),(R Z7178 u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u35 Z1822 35),Z3378,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨(R u7 Z725 7),Z7620,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2123 121),Z3663,(R (R Z5872 u120 120) u127 127)⟩,⟨Z1076,Z2576,(R (R Z4662 u112 112) u120 120),Z6292⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6823,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1566,(R u57 Z3031 57),(R Z5309 u127 127)⟩,⟨⟨Z456,(R Z7251 u92 92),Z456,Z456⟩,Z1895,Z3430,(R (R Z5706 u120 120) u127 127)⟩,⟨⟨Z882,(R Z7689 u92 92),Z882,Z882⟩,(R u108 Z2222 108),Z3780,Z6036⟩,⟨(R Z1127 u94 94),(R u35 Z2632 35),(R (R Z4781 u76 76) u120 120),Z6440⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6906,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u65 Z1704 65),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5427 u93 93)⟩,⟨⟨(R Z515 u3 3),(R Z7359 u92 92),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1960,Z3519,(R Z5808 u120 120)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z7757 u92 92),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2345,Z3881,Z6124⟩,⟨(R (R Z1205 u20 20) u23 23),(R u84 Z2712 84),(R Z4868 u76 76),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6672,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1340 u92 92) u94 94),(R Z2850 u23 23),Z5204⟩,⟨⟨(R Z296 u72 72),Z7062,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1762,Z3326,(R (R Z5544 u93 93) u112 112)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z7568 u92 92),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R (R u104 (R Z2078 u72 72) 104) u112 112),Z3609,(R (R Z5847 u112 112) u120 120)⟩,⟨Z1023,(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z4594 u112 112),Z6232⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6794,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1392 u92 92),(R u121 Z2958 121),Z5287⟩,⟨⟨(R u1 Z389 1),Z7203,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u104 Z1857 104),Z3386,Z5672⟩,⟨⟨(R u1 Z823 1),Z7631,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2136,Z3708,Z5968⟩,⟨Z1088,Z2589,(R (R Z4672 u112 112) u127 127),(R Z6364 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6836,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1579 u23 23),(R u121 Z3048 121),(R Z5362 u127 127)⟩,⟨⟨Z464,Z7262,Z464,Z464⟩,Z1902,Z3445,(R (R Z5771 u112 112) u120 120)⟩,⟨⟨(R u84 Z891 84),Z7706,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 Z2271 108),Z3823,Z6056⟩,⟨(R u71 Z1163 71),(R Z2665 u99 99),(R (R Z4798 u76 76) u127 127),(R Z6456 u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6953,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1717,Z3231,Z5460⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z7385,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R u104 Z1966 104),Z3527,(R Z5818 u112 112)⟩,⟨⟨Z969,Z7770,Z969,Z969⟩,(R u126 (R u78 Z2384 78) 126),Z4240,Z6146⟩,⟨(R u57 Z1239 57),(R (R Z2744 u54 54) u61 61),(R Z4879 u76 76),(R Z6536 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6717,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1347,(R (R Z2875 u120 120) u127 127),(R Z5219 u120 120)⟩,⟨⟨(R u7 Z315 7),Z7101,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u35 Z1773 35),Z3352,(R Z5564 u93 93)⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z7589 u92 92),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),Z3641,(R (R Z5852 u112 112) u127 127)⟩,⟨(R Z1046 u23 23),(R u57 Z2509 57),(R Z4622 u112 112),Z6252⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6803,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1410,(R u121 Z2962 121),(R (R Z5295 u112 112) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z7217 u92 92),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u108 (R u104 Z1862 104) 108),Z3413,(R Z5686 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z7649 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2164 108),Z3715,Z5988⟩,⟨Z1105,Z2602,(R Z4720 u127 127),Z6404⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6847 u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R u64 Z3089 64),(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R u78 Z483 78),Z7314,(R u78 Z483 78),(R u78 Z483 78)⟩,Z1921,Z3495,Z5791⟩,⟨⟨(R u84 Z902 84),Z7731,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),Z3833,Z6078⟩,⟨(R u71 Z1171 71),Z2671,(R (R Z4812 u76 76) u127 127),Z6472⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6974,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1734,(R u64 (R u62 Z3275 62) 64),(R (R Z5491 u112 112) u120 120)⟩,⟨⟨Z549,Z7396,Z549,Z549⟩,(R u7 Z1992 7),Z3547,(R Z5827 u127 127)⟩,⟨⟨(R u84 Z1002 84),Z7794,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2401,(R Z4344 u112 112),Z6172⟩,⟨(R u121 Z1270 121),Z2771,(R (R (R Z4886 u76 76) u112 112) u120 120),(R Z6564 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6728,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1378,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5255 u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z7134 u92 92),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u35 (R Z1789 u3 3) 35),Z3359,(R (R (R Z5571 u93 93) u112 112) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7596 u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2115 121),Z3647,(R Z5865 u127 127)⟩,⟨Z1072,(R u121 Z2547 121),(R Z4646 u127 127),Z6270⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1461,(R u126 (R u121 Z2996 121) 126),(R Z5304 u120 120)⟩,⟨⟨(R u65 Z427 65),Z7232,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1879,Z3424,(R Z5699 u120 120)⟩,⟨⟨(R u65 Z851 65),Z7675,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2189,Z3763,Z6008⟩,⟨Z1121,(R u35 Z2619 35),(R Z4769 u76 76),Z6416⟩⟩,⟨⟨⟨Z156,Z6882,Z156,Z156⟩,(R u35 (R u1 Z1672 1) 35),(R u126 (R u121 Z3156 121) 126),(R Z5414 u127 127)⟩,⟨⟨(R Z490 u76 76),Z7337,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u104 Z1951 104),Z3503,(R Z5797 u112 112)⟩,⟨⟨Z915,(R Z7742 u92 92),Z915,Z915⟩,Z2310,Z3861,Z6104⟩,⟨Z1182,(R u84 Z2702 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z6496 u92 92)⟩⟩,⟨⟨⟨Z247,(R Z6998 u92 92),Z247,Z247⟩,Z1744,Z3318,(R Z5500 u120 120)⟩,⟨⟨Z599,(R Z7502 u92 92),Z599,Z599⟩,(R u7 Z1997 7),Z3570,(R Z5832 u120 120)⟩,⟨(R u84 Z1009 84),Z2412,(R (R Z4396 u93 93) u112 112),Z6192⟩,⟨Z1288,(R u126 Z2818 126),(R (R Z4891 u76 76) u120 120),Z6580⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18089 ok18089)
