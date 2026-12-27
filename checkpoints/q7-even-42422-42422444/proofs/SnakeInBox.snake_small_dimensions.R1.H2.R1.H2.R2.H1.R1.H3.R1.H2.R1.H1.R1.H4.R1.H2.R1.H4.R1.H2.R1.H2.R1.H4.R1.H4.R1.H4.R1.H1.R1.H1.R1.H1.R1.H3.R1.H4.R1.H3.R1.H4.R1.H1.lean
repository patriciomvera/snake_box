import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s33191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 136355146301546) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 1071933684510752780) (lf 5436416069) (lf 5436416069)) (lf 15906726061)) (node (node (lf 79174032212100) (lf 1008906381149601846) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 8634058128869695373398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 828753601907441700) (lf 14430134419) (lf 14430134419)) (lf 1108019663920054450)) (node (node (lf 11879456905) (lf 11543085096) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 1103486372377247766) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832853205) (lf 3244301)) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 17114325167) (lf 8191029983444245594120) (lf 17114325167) (lf 17114325167)) (lf 15772442819) (lf 3162439))) (node (node (node (lf 1335429) (lf 116557292929064) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8412679167994082541622) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 8781442893991406600212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 110621361578709332299202606)) (node (node (lf 9731940485) (lf 139646433034251) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 9372026976508780085344) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 828759099599880230) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 7748434236364146507923) (lf 1144019866924613672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1103473179177041956) (lf 105015777091735) (lf 105015777091735)) (lf 69825364451415) (lf 3293463)) (node (node (lf 121506840682651) (lf 14630469704) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115221553312) (lf 7305703361494888349704) (lf 106115221553312) (lf 106115221553312)) (lf 13208400242012121219110) (lf 3424597))) (node (node (node (lf 2483101701) (lf 12214255627) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 8412724209487914467392) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 999900282413105174) (lf 5436465223) (lf 5436465223)) (lf 140203773452463)) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1103503963624030216) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553853078) (lf 891809488611885104) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16376496348)) (node (node (lf 10256777044239291965446) (lf 119858310889516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1103512761730449446) (lf 12953526455) (lf 12953526455)) (lf 140202699612367) (lf 3162407)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 8781650052977196253192) (lf 55531042054213) (lf 55531042054213)) (lf 135805189808295) (lf 3424613))) (node (node (node (lf 1105927) (lf 15033524320) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1144037459110920264) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 828753601639006240) (lf 62128917192777) (lf 62128917192777)) (lf 132507124990128)) (node (node (lf 7600842271574581133446) (lf 117658213859356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 1103466581033435156) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 1071965570347958342) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3187075)) (node (node (lf 10805747849) (lf 7896161321232462676012) (lf 10805747849) (lf 10805747849)) (node (lf 368669) (lf 134706147819630) (lf 368669) (lf 368669)) (lf 15101313244) (lf 3211569)) (node (node (lf 35736342749213) (lf 125359358771296) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 675616915288408076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630361895557480490) (lf 3309935)))) (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 693635711844433940) (lf 1663051) (lf 1663051)) (lf 1941733)) (node (node (lf 352267) (lf 105557948628999) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8412724223781565628506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7305676355290286866468) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 1543675923) (lf 12885426216) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1103472078994309146) (lf 1466419) (lf 1466419)) (lf 1843421) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 116561118134336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 720650712538939400) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 195719848542276) (lf 3293511))) (node (node (node (lf 1335431) (lf 128652189450280) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 8486484158687564480566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832722061) (lf 909808493958610964) (lf 14832722061) (lf 14832722061)) (lf 132507192090831)) (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 1103466580228128776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 891813892429758502) (lf 52232641372183) (lf 52232641372183)) (lf 17114783959)) (node (node (lf 10537312403) (lf 1008923970718318632) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 1103486373316771876) (lf 135802102669463) (lf 135802102669463)) (lf 105785658223678075989245982) (lf 3244315)) (node (node (lf 88521223348365) (lf 15704342600) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 909828288926007304) (lf 5033746499) (lf 5033746499)) (lf 15504007367) (lf 3342681))) (node (node (node (lf 4630618117) (lf 1138760) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 963886874261880904) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1071939182068891670) (lf 6375989323) (lf 6375989323)) (lf 9372026984762365821102)) (node (node (lf 1302673) (lf 1080990363466727526) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1103466580496564236) (lf 16040468655) (lf 16040468655)) (node (lf 8120885333) (lf 107764488208452) (lf 8120885333) (lf 8120885333)) (lf 1720444884563640382)) (node (node (lf 14429642899) (lf 128654404042796) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 1103492970789290026) (lf 136352328261814) (lf 136352328261814)) (lf 9371954918371161194702) (lf 3309863)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 6051198665889813790732) (lf 15369543875) (lf 15369543875)) (lf 16712081639) (lf 3424615))) (node (node (node (lf 581639) (lf 16107044875) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1144042956669141064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901350691461298454544) (lf 792721500716531744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 811059)) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1103475377126588436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12765570287405265141786) (lf 3318163)) (node (node (lf 828750302433935496) (lf 9371954890327439704108) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732696719620923834398) (lf 134703462613062) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15101296800) (lf 3424567)) (node (node (lf 10625756967207516225552) (lf 136354475212896) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023109831) (lf 7305631306099873546252) (lf 127008023109831) (lf 127008023109831)) (lf 131407411962059) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 954863182198407222) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 8781370836397368541204) (lf 13893198019) (lf 13893198019)) (lf 62129856929895)) (node (node (lf 1400971) (lf 116557292929096) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8634112174264247173210) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 792723699739787300) (lf 121510330785989) (lf 121510330785989)) (lf 8121147447)) (node (node (lf 10403094675) (lf 14630469672) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1103486372645683226) (lf 1466531) (lf 1466531)) (lf 1810589) (lf 3326223)) (node (node (lf 2214830107) (lf 125357211287616) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 738665111048454152) (lf 106115691389105) (lf 106115691389105)) (lf 15369789605) (lf 3244363))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 963875879145504832) (lf 125905692565637) (lf 125905692565637)) (node (lf 129757137682628) (lf 7305631311597431685142) (lf 129757137682628) (lf 129757137682628)) (lf 140203907735759)) (node (node (lf 6346382602072256233604) (lf 981902375839809622) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1103475376321282056) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068487) (lf 1071957877524906022) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871)) (node (node (lf 14295474325) (lf 1080992560946429992) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 134701180911652) (lf 135802505322647) (lf 135802505322647)) (lf 123710025162959) (lf 3178785)) (node (node (lf 990878240020267148) (lf 117661971955796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (lf 16040911015) (lf 3473755))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 1008923970718318664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 8781442897289941483546) (lf 7449862223) (lf 7449862223)) (lf 62129856716849)) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 1103475376589717516) (lf 12819226791) (lf 12819226791)) (node (lf 6510256201) (lf 130854232637520) (lf 6510256201) (lf 6510256201)) (lf 140204310257855)) (node (node (lf 118209782145171) (lf 8633895976193365557292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12013887643) (lf 1103490772168654896) (lf 12013887643) (lf 12013887643)) (lf 9371954918370892693662) (lf 3162411)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (node (lf 15369543813) (lf 828743704692031500) (lf 15369543813) (lf 15369543813)) (lf 16644882660) (lf 3441003))) (node (node (node (lf 1630343) (lf 16644137080) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 8634058127770183745620) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 855771895499833376) (lf 6107603027) (lf 6107603027)) (lf 2007251)) (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 1103489670777962516) (lf 132503030849709) (lf 132503030849709)) (lf 122610245066907) (lf 3178761)) (node (node (lf 101165808402568) (lf 105565330604086) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953575583) (lf 630578719991365640) (lf 12953575583) (lf 12953575583)) (lf 7181492323) (lf 3277119)) (node (node (lf 15100813471) (lf 131956697071716) (lf 15100813471) (lf 15100813471)) (node (lf 1035945575865442438) (lf 747674509326467084) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1071986469458690250) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8265096208204882935862) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 738671708118220820) (lf 15772246211) (lf 15772246211)) (lf 69826438324327)) (node (node (lf 9887580933094851559428) (lf 123151745351691) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577771) (lf 8855473106447699329120) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098999269653364884) (lf 999900283352629284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986798679)) (node (node (lf 12013723795) (lf 16643981352) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 134702523744288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701911) (lf 3162391)) (node (node (lf 2214830101) (lf 136352327729216) (lf 2214830101) (lf 2214830101)) (node (lf 869299194036617376) (lf 8781397851398063046664) (lf 869299194036617376) (lf 869299194036617376)) (lf 9003074083391570215076) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 8265096213702441074752) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970471896088716) (lf 828753600967917590) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 131407411994799)) (node (node (lf 385035) (lf 1080981567373705302) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1103489669972656136) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951430) (lf 891813893100847152) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708437688)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1103478676869480486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202833862815) (lf 3326241)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3342687))) (node (node (node (lf 13221601413) (lf 14630871130) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1053962166686400584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 7305649331493499338784) (lf 14966972615) (lf 14966972615)) (lf 16175194349)) (node (node (lf 1695879) (lf 100066027552796) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 134699570298892) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549291054145634376) (lf 891820483728162884) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 140204243140798)) (node (node (lf 12416376981) (lf 9371810775139363586092) (lf 12416376981) (lf 12416376981)) (node (lf 11946770586) (lf 134703463465030) (lf 11946770586) (lf 11946770586)) (lf 6510338081) (lf 3326251)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 7453151215494289850380) (lf 43435608825923) (lf 43435608825923)) (lf 61030076604459) (lf 3162479))) (node (node (node (lf 9740205138888510980100) (lf 963870384875814966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 8855491114249139077204) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 891800692518862880) (lf 14295916739) (lf 14295916739)) (lf 2023603)) (node (node (lf 9731940489) (lf 8265096193911231774748) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1103472078725873686) (lf 132503030833297) (lf 132503030833297)) (lf 999920078253867162) (lf 3293449)) (node (node (lf 85232590831888008332066826) (lf 119858981978166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 666607517010395144) (lf 140200686117023) (lf 140200686117023)) (lf 15369789603) (lf 3178821)) (node (node (lf 106113677893777) (lf 131956831289446) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 101164465651724) (lf 40136939708425) (lf 40136939708425)) (lf 1071985919098699946) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 139653681234026) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 8781650055176219508748) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957)) (node (node (lf 1138699) (lf 1053942375476805643) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8412724221582542372950) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7305658340891777351716) (lf 14698569923) (lf 14698569923)) (lf 2040053)) (node (node (lf 11879587985) (lf 94562832187432) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 134700241387542) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1810651) (lf 3260685)) (node (node (lf 10671579283) (lf 136351656640566) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 7305604282303086018568) (lf 17114325151) (lf 17114325151)) (lf 15772442787) (lf 3211591))) (node (node (node (lf 1597573) (lf 117656804573224) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8486466144289054965814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832722117) (lf 855765298430066708) (lf 14832722117) (lf 14832722117)) (lf 110621361574202983892762670)) (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 1103458883646619656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376054855) (lf 7305703377987562766374) (lf 6376054855) (lf 6376054855)) (lf 16712130775)) (node (node (lf 1220629) (lf 123151745351720) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1103475378200330276) (lf 135802505339063) (lf 135802505339063)) (lf 69825364451359) (lf 3326231)) (node (node (lf 86322065875085) (lf 15033172040) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 792708306576998408) (lf 1597507) (lf 1597507)) (lf 13208400238163494748198) (lf 3178841))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 8634103152771341254720) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 882787995705966614) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017742)) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1103512759717183496) (lf 11879702699) (lf 11879702699)) (node (lf 9076798001593970114710) (lf 8781650074967428808752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1103478677137915946) (lf 136902151184567) (lf 136902151184567)) (lf 140202699612319) (lf 3211559)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (node (lf 11953868501719538221060) (lf 5534689831825006821388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9076870067985174806694) (lf 3457381))) (node (node (node (lf 73735) (lf 15301640203) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 1053968763756265544) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502259728) (lf 7305658338692754096160) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974947)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1103469879568367636) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 8781650087062056714310) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227907)) (node (node (lf 12416458901) (lf 8043735273822407524396) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 134702925742142) (lf 1564735) (lf 1564735)) (lf 123709958095008) (lf 3244337)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 6051225687487578062860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13355938164155175485482) (lf 3342703)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 8043645207327418089526) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 6051252713483388846100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906676909)) (node (node (lf 614411) (lf 954868683179196480) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8486511200076538052698) (lf 3020251173) (lf 3020251173)) (node (lf 5704933397) (lf 828759099465662500) (lf 5704933397) (lf 5704933397)) (lf 8523817079)) (node (node (lf 1812111379) (lf 589864) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 1103473178505953306) (lf 1499315) (lf 1499315)) (lf 15101304989) (lf 3244303)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (lf 195719848542244) (lf 3342663))) (node (node (node (lf 1597575) (lf 11543085063) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 9150593966940080570422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463885) (lf 999880487445594132) (lf 15906463885) (lf 15906463885)) (lf 132507192090799)) (node (node (lf 10537246853) (lf 1117009264881107028) (lf 10537246853) (lf 10537246853)) (node (lf 1062946280693858444) (lf 1103469878763061256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 909828290939273254) (lf 122609976631495) (lf 122609976631495)) (lf 17114783927)) (node (node (lf 14295408787) (lf 1117015860944044072) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 1103489671851704356) (lf 105015642841239) (lf 105015642841239)) (lf 123710025195735) (lf 3277083)) (node (node (lf 121506840682637) (lf 16107044936) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 101164197216264) (lf 13356277955) (lf 13356277955)) (lf 15504007335) (lf 3359067))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1026937269984591944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 6051252716781923729434) (lf 7449731147) (lf 7449731147)) (lf 9372026984762097385646)) (node (node (lf 1433745) (lf 1080992560946429963) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1103469879031496716) (lf 11745452199) (lf 11745452199)) (node (lf 6510272585) (lf 108863999836230) (lf 6510272585) (lf 6510272585)) (lf 1720444884563509310)) (node (node (lf 14429708439) (lf 131952938975276) (lf 14429708439) (lf 14429708439)) (node (lf 12819259563) (lf 134701583564842) (lf 12819259563) (lf 12819259563)) (lf 8265145767599913156766) (lf 3326247)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 6124985642184786214924) (lf 125908377182403) (lf 125908377182403)) (lf 16712081637) (lf 3457383))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8043744303011894837332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078722576) (lf 891813892027105312) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1666396739890462770)) (node (node (lf 5435957261) (lf 128653330300956) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1103478675661520916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 122610379350171) (lf 3350935)) (node (node (lf 87970997764232) (lf 8855473077860397006892) (lf 87970997764232) (lf 87970997764232)) (node (lf 96114251527134608588390430) (lf 134706147213392) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1859683) (lf 3473719)) (node (node (lf 10805829789) (lf 139653010145376) (lf 10805829789) (lf 10805829789)) (node (lf 963883583311200390) (lf 720652911562194956) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411962027) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 981884780365283382) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 6125057704176870785044) (lf 14698537163) (lf 14698537163)) (lf 69826572574827)) (node (node (lf 1663115) (lf 117656804573256) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 8855491117547673960538) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 117112149942421) (lf 882806693040783396) (lf 117112149942421) (lf 117112149942421)) (lf 8523800679)) (node (node (lf 12013707411) (lf 15033172008) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 1103472079396962336) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 3178773)) (node (node (lf 15944730714125) (lf 126456722931776) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 828753600028393480) (lf 106115691389089) (lf 106115691389089)) (lf 15906676933) (lf 3342667))) (node (node (node (lf 1335443) (lf 94562832187403) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1008911876090298432) (lf 94569074278532) (lf 94569074278532)) (node (lf 120959836651660) (lf 720658409120333846) (lf 120959836651660) (lf 120959836651660)) (lf 140203907735727)) (node (node (lf 139275) (lf 1008923973335646294) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1103478674856214536) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 891803991053746214) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 14295408773) (lf 1144042956669141032) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 1103503965503078436) (lf 135801968320663) (lf 135801968320663)) (lf 140202833862871) (lf 3211553)) (node (node (lf 990879889489035404) (lf 119860995244116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 882780299124572168) (lf 13624729795) (lf 13624729795)) (lf 16577781959) (lf 3490139))) (node (node (node (lf 13221568645) (lf 14362001419) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1026938369496236104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1071957876719599642) (lf 13893198023) (lf 13893198023)) (lf 202317723713616)) (node (node (lf 1695883) (lf 6715389547731715719196) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 134702523580428) (lf 16040452263) (lf 16040452263)) (node (lf 8120967253) (lf 7305793463174249873470) (lf 8120967253) (lf 8120967253)) (lf 140203773386943)) (node (node (lf 7896026205551422750854) (lf 864785691287486508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752142506) (lf 1103492971191943216) (lf 12752142506) (lf 12752142506)) (lf 9371950412022486253726) (lf 3195179)) (node (node (lf 10671579287) (lf 123159932829786) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7010429357724455305228) (lf 125908377182341) (lf 125908377182341)) (lf 16644964582) (lf 3457387))) (node (node (node (lf 1122313) (lf 17046683659) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 8412724220483030745172) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 7305793446681575456800) (lf 6107619411) (lf 6107619411)) (lf 2007219)) (node (node (lf 3288604689) (lf 8043600157037493141532) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 134700107169812) (lf 132504104607919) (lf 132504104607919)) (lf 122610245001371) (lf 3211529)) (node (node (lf 101165808386184) (lf 12214403126) (lf 101165808386184) (lf 101165808386184)) (node (lf 17114341567) (lf 8781280757807751200776) (lf 17114341567) (lf 17114341567)) (lf 15504023779) (lf 3309887)) (node (node (lf 10805813393) (lf 136354743648356) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 828759097855049740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458690218) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 1105960) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 9150539923744552026166) (lf 12013854883) (lf 12013854883)) (node (lf 15772377291) (lf 828753600833699860) (lf 15772377291) (lf 15772377291)) (lf 61030076833839)) (node (node (lf 9887652990688889487364) (lf 123154631229512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 9371981940512506298464) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 7305766427282834440228) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986798647)) (node (node (lf 14161207443) (lf 17046683688) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1103486373048336416) (lf 101717107957927) (lf 101717107957927)) (lf 53332690001951) (lf 3211543)) (node (node (lf 1946329101) (lf 139650862661696) (lf 1946329101) (lf 1946329101)) (node (lf 106115624272048) (lf 828755799051681800) (lf 106115624272048) (lf 106115624272048)) (lf 1892455) (lf 3260753))) (node (node (node (lf 1089541) (lf 1053936879865249836) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8043744292016778559552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137633420) (lf 747680006884605974) (lf 129757137633420) (lf 129757137633420)) (lf 140203773485263)) (node (node (lf 385031) (lf 1117010364392734806) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 1103490769484300296) (lf 7449468971) (lf 7449468971)) (node (lf 999917328870719638) (lf 909828291610361904) (lf 999917328870719638) (lf 999917328870719638)) (lf 2007277)) (node (node (lf 10256632915856606773254) (lf 11543314476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 134702523793446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122610245099727) (lf 3195173)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8781541966586139164680) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 11074183301) (lf 15033171975) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 1144034160575987784) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 7453223284083444187168) (lf 16040714439) (lf 16040714439)) (lf 132507192107185)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 1103503963892465676) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248956272712) (lf 999906875724660804) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 140203706269886)) (node (node (lf 10805764233) (lf 954857684640268332) (lf 10805764233) (lf 10805764233)) (node (lf 104465551409306) (lf 134703731900490) (lf 104465551409306) (lf 104465551409306)) (lf 53332689952801) (lf 3391789)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 666609716033650700) (lf 56630151028807) (lf 56630151028807)) (lf 1630363545429098570) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 963870381587218443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 9371999948313946046548) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 8191246169420499304480) (lf 14295916691) (lf 14295916691)) (lf 1859795)) (node (node (lf 10805715085) (lf 9150539909450900865052) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 1103473178237517846) (lf 132504104607889) (lf 132504104607889)) (lf 999920078253801626) (lf 3326217)) (node (node (lf 10404368998033136959498) (lf 123157516910646) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292335) (lf 8781316786604770230280) (lf 12819292335) (lf 12819292335)) (lf 15772475619) (lf 3195205)) (node (node (lf 123705863938193) (lf 136354877866086) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416071) (lf 855760900383555596) (lf 5436416071) (lf 5436416071)) (lf 16175177963) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 136355548954736) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899512329) (lf 675621313334919188) (lf 4899512329) (lf 4899512329)) (lf 1974509)) (node (node (lf 106507) (lf 1080963975187660854) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 8634085150467459645526) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 747687703466000420) (lf 14698569875) (lf 14698569875)) (lf 2007269)) (node (node (lf 792721505079361672) (lf 1144008871808172072) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080969475564880016) (lf 1103512760656707606) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 14832853149) (lf 3326221)) (node (node (lf 14698143899) (lf 139650191573046) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833775) (lf 693629114774667272) (lf 140200551833775) (lf 140200551833775)) (lf 8634112179769926238370) (lf 3227975))) (node (node (node (lf 1138823) (lf 126452897726504) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8634040096878999814198) (lf 1351717) (lf 1351717)) (node (lf 15906463941) (lf 882786896194338836) (lf 15906463941) (lf 15906463941)) (lf 132507192090855)) (node (node (lf 10537279629) (lf 1008922873824018516) (lf 10537279629) (lf 10537279629)) (node (lf 1062946280693907620) (lf 1103463281693196296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376054807) (lf 855785095410728998) (lf 6376054807) (lf 6376054807)) (lf 16712130743)) (node (node (lf 1243008891726479364) (lf 136347495497768) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1103478676735262756) (lf 101717107859607) (lf 101717107859607)) (lf 105784551419033653416149022) (lf 3162395)) (node (node (lf 121506572230805) (lf 15301640264) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 882806691161735176) (lf 4765294659) (lf 4765294659)) (lf 13208400242012120989734) (lf 3227993))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 8855464081656258527296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 891795194960723990) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017710)) (node (node (lf 1187979) (lf 1053967664244621323) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (node (lf 6510272597) (lf 104465953325118) (lf 6510272597) (lf 6510272597)) (lf 69826438225983)) (node (node (lf 10671546515) (lf 125355869110316) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 134702523826218) (lf 16711622839) (lf 16711622839)) (lf 140202699579599) (lf 3227943)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (node (lf 11953940559313576148996) (lf 5682263784414951669772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175128805) (lf 3359079))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 1144040757645852744) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396716465226540187664) (lf 747685504442744864) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 974931)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 1103472078591655956) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224209946) (lf 999910174259544138) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260675)) (node (node (lf 12416360585) (lf 8043744281021662281772) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956087) (lf 1103490773510832196) (lf 69823350956087) (lf 69823350956087)) (lf 123709958095008) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 128657893703776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 693631313797922828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407546245347) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8265006136212335362102) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 720657309608706068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941677)) (node (node (lf 1155211) (lf 963875882433953856) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 8634085152666482901082) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704818709) (lf 7305703376888051138596) (lf 5704818709) (lf 5704818709)) (lf 8121147495)) (node (node (lf 1812127763) (lf 14227767336) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1103475377529241626) (lf 12282388643) (lf 12282388643)) (lf 1810645) (lf 3260687)) (node (node (lf 18143888236565) (lf 119859653066816) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 828752500516749320) (lf 4362592305) (lf 4362592305)) (lf 195719848296484) (lf 3162443))) (node (node (node (lf 1204363) (lf 11543830572) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 9371981917422762115126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832672909) (lf 1071938082557263892) (lf 14832672909) (lf 14832672909)) (lf 140203907735783)) (node (node (lf 11610988677) (lf 1144030862041055243) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 1103472077786349576) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 101166210482214) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975)) (node (node (lf 117108525670547) (lf 1053968763756265512) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 1103490771363348516) (lf 100617327796375) (lf 100617327796375)) (lf 123710025195727) (lf 3293467)) (node (node (lf 990879889489084564) (lf 16643981384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 1071957875511640072) (lf 13624713411) (lf 13624713411)) (lf 16577847527) (lf 3391835))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 1053958868151468104) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 7305649328194964455450) (lf 6375989319) (lf 6375989319)) (lf 9372022478413690945710)) (node (node (lf 1695889) (lf 10469310492) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1103472078054785036) (lf 12819226795) (lf 12819226795)) (node (lf 8120967255) (lf 999907981276201030) (lf 8120967255) (lf 8120967255)) (lf 1720444884026638398)) (node (node (lf 14429905047) (lf 136350985551916) (lf 14429905047) (lf 14429905047)) (node (lf 12819259547) (lf 1103512761998884906) (lf 12819259547) (lf 12819259547)) (lf 9371954918371161194654) (lf 3408169)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (node (lf 15369674949) (lf 6272559594774731063308) (lf 15369674949) (lf 15369674949)) (lf 136355549855972) (lf 3359083))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616842) (lf 8412679184486756958292) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1728595) (lf 101165807829024) (lf 1728595) (lf 1728595)) (lf 2023669)) (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 134702523645972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 121510733373595) (lf 3482023)) (node (node (lf 101165808402580) (lf 8855491092258906521644) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953575607) (lf 5460866824533992112136) (lf 12953575607) (lf 12953575607)) (lf 6913040483) (lf 3162431)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 6493992581253686394892) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411765419) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1008906378532159542) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 6493992585651732906004) (lf 15772278987) (lf 15772278987)) (lf 69826572574823)) (node (node (lf 1155085) (lf 123151745351687) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9371972933313251541088) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 891813892295540772) (lf 121510330671253) (lf 121510330671253)) (lf 8523800663)) (node (node (lf 14161191059) (lf 15301640232) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1103473178908606496) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3195157)) (node (node (lf 1946378261) (lf 128655746220096) (lf 1946378261) (lf 1946378261)) (node (lf 106115691323553) (lf 7305658325498614562824) (lf 106115691323553) (lf 106115691323553)) (lf 15906676901) (lf 3178833))) (node (node (node (lf 1597587) (lf 963864884028997643) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 7896161332227578953792) (lf 125355869642914) (lf 125355869642914)) (node (lf 129755929673868) (lf 6493992586751244533782) (lf 129755929673868) (lf 129755929673868)) (lf 140203773485287)) (node (node (lf 253969) (lf 1026938369496236043) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 134702523547656) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 828759099868315690) (lf 135804653068439) (lf 135804653068439)) (lf 25233924214)) (node (node (lf 117108525670533) (lf 1144046255204073512) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1103512761596231716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123710025162911) (lf 3244321)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 7453376393276635529224) (lf 14161600707) (lf 14161600707)) (lf 16577781927) (lf 3277151))) (node (node (node (lf 10000375941) (lf 14362435670) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1144031961552699464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 8781650062872800903194) (lf 14966972619) (lf 14966972619)) (lf 202317723713584)) (node (node (lf 1302663) (lf 8264916049926136627228) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1103489670241091596) (lf 16040583343) (lf 16040583343)) (node (lf 8120868937) (lf 882809985938522174) (lf 8120868937) (lf 8120868937)) (lf 140204243271902)) (node (node (lf 10805764245) (lf 7822284272944942678060) (lf 10805764245) (lf 10805764245)) (node (lf 12752142490) (lf 134702926594110) (lf 12752142490) (lf 12752142490)) (lf 1843297) (lf 3244331)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 7231790286609372577804) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16644964580) (lf 3506539))) (node (node (node (lf 40134926016521) (lf 100064618414134) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234467) (lf 8634085149367948017748) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 882793493264105504) (lf 14430150867) (lf 14430150867)) (lf 2023651)) (node (node (lf 5436088337) (lf 864776895194464284) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1103512760522489876) (lf 106114751766673) (lf 106114751766673)) (lf 120410684874907) (lf 3227913)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 6051198663690790535176) (lf 140200686117047) (lf 140200686117047)) (lf 15772459235) (lf 3350935)) (node (node (lf 12953329821) (lf 139653278580836) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 792710505600253964) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 327691) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 9371900852629469298742) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 747678907372978196) (lf 129207314800843) (lf 129207314800843)) (lf 110621361578709332567834670)) (node (node (lf 9887652997286160605194) (lf 126452897726536) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390243469) (lf 8855491120846208843872) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 999889283538616356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 12013756563) (lf 981890277923356712) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1103489671583268896) (lf 101717107957911) (lf 101717107957911)) (lf 69825498701903) (lf 3227927)) (node (node (lf 88521223397525) (lf 14227767368) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 7305676339897124077576) (lf 106115624272032) (lf 106115624272032)) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 8265105220901695832128) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 792716003158392854) (lf 1695823) (lf 1695823)) (lf 140203773485231)) (node (node (lf 385055) (lf 1053962166686400523) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1103492968507588616) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951382) (lf 101166881570864) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2007261)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 1103490771497566246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140202699612375) (lf 3227941)) (node (node (lf 6375612447) (lf 131955623329876) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 999873890375827464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941383) (lf 3375461))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1035951066443415624) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 738678305187987488) (lf 16040845519) (lf 16040845519)) (lf 16175194289)) (node (node (lf 1695903) (lf 10469572636) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 1103512759985618956) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 8781650085962545086532) (lf 1794139) (lf 1794139)) (lf 1148553160883421374)) (node (node (lf 12416458903) (lf 963864884029227052) (lf 12416458903) (lf 12416458903)) (node (lf 532525) (lf 16443179088) (lf 532525) (lf 532525)) (lf 6510223393) (lf 3522861)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 8191020978444014092300) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538) (lf 3260783))) (node (node (node (lf 9740205152082650513412) (lf 981884780365135883) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 8412697199984778100822) (lf 15772016811) (lf 15772016811)) (node (lf 14698602707) (lf 8781650066171335786528) (lf 14698602707) (lf 14698602707)) (lf 1859763)) (node (node (lf 11879456909) (lf 8855446047466539712540) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1103475377260806166) (lf 864788446912544912) (lf 864788446912544912)) (lf 990912328639266970) (lf 3178765)) (node (node (lf 10671595675) (lf 125356540198966) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 7305586267904576503816) (lf 12819292319) (lf 12819292319)) (lf 15504007363) (lf 3227973)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 882782498147827724) (lf 44535120453641) (lf 44535120453641)) (lf 15906726117) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 139654083887216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436416009) (lf 6051225691885624573972) (lf 5436416009) (lf 5436416009)) (lf 16175177901)) (node (node (lf 221195) (lf 1144014369366392843) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 9371972927815693402198) (lf 3288703019) (lf 3288703019)) (node (lf 8043744303020015894674) (lf 6494019616045590200356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007253)) (node (node (lf 1204243) (lf 12214255656) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 1103469879971020826) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15101305045) (lf 3162383)) (node (node (lf 14698111123) (lf 12885491776) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 7305631303900850290696) (lf 140200551833759) (lf 140200551833759)) (lf 1876069) (lf 3260743))) (node (node (node (lf 1204359) (lf 126453166161960) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 9371909859828724056118) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713357) (lf 891794095449096212) (lf 13624713357) (lf 13624713357)) (lf 140203907735787)) (node (node (lf 11611021453) (lf 1035944471588290644) (lf 11611021453) (lf 11611021453)) (node (lf 1062946280693907596) (lf 1103464381204840456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839052823) (lf 882806693175001126) (lf 5839052823) (lf 5839052823)) (lf 17114783975)) (node (node (lf 10182981046450943836164) (lf 1117009263874179112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 134702523777060) (lf 135802102669479) (lf 135802102669479)) (lf 105785658228184424395685918) (lf 3195163)) (node (node (lf 121506572230797) (lf 15435874376) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 891813890416492552) (lf 5033730115) (lf 5033730115)) (lf 16040911075) (lf 3277145))) (node (node (node (lf 2483134469) (lf 1105992) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 9372026958916594040896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 999881586957221910) (lf 5302214727) (lf 5302214727)) (lf 8855513644349823500462)) (node (node (lf 1187975) (lf 1144039658134208523) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1103464381473275916) (lf 12819243183) (lf 12819243183)) (node (lf 5839167561) (lf 891820490707484740) (lf 5839167561) (lf 5839167561)) (lf 1720444884563640414)) (node (node (lf 12282159251) (lf 126455380754476) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1103490771766001706) (lf 16711688377) (lf 16711688377)) (lf 140202699579551) (lf 3260711)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 5903624713299868942348) (lf 14295802051) (lf 14295802051)) (lf 16711999717) (lf 3408231))) (node (node (node (lf 319495) (lf 15704342539) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1080992560946430024) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 7305703374689027883040) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091)) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 62125695639569) (lf 1103473178103300116) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558295504352788506) (lf 1071978764487606352) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3285391)) (node (node (lf 12416458889) (lf 8412724198492798189612) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 134703328395332) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101313184) (lf 3359031)) (node (node (lf 10625756950164884652048) (lf 131956428636256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127008023044291) (lf 6051252709085342334988) (lf 127008023044291) (lf 127008023044291)) (lf 130307900137643) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8412580088802280210486) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8191075026037589147668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999)) (node (node (lf 1269899) (lf 1026926274868150279) (lf 1269899) (lf 1269899)) (node (lf 3288703013) (lf 9371972930014716657754) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 7453277329477995986980) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147479)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 134702523695130) (lf 12282388627) (lf 12282388627)) (lf 14832803997) (lf 3293455)) (node (node (lf 18143888236557) (lf 123158187999296) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 7305649318299359805448) (lf 35738356162593) (lf 35738356162593)) (lf 15369789637) (lf 3195211))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 954868679756546112) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906414733) (lf 8781650059574266019860) (lf 15906414733) (lf 15906414733)) (lf 132507192058031)) (node (node (lf 11611119757) (lf 981902375571374166) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 1103473177297993736) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 999900283486847014) (lf 118211661586583) (lf 118211661586583)) (lf 16577781943)) (node (node (lf 10537312389) (lf 1080990361923141672) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 1103492970386636836) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862875) (lf 3326235)) (node (node (lf 990879889489084556) (lf 17046683720) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 7305766411889671651336) (lf 14161584323) (lf 14161584323)) (lf 16040911047) (lf 3440987))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 981902372551442504) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 828753601236353050) (lf 7449731143) (lf 7449731143)) (lf 1974385)) (node (node (lf 1302667) (lf 1035913683047612444) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1103473177566429196) (lf 16040452267) (lf 16040452267)) (node (lf 8120885321) (lf 122058139484240) (lf 8120885321) (lf 8120885321)) (lf 140204310388927)) (node (node (lf 100615985488019) (lf 139649520484396) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819194011) (lf 1103489672657010736) (lf 12819194011) (lf 12819194011)) (lf 9371954918371161129118) (lf 3457321)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 6493920523659648335884) (lf 14295801989) (lf 14295801989)) (lf 16108011748) (lf 3391851))) (node (node (node (lf 1368199) (lf 16643981323) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 8855401042256591503444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167571) (lf 1071957877122252832) (lf 5839167571) (lf 5839167571)) (lf 2007267)) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1103486372243030036) (lf 106114751783085) (lf 106114751783085)) (lf 122610245066955) (lf 3383707)) (node (node (lf 101165137297544) (lf 9372026947921477763116) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575599) (lf 7305541231908302716936) (lf 12953575599) (lf 12953575599)) (lf 7181475939) (lf 3244351)) (node (node (lf 12953329823) (lf 128658162139236) (lf 12953329823) (lf 12953329823)) (node (lf 1035945575395639430) (lf 828753600296828940) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 129207851638955) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1116992771199664182) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 7305649324896429572116) (lf 14698504387) (lf 14698504387)) (lf 69826572574799)) (node (node (lf 80999653353768227677749252) (lf 123154362794056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8634112177562782056544) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364932) (lf 101166076264484) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523800631)) (node (node (lf 10403111059) (lf 16107044904) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1103475377931894816) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 3227925)) (node (node (lf 18143888187405) (lf 131954281152576) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 747672310303211528) (lf 106115288670369) (lf 106115288670369)) (lf 15369543845) (lf 3211601))) (node (node (node (lf 1597603) (lf 1008900880973791243) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 8043735284817523802176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137682572) (lf 7305649325995941199894) (lf 129757137682572) (lf 129757137682572)) (lf 131407411994831)) (node (node (lf 385041) (lf 1035945571099918422) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1103486371437723656) (lf 3154468903) (lf 3154468903)) (node (lf 135804116066455) (lf 882806693846089776) (lf 135804116066455) (lf 135804116066455)) (lf 16712130745)) (node (node (lf 954848892909928580) (lf 100067101294636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1103475378334548006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202833862863) (lf 3277089)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 891787498379329544) (lf 15235342531) (lf 15235342531)) (lf 15503777959) (lf 3318163))) (node (node (node (lf 11074117765) (lf 14630469643) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1008926169741606984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 6493992592248802672672) (lf 16040714443) (lf 16040714443)) (lf 1657386792661942320)) (node (node (lf 1433735) (lf 8486276978811053899804) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1103490769752735756) (lf 1450033) (lf 1450033)) (node (lf 8120967241) (lf 891817185193279550) (lf 8120967241) (lf 8120967241)) (lf 140204243271870)) (node (node (lf 10134659209) (lf 8633941012189639344172) (lf 10134659209) (lf 10134659209)) (node (lf 12752076954) (lf 134703329247300) (lf 12752076954) (lf 12752076954)) (lf 6510338129) (lf 3309867)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3539307))) (node (node (node (lf 9740061023700435124228) (lf 954863185621057590) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 8634112170965712289876) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 8191237162221244547104) (lf 14698586323) (lf 14698586323)) (lf 2023635)) (node (node (lf 5436219409) (lf 8855301932278463594524) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 1103469879702585366) (lf 132504104607917) (lf 132504104607917)) (lf 999920078253867210) (lf 3260681)) (node (node (lf 10404098780955983101962) (lf 117659958689846) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 7305577260705321746440) (lf 140200686117039) (lf 140200686117039)) (lf 15369789635) (lf 3547567)) (node (node (lf 15100813469) (lf 128658296356966) (lf 15100813469) (lf 15100813469)) (node (lf 4899528773) (lf 8781442889593360089100) (lf 4899528773) (lf 4899528773)) (lf 1062978719843958954) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 100059182333963) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8043744286519220420662) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 792714903646765076) (lf 129207314768067) (lf 129207314768067)) (lf 110620845065368920025317422)) (node (node (lf 95117487743109) (lf 128652189450312) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 9371999954911015813216) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653250196) (lf 828755801064947750) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114800375)) (node (node (lf 14161240211) (lf 1008911876090232872) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 134700912476192) (lf 105015777091751) (lf 105015777091751)) (lf 69825498701855) (lf 3277079)) (node (node (lf 88521223397517) (lf 14362001480) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 828759097586614280) (lf 106115624206496) (lf 106115624206496)) (lf 13208400242012121219142) (lf 3342673))) (node (node (node (lf 1409359877) (lf 1144008871808172043) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8412697187890150195264) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 101165136740374) (lf 5436465227) (lf 5436465227)) (lf 140203773452495)) (node (node (lf 647199) (lf 1026943867054456843) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 134699301863432) (lf 7449468967) (lf 7449468967)) (node (lf 1108003719927611542) (lf 1071957878195994672) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1941725)) (node (node (lf 10256777044238822162438) (lf 117659287601196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 134701315129382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245099679) (lf 3309861)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1071931485487497224) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1053965465221333064) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998051014) (lf 8191093047033168429088) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16175177905)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 1103464382010146836) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 999907975236288582) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 12416376969) (lf 1144008871808401452) (lf 12416376969) (lf 12416376969)) (node (lf 532509) (lf 134705074077790) (lf 532509) (lf 532509)) (lf 123710025212065) (lf 3178801)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 8781316788803793485836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545428901930) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 981884783653765174) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15771984035) (lf 8486484176279750525014) (lf 15771984035) (lf 15771984035)) (node (lf 14430134467) (lf 6494001601647080685604) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 134702523662358) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101305051) (lf 3195149)) (node (node (lf 10537361555) (lf 128655075131446) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 675614716265152520) (lf 17114325175) (lf 17114325175)) (lf 15504007331) (lf 3342661)) (node (node (lf 12953329809) (lf 131957099724906) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 891789697402585100) (lf 4899528713) (lf 4899528713)) (lf 1941739) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6340bb4e178aba101c70b4e478b0200e26e1c0ef1b85391630486c09c8718342184ddf8382019c18b8dde87e701c41f94e4183a2154a71fc54f0aa238f623e84fc9c7718041534e398c4e1b6a3b9c7b70ee538de28c89648f271dd43c947258ffe1c9271ac109027538ce32e83009c5301bc7144e31839a0382717c21104711d4e3a9826e9c030b3c326470d88b2170a061c70d018537f600c8dfd012d02060148021010137f670087009b4f369c04d471d859237aa385c0630186018c38587f30e3a37f409d4e2d8ca21192715c38f03c938a62d882529c4f184449a4e2581123712711c7810de11bae031808b0dd6382a710c66b0f8d387e6ec81e89b0f0adc6c3478f90021e3a70ec091058603826d4c2f901c1341e0318d068f0b030c6d4813c8e0f030c383870b0ffe1fcc37887851a0f01e400483de8843024c21049319a0e11a2497c92f1262186449a4e1b80de0b140704e198806118a70bc07f1b8e07a270ac1c1010e3852701c0631c0523d61c788f48e930c5c3a44e15821a0c5c6e24e13819a0c12703ce070841384601e809a9c1f1bd43aa4e0b887e018c1d48e0a9c1b018c705c3fd07c1381670280c29c131e542324e0780560382702c70b0dea01ea701c00900f11c4638880c29c031fcc3714dff80c604f26fec31504a1379e2ad8de69bf71bd43cc4df98e0e030a3f7c5c5046908f611e82468cd7200c3f7866a9bef018c12e804100ed37d637a87629b43368403f4df38ab611a26c8c1b50192036c362862106d6193c1c583048e93018c6d887b70e92091400980071b2136c603186f90e4236c23b8c7df0ee1365e0618d9703d137c614182fc9bdf36ac39447578f6e1d5a3bec7f30ef937b610982a68f171dd43c54deb8cba0c126d3cda7018537a610982328e131c240614d05818634142314de7818611a4682cd050e0d379607e82fc8e5708443954d9b80b6366a6f1c06301ca025c03c8de18dea1c026efc10d02753776239851509c5376e28a8a948fd701bc3f54269811209a26eccdab0e69375e3cf87750e09375607e829d05f936fe04680fd053a36fa6e9c1f503591ba6374879e9ba30b14128474f8fda1d3a6c0c0c31b0201e23f5c2c50fd5373e40487ad90061eb23fcc7fb0ff11c3e38780c29b9b1a5428c86ca900b201c4028d6a9b9711742a7496b81f225aa6cdc21104651d4e0618d9b0ea51d463ff87509b93083c2ce824a8e8b1fcc3a24dc78e6a1bd63f986f49b87019c12f8dc29b8b01940618da90285370e01f80768dff200437f4d839b060baa6e0cced0f7936fe02b80b09b7b20043a94db380ce36ca6d3c7070ffe1bf24b5c08d009a02c23a0c61312d51bae3c586e981861bac38846e18e821d2437086e90de21e246d34dbb8e16030a6d3cda700f536e61d280c307c21c2c6dbc7f30f0936d63a487b70f1136ce10782469b6301dc002813a9b5f01446854dad9b52030a373c6e7018536ae3f9871c9b531c743f9870a8dcf1b9c38647658dd21d926d3c00907c11c663ff87189b4b019402080ed1b4701dc6d0c0c31b033604378472b85a201bc18f82508e3f1f7c39546e78dce1c7c09d4d8d9b1a1d026cfc1bf027536763ff87408e4f200439347818ffe1e026cdc8010e11366639881e69b2f36043984d9581920bf26c9c71f0fbe1d1a6c8c13b00ee363e38c8d8d8ffe1bc238ac8010e29347e0498d1e9b171ba43a44d8990121f3e40187ce847b1d2406186e90e1d08d611a80210479361e10782449b0b0ba46c1c0c30ebe36063ff87069aff01bc16887eb84220942376c6ed0fd535f60118037046533be3458cee9af71a2c35a46ef900a1bbc3fa86b49af318b436b4d778d620d040a6830d067135d634386b89ae7086c10e86809a8b14446a24d71829a0cea6b7c0a5087535b6091816a9ad71a2c3654d698d4a1a0c1a186b89acf0b9432a4d659a4600e26b1c6970d951d9e40387669ac304c40d64d5f88e6138a6aec68708ea143c09884989ab7140c3604ce18c2a0f7467047f18fe219aa3d0c7fb0f41356634f86d68f57201c3d54d578f56201c3fa4d5582060bf26a9c35506ae0c441404d51873e353e17d82f301c1353632c86c09a9700cc01a85849a93144405281fb035d351e11082cf050135160fc80a5035d350e3378cfc9a830b2c1404d3f8a1a18241e684309a7b1b1c3298805100e1f9269dc69706ca0c6269cc21504260d6269bc35506b2024410982cd050134d61b983549a6712cc25581209a63024c22983b3084134be22c81db0966152a3b6c7ff0ed934b603883ed0d5a0faa695c7871a531f7c38f4d2787da34962d485b30d01034e06980d90071348e10a82170d013486038845307d5347e22a84209a3b11740704d1b8a1210da68cc6750cf612f268bc1d10a953456284843a9a2718343604d118d061a7c35c4d0f81b6081a686c06b02020202685c06b0101342608183970609341e3c08d058ffe1e52260c2c90c9512ee26086770975153603883ab07d915262a680dd0a91340e3068cfe9a0312b40b64cff8ce233f628886c099f71ad42c58cf98fee1efe40187be99ef19c467ac60d19e714243604cf18d16170c3078cef8d6a1b243fa8ced900e2012675c11f031133a623c847b0071096610c82cb04b128f628a847309c128ce51e84cd099e28ca51eca3109ae28f2131c24304c5) (ReplayFast.packedGroup 6 0x1f3430985db0cc61b1a17fc30701960bfa7c3c36d06160d4a7c2c511015e06ca7c1c4611a793e062b6858a9eff16847bec7b90f793dee28585629ef3141c3604f778a0e125a7bac47d09f13dce30986c89ee3142c7334f6f859a0e227b6c477092d3dae2fd86c09ed30d1c35c4f6787660fb27b2c60b0d813d8e3418d129ec316247afc7c10fa13d7630086c09eb7140423b84989eb311dc24e4f578d0a1b027aac6b109853d4e35883389ea31f342f04f4f88ea12627a6c3cd0b313d2e358814d06713d2613c83589e8f184c2ef4f458aea17c27a1c6730d813d06281841b09ed3cfe358814d0979139628b84e49c8b140c3428e449e7b141479dc18109f13ce62bc857700713cde23b84f69e6b19d42cc4f33811602242ef4da985e236a2798c6d51e5f19b43604f2d8c6618c40f6856483f718cc07041ed83f607b40704f2b82621262794c52f0ac13c9e17b839e9e4b09e42f94f2384f20d4a790c2f70cc13c7e10982809e3b022c0448f149e371fe43e84f198da20d5278bc3730dad3c562b785e089cf11c42734f1380ce1e246db8d8b1b76003c1234f118116112c3dd4f0f811a03ec0704f0d803e08ca785c50309f93c261d583ea9c4338842d04f0788420eb468a4f0580b608e2781c40700f13c0637f87829dff0f84711807a9dfb011403280e71df21fb477dc7190df93be60cb80969def0acc1c783669deb1a1411c4ef38af617c2778c77306cd3bbe07480491a4d3bb628581b29dd7010c1fc83e11dd3388c03c4ee7811e14dc29780e1004e0622772c60d08713b8e2788cea9dc303340658e5f0af6192276fc6a90dad3b7674f83009db7040476cc0531a153b5e0e2831702753b5623e84ff0a5613da769c3ab096639da768c0eb0092026a740c5fd1d013b3e378807a9c8f160c72345bd806a044c08a83f30b7316e42de86809d9b1b0c2a94ecb8a1a3b2634386c09d8f02340d84ec58a1e1b02761c5330ac13b061db83b50d011d4e04482b90ea53afe6c682469bbf0c5c6ef8d9304893af631886d49d770b1c081839505f93ae628a81e69d6f082c6fb8d8d04893ad622c83f29d67110c3dd4eb180da07640704eaf8d5214cc36c4ead807a100c03c8eab9bc20262754c6fb0f3e11a2753c5ff0bed366638c8d989d4b17ec751c6270be938ce1648e329c6301b47184ea1853e1b0274fc6050d813a761c48e9b86160d6274cc37101c13a5e3028cfc9d2b077468e4e938af617da748c55d08c53a3e1d283de9d1b18a40704e8b8c020aa2744c10f02a53a1e2cd83ec9d0b079c04c86ff0e653a0e1d883d49ceb117473a4d1d85aa3472740c5750bed39fe38b87009cfb1c540934e7b8bf617da73ccdfb08c539de22c83ea9ceb1b4c72f4e738c9e173a738c50d093139be2ae81e69cdb04f46c9824a803304f469480189cd31eec38886f10f1639a2735c40700fd39a603d800907bd399e34186c09bb3156425281e71bb204f2732c13d0e321c4a731c04d01f2342a730c4a9028538263dd8e089cbf0b543254e5d891a049a72dc18b026d39661d583f285430a84360423b9a4608ea72bc6f500f5395622d854c9bc703bc2038de29ca70e941f04e518d521b52727c601054938d63ca84629c3317fc3604e178da60b541c44e158b2e0f52708c6f500fd38361d583d4835706ac3604dff8a12081a1d8c3b1075e1a026fcc1c30f7537ce03b8d8f1b3d378e3288dc9888a11926dac6a90a661b5219ec50f035d0cd619a86790679369e6da83e08e1701bc3854d9188a236426d2c0631c2d349e0428da6847b019c11e480780e2349a375c4470dd51b8603486e0900706e46d2480181e238623ffc4431be51fee15e8e148fe701a46e447f1810a378a3f6c1b91c691f8e0dc8dfe8fc3110470647df810a38423ecc05b046501ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e82ef021c0bb424580ce091204dc085013509ae044826a82f3021c0bc417b810e05ea1f0c06907c1025e0428096881b022c20643df80d20f7a1f2c06907c90f8e03483e28497019c125424780ce091a124c0670491050e0328142827b019409e413f80ca04fa0a0c065028104ee032813a8817022c2054099810a026204ec085013909be044826e881f022c207426d811209b23e9c7fb0fe11f263fd87c88ed31fec3b447c18ff61f023adc8030eb51b8e3f986e28f4b1fcc3d2473d8fe61cf238bc7f30e2d1eee3ff8df88dbf1ffc36f478d8ffe1f623bbc7ff0f191d763bb875c8f671eec3d947cd8fda1f4a3e5c7ed0f951f0e3f687c28f8b201c3e647b9900e1f123bac7750fc51ede3ba87b88f531dd43d4479f8eea1e7a3bfc7750efd1ed63db87e08e7f1edc39f47a78fbe1ed23bdc7df0f4d1cde3ef87368e7720043bd46e590021cea00cc6e500311b8e37180188dbf1b7c00c4e4d83820ae41b34d8780ce361a6cfc10d00ca367a724c1b71c9137460378dd09aeb1a8c6ba4d478122351a6a0c0911a810946037825084ab01bc12a425380de094a12bc06f04ad0a06048828089331a1c24c43ed80e20fb20a9c06d02a502c604680b08b331a142cc449f8d0e127a24dc6870935125e3438496893b1a1c24e46b98d061ae2675c08f19d50626047818887df01c41f743f180e20fc21f5c07107d534861d98d209c970144686425980de0962724c0870216)) (q (ReplayFast.packedGroup 6 0x420a84bd09710ee230c26a88a49967425c42e489180e201bc4488cb296ef42ac038806b16ee101c61350ab87fe01ac1fd8b78a153077c0b550a78f0e36dc6948dbb001a04f284bc555212d429633d8675097d428e2ea85d30ae61662850c0d7018e197c2ea860b0601427e15e8748a12f21dc26b886ca12b14347a74e158056006c70a4fe58b2e4252620c19718813c0621686c09dff1a2c3634eeb883617c273fc60d015e10ea666c4770a95328e1d4840a992306fc7f24c838a021b02620c0991cfe049a5c0c017000e3bfa464c04300f20f1439d86f2917315b42c448799172172443c48c19e02026245bc02b0036164c1ea4877903601c4037806d10ee35a48068347214232bc35c8ccd18821a84253887890ef21dc453c6a511030d1435c4877914e21dc34180d7018e01c4035802b003600a44408239108e0fec203840117622e3c1ea825b0a1a2e8418288858cbe1b02440c5c70b96425c4408461110a090c46448a790ee2244423489d874a3baa44bcc8304c2328a448c07100de01ac1fd8407172921de038806f00d622dc44e8b81214a0d1440d887510ee2e5c65983ff112e2304448489780e201bc036806b172e30ec8518cb29127225c26284d11125225e44b84c7116521de42384d110b9208626584d110462304410487590ea21dc64888810996134443c88c1114d32462e485c7192121de2cd82431102132c2688879118221da43ad09710ea324600d80290472035c0638305213e097412f8c90a12f171c84b509f818e035c182806b003600a411c8b9100d6337e12d8ba2988f143468948c180e201b423a84be9103220412188c09703036406a86a3213d20962ce825b1049227666f8c47170121d643a85c9113942961a388b6970301c4036806b1702129c5dc4cdf80da01c425d8850916f428445b4c4780da01c425d8c4719be428e1ff84a7112522de0368071097601bc6668c41195e129c35c86a10d4a21e645b88790486208a850c0d901aa1ae47fb909f8d3e154284ec29505f9426e1b9839ea133097c12e8c8aa12f21d444ec2431139425600d9093805208e2848c5cb0471423e3068d5aa11b1bdc3c383fd1a0d3bde0dd8ef6a1171ac47605089856208f2843c6e1048d421633d867f0445420e1858354a1030e941fb83dea0ff082c83ec2bf048d41ee2318e579cae1e623c8c77d0f2141e622d83eca0ef16dc7f650758596086414c8d410bf60c02839c0cd01961b4c32650718d561b5a837cd7304a141b667e80b0a0d7137c0bd4143837e04340a1506980ca071c387506781f6067c058506588fe418e1dd8680a0c30adc125505f823612bc0a9505d87a6016c2cc505b840a1592817d01f200a0554817505983da3dea82bc7cd0f6141561a0839ca0a701b4035820302d541460378253005e0382827c7f70f7e1622316c62d209b1a9c36a504b88ea41263588680a08f0f04822c56f0b11410e35583750db1199e0e78fb2860f145c18386670cca176c6c486c6860f145c18390409ec3184c2b78f610bb5410628b84e0a07f18442b885daa07b183405782a69d27024c0488e92a0770b5c32a5039993e32ac2ec8cb0a06f08942c550358f821fa275fcebf00f540ce101839c9af31a9c6bc4e2184863882818c02f04a1406e284901aa05f11d429986a909793a8e2fd8ea2a05b144421b502b8c1e1b2280dc605203540a630786d6a04f023400e8091005e08e4154500f811a024417b900ea04b1afc1535023811a023c28781310361408634886b4a03f141c7a7501d9816063c5e4501b8126023421b50198ade162a80bc5c704714056049808f0a0211dc27e5013803a00bc11945a78b4e1a02808cef50551403e30382a6a01b0d1c7fb500b8552402600e802f04713a8e04980911d45401e14f8300a00b14cc2b150038a2e138a71ec093011e38f27d4c03d1f5201e2800c1f507393ffe046808f0a163ff60fb81ae9ff71f4c4054ff98c4e19827fbc6a30d713fd6165821904a53fce6c7813a84430b147f6421f843e08843404ff18d0208841ac4fef81120abc3874fed8422094a7f5c06704161b7a7f4c103072e0bf27f3c59d07c53f9608687849fc710842818f749fc3022c22487ba9fbf0af40e48dba977b15642ae8bbc8a4f155c2934fdd8aae157463b4fdb8d261b227ecc1031faf073c0704fd58a123f4e21286c09fa3040c7e7c1d101c13f3622d83f09f970b0c14083010bf617c2402c8050fe93f262b78cfa99f333e435a4fc788fe12c41db86809e7701b47e34f1b88fa3cea6fecfb301c2023c1ac4bbb9e3617725ccc6550dda1ff25bdcee907bd2dce032808b0bb22dcc5dd8b9916f603a402282890752083c0848dfc9b9f373c2714fc780e212ea7e2c45b0da93f0e07d8bda9f830ff41f14fbf89be102a7dec7750eb13eee6fd84649f7310bc3604fb7841e3ed62ec826e9cbb012c72e4fb381220b340704fb19a623ebe2ff85f29f5b0b441284fab821204345e24fa98de61bfc3ef478580ca1e127d3c10903263e960df81771bde04f2707ce0f04d13e8e02f859704713e8602f80389f3f15f47cec6af0d013e6e06680cb0da619227ccc2f50c1a3e5e05382a69f2b18242cc4f9381be03347c8c08104a53e3e0e9811702a53e3622c83f09ecf114c7b34dad837236b40a04f8b8bba3e261b1826706a50c1e3d9880f0f62) (ReplayFast.packedGroup 6 0x1f3c3fc87e71af6195485ec8730c1e42de1ba9070991f022c81f8f1d10ca321e2e388628bcf207404580890bf618042fe82ff105e218c11a8227190e179c64750af8c16181c300886310d2219c78e87cf212f1f9c32a5089844e3e02843c2c504ad41f6019801f04711c1e383800300222dea830c31b04a9414e1cb8206a09f084412a501f81de3e9a7f2ce8902e53f5622b82cf0bda191a7d3cb81210d3dfe22e81dd0da6153a77ac20f20c13b9e354847d0a7a12e2742c05b026d39961b0894c9c2b141c24c4dff8206159a6f7cdef14ca18445344def8c2a184c5314d6d82020c1269bc359052a34da6a0c6b109660cea68ec06b01f23472660c4070aba11a264dcd930281323614a8c898b2e084c11b4c4d88ee13e261bc0eb088a349a5dfc68107622ee62bf8038976b0e9c2054baf8b5e41e244bc2191a8120ee44b825f10752e8e0df8d991b3d2e7622a84f30a9d2e1e2ff8581083217c25c2c8cd11a2089c473464583b20e22321c64301be19125c1c27905492dfe30a86c910161da43e483190cd216825bec56d1f0218547bf4b738cea19bc33d8d7316e30b141294b659bde05ea461c059016122ee346856d209e1ad2025c59d20f9006e025801b07fe01b403583fb16fd22ce28881b2914b1c0439e822a914719c433684c29127067c0c4488d8c12222e3428cf290f30114742487584164222436c4dd0a9520962798188904706e40798784904308cc2cc481984d21d5c7f740d7890e1a0200dc04b07fe012c449812300de01ac1fd84a7172e006c46188b309ae012c1fd90b7116622ec1a383450d6e21d4410401b80960fdc1fd806b176601bc5cb8893094e42dc09180d70a12206443685690ac2006c8298345111a21e4411864f05ca34245d1401b80de01ac5cb80d901ae00ac00d901f0a6638541ea8b910b96171c684864b174620945df481980960fec03585091126129c091806d09aa2294451901f02d6414c0fb888b06be2062451c12301aa031c036806b004e006c451816b03ee12640c48b851f4e2dc467b80b0918701c403684bb212a144c84b48b788461b02448c1c700c312a409e404b912601b4025806b024605ba025c061009601c445b8891080e3302448c8c32166224c0258f3b01de00fc03888911b861bc437987190dfe3f945b2840717fd2d9603880990136064c7dc828916ca31341a78c8896cb01c40368c371936042476b48c3809601c446148b780e22dcc45b90b316c92dce06b90bc96df181430683029187101c2028cd8916f0e5c36080d5018e14446ff48ab8a0610da41dc25d19191c4e038801b00523bd459640618e26224a025c07100d6224c5d38061009506ae0cb80e70131025e358833e809701ac03880d5018e012c24484d1091a13545d881ab0e26025c2848207068e230a389c06b00da35b20d5c04b091201c4035848d1762144404bc8b700e201ac55d86c0809701ac038806d0246035401388a5012e2dbc0258b830312067c0b5404b80d601c409188a5012e2dbc55d80c70036012c058860d0d8201c4035842d176e10045d8404b80d601c40368b7d021206fc09e871b0e2a025c5b781230316049c0258bb102d610bc0358071157606aa04bc06b00e201b45be8109012e2e0c0df8e651075025e022806b00e201b45be810900de2e5406b80d5004e06240c581270e261c5c38c87011dae04f45d780b503720d3c04b8b87173a0a0c1448fe917412296038806d1eb6228c25d85130a5621dc45284d711550186449806b00e201b45be8ba7094243145db84a508022ee40308bb0907701140c9812680c314242b4806f00e201ac5ca806d16fa2aec09180d901ae035406380290d8242f445b8ba11eb61264158855319ee17fc7ea842f00c20a045da8b6f038a06fc5ce8baf17060a243698ee71076062c5b9406180d601c45db8abb0246035c03080290ad21b0485e88b71742126407b8cf70bfe3f542178281176a2dbc5ce843f008a42ba864c5091d3d3a160cb8e84988301140738c40a18b01ac038806d218a2df2863c67b0939431625284cb099e21dc46150bd8cbe3422850c6ad09853ee6148809a9e7710b47dc44678dd2119a659c6150b3d2ef633a84c2971319e42614b7796ee2e9c2028cc696ef0ffc1fb8ba491272e2465985131e7642dc5bb90a102c642f45de807100da224c202840719b2311424a84a5114542f628990a11e7601ac44983ff07f6128c1fb88a3092a2eca850c1630acd2e2665990a1216e2ddc85e90c50a263cec03583fb09461584459816317114316038806b0a263cec0368bb716fa155c2528561116542f62898f3b00e201b41ff8891080e311466084a52179430e077825f05621eec3c286f1000a01da860c6f100ed42f612f8822971315645c450a1a14242de03890bd07fe101c66550a180e2428485990b707fe2d965b4840316c9428636090a10cbe42b2850c34721412ef62898f3b00e201b40358b87177a2df425288b2996743041ff8cb2a17f083c11e4cb396ee32cc8608071080e42fc6654db3856e36ca75bc25d1d6d43066598b77217e42f2402c8051af542fe28481630ad142f6038806b174e0fec5d550bb8522360a85cc6070d8142de038806b15760fdc55c508984b6422285ac6350dad42ce015801b21631a1c34283d4a15f0a2469350ad81ae031c18250ab8302))) (q (q (ReplayFast.packedGroup 6 0x3e527afc56f1ebe411a7cac661224e081c8738f94a267052426150e7852e10ec7ab801f07a942464f284d314013e5614b843b224e09d46988093007206241e8805d00a609c473386c10ce619b433785d106aa170c1c4831f065e05a27aacf2f1d7938861b1880498ef12040a88f5493df276447589e513de280c4d4851703c60f0463b466799b6449c7ca9091052e0be478390e70d7a199c2108035004604dc1d683b9005634c40499137171244f2333c42107720eec8a083ad052a166417c8035004604dc01582710126102487c90f51c420d2c75886810d6e342c33381689c43099c1aa908306121724899891513aa27d44f6897d08e215c434986191c41450634f913ea1cf10841d68297087542467ca8cdb08420eec1dc90910d0a1984873913f0cf21b3c1aa509184ea336c21080230472424289fc68106961b625c4c27101c2199c0e68b8906a944ee1c19100a253440c89d8999099a262a848ccdb1a62449c210802b07720eb401a8023026e3e5413a9091055610a40498271014e038489f85650d82199c894513f8556029c89b8667039a0d5433c84c3227b440c87490f8a2770d7c47784cd11c144e607b8e08a26f43e4895d12b108644d61af88e4a257210c4c750919cce10a484882aa9f2b336c2108035075a0eec893826702ea06240e58f95052e0a547838599006a008c09b83ad081244d4895835f11be210c47251359376210c4f251338ade178487f87d10f82411a7caccdb084200d40c481cb03a603241a88023026e0eec1dc912704ea3e5415591330d0a172c3408d0b21ce1aac8985133a25a1082898c34902d144b60118238a25744b44c44f9599b610840ba83ad0776449c204829b1f2a44aa897c4e71aaf355c35a512b84ce43d487c912d06be238c89588e6a25b26344c8912b89ce3d462b78f510f61449e13882f71a061084015803500460ee41dd83ad224e44ac155843b0d7a1984896834b06e61a042d68e00a25b0bdc13a83550cf21b648738238a2570bdc6818093014e10a407086c106e244a63398354a24f0d3c0c481cb073d340e22b866099b7340c66d5125859a4162891cfe502e1448617a82aa9ebf3d7c2f04d038a06060468184f8a23f0f742cf511d8ae218642f151198426166266dccdb2231446e1f585c2a233140c88bc4f9222b19c4360511380be10ea888c8ed06be265a887c8f106be266a886c3d11fbb08c42cc4cdb9fba336a885c7f91af53f7620984170126442c4098275030e140c7ee510b8a06158a884c6151fb5441e0e580e0a20b42bc2f04fdd9fba00e405385650876040c02f82aaa20723941af898ea2033cbc36c4dad80ca36b23aec75d0fa143fe46e835f130d43f61af88e6a1f708e415550f991be43de1af8988a1eb23ac1af899498fb26f44e088df137626244d886130a32078c63e50f389a213144cf50f18db61b643538fd4a1df1a7c36c50ed822204da873c661059e171432650b38396081a66dccdb0a06104c20b8093030e09d436090b31fba00e434286830876017c15582f90ba942ce859843a99b7140c2098417012602b40538cdb10ba3f76138818501c1336e8738093030e09d44258038981f0b3c32448439086155c2ae8fdd091a303a421c84319b6156463a50eb8d161a444c250e989a613144e748478036211a873c6c10d06439626884d31359210e2468c2b0ab23032409c81306be210a83dc0f120f537660de8dd88ea707043a94da581e23692660c0f119812e8e0768ba290f3039c43c50118d764042659c69319654236078908c9fbf019c7ef50e381da079a293c4430a4d377e15e8dde8b7b116c2de46eb81e21baa829c10320a534760468d1c970718045c14fb9808e3ee2183c613060d41ae0e1906aa0971a1c8254f7b83ee3dea7f3c44f1fcd438607580989fb30b1c7ec4fa5821a3e9277cc0451df13ab60758eaca1bf0ae413447ff81ea1ffa3f9c2bb0fe51fc601e87f0a1ab141486a48678a02219a830c21b20c1323602f8c8c976b10fc5da4b9d83ae2e7286ec1d7104906ae02281aa9cff144473f50db86ca358a70bc1dd1c2d3c6e2828f1a8fdb01943f647df81ca1f7a7a2c5fd1e892dce2d58b729dc7075c7714d478bd6351a86cc5710bc1435e2ce8fa6a1ab060427d50d38302434627c867f06b1433e22e82cf01c1431633c83528ac7080c2b14839a18a20e42fe883ca18b182c30088c4a15f1f44643c7f90d6931360fe8f7a90cf060462647d7842209422f3c30b066d177e30288690bbe18342f3475d8f82162a2f3c82f05c220722efc0850112177c43486070bf6180c417886710c63c743eb875d0526089c40e45dfa1a6179c3eb875d190e177c4324c8f8c261952643c5e70f9e1f9c30886548bbf177c306882e8bbf177c437881d010a02241498227190d179e2ef8c8f10dd177e40e85e7218a177c30790d510821a4435a87f70eb642bc43386130c2221cc4328f178d4e3c5a857c085011243422efc08b010a022485786550bbe20bc3f388670eb617f486750d5a18a022c04490b710e63d1c869c5ff10cd434630085fd105e433e4318227052543163e887f9218a433635a86911081179e043808b108a179c43390cd0fa21f543e787f90f661f9c35a8d7b0caa1994344868f10e6183c42986d50a7a144c2748856a19b3c74431860b21970d7441750c58fa2) (ReplayFast.packedGroup 6 0x144420487d10faa1e843d984e702ea06c40918a91091d31467b08a91877e39fa546c69706ca1b224f6c0af0a2210244ec89bb1406399c5008d570d163ff40ba912e92f3099c20489ed15223d4436e8979151a3d7c4db89bf18a225d27afcf5f2042415e26989e0a04315bc2f087d10ff2134c810897a9ebf11c4057851113e615bc2f087d10faa1e843d984e702ea06c4091848f078226b24bcc9d513ba25e4628c56f0d22441254fc1eb01c12a464fb89ed1376280454884d3153d2a4669884571faa108435383b9152127de13880af0a2234c4133840913ee31447a88f5f136e15bc2f087d10f8239fc1df90449ebf14442b085111cce02bc2048f5f08e229dc670868b09a627842b78f210bc21f443ea87d30f660c2427384e102ea14840d78355138a073c62a838894ef27cc5048a7713d13d7e2888e6719c627727a8c45708420eb473f4c5198a226ea4fbd1011eaa44ec1a789f703e606ba06cc0d90841355e84889ba8dbb0dfc36e4ce78a223d5a66ec7b3101e1b1a628c5111cce42440fb8564953f2794546ccf30cda1b5253dcda90cc1298e2848e668dbb1aac36e48438d4e170a333ccdb0812199c4218a630d0a2a7c53d8cf313662a344dd4a7b98a21a1453d8cdd19e6339a68ac8e906be264a673cce119c60c1c26a89a299c7134c4e94ce189a627aa66ec68519e6300253dca0114f633cc4f44c518d0a28146798c5098fb30bc637d10b101531560a684ba98a7134c26a8a5e98a3281c4f38c7b13b5308619c8c1183a6045c0c44c0386ca25fa600c9e509ae26a254fca79152643e43428cf314f22a7c5c4c4d311c92a7e1af8a9d89a6263a53cc37321e1298e421866719b634c42048a6314f12a4e477835f133129e61338a790a121b04339866d15252a5e1b69082952729e467b8a93152e27044de8a85137d2a5e67b8a9719ee2a7454f8c011e8e184c34587d50f9a1ecc40684e713de1b2254fc4c90972270a54ec9dd141211c47a387d50f66138429084b9139d2a5e4ed8a0713e211c42b785e10faa1ecc270852109722732549ca0113762a4626484b9139529e66ab8a7913662a3660889c094f329e44f589e913ce2a167a38a818d1642ba53cca7909a629ee4ee8307141129e64ed8a0713e229de7a890e694c7298c28486c121e219b41c186d508ae10844fb83ad014e3452538d0650841298e8788373220643e453186d50d5243a2531d0f10706115c367842113ee0ee41dd83ad014e44fc35e843a93ef10840158fb293df0d8c0ba83549087336c4f686830cce10243608509108627dc87a48438d061b04284884308ae336c4f686671a6210245c485c714c627ba533d05721cd298e1338a6318423e5453389a313c6279c2b8911d0fa21f3c3e487e719660fec3294a679f2a299c7a383070f9e26843f38a6b88c2194a533c9db180627e2531ca0713be27ac4e089fd08e2184481f87d50f9e1ecc3f384e10aae194a4f7ca7b14c629e453a8a71149a27bc53b4a6394c62a5c5468a9d14be18548068a850a4229aa531ca810a2e439c3d9880f14ce30bc2688a6294cf13445334a8195262964548846119c240345404a7b953e29ec2688a68985f1a4c30a86c6984326cc608c9bd060e26d2601d0e720ae4472600c9f513823d7c4d74bf79f02195412d85a09713173c4ffc6a11ed127de881910f22223144183835f1319210e66d86670d061b04284842908420eec1dc802313da303c13a8d311086171c61090fa908727fc2108035004604dc1d683bb13da303c1388d310812173c2cc8295108603240c4913713ee440c6008f9518a62fdc5c4830705ca26325c4c9db135627e44e6851714d70f7467148439806440c21080231a16024c138802b01c200d409b83ad077227b46078d3108120a0c6008f9518a2210c8598b8921e629aa421c843182230bc0e9816898a7245c1838910985f31bc0c68c5290871adc25c884318f9300e4f68c0f13ed27fe210802b13fe0bd46018e1c98233044617855b18593146471830711d9308634186a10b861a041858dd098070dc45e0c34703de0e7254cc6130c322a62535cbc10a2e14645354bc1985e315466e8ce319ce2f04601819307ea1fc25fbccc318a22fdc61085170326238a7cac6130c3227e2600ca0711e227f44d7861108c230040cd8c2c93ff10840158271012627fc1b88347073527fe07081ff068e0e824fbc9ff140627dc4ec89e5135227be30a851708c2339a4f6c6830d3e1b5422b842107720eec8a0466784e2336c69882670812449c33380dd08ae3e5428484230cc20a544f689ef2251292626684d7149144a66ab91290b3219ec33e86752266452e8a589b5229b267426589b0a29743944e29149898e268a899d133098606241aa814d071144a682390f9226a44a44ea89f518f627ca894c56f0bc2443c1af87d511c61ecc873c4712081411e4c68989131e266463d899a9aaf26ec4ec89e51402280c63dc47120821a2c6ab49ef9d7a1aa489449ed81ba0334103845704e234c413384090b92172c823913721f2439c4f790ff1ebe27544fa88e713c2271c4f6851703c60f7463d51478ab6119a8a2c0390626450e2408680a26f1a8c35c84bb097219fc675835506420e22873c98d132a26444c789871336264c28b83c10c323372823c69f1d793e5622b841101ba033406c8f550ac2)) (q (ReplayFast.packedGroup 6 0xac4c4848f0056299c5c4448f8bb600ac24789b70c5b180c445448f805626fc4e0868b105a176c2b786050a121594316848f1e2918b6302868b01be0334681848f05f9176e01589bf105a26cc20489b513e218b44dc8571222e1fdc3d687cf147a176c4d8860f1ca127c6416802b136626d44e085171eaa10242e289f113713d5601589c1137e1a2c4c489b70ade123c5c4c35d1279123e3038979091e02bc154822519f527c68828d8914ed12e68958948805712e4015882d14ce27c2015c82d005612e4302850914ce3f22015c4b9105a181453389f100561a0c67e88219042449a015c82d0972299c01589f186e61b6c84884570c664544210402b905a12e453386050056024c7aa8421006e0eb44f8863305022084848838301c235bc5c48a929adf14446b749f1905a108401b84b914ce181401580930db61b541c083830cf219b4070828119fa27c41ac4f558972299c30290c494cf1814416802b01263e248a9913b1eaa36a225cc6050972299c341910319fa23aa7e4c565218a3c52533cce714cd355e2bc911894cf355c25cc4b9220620b4531868319fa102447288f111c6299c8804f898a2225e2626cc4d20b512e667384b89e2b00ac04984211e0e008c07d906d20ce02c43398359224a0d5263dc05f07a912e6881882d081212e434286c10a2223c447188ef18f6239267fc26706b1338e4078a7699c3456c4c74a778c321a4c36344b9a20620b47e48ce1081212e44f989dd13d229dc2b7847121ce145c13387af0f663e1c40789831ac61a5c1b1914f0fa512e66988409208e338c78a88e519fe1444360866d099212e44e24f1588e215bc34590e70a2e1ebc3d887b30fa61f3440783091e2a3e246b550478812411a8afc22719f5411e4ea8c7b13c13f267e4882d0812455c8ac904722b631ec8aec35d1299456e1ae8942a2b326341ae8940a2af253c1ae899aa2ab0bdc8a9c979091e40f28a7c30906a53f266708fc921ca27a27e4c68b12f2123c05782a9044a134c7e489e099c333845045103a29e440c8685151806e0a028a7c18b12f1416e049850920b61b042b280df01ba340c33983951aa60d4c0c4913f80660a0282dc42100461424783905b0161440e0c5882d0812453c4bc83611cca253c89f91052205453e0c5897906c2135449d513f86c21f543d98ce7227d45061848358a27f25048738942a15f06248578356905b1814416511d927a0d8446f509386e64242798c2671f0d31de1858f8706da1a941a18897066d27de1b088e891a30d84473482d8a063d5c281882d18ee424c4fb911d21ea140c798860f18ee18b420488e711a223a42b785db0fa21f0484488cca23b447441651378ada1a3467d482da26e20b42818c7711bd44f62b88619223d44de4fb882d21e144ce357833aa25f386c330482d8a063d5c41644f589ea1a02880d1050b9223a2416d101105a140c63b85031cce23ba895c35d1329440641685030ac2140c63b8b88a1f7225c2f3482d93ee434441690fa95030b3c1a9482d8a0644042b78503082610241b088210d82253c33884f9030a20b454085da905b024c4168d4f0c1e1982894c69f0da9449e468835d11b544764fb90931041445e34686b4a1a7141486950638772418a885c4c909a62a0a1ddc03700460eea862c0df019a4312882c5710c32176a881c5c9128d44067338e64a1f70d844a2482186be2082878c361127943461b08948a18b0bf4681482186c224e21ddc3bb075a2082849c37322021b6427690838cf234d27fec37f1ebf1aac36c4c039806280a7a8c50518ef060488b49f78a06123c8698979891e3d7c7fe897918ee142421482a7055208c44fb8f5101ba419484181d9084200d409b85cb21253d462478f5f1ffa25e463b850908520a9c154823113ee08bc17882f90d0a00ac0498f51040e104401c85cb0b220c4c725835919d643b408b8681218a0e241918168a18b0dfc89849f786a60d5c185831313ee43b40c485cb03a6424e1a48e4b02d125e62478f5f1ffa00ac0498c7708520a9c15482f120fa424c4bc90af01ba07542108d39225942be0c48e9c92f30d4c1ab831112f208e2849d09107063d440c48ebd0cf20d62848d0c50db131de2b0848f1ebe3ff463b90f8a107072c0e78356a0cb0c2c1be835298ef3d7c63b80dd084200d40118137075a123c7fe9065039e44aa832c0dd08420eb47fe835713ee44aa63bc48f18ee40867a1835898ef399c2478f5f1ffa34c40c48035062610841a980df1eaa0e2463b913c9ffb0bdc15282a71a0610a415084210ce600d41ac8f9786a607540c44f5f8a063d5c7af4f519b523ff47a84f5f8126123c20b84130a0643447af8185030e204c6d48f511f2e0a9410a83531ffb0b543304f979b5200e47b0c0ad054d3d7e281841301261b0417b8f990ce219cc15282a709f20d4c056818506de424c0704f519b523e5c0704ce78a1215824f8c0c913e1336e354868098a31a842e14a91819a108253ec6ad0b8529d629084e0949b03741c449f78396081c4f8c189019a00d421049ed8a3229f24bcc01f0046062406e84208ccf07d41cf448f8cce336c24740d994ea135c526402b80560362247cce704ce10244fb897913da2a444f8848f136e26f462889c093e317842b789f51e8e27c2548c9d513b631444ef47a18f8a1f92247c471015e) (q (ReplayFast.packedGroup 6 0xdc41b1889704ce06042828d45218a3ecc20990d50a263a5422c8c51071a1d743d0c9cb098a26ea3aecf95097331346c486cc871b281c501894f13fa184414387a118990a3e33284e28057440c8ee8511218a00ac4cb8511218a0d744a5402b901e25244078ff10056145c43b875d097215bc3098831051e11c41c687ad0f9e400c2ee817504ce25441ac893706121a5c335438d8fce202432a838d0d990a3e3098511127a453c7a78135051e47124a8c6a306160d146b8889706b100ae0158941101f0d743aecff1097200ac6ae898d12a6265428b8613050e1f947c58ced061646fc4b8428f878e29ac8bb8f8a850f15bc32a8287051e1d7462644b9980605d428890c500563fc425c918706ba330c4a0880f127d12e64cb90d3131a464425c86951bba184c66e480f8d2a37743d9880f21b6373436383630c2642bc4a84c0398064782510c6950d2e2882601c955005615246018ff09987145c71b4c038a224314341918f18060c2c35290af23b20d8c86884b9077e41143de8ced2312184c3664c03a31e1444862914106c60d541ab830906220a0416182cf1ff6300c893836519853fee8a9898d132a25c44cb898b0ade46fc2398ffaa283463c28890c5097245041ae9126a2a71a5434b8976a24f15bc4a08937129624fc34b912721b545062b7898d12e2265c4c586971ac6449e309847310121f3c33591411899434e28b91529987260430982e319853fc64aa9156989b15bc2ee47418c321d02015c50503021a0c01586a31c7a3c6c23e85131e1621dc20b81eb036306c48bb41eb9fe23f22015c5050302255488191eb0cfe11dc2418fc900420f5401591a70aa207ac8d2402b830225548f5867f08ee14141aa836309f600ac8698505030213ec2048c4d098a46420f5c67f0cee22040f541b1825e02ac0d84c4d938226ec62689b883d714140c0919f1ede07ac89391d6a3d706047858f3d0826469c2a851d789f610ac0d74955a3ae25541ae893b23da24f46ae84cb127d25564c391eb1aba132c4c5495392a625528f6c4d11275254e2688952a3d7261c2688988a3d315c434d861123cf090c2d051e59ab2117487751e388aa152a831c45720c610828f0d10323b9477e8e28986a3bb47744c851d79aa606048eb51dd86ba25128eccfc906b200cc8ec51db9d820fca8ecc037090e087a8ebd00d22d947563d787b10ff21f3435a86630bb9474e06f82cf239d474622e854aa39f3b7c2a586daa39b1a9c36b491d85c60b8448e51cb85c219528e4c47f0d01471e3098b98a38b0d7449d51c380b206c27b7c3591ede0d52671c7b319c547063088a9a923f0b8c170891e9f171f9c3f287cf19da1b1c36686631f1546fe30986970d8d1bbe34586ef22c5354e1b98d52a37b0d047a5514184ce450282ac36d20a946ee3549164a3730d048dc4097829a025a8dcc36d200146de7c388970d5645428dac14d22953e7634285731f39400e2389002a36714f478d51b1879216625ddcbbb0d6946be288860901560f4421d51ad85c22e628d4c31106a52dfe34b8b7e945728ac2688a16947346a451c51ab927a0d744c44cf999f226b44f484d1137d33e68d590e519f146ae4d184d5136946a626b8a2e9433286426a8a14a34f033c89351a5882610c28d1c4550aa100960478025230546868bb8352a33f023c0178fc8945b1a2c348868d145946768ce84d70996273a8cec9ad233713344cf516d8d3e0dcc8b28d5908ba152c067916ca333115422b9128a32f0d7449b51958ae218442ee51938d221a3c4bb5191927e0d744c5518fa31a277c28a89d0a31b146428b89c2a31724241ae8900a31327346e68a06a30f252c1ae8996a30b0d4c1cf82c301fa0c028c1c35506ae02448bb5181811e02441ab517f88ba345a8bec47519b545ee0bf8fc8a2f303342a5517786220c4c01c4ec7811e3b1a8bac1f3036603e40b551738af2088a6a9c35706aa024433c8d52a107420c8b2517186e60e728b7c2c3050145b60eb91269aa70dcc6a9835722d70b3c36b51698a96459e22e86d69a8f0d4c6a38680a2cb0dcc36c51638c263bfa8b0c685062215e434050d18a1e43428aec5710c323e2c7ed515b8c26194a8aac1f9073d454e28c8a3aa2a30db41a085e6990f321c3f44b99973235ea8a7c475092d44ee30a8652a257116c1f54f578c063d5a893c0db03ba354a892cd23046529d62398a74a15f1a941858353112e42ba88cc30b06fe0d52882c30b06fe0d4a869c6a10a22060478d90d3082e104c27c8897181e19ec88d51038d0a182467e50fb80720c445df50939f0e0db487d4a7994f2424a880c6091d9543c602a80b0a1a304c424f50c58c0a399a475d0d111d527b628b89eca15f0d142f3506da2ba2662833c6af0afe1a024fbc9f7128d416e4a7904786c223c27e4c35906aa0b341404f8980563d563028eca9e430c2c8254a838a422a0a78ad07d215d399633e835291df39944774d6b844e246a6abc275055127be356868092f3140423b805f00b61272247c9ef1ad500ae015848f13750eee30183ba891f1814247868319fa00ac46f897921e1313630c91051b123f6a5c4c68306161a94340482d9aae0a02247c605091e00ac41689bf171231344da8cf989ae26725c4c60522a9299e239896093e3181c79049b386160d6a445c31306a5176e67c9044891f) (ReplayFast.packedGroup 6 0x468c27e50d385aa1932861c45907d942be19f8348a13312a46484ff181fa3fc281dc4bb2295285e20b84309423167444e492b942228542698a16924f19148984925924a249c268892aa05b1abc7968680a00706e43c24e079c0e2e3484c8c809ff70cec08d86809fe33a643304f958d62450a796c30d1e593e2e0ed81709f07051c0b54e99819603343264e079d32381a796c30f00713cae16982529e37019c8614e9984c2096c5c94e3f8d62120418786809c7b43cc8a64e378a1e33a401c812d093135c63588d70953b02bc8164a2b829a0cd250dca2b143528e654e8a389c0f328484c8b9e8e0f01a43834dd3822604543404dcf8c02399a54fc1d10aa107ce0f98a9e9b9b14447724d3b848634ea6c4c685198535ae4cc8a0505ca2462637cc6f1dfd358636786809a8b1acc2e94d3d86de3a62671c17d06ad33763008cc38a161b024b0c0a305ea0a9a4aec6131a79220635888808823346c78384111a3d256e4ad84d5099225724adc961099e256a517ca2f099e28d264cc02b191f142c4aa41fd8a1607f42b445e184ce178263bc18109f9178620485e098a3032c064838898071a1c74b41ed8ac215a429b81ec977f0ef48bb4bb987560fba550c2c7071111be238846f14752a661b98eae94cf1e3c3cb4a498a1615a2512c6950a4211cc6e786c6944303342a94a07a33e00ac0c08fc91a9200a407084130a5a4352501c38302fa0d524ecc3810c661b5a4aac1f70ad1219e29b86da8f5f142c79686d48f4311c453341b1870245ac1a9402b836200ac88189e0805700ac6ae87ae805700ac0d8910309a626da0f5c4cd14d900ae88181b1005627ca0d8c1b113ca07ac33f86cd0f4206c40f5830b128625ec3488866836307ac33f81b10d9b143c79541b183621e8426989ba83631ebc6ae86cd0362134c4aa893c932b353c1d0495593821a2c4ca48bb888a0aec06147af80564672366c7af0d991f4e3098f828f5f35743d046cd805607ac184830b0ade1e84366867f1176143c4c189cf0d3a277423987d30f5e37740ba81311ba522ee0c08d5323d515f63568681050f15f45dc41eb83d60a1c4f2485d83020d52143c1eb12860a1c42e868b10cf1b2c489485d850e07ac4aa919f10ce1a1c287885d13d6276435484751e9e125c09a83bf177e22ec4f149d9938a133c4d1486783d606c44f54287940607ae0f584cd09a60a1c4e58d5d13750a1e43381eb0d1613342698287005646746ae89958d962432433c02b132a35748ce46d188e2123e3fb87f50f5a33b424784e28d9715bc8af4287927e357449e41eb8f4235740f5802b0d9a0a1c8db8f87152e225c0ba91510d5e282428b8a01139e27ec6718ddc850f07ac3d0802b0da2219c0ba8517139e1b2c1b1828706a5219e28b8359050f099c50089830ade0a1c7aa8a048da31b343d0802b0a1e28241b9813103ea06cc7aa918483d71e846ae802b03d606044ee41eb8f4200ac4ee83550d0e11dc43391eb0da207aa4cac7a109a606c44e0484b881213823d0c02b13d21e8401590e48d9b00ac366894c8517181421d42878c2646fc6c485dc8363440c0d889e1050e134c88181b1136d0a1e0d8802b220627ca0d8c9950d520a2c4258d5306e6459476f808f02fa15144a189e50c1e0a1c4f3885d0361212e1458ce08f63375c231428b9096134c015894d05161b361ae86cc8517212c4ca89d9140e11c401586a91aa6459476f81750a26138c3d787b10f821f34307828b1401281e01591b313b92766015894d00560d741b989989097265435491ab1aa60dcc8b2808f02fa1b5c2a2893d0c1e212c4dd8287850e1f9c3df87cf051740641458c4c9097212c0d889bc90330abc40c4995932a27144ca89d90992280e01589e893b326544da499784ce183c2ee4995932a00ac874499594921e8601589be8d9b00ac4cc438d8c62152a0d8c6331a9e4554070402ba20600ac4f0802b13ca06c4806838c836306c41c6916d18ee00ac28890c513d6274c4a189c513ce2654290861305161b343d04995938a279c8a9852113291b2e34a84730a42373c3654955806645ea4a9d0ef23ca152a4a4c0ab116521de22c91288973024c70341b1836212e23d0c97b13d646fc4f341b19e36144c43b81810a7646cc282853f1c7e1a0c23e81810d4607ac2828e3d0a0a060420b81b089730604015838d1aa6203c8f5867b0cfe35148cf835506b23f241b1837106de099c44b802901c2104c86a851308ba116462887a1097227aa3d0ca9923822a82366cd8918990e36670802b805640340158c7712aa440c1c689f514421b344f689d5068e07d41ce83630d9620243d689c71bba05d428881ad026213144db46cd805625548f586771ed10e363668955005631dc288838d1406145c1a381f5073a0d8c4a488090f5a272c6ee81751ac21e821c6c511218a1b340158c77071a145c1a381f5073a0e841b182d712a6454c365880d0dda323c4cb4953868e07d41ce83630a2e31dc8a989530d95265e4a58227122d265630986c712a7370480c438d871a25542a4802b2206463c4a88347046a32624a8cd6b129d25266e68d6314491b364aa838d0056276436689db101f144486246cd8d9a0d8c3aec34720011b364ef8613231a1b3440686ed068e07d481d83a0871b00ac4aa818123d619ec33f8477233e0d641aa8fc90052))))) (q (q (q (ReplayFast.packedGroup 6 0x12f428984bf08b219cc343848b091a27044028363067e485c1a9448b8cda19c425e8513097e116434286730d0e122c42789b71382038434588050bb60d8c4dd827d06a5122e3368671097a144c24584d50ce626bc4d0848f1af518be95981f7040618ba298d2b303ee080c298862f93160d7c4704531a566214410081f125221a14337866d0d061aec2e885d50a62339c07084b30c5e44bc2e150e9a1d2271295bc9f31232089c4a652b5922627841138942a5671af42b492aca5631a0c343914aa55f03b403c52ad8d061a1c67c52ab8d0a08d4028823904264aa635d8d0d1cc60a9a953c6bd0ad14a9634389b4a547017c11c92a1806e0f52711ce2324294a7e13c8f86a53b10142038b66a5370ac41235299814e0aaa460c0eb11824852898c1c522614a3e0788b7a90a34a3c42845318d7a14c42b052978a8a3af294ac6850d0e3832949c66d0ce2052c25e81d102d54a46339916ca51f19b4338806d00e212fa946c3e909754a2e357833ea51315ec2f952878a1a40d28f3c69b23cd2eee2b88611177547960e881cb210547861b991e521de47846ac528586a23b8c6a351e1a3c245c2941c6350be54a0616b858a9d8b1a1c762527f85a241ba1dcc3b909de108293ec27506b149ee31a90b6a4f3182c15552778a1a0f3424b4f959f2a00e28ecc45d23b149d631a9128a4e71aa42a386d8a2d7075c8b5527180c603bc15780c29e0b0844782526f88ea49b6358814d097d3bfe28b8efea4d713fc28581888f230e9c2068791078949a60ac8f4e9e7f11d479f526780ba125a932c6130bb913d627a8358a4c7180413c835706a619f408e90dd0bed44362bd910c8dcb19747ea42298e861b9411452618222045427c525f8a1e127292ec6251de5435e22790d6a4b7039403d47ab8c86191c22e86d8851f145c67687ab051e1b1a92cd1d70db1495e286849ea4ab2f545e58bd7089e082c1d283f71b4d494e4be8227126d49460289124913f176444f48a5808e0a444528fb8a06340c4070524180824902927c04100f14936086813c9d93141c764524b843238a2924c4dd0311491e35985d4a48b0acc6cb52438b561a0283ad0750d8149061308076a47f129c26c523d807a01e26e3cdc703d148ee08d81529c3f06e470f813aa4731dfc3824e6f81ea39ba91bc2190596094291ac45307660fca919cf1307c248c60088017047948be1648e1309813a461fd8e90a42317f4908522d8c0e0a9230bc41b1e15147630b851d0d8d481616982568a5b14b42b05201887e119281ac5ff1ccd162632990350b112e666778b9906c6480281fc7cb1019370624084be9b0b44246e08f808b3f184c34585711af633bc63791ad0fee1ff40e487cf0f961bb42cf8069207d1f3607b84431b09162e2b787c30f9a48142c551538c26454c1cf82d7173148ae02f914ca453137c627501f8562407a913c27d04e200aa912c6050c1a0bfa716c0f71c59488e0d181889c0b018c70252218b6e153290fc03f021606340768179143601e290ed06107e6476c01b832704a942062269080a43711042539080a43303fc2b4521781220b2c0705215888e0ea41ef5213822e4372730c1c71cc1303e2f68c0ea42315d42f9520f8c4e17ca2d2c2430b493b3e12e8ece9e7b15ec7924f198cf219dc0c08f191e79483620485f0a4171dc41b44a798c0a29e20f2c0ed03ca371e6e380788da3145c3684feb844a3e02261c47d0a7a130a643cc870ca9168e7be85a29d9f01047f58ecea4130c2c79152078f7e1f3c7c09205989a089413382a4a407189c7a2520185ae0e6a5fbc56d1012202c40687bf0f921bb45fb51ff8c16431c2cc513b9e4a09e4732503f8c2a1a3481f85710bba44ec5cc84490b42083c8ff4f258c023c928ffc0f7103147f637a8078a3f71814783517b8b7e3caa5bec69316f94236220908ca21b17ec8bd4dcd815e373263bc50518ed429e306910c9e9b18247a64d1d83ba34727dcc0e91f713be60738ef89eeb13fc7ba4f6d8a023db2817c507205d36461608d908dcf0194373443580ca429a219c4350d7e10ca6d3c59d1b4e012a8fcc1b922612dee201804300f11d1e3a386f700ee001c12347e3a11a0ff469487e3002a00145bd4c91810e32428fbc0511ac947d6661802a85eb0bd417780e0a3e71a7c36a82d521dd47c635386410dad47be2848568a3db09c41ab51eb8dae0b3c0d88357023a06220fdc63103f547861cd91d985923f428ebc37906ee0382629c205073d036662980d8a393028c89046498196033432451c581b6037432451c1811a024c21c51b7811e024c27e415182a212fc8d3d0c309793e567968f9486470c8c3404e9d8cee19e40904025811e024406780d11d3a009250dc7270de524ae4958a1aa34b14447ab51a3807205fc8c1519f88fe0ef28cec6b1239128c60e78f6e945f28bc26484d514613dd62958f74a31b342c0b55189879a10ea8c2c3cb08f212728bdc6250be5450e3569142a2db023c0488358a29b024c8a6516b83ba0d528afc0c501a20bf2824c47d2091454606f9150a2ab0b0c16485f2a2a70d8c6774d9581b636528a8c0cd05f9438602490e09e1b00cc786514d875a00e28a0c13d001a1eea898c1090279449e17b82aaa1e703b40f24a198bb209aa495ca1909ae24aa5dfc67f0cfa2efa510c0c9144143961688252a1b7) (ReplayFast.packedGroup 6 0x9746fb8d8d20fd1c4e70187e0853b1c4c14e860715a126ee4dd8ad8942303947d44713853a2b3438989bb81ca1fc61418fa88e270a7456680e5010a181c15480630d7a1a1434182f90506174432e8b31166a0ff42228b2d0e2616dc21b8b210fbe114c15f86fd1c3a06d43dd429d853a2b6c50887f108064a5459547f1815a28440388adb13760a7414b8b2301121fc403186bd0d0a1a1c17886070c9e19747068b350862111415d84531c1206d47874a118cba284256ec055026d284656d829d165a0ff422089bb052e2c8c3278b351422109c59785d907522bc42324a11853a0a5c5918b350576181c33785f315b62cb41fe84411376022404687f105e2193c5958043074a2c245978add00de28445904add95ba11547e84b09a4021764578c7970f1e103256ecb3315ba2ca47ec8f8908bd2b7603181c91b012b6e14e8b3093770a740788b308fe30bc417b87f101da03945898dd515951fc630389bb0fe22b6c14e8b2b16624a546e14adb95a22b562038b3095a31af4965843a8fe30bc417b82830fe22cc46ea8fa915b11fc64dd813f0d0e0a0c5848eb915a22c7456a87f10316065c7428af095a31af43038283086e2b447d48aca95a31a1402f8239042208240148687052a404409f82830c9e2b747428fa915a22b3c56282b7007e01e437886fb0ea21e7c13587ff08ca3eec2eb8adb017e2b2468f84dd243d2b7634286870d7a1a0c17b8283031606bc3f88ad1159e3eec3cc874515a61974706834915ba2b5c18a87f29f77193c3ff846515b610f40eb8b0e9d731a1c5898b2b159a1fc40c5819715ca39fe02e8136961326ec14e8b2b084e26ec14e8b2b00b204fc343864f165e2c2403c803f15ca02bc09b4b09887e3eea4ddc2f105ee0a0c32783bf008626ec75c829d1662100c03c86f50df61e645849201165d2c2614e80790de21c94598813f0d0e193c3cf87ff166639fc056813721ba2b947248b089d730efc35e8607087526ee0218b13163e37542018acb13763b42587c68505f2181c6d48e1d011a402a4ddd1fd0e0104fe09f89bb02c64aca582c64f0cba2c0c5828445198104fe4dd810f027e0bdc17c868520fa2c9c0208b0f004e00b46d48eb91d9f01cc0b84eb9887a193c0948ddf840e15549528b5c961f03744dd810f15fe0444587868520fa2c9c09f8027005a00cc35e867105e2377c0ee8fd916be13e458c80ed21622d5c7678eb90de2082c38c8b3b1b3e0c546e850b1806a007c8584eb9827e009c01682f1006626ec087868520fa2c9c0888b0f1bbe3f6458c80ed15fe06fc043804100c6041c01a8ecf0de21bdc38c86df1d72224409e83a7031e2d642508b5b15a60fcc698829722193b3e5bd8b5c9d7306fc694871f0e6e04f475c81789bbf2bfc336867306722d541288b3b04ba082c6ef49bb827e01cc013802d0cda19c47679293029226ec6d44ecf827e0bc4327868520fa009c01686bd256215542b485611fa2116422a843d1d9e05749678ae515e6010495252cf807e048c9528b69094e2c0a952c0f1080e11a46fd80789d9f01cc342907d020e00cc0b78147022e09445878b5d164e2d645ad8b3b010e03c420383a91d9d2af60a28122827f007c17c8d0b027d05163418687028a131426689be828b1a0c96792a4827f2afc00f80350d0a1a1c1ea8abd028a0bdc55c865d1586111477c8147154e0c5408386850d0617442cd92d115760e941f087871a52129c09f52d1828e009c01686bd0cda19cc34186870b6e0cfc7ec83e908b215848a54abd803e00d4342868707aa100455c414585ee007c77c8147154e0c54342907d155a041c01a86830d0e2aac0a283d50ba219740dc813b1572166c561872107ea362c55d85b7155e0afc105824a828b2aac17b8ef9062a041c3278145021e04445538aa9037e04ec391879f15793be6341834915692af607a855d08d5051655580f50d0a41f455682f905e2181c32792d10cba2b0c22281450f2e11920a2cac3154a00d4013802d0cde19cc33882831b7a1bfc77c8aa3052e17cc55882bb041a09ac2ec8abd08aa347c07084f3028a0482968caa515561af42b28ac10ab61a0c9528123259f13244f452cd9fea08841545011806e008c8084efb9df6050294ac05925294b2e35e86850d0e017c21b83ad07a94b263c28435258f00541ef52c586b207541a952c383e2159a960c67d0bd60d6295fc22517054a8601092a093df11d44f750278c0e409a418c831102d407604980911cf53a4e3048e9290630d84418433d811a023c19e4e938a1a0f348e04c0b8c023a4a603d01d180d2f9e5f38c4b0326302a95ec55109fe13f295dc091011e0dfc4d94e9b8122023c74d52b9831e079a8d6c6132359431e28683cd218e3d32956c60d19f9485e8978275234144be01c8187230543a604880931d013f7630583d31fb942be2bc822f1e993d963428f6496a30d443404b4f8d0a1a1c5a78e0d16a137d622b8e5e9b870ff459649cd882a17c24ddc4bd08b212fa4c5c9cd08c2267a427c6830d0e43a44d848059fea0d4a317c0ef04be370c1588df505d914c633686730d063f641cb8e1b215d122e34286830ba9048e95692b30402080c09186830a62122c1a4816f0d7a1aec247ce631a16014c21d448b8a624acc0fb8851040207c4101866d0ce218bc25e85330a561a0c549866d0ce2)) (q (ReplayFast.packedGroup 6 0xac4033823d0e1e360c104820f0f6a0a0c5e6861f069e175c1a58fc895a3000c0078ebe8e931d245e14acf83be06e40db8bc3178a22cc9094acb958a1b02564c44115921e343ca8e2c95931154049806f036a0ad432880f70882187c31085d70d862b241f08db70f3211a42aa8b9d178a07040db81bf17a62f1c5e182d1065e03840ff864495932b141d183a51a3e2f542818fd2958f2a945e84ac380220ad432880f7088201a47044ac19fea2f3255bcbd11553057c1ff8b6c954b23e40db81bd03762f145ee8bd31f1e057c25084b316da2f5c1ff8aa51b6e1bd46834aa59f1e12b425a8ac50ec62a9493f8bca954b3e3c259834f179a2f5c0af8b6d07fe128425684b5011e01b45628aa517be3a543698e1707160e441a68bcf0d02097c176864f1dc12a965528fe700123ba2552c44f0b3a083c04482bf00da019c5628da707c209743c48db70f162f246c586fb0fe60c5447f8dbb02ba227403c8bc717aa00ec0db81bd03762f145ee8bd3011e045c7c784b5095a348c1a683b1007123fe07688f982ba2f1a3eec2c1088a0fac1f684a10966166c5ee86c50392188429387a70fb921460af8bd08b5b0a1413445a78b5a169a427c55d0aae317a40dc4ab096235ca247c4b70d010a760a5816e83471ac425e41458a2210c209fc0f11cae4802026c29d009a04fc55581a302c605745528aa70246129c2528abb158201c40a241a3853a04fc55a414583a21164587404d853a0be417b804d062a3be429682f70d06013418a834910a104fe35e82f90c0e123a026c1df0d7a15a402686830d0e46d4495404d83be013409f816d009e0be4685413f83be23fc0b8404d809a077c14e813f0d7a1a1433686830ce20bdc3038349064a0c7c40d8aa702d62adc7828aad03464b342b485b7028a12fc42741a38d0e0a0c14b8add1562068c1068ac91551206e0b2804d05ee1a0c1a4832510362b7c0dc806f03be19b43388af311f2128425e84bf028211646d58b0f0e6a075c7378ae1031e398c5624abd8ad2452a45dc45b117526ee3428e2e917745ec2df803707e5013614e8283009a2abc59d816502be2b9c57d8efd1cc62b3a026c04d117623fe17b829d1df205340ef88f98d061a1c953914a917701340ab815f10a32bb440dc1df10351fb60dc84a702811d66220855d07f611a2026c04d03be0a7435e86830d0e1d645538aa3010a039c2b48abf0cba2b0c15f84451b5a12848a54759809a1d640b287ec8fe3008c1f647ed8506077c35e81b30d061a1c2b487ed0aba1fc45638adf032e048c47c84c911fd1fc60ef86bd0ad2019c14181b9157a2b1432e8d0d15ea00ec15f8c368fdb2b645798efd16051d6614e866d0ce60be417b828306763be45698aff1dfa2bb4296c04f1a15013629682970cba214414e804d03be1af45538ab1157e022407a844515c636b2026c04d255114b632e829d1cc62b0a14ec13f0d060bdc14e87f1052e26ec1a483150eb20c7c190852d01da19743f68eb710a30adc15f8b4c8fdb03b40318b3715f61fb459f8b41011206e469488ba8fdb1a1c57d87ed1b3e2b9c58581a315b914b64dd82f70d060d243ac831f0a5a0c543f88297053a2c5c58a82b71d6e03c458f47598a5a0bdc34189bb06920c543f88297053a01cc09f868710a22b2c0b58add0316068c3ac8b0d15fa2c5c5d1855d16951d663f880730d060bdc4dd852d053a0a5c1a48851159605ac343813f15ba068c18a8283041a1d6458d8af715922c1a3acc7f100e61a0c17b89bb0a5a0a7414b834910a22b2c0b58687027e2b740d1818b062a1d645808b11174615745b14ac99592367a3acc29d041a0a0c56890df0eb21e7c5824ad183761fc4039868305ee26ec296816b0d0e04fc56e818b06920c5435e8ad121c61cd46d5814115c715a40a24ad183760a7410682f70d0626ec1a48315050615540a28ac902812b2e18a8159064a2b8c5748aef15ce03b415c8eb690a314b440dc6bd0ad22af2296c2f70d0626ec1a487f1052e023414e813f0ce60be40ae8acb03e207dc29683588a6314dc75e452d8d7a19cc0c483530a5a0c7c29880711036214412e8afb094e2cf2565c9bb0d060bdc0ae816306920c543f88297053a0a0c55e8ae915be05141068acb0316067c7d28ae09597414c0da81cf02822bbc564c71b1b7a437a4ddc7f113760a5c3398ac9033e0d62564c9bb0fe2023414e804105f20bc417b864f159238c40e6843d1bbd2b26343813f0fe226ec0d4807302dd06a60d48adc93772c64076829d0fe20a5c5a2820d00c626ec12e8b3b0cba01bc5ae8b61088a2b2c378924f16f60ff45648b5695970aec04482830ea21eec13581b5037a17645878b5f08aa2d6a4ddcb1901da0a743f8804100ee1bec3cf864f13762d5c2138b5b16ba10fc23283fd15934a545ac49bb8c9e19745ae8b61080637223f8c29d0082089409f82f905ee181c1548ad1137603c403c86f10e321fc45698acb158a1af409181450ad207dc3418349062a05745788ac71b3e2b22565c68306920c5435e815902c62b1c2b48b1d15951fc64dd80f115a21fc258ec14503720502578c091069e072c8598af1031126ee56889ba95e31af433686730d060d240ae833f0a5a386a568c29d0d0a1a0c32e85d10b36101c56c8b6b15a22cfc2db83ff16d12b460728ad095b736743788df695a3) (q (ReplayFast.packedGroup 6 0x94491b8209179a437c14182e106022f3a57ac0d5019e2b141278b1b065a053c58a8bc880eb16c45ef85b717ae113c5b68fb100ea2f740ee81d115e93ec65b680c901b609441088bc904c22f3c5e88fb1060a17241a44fb196da2f441308bcf072e0e4457ad053178d01d65eb84a917be166c0da831502821c8c3c58fb107ca01d400880150dce0b0415d8af517a544e606d8e289d172f241308e8b179d36466c88bce9f6312a41f14803862a48dc5e682bb0112036c12882111792008412b80c91a162db4401844f1f61414e5b680ed17a606d406d806320a60c543eb923704ae2f245e685b70b622f5c5ef844f16661bd492783fd17b5414e5b680ed17a6037406d8ac520a62f241308bcf17a23a2c5ef82c1217e2f5c2db82531fea48745e684a1103602245ee84511b593a2e06e80c901b619742d88e330c8e3fd474550bf836a0b0422790bf09522f740eb8bc51f56430604386e6a17f10d46d68089216300445e683e50b363fd2829cb6d01da036c10890771fda2f5c2cd85b117be113c44e8fa317a9404691b80891799402e14a83008e17043404381b501b61c2a7e9c31504a13ef611e8fbb8f76001c8604fb18b6e2f5a7d4c4a717853e9622d83f29f4307640a94af595ea2f32782c45517b93bf6162822104ae2c6c5e44e31820638c277cc43f074e1032774c2d308b6191a770c00d02753afe16a8baf08b600c40704d938b36364c5ed4ebd871e07a26c9c2cb179a02241628bcf05a62f7c03282ad01be036c07b84450ca21c4438487750e4e187c31085d90d861b145ec8bdd0aa613742798bc51f5605ea3eecbdf0ca2111407b859b055a037c25087dd178601940e28eb917960b2c2dd8bcd1fde1ed430f86210bb21b145ec8bdd1b263ec275cc1c500ca0c5c7368dbb1b8a1d14009824a9cdb00340078e6c9caf0b445678bca8fbb0f9c3ee4e099b5e2db26c9ce09094212cc5e1859b09e62f140a18bcf055a364c5ed4143855a0b141638bcb17a6083c18b81429b2703dc64841438496364c0a14e2f8ca244e2704cd8117bd240e13089029c071c3c3b983151ded37ae0dc81bb17860cbc5e94de7841a0adc12e82469bbf2f6c21f8441088611145ec8bd717ba2f7c1d984b322553756562843f0882110c5ec8bd717ba206c91a4dc98722385a2d6c2af0b59370e25084a91605369e0e381bd17862f1c0ad8b0d961a2db26c6c4b317b9360e2218de69b0311145ed4d0783ba1b4c2f68c37a57a154a5d1cbd10e562f225cecdaf17912d8e0288bc904b62f3c4288bd10202059c5e3806700a62f540118baf17be0afc5ed8bc3037203d45b184010aba11145ec8d210942118c5b5c7990f2a36ac8a04b63887e022c07a8ed91a162f540118baf17be2d845e58067057e2f440af8bc30aba10040dc8d0496c316dc7c983ec96bf00740628d0a96b701ac08080e0969b2f1c595831500c601cc0718173064a0d041908bcb17a60af40dd87bb1d6e02240018bc9179a4a9414a864f05fd2d165ee84a317ba2adc3c08b2b01c60f7c008800917a201e419283210dea2f2c7ef8bd296832f6c0818bc701c603340648bd516f6100c37886fb0eee1e7c5da846309ba15542ad854b17b92cfe0dd82b30f752cce04482b91b752cbe0ae8bd096572f6c0a68441087e2f5c6908bd8964716bc8ed4b1d848a363403f4b1b84ba2c665e8832517952c561d88fa0962301bc562924100ee2f2401d8211008600e41d88bd48c370fec30d8b15179d186e07a83a9087e01ac0808b1117ba186c0dd81b9036e2f4c5e18bc5011e3a547488bdf0f3236dc90a83e1094216747c7832f1795186e07a83a9087e186c1f08db70f323a4230dc10101ea0ea4034843f0116157474887970f2a1e6c3c787bb0e6e103415681e90c360e2c6f58bde962303d421f855b08c61e646db8b10962b2c540dc885117852c5657e8069011610fc07a87bb0f2a03d421f8e9095fb0ab415782b1056a2f345e5924b17bd2b7e158844100d203dc22e845717ba2f640458adf178e06f46dd8db707f62c4256fc08b088201a41fd8afd1b6e36ec0e38ade961b0fec0348bcf01ee0984020807b0de21e046ce8b0d17960ac41058ae3048a2f7c18a845d08ae2f745ec8fe1242a071c0e184a117863e3c5e24b0d87f62f3c07b8261008201ec37d879f0df21d943788781161a166c5878bdf08ba115c5ee8bd91623128c90a4b0f979e098407b82b50ca23fd4175828517992c3621e80f71c162f6422b8bdf0ca2146e28d8468961703fc7e18b6d07f609840208afa960f0864108860d05512c161c88bd09607054c5e14b01872e2f4257fc6c50a4d2bf690a84a715bd2bee078807a8fb70a1412d82ea8f1b2b3c5e5821101ee1e343ca87db1b6e1ed4227806907fa11a428d859b1fea3fb45e682d11fde2f4c0e28bc304aa2b0e1928bd08a370ff422787e11c160f8c5618bd90a362b245ee426b857609ac7de861e95ef0b0c18282fd04f23e241dcc45507712bd691b861d863e2f42181c34b0d86033416682951a6e0c0c2eb863b0c9e18745ef4af1811242fa577cbcd15db0d3c5e24ae982ce2f42573cbdb159f167422780f70ca22b8c5b68bd102ce2f1c3ac83fb0f3236dc1f083e307522b0c2518bd9159e2f7200bc59d089e36dc3a283e1002e012a571c0f7057e097c570c3fd21ad2b7e0ad8bc295a7) (ReplayFast.packedGroup 6 0xc845e9421d84d22b1440d8bdd043a086401b802107da2f7c5e682bb01120204066845317b217e42ec85230dd3342c5b645238aae1114031840714be36d476a8def14d2296423485230dd109a601b83ee843f06f46c141b58bb22f32014c209006e0084562859b00520c541869067049e12bc5e58d0d057e092c5b68d9d0de22f6c0408b7b1bee2f545e4859707aa0fac690849101be033421b865f200d00a65ed859b006600840308ac5010200a45e1815320be1ab410f8d231ae62f345e48bcb1a1a2db456d8de68053166c0da8029010208240178061057e09a4044808b179a2f64161821308a62f245ad8b6d04ba2b6c1234269857e01942228081041201846dd870f0e8a1d5c3da824b062e2f445e982c707220e2436186210c9e0bfc141827504d22f32014c02f0052071c0dc81c517ba2f1c5e984591fb105060e2806501022c6c6dc86f10dea1e0438c814102761284006801515ea2f7c45d8bd708821f84599859b158136e60408f0296370714032808100060024002804102762f243918dab04421e2c2cd87e117ae16fc5ef8af5888a0b046dd4a1980ce2f3404486f10f762f4447ccbd3038a2f0c0dd88f892630d3c5e64803871e49123a9c45b00c20b245ad801d1a191d2e5ed808117962f5c105804b0e961e7c5748bc724aa1d643288edb179d1c4e5998bcc80fb1d2c6ce878b0de20f84004807c865f0ff422787130392071c0de8bd317862f1c1638b05065e166c3a9432f858e0ff4227832f0ea7040c04083050c9e128c2ab893107c50cbe2ce8bcb065e421a389c3fd0102113c03482bb0112030c3dd87111a521bc43c587530e2616745e58221210e2f2418a804100f63bf45e184a9258e3982389c0890576113c03480810e221e2c3dd86f107fa1c4a3a9c06901021c443c587bb0de20ff42cd87128e430fd46dc426d858a0c04141830508aa10d45ec8e0b0f0636f43908bcd05761764136472188aa2f64705878b0df60ff40408295246e2f24020836d00f62f4c58d82c117860714375446b8576286221ac59b086a2f2c1629087060a0c04966860b0b9a0d0c5e844358b361104040806900c216745ef845d0592191c2608e750bae1b0c5e981d91c3a03845e6808f041e1d4c5e241d9857a01b45e181c5062e42b41c5836b0ede1dc46d58ee10185075621a83de80eb01d40e9c3b3100501d68618075036b16dc5e5419180c20ab415a819080eb11641f584b3178612ac25090c30b362b145ed8075010216bc4038bdf057e324475c8bc5069a2f4a0c8cb5b179d01d65ed8445175e2f7a030c07516da01845ed80c91db210045ea407580c2101c5ed406180ea2f2c5ed806108862f740ee8bd303b62f0c18b81d1178e075c7d580810aba3b5c70f87231be61e7c327846a80c32f6c0408721178e01845e981d903aa07745e18bc51f562f740c88dd880c32f6c0408af500c21c845e380751796019c0da82bd01861cdc0e98bc303b62f742ad8d830c9e07a46f9c0c901b60e2c1c78305179d074e03a8bcb00ce2f6c0408061036a0af46dd8745062e092c00986e680c32f6c040806117ae01d45e580dd0116021c05c8bd9178a0ecc0e981d517862f4c75c8dd589420faa390cbdb010201d45e581b5039a072c0e787211785020607880f501012bd62cd806117ae03741f68f6710070eac21947fb80f200241f047ed87ea3a3a030cbdb00c22f0c0e68bc703b62f742ad856707f6128c0a58a508e432f4c5e28fab057a0c5c860406197b6110403a8bcb094e01845e38ae90396073c5b68bc517a603c43fd406197b606d407a855d00c2053e6d587351cde0d7c0f4406180ea2f2c3f68061029d086e4288b6c829f0c5c5e940d581e603bc040cbc715d22db2030c1b503b207540ee8bc31f5601845ee4075843601d45b68ac3010101d606a821b039a2f1c076806303b62f740ec8bd300ea06d403b86f5029e48dc5e68b330e17110c5ed414f9586086a06ac21b01b603540678ac50082010c5e48bd50422094c12886af065a053c58a421b80ea2f0c10d8bdf15ea2db439088030e15367e30e8bd29b2316dc1294721978601d40da80db16da1c2c0768dd5028234a437b807f00ee0ffc0208bd720ee2f2210dd13915ea42a410d470b978e073c5e981d117ba072c5e280db0436094c12891390b360c545ef8d9f08a20b04390870b0ee61ed40778d9084372f1c0e781cb043608641ad4dd596da128403a80db094a129c5ee8bd703ae074445d8bc5178e2f7c0769077100637cc0208bc895eb02045748ac502da0c6c1938af51d822d8257acae902da2f0c5e3807517ae129c57a8bdd09761564961892895eb2f5c040831b063e2bd410c8ff52272166c6ea8bde95eb075c1ad408181b60944064808080eb2bd45e1885100e92bd67458af500e93a2e06d825100420324685807495eb2bd42cd85b10b6e2f7c5eb8dd581923b645ea831515d22f1c5ed844f074a03d41fa90bf07c22f4c3c381d503ba34a47d58e6117b92bd606480db1f2101d60da80db16da01d47f682531fea095c5e48e8b179a0c5458d8bdf01120aec5e18bd1063e414c5ed8bc71baa03c40e58fab0dcd01d65b68063036a032406d859b0b6216dc2da8bdf17ae113c03a8bc303b2074c0ed81cd17a62f145ee8bc705821b1404380ed113a1c243878bd51b7a1ed4310864f15ea)))) (q (q (ReplayFast.packedGroup 6 0x2aa40ae807f178e1bc437b86f9071e1d443b687250f761cdc3b282ed06d207a4137817b088e0c1a05ec25f043502ee00b8bdf023604640604017816a02e408b8bc5010e046c08c80b7158a005c5e782c5017602f41908d2517ad0c865e58067089e16ec38440bd817602e400b8bcf058a2f2c0338117178a02d404380b70a4a1c244288bd111fe2db205dc117178a02e400b8bcf05862f341628bcb041e02d406f80b7020e00d46de872704de05ec2eb85d909ba10845ec4017802e2f2c019811902362b145e8832504aa16d492140178172032c00f801704be1ba200bc0d5016a02e406f8117178a021c01a801717ba114405d8b6d15ce2f5c74380d5019621d45ce40bb816a019c08b8bc5010e02dc3878d8b01762f5c7dd804a817702e406f803502920faa00bcd8101aa02d40338117178a021c05b8dbb0172037c01a80bb17ae2adc00b40bb89660faa05ac0b901be032c08b8bc50236046405b8035004e00b405a81c3036e07045ee8bc717a63a545748fd905a22f7c5b68bcf1796097c05d8bd707fe435a05dcac5017902e608b8bc50236046401a8ac501761b3c5eb80b903862f7405ec4b31a4a0fca05cc02d004e018405d80e1096e2f1c7e180bd17be38c45e78651088a0c84071840f17a602e45e58117178a021c2948ad2896f02f45ef8d81096d14a63678bd7017600d474344b7822e2f140db80bb0d9e2f5c01a8e8701722f2c0338117178a021c05b802d004e018405d80e101c6030c38f86cf17ae14a45ec8321023604640838035158a2bc45e6817b09ba10842f78681096e16cc1f946cf817a2f7c190802d004e018405d80e101c602e45e58117178a02dc2ce844f0d9d14a605e8bdf064200b401380610176038407180b91796045c5e280b7089614a45eb859d0d9f1b3c5e381b710351b3e0718ae91f8616e61fd90d716d914a62dc80bb0236046401a8ac50a520fcc35385a90d0114a62dc86c3017a2f7c225802d004e018405d80e101c602e45e58067022e2f140438119016e12846998bdd0386137c06187a70a5116e605e8bdf089600b401380610176038407180b91796019c08b8bc5010e046405b81070b722f5c3678d3311762f72367c0bd17be112c204802d004e018405d80e101c602e45e58117178a046c05b81070dc630dc5ee45b9817a2f7c05c8bcb0b3a296205ec117023604645628a69017a4b0434040bd8d9e02ec2dc864b0c9e018408b8119081e2f4c5348ac117b20c84016802701c2038c5e280b7020e0cc41ac83890716353c5e782ed0ec21c9c8358bdd096a02f22dccac5022e046408d8a6915822f642cd85b914b22f5a560c5ed06b129a636780bb081e2f4c08d8119158a169c8694a59864200b401380610176038407180b91796045c5e280b7088e206c0db8bc715d23f0c1fd8fa716d9206e55b92328dc7019c04388ba8d9f00b4013806101760384071840f17a602e45e58067022e2f14043811b023202dc0838035158a1b3c369868117ba070c371879397b211243c943218176046c08c8035158a0c844038bd6864300b4013806101760384071840f17a602e45e58067022e2f1404380b7020e00d440d8bdf0b3a2b9c2278bcf16b63f645b68bc717b606dc5e880c30e1e1bac19083910e3e1ed45ec8c5102f61b0c26e86230bae108240dc02d01722f2c05d802700c203842078bd30236046456285a714b22f3440d864b0c9a19742f68bcf17b62f6412f8b6d15d2186c5e3481b8232046c2d3803500661b3c40d86810502191c2c282f90c0e16441554a59822e046467f46e38bd21b8a50dc32117a102ee08b81190b7602ec1ac48bb83861e4e061871f20d51cbe22a8bd8817710f42078bd3016e02ec5e883e186422a9205dc43d019a103c5e980b91796019c08b8bc5010e02dc56280c30e1e36ec38f87b51b6e02ec5ef872f08a62f5c5ed859d07c20e945ea8ae7179e1e4c2eb861f0c9e2c14182479380660a0430688b687c310f41fd83e08e5f045c5e28087016e10f405c8bcb00ce030c38f80bb17be36ec6db810717b241ac5ee845917ae16741d48ab707c102ee083845d08ae02ec5ee46e38842123e28184f885773e9415d848e8b8312cc7d245bb81022f6a292c119022e1144227844b17ba2f5c5ec8d332469103e08b836302320d5205ccac301710b062dd85c10d0102e60198250816f02dc15680330172094205dd06b17b102e605b80b917be0b046cf40b9816e0ab40198e28816f02dc1568107006a007c013802d006601845e582bf057a0ac415b8bdf17a62f3c5e680b901c22d6c5b69177069e2f1405d82811a6e36a45e48f9b0c8e2f74060848508422f646fb8a1b20d5030656285a681772f2c15b8bcd057a2f4c1a78035005a009c00f917701720afc5ef803300c22b142f580bb17ba02f42409145096a048205ec6d31a0e12142a940bb97960adc5e682bf17be17b45ec85d7057a2f4c1a78bc505622f3c01680b9004e3f645e38bdb018202f408380350ab6137c835872f0f261edc2078525075212848958bd681732f2c15f8bdf08ae2f6422d8bd7075211745ee802717b60adc5e682b1179e0af45e980c1017602e40838035003e00b48bb834f178a137c83587290e5e1e4c2078bb50bae2f5469b8bc904161b8c0208edb16d9206e36785eb0d010aee22b85e91fc509a605e81c9154a) (ReplayFast.packedGroup 6 0x45c5eb80b517960fec016802701722f7c0598bdd23b22f3c0a18ae916da407c2cd8017178602dc03280bb0b76048473481c517a639d432c921507be2f641d28bd508462b2a0a1c0b917be02d45e580b317ba009c01680c1178e2ba48ec8b6d04be2f3a060c0b917be04842dd80bb002e2f0c05b8107200502e60598bdd018216ec05d811717ae005c5e180b7020e00b40308143179e2f6c05c8bc703721f8c5b68b5b08aa2f640458784817302e406080b317ba009c0a18bcf17b602ec00b8bc3016a2f2c2dd80b7022e2f5c2ce8eb917a600b45748fd1072a040c1fd8b6d08aa45441828fe704ba2f64327878917921ed414a81b50c3d02e65ed811717ae02d45e5859d0b7602ec00b8bc3016e02e40dc8bc715d216e20a1c11717ae02d45738bca818302ec05a8bcb022e2f5c00b8bc3016e16ec0608bdf0b3a3ae45e982c7179e395c5ed40c1817602d45e58017178602dc08382d5059e2f4c5e681c5062e389205dc11717ae005c7d440b58176005c5e180c105a22f4c0e280b5178a047c08e8ac51b261ab492140bb802e2f0c08b8bd7094e03041628bcf01aa005c5e182d117a607141658bcd011202dc08380330175030605a8bc5023e00d400f8027005a00cc562825104a616ac81640b3806602cc5e580c105a23f4c06080171786071c08b8bd7095202d45e280b7020e16ec6e28089126103065e9811717ae041c00b8bc301823984391878b1b5602cc5e581c70952019405b85bb1b8a2ccc85840c181662f2c18a80171786071c08b8513016a2f1408f803304aa09448508d928167045c5eb814317be167400b8bc3095202d45e280b7018202240598bcd05773ae41a78bd2818316ec0604143802e2f0c0e3811717ae12a405b81070b761e14090c0b5178a00d4044808b179a2f6422b85ed030e1082060c017178602dc0e3811717ae12a4083878481733c4c91883e4816b045c5eb8017178602dc0438303179e035405a8bdd089a426205ac11717ae12dc0608bdf01722f4c369802d06062f3c05a802700c2035415d80e1002e2f0c0df808702ea019405b8107006a007c384872722ee05ec09084dd0902288205cc303179e02e45e5801717860c5c0a1430381822f7c05c8bcb002e2f0c0df8087022e2f5c05b81070b762f6c2208bd121321b9c5ee8315062e37245e942bb81822f7c00b8bc3037e021c08b8bd700ca02dc21e845708ba1c445ec8bdd17b61e2c1d484a907f60f7a0a1c0d50b820aea05ac0d501822f7c05c8bcb002e05d474e8bc3037e045c5eb80b7020e00d403080df05aa0b3c5e98bcd062e02d415d817b089a111c26e8bdd17b2108431e8dc10aa5030605c8bcb022e2f5c18180c1022e2f5c05c8bcb0b3a005c5e182c3179a129c0a140c18b76045c5eb80b917960304181cae7179d030600b8bc301722f2c1818bd1062e2f4c08b8bd7089e06fc05b808700ca1c443c5870f0f6a1c2439380c10b3a041c01a806107220e2436186210c4605ec32785d709ba35b45b68305019a2f6c21085ef9c162f62181c11706062f5a060c11717ae113c00b8bc3037e021c05b8107062a16ec37340b98066030405c80d516e22f3a05cc0c10b8200cc05c82ba8b83045c5eb84b788822f6a190c6d3144103062dd859b0b5616c4060811717ae2f7c181c44f0577005c5e18087037e041c05b86e68183045c5eb8bdf089e005c5e181bf010e019405b8107006a00cc030831501822f3c06a8251246e1c24387871101be2f3439387b50f1605ec26e8faf08422f641d485d920d60f943118bdd09423b3208bc017178600d456282bb038e06fc5ee8bc508b2045a15dc01717860aec2f78bcb17a20c5c5e985c116da16cc190859b062a019405b8035003e009c0168061158a1b3c25b8bcf07222f6c1c480810d861a9c8bb830304ba2f242d485af0d022f7c08f8bc5010e1c3c3da86230bae34da181c035005a009c00f801717860aec18b8bd3016e0c842cd85b30b822db4367831500c22f4425b8bcf072245dc5ed8081071201945788bcd069e2f140908087090208f4387820b0f6a2f2418183ea896f005c5e185c116da0c842cd80b7020e00d406a825f0dc6116c3a38d29096d1b8e05b80d50b660c842cd85c116da097c5788bcd002e2f0c15d831717a62f7c3718ad3010e2bb2371cbdf0ca22f6a367c2c7059a2f3c5e680d504be2bc22f7c5b70641170600b8035003e01d468580cd07d634b424084bc8b6701d4294cbdb08862f72292c5af17bd12de6ea813c864300d419083ec881f193c3288e7517bd0da604084648643005c5e180b7020e10f422c845317ba2f645ed81c7011602043c2803509420fba15dc2bb08b22f7400b8bc3087a071c5ed8081020e02dc2298bd901161b9a15dcbdb05760c1e03a8bdc8577020401a83ed0b360fac24084a1002e2f0c05b8107158a071c2218dc5010e39b45e28bcb023a0b0210dc07b000e091208bc11d023e201a060c2c500663f4a05ec45908a62f7426f8bd88177371405cc31504a902d639687730eae1ca43a2820f062e437c12282df1c99005e05b8107006a2b1408b811902362f1404380b9016a005c5ef82c905a62f3c5e580d500ce02ec05e8bd70b822f7415d8792817b02e400b8bdf05922f3c1698bcb017a019c08b8bc505aa2f4c1678bcd041e035405a8087016e041c5e8815f16da)) (q (ReplayFast.packedGroup 6 0x3840368bc305322f3460786c306e607645e94299888201d45b6808100c62f441c88bd311f20c5c136cb330e8a3bd2110c44100ea2db41fe8081060e018c15f829f04ba2f245e8839707222f1c5e981bb03222f3450c8b331b6e1fea0c8c2c3201505065eb8bdb0cbe2b14360807516da11040408307084622745ea40b385864272025cbd7060e01d45b68ac501be10f402586bf0282064438e830517be2f6c327822117962dcc966826d0b6a0a645ec845517ba0cbc5e68af701661a0214cc07516da0ff40408e0b1b6e1e642324221850610f403a8b6d057e0a7c12e8bc9052a2f34197820f08bd06460a0843d060e01d45b6822117962c045e380ed17b606445ef845d08ae0a645ee8bd91b6e022c7ef8333960a2f4a0c8c07516da0afc14f825d17922f4414a8391179a23e419786eb03210a7e03a8b6d01022b8214cc07516da115c2f78bda8443050417b86bf259a16c45ef822117b509b691b87eb0551088603a8b6d04da2f741978bcd063e48da0a0c30701be38cc1808bdf00ea2db45ed83fd0102193c8a8843d00c60a645e5822117922f441cb8391178e2f4c0a081bb246e2f3492786f516650a6603a8b6d07fa10f415f8bd1072e0e445e38bd303761bac5ec845517ba1ffc362879d0f6a1882110c7ef0441012e06f8ac500963b7406f807516da2b2c32f8b6f05320a7c5e68bc904ba2f2c5e88d0907222f1c5e98333160e374222fc26b17ba1764397404b860e2f5c03a8b6d158a2f6c0258e3308ae2f64705878b0df6148c0208ea11791012e21e8bd700ea2db41838bdb01020ff43708b81158a2f7c0258bcb08be2f6422a8bdd065e41d45e6445f887a2f5c183807516da2f6c1fe808117021b845ef804b17962b14204845f110a09b2291c3fd15f50dae201813f074e2bec30886f10eee103215dc2bb17a50c1e5ed836b0e3a2f7c1838bcb0b3a2f5c2cd8f6717b2112c038807516da018404085230586387417e830508b20a543278bdd1792097402084070aae3aa457d452381020dac38e8bdf060e2f2c2ce8bd70b363d9c5ec808b057e01d45b68bcd0bb210d45ea83ab0a9a0fbc86180df17ba2dbc2fa8522886b1764225804308060e9c3c88b090b0e39ca1b5c3071796166c1b5865d05e62f7c5ed82bf0b3a2f5c04080611b020e2c03a8b6d00c6186c7b3845917b22f740458b0517a61b140e4920b01850dae1838bcb0b360dac719830117be037c16382c30b3a2f345eb854d17aa174c2e783ed1ece356474083a317b22f6c225807516da02042018def16110dae1838bcb05de2f6c141859b00ea2db42e985cf0b0e0dac5eb859d07fa10d45ef862317920a5458290ef0982190c22b8e808c470974105804115f608ac39f86f886d7166c2e785d3060e2f2c5ed80611ece186c22c836b08b62f7a1b5cbdd17b210fc0458081071601d45b680630c1e0afc7a29129160a2f4c36281c90e1e1dcc1b582431c4e24ca30dc07101c200c41f643078b3601d42dc8b6c85770e545e342559b1a2f0a10ec28505d507566858f930fe1074e15a8dba83233c145ec407583222f7c03a8bd703a62eba03ac075179e2bf44288bc317b62ba45e38081002311040dc83fb094e075400892c8832301d45e78afd17b602045748bc710a22f0c0dc8065088a19440c88bd70eb2129c5b541d587f6188a0c8cbdb088a183c03a8bcf15fa02044288bc317a206445e581d50112022c0438bcd17b22f146908f670942166c15d41d5860e2f6c040844510a22f0c0328075179e2bf45748bc7037219448a3419197b62b142db8b611f26418410e83b707e2467412a407596be064403a8bde83232f6c5748bc700c21d4c3678bd70c362f6203acedb17aa04045748bc716be2f6c68586e900461574200819117ae01d45b085670dc506465ed8401094211140408ae9178e21445e181b907ae186c1d281d5032212ea374cedb17aa21445e186e9094e12941838bd68dd32f6c2008ae9178e1574222808110a22f0c0dc8a510ace01d45eb861b074a07540c8cbd908aa0642371c92316c62f2a367c45705922d6a311c1b9094e075210dc44107ea394a013cbd71796009c5e4862317be2b8c3a58b6c804f0ac40348081087a033400b8061159e2f7c22b845d17b22f7404583a907f6009c38787bb1b76362c3788db707be370c18a821b1c11009e0de8bc715d2128c5b680272429188e16b8adf1619170616b8bdf08ba2f741048069010210f4108821917922f341428da7103116ee10e8d9086672f441998bcf02822f6a199c2b904ce02246f580ed062a01bc031801705ae0ccc1308bc91c06084421e85bb0c4601e42028bd500be1702311c43d00de005c01d804317aa17068a6922117b2111c5eb45bb8de21db477b4333979e18745e98333011e26ca199cdeb062a035400b830b1dee1dbc3b986f51b622c441998bc28b73421c5ed831f97a2050618a8325063e2f0c0a08bd2889f010407192af00f62f1c1308103179d0f9612f80d51c210c0e5ea8043080e097c207813f036b3d9c5ec4143978607143a4412187fe1cac8278bd3064a2f0c25381c52591045e2e780c18bfe15d42cc40bb83763af205cc2d30b62414205bc3ab175d02d60de8fe081670c6c5e84017822e2f5c25b8bdb002e03045e34017828616ec08b8bd715d20fec5b68017004f1e2c37d807e802f) (q (ReplayFast.packedGroup 6 0x97c06a808117aa010c2018e0515a2022c2cd81b4810304fc5e6809117b601b40138bd700e2012c03d8bcb056201d45b680d500c601841d580811b76022c5ec84531f6603845e982cf017a1f7469040bd804e2f5c0458bd908a61532040c13f179a02445ed802717ae01c4025806101020fb47d980e107d62f4c16787dc81031d140138bd708a62f6404580bd07de166c04040bd80ea2db4031804b01aa01b403d8bcb0562009c5eb845317b2022c384872704be11645ee8fe10ebe2f6c22d8bdf0ca20bb41c580df027e2f3403084a102862f4c0ec86c307120c541a78245178a004c05e817a83b31284025807b17960ac406a807516da018c036802717ae114c5ec808b0e221edc5ed84590a4e2f720a1c04b00f62f2c15880d500ea2db4031806d004e2f5c2298bd901161c443db845917ba2f6c22d8aff17bd04fe5ed806d004e2f5c025807b17960ac403a8b6d04be03540318089041e2bc47f78dbb0b361d5c37a812117aa0eac7b3907917b23ed45ef41218086100c57d408180da012c03d8bcb056201d45b6825f01aa018c7de406d97b61c2c5ee804b00f62f2c15880d500ea2db412f806d02862f4c0138bd700e2111421f8bdf17b2024c74a406d804e2f5c00b80611656054c2598528804f2f6c1eb804b00f62f2c158807516da097c06a806115c6009c1fe844117be3e9c2cd8081179a024416780e100da2f0c09f8811024104fe0e281d917a5020603d8bcb00ea2db4025825f0562110406a83fd1f4e166c5718bdf07ae009c107808117a60b5409f81d917863ac40478bc503862f7436990d307ca175c3aa826e83b3005c0308ac5037e071c0dc8bc517ba2f1c73a86590d8206840a0c4eb031104fe03d8bcb0112110403a8b6d07fa012c158825f01aa04860318da0810301ec5e5820f0112110403a8b6d07fa012c158825f01aa018c6d0844100ea2db41fe804b00f62f2c158825f01aa2c740e28bc3009601ec5e582b101aa0c54563407b8096035403a8b6d00c6020415682d305960b445ef8bcd17a602245ed84450ca204fc5eb83fd00f62f24108878d0242166c310861f0d8a17645ee8bd91f462b243908bd4824301d45b6804b01aa020415682d317be0b2c5e68bdb027e2f5c1fe807b17921114044812117a104fe5ed808105962f341698bdf01be012c06a807516da48842db8bd51ece10d45ec407b80820984142820d1c1e01ea040c08117b502e609f8bd08103012c03a8b6d00c22b140408bd7088202e42cd85b10b6a16ac5ef82b50ca205040ec826117922f443c6872b0fae0c94310861f17a60c6c5e185d70d8a1a040e28bdd0dd62f6422a84ef0971076606a807516da148c01d8009008601043f08bd517921e242cb82110eca08dc14182ea82831944220807516da0ff406a86f10df61e043cf851a817302045eb804b05ae01d45b680611fda2f2402082610a461be43b28b0f04a6170482840b3855e0872040c5b70b7616dc030845b20a1012e03a8b6d179e012c0408bcb0b6e16e2040cbdb179e012c038806101720204222843f17be2f64164809301c1020605c8bd1179e012c038806101022f7c164871d01c20e448c04081979e0c1c0598bcd056e2f6c040807516da018c0a080891b761d1477a83150e221edc05c804b00e2005c03081d917b2024c07082c717a60c5c5e18153094212cc57f8bdc83b302cc5e682b717b6020403a8b6d00c60504044870f0eae3eda0a0c0b901662f341078bd1179e012c038830700c202fc47c82c70722038438e830505fa024c5ef864f05062f642ec826a817302cc5e6820f056e01d45b68bd117b602045e7804b060e018c06f843d08b2114c22d8bdd17b22f7c05c813f84d2071c5e140b98bb20224388870f0eea1d5c30f846b0c9e0a0c18040b380ea2db405c8bd104ba2f245ed8081179e012c038806300c238740c880b3191a1164229845b0c9e0e5c1c88bd517ba2f645ef8bc717a6100c04582bf0376360a05ccbdb01022f3c0258071060e01845e8813f1c3a02e421e845908a6116c5e48bdd17b22f7c105808b20fe0afc6c581d9047904fe5e88bdb01022f3c0258071060e01d45b6806300c22f3404482b71b661d146c58141027e038421e84590e1e2f740ecc26920d22f0a09fcbcd0126209c09f8bd882832f34044808100ea2db403182c9058e2f7c5e988f915e904fe2d485af0bf22f7c2ec882881732f6c5e7804b00e201d45b680611c3a064464684530c9e2f545ec8043080604fa025c04b17ae0c1c03a8b6d00c22f6c04083fd088205045ec8e0b1b6e1e6405c8bcd0122387470d8bcb03b20884327846483b301b45e1807516da076437582bd066507660dc81c5057502e65eb830700ea2db45ed814117b2382c3c48d8b0882020405c81d917960adc77a82990dd60c545638bc283b302e4133804b00c201bc1628f87206102e6133814117b22f5c03a8b6d17b60ff4025806103b22f2c5b980b91c3617e444f8bde83b30c1c03a8b6d1c161e0c6de820f056e1bac38e8bd117be23e423582c71be105065eb8bdb088201d45b683fd0102012c1838063002e01840498e1b179605040ec8221179a0c1438e8bd1058e2f7c5e988f9166636dc3a283e30fe6128418a83171605088603090ad1c39076602580610126386c5e58bd708820204183807516da018c1108bdf0592) (ReplayFast.packedGroup 6 0x3c5e5801300522f0c01380e300ea2db40318da3000a01043738bc9062a00ea007c00f001a00a45e1802701c601d45b6807b179e02e41c580770dee1be405e87370eca2f1c17481b906c243ca03bc00f004e038c03a8b6d00ee012c0018080817b0e4c5e840b980f62f3c007800d00522f0c013807516da004c04081bf038e06e45e28bdd178e3f0c02586f10df636743cf80b917ae2b8c5ef8e17062a361c49840b9804e00a45e181b9178e3f0c0e38bdd001a02e41b486510a4a103a05cc02700522f0c0dc8bc71f8601d42038b6c8097009c0148bc303722f1c0258fc2810301ec5e7800f00522f0c01380e3019a01d45b680630f7636ec6d18f1b0de21d1400384a100fe091c1ee859b07e22f5a03dc00f001a004c030c0291786009c0818bc703722f6c07180cd00ea2db403187bb1b461bc4002804300fe1e145ea83fd09420182007c00d00522f0c01380e3019a01d45b6806304be2f3c0818bdb178e06e400987bb1b761bc46db8b7b001e2f5400480050dce1e1412184a10fc201867848bd6802702240438aee801f009c07180751e062db2006c0291786009c07180cd00ea2db40318bd3038a003c5e78bdb001a2f2c18b8eb700262f22006c00f179e00345e9807516da1fac5e48041004e00a45e18bdb038a038c0319237179a2ccc37a8db8801f003403a8b6d001e098412f8061179208445e5400f804e038c03a8b6d00522f0c5e981c5001e427c5e5400f801a01d45b6800f00822f2401dc211004e005e0658250801f00a45e18bd3038a01d45b68063004e038c6d1800d17a600a45e1802701960224001800f179a005c5e4821300c200ec3788d9d00e21f5c5e54071862e0912030c027019601d45b6825f04a22f2a01dc02701c601d403b8b6c802f00340148bc317a601d45b68261002e2f2c18b881e802f4044006cbd300762f2c038807b17aa2f6c00b8089179a08640458bd9004e031c9158bc9001a0c540148bc3038a038c03a8b6d00c22f3c09d8d8f248101ee038800d00060c540148bc3038a009c071807516da2f6c2018ff300f101c60148bc3038a009c07180cb00ea2db403187bb1b761bc46db8bdb00c201c45e78bd5024209845e490771fda2f5c2cd821a80e300a45e181c500ea2db4031802701c61eec37880cd018e031400b8ac500c22f3c0828bd106360c9c0368bc9161648845eb406d84222c52030c075063e2db201dc31500522f0c5e981c5004e038c066807516da018c84f8eb704be2f245e78bdb002700ec3dd8dbb0dce1bc43a2800500262dec03c824b17aa0ff42cd854d17ad00ee0138bdb00522f0c071807516da02240068bcd027632346948bd50dee2dea014c029029a01b4014807516da00ec5e585b90d5a018201dc02700da040c5e3802900e22f5c2598bdd037a2f6c221855d00ea2db42038dff0076038c0318923142a226412087ba80e300ec3c0802700da040c5ed80290942038c03a8b6d07fa11047f3921507c62f7c5ec859b0dca2f3415b8707154a05ca030c03b0f02009c0368bdb00521284065807516da2b142dc859b20de12bc5eb8ddf1f8100ee014802700ea2db4036803b179616e435686f117b6038c06380c5002e2b14203844f16f62f245ea87eb04220cb458a403b8f461bc4013806d02062f1c5ed80290942038c03a8b6d00c209745e48bd1080e15749578b7b09b200ec5ea8489191a165c5e68e0d056e2f5c220870707c223e2030c02717b6012e07180751cd62db2014c01700c2054c58c804b179e00a45eb801700c2054c01380e3019a01d45b6823f04be01c42ce8bdf17b604141fe820102ba01fc3788b450aa21b4c35585e680e3012c5e782b100ea2db412f802917ae005c03081531656009c0718ab71f4d012e00b806102a6012c50d8bd28097009c0818bc717b600a45eb801700c2054c595831501c601d45b680630376012c5e582bd1d6e2f24038859b0b3a2f7c32e807b17aa2d045bd8bd90dea3f54389407b8b2e173a038c02701c601d45b682bd1d6e2f240818bc70376018c44e8bd5191a09b45e6404b802e0184561815280532f6c00b806102a6009c0668075158a00a45ef804b179e040c0b98329063a2c8a014c02900db012c5e7402980ea2db4203801700c2054c01380e3019a031c0628ac502062f1c0b9855d06520c745a691db1d821bc40148039007601e2025c075004e0b5c5978104804f012c06a802717ae01b4040807108b202e45ee4071804e2f5c03a8b6d009601ec5e5825f0102050c5e181c517a601840df8bc5011e01c40e38bdd1d2a2f7c5ed86511f662f3405e82b101aa04fc37886f91b3a1d946d982eb0fb6166c1418bc91afa0fca0a1c0bd17b601b40138bd700e2012c03d8bcb056201d45b6825f002e01840a98315027e1bc46ce8d87048a09245e680070b36024491a8e5901c22f645ea82cf06d62f7a09fc0bd17b6009c5eb807516da012c03d8bcb04be04847848bd4817b2f6c0138bd700e201d45b6804b00f62f2c12f80d500c202f45e98fb3179a04fc2cd8db31b3a1bc4735413f817a2f4c0408bdb004e2f5c03a8b6d009601ec5e5813f1786071c5ee854d060504fe5ed806d004e2f5c03d8bcb0096035403a8b6d09662f74203855707ca1e6423140bd8102009c5eb81c503920952040cbdb00da009c5eb804b00f62f2c158807516da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4a27ac82111b609e488886850aea1f7430788cd05ca19543f2876b19da18d48878a8d11b20c2c83286af1e923e7427a8cea8ed7236c8888821113e233417287dd08ae183c2ba8093102623a43b5841f0c8a2a4c3468c86913f092421380c08ed71f742ba868504f208c41179177234200e47a48e5f023e3582322c821113219e4184867f06be221446c8f250c1e02f413c8601115e0d5c1b18e1705aa191493a872111d2444434d88cd04860b9418c86550dda1daa322c35f11c62364204910f0c8a2a3440487ad14c6239451e889e915f0d7c47183130cf219fc0ba834d21ba3044877910f144a227e25e88e0913322143418f25017a09e43008f4906a64b1416a86c1071213b434f8ceb0d01221634180bd04f22e24352830b20ca13d46758f4890ff080408248758c02160c13b85f290a309e471d41d596c216dc01b81d50196094a038c1c5062e326c03848298122433a413c0871bf1207e2528658903710fc07a80b51c6920461fe901e8fff27ac29089c48ff72a0c54a45158a2e145452a47f386e60d4a3bac7751a31005e00b8d0a8fe30e7c41047ef88fa12f23f6cd210b851fae2228e2e86473cb419147e39a5619623f0c089055e36ea3eec27924211f6e21b88c30861003e20d800e8faf0c0c2e147b7a4ee19ec7a647b584ee160c111451b8d4611d48a7851b1aea49a41e391a68f4f1aa41d5876107d91e7631a8ef28f2703fc6d747919e5a00e42c1904a8f1b0234151478985ca23323bad0c321491db63b687348ee7017c2cb8e0c8edb36ac32c4765860a0a8a28dc6a30a3635d215cc2bd0572327a3b0c5451f891d7e08c8fa08eb31a443458a268eaf0efc24d4755825604cc01c465b836e196a2fcc3f30bf101c615e8070802303d400847538d0e27ba3a8c08924e11d2e2228e2c8dc7036c3714749888e328a12ac50904a91d1e22087ec8037155400d45bf8b7e3ba239fc0e524791cbe17b922c8e5b00f492d472b89464202390c5fb241d009601880248e3f181c89347138a023cda14cc19d05311c4635492968e1717ec92e4709870247aa37cc06b23ed1ba61878ffa8dcf1a8488d46e5843246a2371c37723a5009600e80248dc3140c50b46cf949e296c28c8a568d5b348421b469d846a08e4109902483a713cc0e9466380b6359232dc0e7257119660df924c834b03a485d414183ae04440d281408c4713cc68f4621859e17b478f461f8c3e0ffc1fd83f71765187e30f840508022eda30fccd9080e2ec230ec5070ac116d6168825689df16d450084ef180116d627786830b6a17e487a461b8c0e3b122fcd2ad005517be1b98d588b7318341a88f6122ed16d62dc85b5139516e62dc89a88b8307fc79345bb8c0e0bdc19991268b7313bc4f284d7201a28022dac4ef13ca132c4d445b386160d4c7fa80968b5b093c11145a58d3a0f742d245a98d2618545fb8c2e8b4348ec74484988b1330441aa45638ae63d32294c5090ac5149e2b691e68a4b445427b451ba4d212fa208c0a7082113be2848569040607dc87a422984b6082c1488047045112e635684be896f15b4617903f196511ae286849688cb1854884903f0b41117e168835288a709fc111444f86e618d46ac44358b26173a211c69f1ed1103e112913687e717fc67e430786820db4183431b863645921f2c24319410f8e29e916487c301241e1923901310dae2b58663205617ca1b4c0b90cf6185a19cc50f03650cce11a82390c0e37b2194ce471cf5077619485690da60ca40ee81af0302372a197c4410fc50cb60dc81e6865314142858f7e864f196c3604325a3ae49cc0fd431f8b62481218ec6a70a6e18fc36a431b873a0e6c8ec86d6860f0c2c7a543039d820faa175c43b0a06108421942e98c263132169c34120010b2e02f8de885771a9c36c42b788923efa067c0c5019e081a14fc11103110a6608881cb031109be3138ede84db262c4e2426b8bee109c15442698bfe3baa12ac66d1a25094620d8ea48497160c05c42498c0209e41544241a4d61b0211fc6270dad08f63128f3c843b18ac746401b847a006c34786910d1236d410e86d68037006c11ec68b13bd086e2b98f208037086c00d89d2846f1834155401b8d22006c509820f00361a3c52742058a0e15a200dc5090d22006c102820f1532282a102c01b0c7e19043478691143e22bc4588a3b208614e40708205068245c2110c8972515006e31f86410d1e1a2400d86d91d5e14e445788b101c208042b4421d86fe287a00dc6d30d22006c1af837f10fe4164479421b8d1e1a343488a29151629fc107c5331ff9076604984551f9d074e0eb91e2836b3ebc210417b8cee19fc19c41439e5617ca09fc2f7073501be2b6858880db01bc036413b88ea49da06ac60b0b31031e0ee8550817b180413c85f68173106c75340818bfe1834015407b8c1a2a7203bc67d0cea0cda03ac44303921eea030c2d51fad012e0889222807703cc0e9402981ea3aca013c4330c1a34c4281843a8027190c32584570bed003e2ff8ef2801b00a403a816b001a009c0818afd179d003600684b70b662f5a006c00d001e2f2c009861d00522f0c01380e3019601d45b682571afe2f241308bcf020616dc5ed8bc717ae3ea43f140138076012c378875100522f0c0df8bc5001a003c5e5801300c22f3c1a78bcd174608342d6403b801a) (ReplayFast.packedGroup 6 0x9020f6c50b03d901ee4c3896f0d0601ec2fc8a8c908f211c44c4829908e20a2479c84711e5120e4238482910b211c442449b908e126a3c8c8470f21198e42386628eab211c3aa4323908e0c8a585c84723c10c6e423831a8b73211c2dc4329908e0ca20ecc84703b10a1e42382868afb211c2be4b09908e354210ec84704390c964238324960f211c75f4b05908e2c52581c8472455018642380609603211c90b4aff908e40b257ec847225d2bee4238f3895ef211c8a24af5908e4962578c84723410bd642382f495df211c8eb41fb908e07ea576c84723b12ba642391a283e7211c0f94ae7908e2efa571c84722992b864238d3c95bf211c71b4adb908e3cb24cac84713292b4e423917695a3211c8c14acf908e43ea565c8471fa12b264238fb2958f211c6fe4ac5908e36a2561c8471e1d2b064238e94956f211c6a740e1908e038201cc84700712a964238ce892df2a9455b807b151a211c30286a913b21c442fc91b30a2219cc337916d140603840528d6f086e0eb421083d5047e1c841a7896e956f01ec8a547af8c4e3c9413c867d0cea3a941ac81d30da90e36355837f1ffa42ac1c686d680f7261c5468aa51ffe211c3d790c900f619cc336866f1932280c4ec8531047e1c84070834f1a911ebe423852f1e321eba554c6830bf12a964c38a8d0baa1a0c2fc85d50d06142c1f94a9d946e3c92546c35f11b907b642381ec87e7344c1f98c989517211c35587ae8823211c80d86050a7236a43308627082207ea541c6051ff129fe3138605009a198203dc605255a02bc03d804d1a063fe47834a7b8a2240d253cc5ff250529a630680af0551298e37692810ca9296e423853114f5296617e80fd035d295635390b48c2f211c30b81871e82106c2fd834f065217d474a80a11155293e13c8e65017912761e9905d0939291e523834f0c2d291e2ff841b017217d42bd8e74947b3d0433d8503083602e41a784fa94771a0451bc8471c8d28a631a8f3c944f074c2f84a25870218f436b4a1f8a063862120d1650cda19dc8418187030a13fc27b8a790481286e31a904c9433211c0468add007233a450bc3c708d50e961d283c2942b3d5c11a4a13972e337c5c84a0b84862dfa4f7cf6b0055279630085f2939713ac84849bb8a023d624d4c10d135126ce22083de935313740bc49978d421ae24c5c27f06b125be02e91c2928b18047a18f4891a323444a2493d88ee33aa499c50f093d24c61c39272864b0c948eb8ede92470dfc11f48ff89a624f23ffc7ff180d23e62ec8cba91e7023c88347ff97ce065c0c68be28f27463c3ff89d2890b12145fc80f717e5121607480eb19791146222845108963392035c0511a1601ac06585b11fd901ae0288d0b01963fb4108901700a2342c0658fed00d6084400b85ab0d5e1e4c4dd80cd0192031418584850d022214674914b0ace28841bf881691d306e40e28c709037156c40d48bb92de0b7c52347598d1e1d62458c43f08c6375c04d48af8a0e127a44ccce9093922168ce8f94900b4394402449b8eaa126a239c473146d12163408483890a120c01c48178dae154a409c045032602623c4c43f01851da6222865108d118ae02882388a37172428d45e99d0a39fc2cc45dd8d4a1ae22b5c37f220a265c36b44f58d6a1fdc3e78c87050a1772178c68d1775027e40b8821102609e404f82f10cfa19d42ba857b1e924b1427a91111d4a189c44c86d5233243746d4907d17050bc604f882104f23c9439086350bd1027e41088db04f2443c2b588d906ca1a5c1788f250c1e1b244058769013e4b14184862b047a23a469d88cc8c57208413c82f11e4a18ac30091110f12004a04fc8db10420bc4792862b221e15ac46c869706ca183c364880b0ed21dac05e8279102e204c1c480e106a60d5c184867306260c440c4841f225e13b4466809f10a234ec1938d150f124442315c6390c5617a627a911085e315ac41082790c0219f42bd8353258a13d41c4911105aa0bc4330456b904209e4300881710260c2c832835306f617a45c1824901fa03843b5857b09ea444410e856b0be91dae05e84571e4917a6410827906160d4c1b1910f0bd23c94442860f0ed517a6410827920ca180440b88130b0615d42bd84f5222217a42fa86291b52214444fc057047117a62bd8575104209e4185835306f63d2483286010bd2226473384ed1e2922664748a9309ea444441082790c02205c40985f524223c94473867d258a103c2b5cb83082a36a227ac8e9104209e430088171026193c27a867d0aea0d4c96288e70ad62a4c44c860f0c2a17d48878381226e08945c1824901fa10540704899952620843468c87226e191616b92be8ad7236c41082790c9e23a427a867d06a60d8c2ba856b119a0b9432286550fd21f943e48ced23ce3f6c46c9105221d19164108279258a0d4c7a486011026183c30a85f5221e46641c091291bfa437483e80a7049113d646d8821017a3c9422b860f11d209e43009111102e204c27a88e70c8a19543f387e90f7e1fe47c08225170609248aa84c101fa03841c192c5222e0d5c5498185115d191641080bd10260b5c4288b8300ae089489b8a931132191420f91768f13236c4108f3d0c6a443c307889f06162364546880d0dda236c3c48654913f208479e8635221e183c2bd827906a622641b1876b99de)) (q (ReplayFast.packedGroup 6 0x29825e5c0ed03d12ec622c8f08951719f41de4a339f1a3f3489447ef8d6205343f748478a662a2a02bc057218d1596208856480af3a4c1e6850d0c12461421d8057108e42bc05880cd084234fa4bfcf9f050e2bfa4a5c94b146625fa546c45b097528ce5198bb1129623645f18bdc87a735741e94a3392962ec44be88d917ba28cc3459193151a2612517ca2f23fd2ec64a5897b09ae25ca46cc8d912e12ea673182aa9297252c2774b9ba18e0f348578a2f8462211a4a5ca2f129604ec4468bb2951b142476149d98c0a2764536c091011a0aa24ecc6050d521c445e589d9158a4a64070494b92963264410494b945e252c5368b9b21f229b426a8a8c97371a4423583bf0bb643f2536c6911466323c6ae8a39a0ae26da519c6b50fee1f3c3df8a6c929728e44108a39146628bc5cd851103ee401434886b5230e252c4cd4b9b965628e65178b9b02762ea44468a38975b14447b24ba98a223d945cd446b88ea11aa5cdca33248d29b62b785db17ae406251cc98f09a643e2519ca39145e28cc87c84d521fd28e65178a330c0a3b244c784d721fd28ce6ae8c8f147126c62b8861923cd252e3fa8ced129646fa4cec6b30ba1132626484d5099e26c2264c99f09922672517ca33145e2c445cd8bdf16221a1453684c9176246425cdc3d306be43fc26788e096232c4426b84cf138917665d48bad0bb22e6a5f1c60b1b11292e7318edb055528ce5178a3314961a4435a87f70f9e15bc2ed8cfb077e089453684c917be17848c84a6d9362133c4ce4a4b94da292a5efc35f21f213244704a5382622f7a51fcbe30ea928ce9238be717e6255441044739d2642bc529927688df11bc2394a2f945e28cc51f88210c1a3b224ddc3cd13752fce5958be78a1a1a1c85c4be3862209d41ac92c5053d2f7e0fb8f84947f28cc4468a3e9267182485143d38a1607dc09881ad12663e3c1e99175231928fe34886b50fee1eb43df8a33145e142c0fb86cd02623d6c23681ad126605d41df9045147e252c27146e18c120f243704bdda32e25c25edc5730ea52f6668f8f88919b0d7c466412d826a04b457d49938486264a49cc35f1709089e4848227127123661af88d8963b151c58e4bd7844a0efc2f04bbb87de0ed424b4b2b805620820c1c02d03051dd62b9877491bb18145dd452f8c0a23721bec37d16550fce28883f2882314bc208481381d6204a3b4c0f70ed11e9e3d38bb896bf03d45af432f81da0cba5eac53525851d8635487608ebf0cac3af4b3f869e4a123f5c2b50fd51c2606d870881e703cc59f4029837a00a25e9c2bd1d712bf68c08afc96bf11047484b01a3022c02578d18115e1178653485e11b992b1e6bd8b5f0ff9069604281a4946b0e0c1c08ac688e711cc51a4aef9dbe151457748e782e2239c7d04bd182c215a25e7c5030c1a10ec21880ad014e104c5708b0085770dcc15d49ed93ce134c4de48e782e6043c0b8457d8afa239a3fdc9ed0ff52f362a38e5089fb061427e84fb0cfe45aa27ec18509f9060e01a801f15e22b44138818301c107ae88581ea97970e0c93948678da6219a511c68d14452406466836112012f2602d803894471a3c3488a22978f00ac4b74bc58c1a3b2a5e1c6a706e6354c1209165177f1b5c44cc1d711312eee2868436976f1d547a7494b8a263dea476c94b06c223b25d9c6b319f129b626784d514d9094e7fa825282a312040a84385870a18cc8384bb18c16330a5cbc30b22b9094e5cb8252974700ac1034b9d8d0a15d471f41439fea050a5cbc2c505490546358815097230f4c57d4b818af21d523bac5770ee92c6606680dd040d0e1e355838716312a2630790708ff71fec5444b7f840608122a7c0c9019a153a110c30b06da00ac1104b7386160db4110ca971f0e30441104a738d0e11dc34041eb83d629ca1bdc37b16e52dee1be835496e70df40704b718a1a294c24c8497078e1d52529c50d08f22a943aa83cf093d227e152889f054d292e52984c914952dbe0268d9496db499c24c4b6b8d7e15a25b1c30b06da308454b4061840201822c4c4ff1e510cfe2c4833e8c83190431f80e086370dd418d457d86be264223fc47f0af9191632286548c6f3cf431b863915c2338c0704b6180f626ba3f7c52b0fdd294636785170a4229425afc61314c51fb63f68ef2847f0dcc11f9165161e345c0eb8f271aa52cae18581d706a9289e3138411225127be31385fb04de08fc71c86790cea289c1aa48dd85f6198203dc8dd1eaa01ea4c3c61b0d0e143c4f744118a6e104249dc6a90a7a1b6246ec987084626944c38b2b135a26ac46e893b10920dcc18d89730d221ad43fe87cb12162d7c4d386a714521b5c277860f0c1a298a5afc56d23d2479c277860f24c61b6a18dc6ab06820c6a5a6c7ab0dad1f163de87c518992d1635f82aa930f261c5958a8c9683032c6874b2f82fa0bd2595c07b1647143c34383f28ad71aac2b54b1d8a8a038258dc5390c8e1b6a58cc5390db12c5636c917f0dad07b676381ec92ab143c4aa4b11a336268a585c2a5055203f418247d78cf619fc3eb48678a72219c62981fa80f701ec1b98b1123020d1c5854b1180f62c442ea486785f6219a588c3731af21742192c7110649219e55b81fb10cd2c3e1b9916922c92c3636b86790fe525be46e893b86c224ea44ccee303120c4c6a342418a5e) (ReplayFast.packedGroup 6 0x489c20a81f2835b17fc2888a831d2e3cbc4f7866f1d761c84512834f14b104be28881ac82533dec0fb8955203617fc2888cc3025204bc44c86730cde204405288b291c3014c1ea48d987aa2f7c4a448b3a2d60872055c5110156444a44cc5ff0a22346c21d8eed08322f7a433c41900711d5e2ff8511222a1d5a0d6c12f102204a60bf8129035905162ff8415028920ae5528a3a84ab150431f904c835f08340fa820d04aa06bc6c7440f965e21420d7c0af0a2206bc17b8f27069e40f212ac255041a00ac2c3840f248d20465c38faf04fe00e2097c12f12911d5e20d8c76881f08340fa85ff1a86407420783710eae033405282fb020a26540b288b28eaf0dc480e85ff15c208744e6440f8a223dac339866706aa0bec0be85ff1a86407410e89cd161109560fe820c848300dc896423d84822ba2106c20d129608f44108a2904aa103c68a42558bfe09e412480ad014e16040468ad315e24b1451a863b082a17d211ec20d129608f412a910f0d221ad43fe86ed1042444413c85810eae33bc32a836305ae3c8c2dc83568eaf208430786151e7a345212ac20d11b108f6106894b0d66161c12a823d0ba11bbe13c8a8a84ab0834410424184fe2bc2106c20d178a0952106c24104aa1a1c37785d7041a416c6a981751132464c35a85db0fee0efc3d68f6d11ca23846ee89408483095428686871a2620ac12a86870dde175c7aa8bc30482354c4088b1b053e24f43ab85da9057083482d425597661bbc1068a99105627041b98867137a1ad43fe911d0c1a09548148a6290570834415486786e64604864866d22ca219c36b482b8b0e13545b0458b938213544d7420d9af61bbc10687fd1b1e183417b858b0c1e27c2377cd8b09dd1b2e2898ce689eb1ddc71a420d9a1235ec3fa8ced0ffa1bb43fb87cf0f7e1a2c27a86cb0ade406447686130dde471c7b992650ca603dc0e4820d088620ac40c46cb9b1623aa27acd8b1a1235ec3fb87bf0d1613bc2b790190d96245c345861309e92e5e77f8b97208134267aa8d088c2f106c05e8a4f0cf6185a6c5cd8b1b1f161c9234d8b8bfe3b2c2c38d8b1a11363613c8f230ed63e645704d8b933a18944f84d8984f23cf431c8a8a9b0f00d40c4409f86be027a54cd193153243aa65fc31108a52bfe3138db494b71aac1c386271d46296a52ac57b15fd28b62fd910d246e32fa470c93f06c22382511c37314a92046516902f1445168e2b685a288a7160c22945658a1215920a8c03502a116b612f88108aff15fc2d64ca38d0e45f22c0c5811945285e23c8a1694b7181c52d41ed8a1607b250cc6cd2295015602a8a18948f13fc2b4421f81ea087a51ec02b11d9185e30b8a471479204622088108b73023c2dc4a1b8a66286a6c1c27924c642425c1c601170609248e4808d01522cbc570876b0cfa28dc0bf8f48943b1a4450e4d818d0e3602597c279149e0d5c89d8457165d351e1b68d469b0318047bc42d184ae0b441cd4d75806606226b9c41d1f1135b655b8ae1073513ee047809309f528865108dfe9acb357441047d7819a19243eb4c558a6636d42d78c549aa32e8441449238d56248a126c24d04a522c607588b09a9f10743894d498d6646942e94b978c1e4832540c6ab06160dfc8388a8116992e0634286811702126224dc47509352e561bf85b2971f1fdc3fa87cf19da43d48878b971a2920ee41d8b95171d04b633d812d24bd0cd67c38a971fea0cd26a3c341027d01de1a080769a7b374c2f4433598220cd22d6c30d0b5934ee29e90429a6f35745884d338bfa3b12695c6a70ba5347e2fe8d889a332b4c93e4d0f8406454a684c96f09aa44724a0c94106c2238a683c627242133fe1b989ee91330dcc35491bb1dbe14f444c48e591ca33ee1b0894287c71aa41f14cd983de07fc66c4ce9883602f2135c27904d533967318edb05452c2e0f88201043909a620d82690bca1f6a126cff5049a2c2a671d1551bc9337e8b7839106a532ee3048cba94f315ec53c47658a063a7a068c091011a0314068876499b343a431d4a5194a201ea5d0c0c922f12e5641d8b9504b62e8265fc6270d4e1fb62bd87ec85270b8414947c58f8a406231ec3c9126518ee31e863b01c1168e34d82430b4642225f9c37723e10de635386010c6a1e7450d86d708aa0de42a549bb97e6175202bc9bb00ad321e1708c869637036c06e8379163532ee06b8598996b47cc32345238082148a06bc3b101ad00c601883d52381107e65a901c865300e420f8328996b19ec8db4be794ee1864903880895170d4c9628388949b3d9c72a85f091f7131c47d40d38b06034a325cf8b2245034e51b80d301222f9a321c0df149917ae33f8a8a8bcb032c066864a81a7190c51b85eb0bca03440694a8f9bb62a3a069c58117ce034c3254ca388323a9a27cd0db09f1326e3018598991b106474045d98bb240e2638c5970ba1314e61f8cc5062e32b25e9c0f517a511fe2bd914308fe00e261bcf6720f23d12610c03507a9303e0e88dca863f48dc18f921097ef2fdc5c94c0780460fba600d10d242217425fbcca907fa32b2009c0130be52fce69085af1e892f9e2f985f5012628da5f1cdd11f5a0e7a5efc05d07a92f7664a83fd192d2f5e2cb8b7691f3039c6cb45d991f2097c2ec48f9996a23e465f48e791ce0e72528c3eb0c3d1b3e52886cf0a2a))) (q (q (ReplayFast.packedGroup 6 0x32b4657844301c6033406580c50dce318407f8e311726018c403882700ea313c6528b93007a328423380e30e7e1bcc37f84da902f02dc6534811972600f40318ca1010a32b4221846701c622c423182890f2a327c4138075189e0d3c652480788ce32b40718e348e57348465546e7995e06f40428cad0886119c0718d0503be119c2b3889488cf32b40668b3b080e10041fd8b93194e32a408080f901fe0eac05b8ca117de31841f58cb10ca2157415a8467195e1b9c0de88070e5612bc0328c3888cf32b42038b93020232841fd8ca90802329c05b8cb1056a111407f8c610aba03e45f780850ca2038c7698c3900ca06e4233480598361cc63208caa8dcf32b42008ca7080e2e4c02983fb19520eac373472b995a110c04280e308cd1c360cb8d9923f11b9e0628ad2877317b41a583b90b4e41ca16ec2dd03d1192605b8ca88c83062c0c78c4f0222209231fd0dd189d18f65088fb905060a24640862f8c42327a314c34f189d16e67158ca48b031cfc5c944db81360a241a78c9e81df1e5439880ef0aba07a41728cc0898306044a244838eae00aa22bcf0b210a120a20ecac91052205a193d10308a502ae83e832701562a720c1c18301c206248f644159e4609e489d8a4f24c6160433c83571f32115c57a84c10b710db63008f2304f219f400943358d2e145c4ae4329830e0ca2192c3250c4e14ba180cb0b1c0107e625183f70e561e1c3bd84da83bb34740ee41d980ee00aa0e5c5ff0fb501de54b8f8704fa0c042fd80770bda072c33082fb11e641520e5c1cb00ee0db420e862e83973e1c03b830104fa0c2c8b68a9706da05f420a8b0903f2038203bc36d05a63e1c13f830b06021c2c402836d00ee3e1c18583010bf609f48b68a9706da17c43148639030a2adc1cf8ac3115506861a083011eae15d47c3827d04fe0c2c8b6929f152e0db41cd839d05f6072c0d0821d1ada3f2c0ec8d7306690c067c3827d253e0d041b6839b060207fc82a463986da18be1a083348c3b083495b4419964a2ab4590862f0831153e4558d1b0a9d1706359863c89231acc69b8cf888bf22341bf9119220a05fc8d7845f04fe09d4015445f8c122bec8d88ae888a715d485386850c2e09e479280bd191a2bc45698df51e9236349628d8919d629521c0c6b90d42173a135c60b0aea09ac060431d842e2d32181c5c1027d085e8818d8284031ed437741f18bf609e417b872f113e085c1888d8c819f229c0f885c7019e11e423d847508ee19fc33d820106060c7451881cb03120e0406f8a8b04ea2dc21c0c1f30dce489c22f431d863a0c0c06785c703e2080423c84750cfe19ec0158b1916821b9c44b8a8a863b0c0c067847b0cf6495c1e788108607033c2e381f10402172423b867f0cee1a1c2868b710606418c8e28649086e020410343038c722b7c42882350b62114a100c5c908f211d423b867f0cf61a1c0e78d1112a6059c1c0830315be080431f81f314a2124468988208403073c4a98843225248dc6bf8ba1054629e45d141f1819e07c4100861d063a190407083812399187623a8477019e141c24f861d0cee07dc23d88a70b9219fc33d86871c821c3458d806d246e0a8c41040cf8b8e20c481180ce906317244aa801d005e08e40688830982f03fc76c45c18b820d22609c231045e00e21adcad306b52f0e3408d23023a2c0a122c0ed00fd08a6105825b04520ac41224b9b821e0ec43314991841608a412d929a844f089c4c84a8f897e12ec23e854e950f06bc4a547fb951e1fec54344ab8956201a5c8c5111429103e1b9840f1b0509a628185ff19d209a25c0cf490cfa02f20d6c22f0c1214340d6875517352df6339835896eb097412d8ba71db632e2377c6850c2e15d43ee8279214e16045788ad305aa3d2496286ef19d63582258c4b10956348a533cb6314ce2ed25b6c7f70fea1eb46768b9696c710fc40044a98e321e04254844d258e2242597c04300f24a3c0768c64951f1fec54741cf839e0744877487781b60324182427384e60aa2181c6a10b5e21dc18147ed8c6a1fb258dc0df1c25235e12188d6946328c41aa4ae1803e308256fc10306092a661638d5894ef3e347e686d4913317f444c44f98a0a13e2386c45d0e19298e2f6864c94b309d42bf4a2f9456143c0988a2e947732d48944a358d0a0f241e8858f15b6221210cc22f043128ae3058579045e1662512c67b1fba2a924f7ce63086527362818f628d27146434a44658d2611924cac6832559252649e829f1c2922ce015905a913315d400946958d2a29dc81f913c87970f34499421188ee3db45b683cb15b62e02096cb910259050e1088142866b0cd43578b628f9b029c0824419982a2dd460b8c190b5a304a1e3cf810c2a36145be87bd0f7e0af467687e7185e194c32a851f0f990ef62bd83e708320f1c1de4135942e2b7c1e78135093d04be355812e909f421424b47b586160dfc791478d8a1a10c21bac84f193905ee0a690b706ea35dc515817b22f649b2368c6d122b11c86048808d054d179e731843a861b09d48d442198afe0c3410c87b48873036c06e864c835b14342c083c708320a6c21c412f86fe179a094c0910f1902be0d7894b041a14446c78129015e214402690b88253363c0d7894b041a161c09485870d6606bc106894b1b1e06b401285d10af64434312870b025e) (ReplayFast.packedGroup 6 0xd3462740298942001433e8467195a033419584b3195207fc4d9921518a2385c1d18cab06963b9c0da40038942001433e86790cfe119c65680cd0196031459d8ca500062fbc0148c6101fe2b2c5c98ca1056600ec0e081c5189e30e42598ca90e7e1bc43c0921519562f0c090403b972600f4042800508ce038c7028e07042a3e8a014cca503be00a45c98101073200a45c9810119420e3c15981bb00062fbc2338cad0aba021444488f8805306ec0018bef010a00142338cad01c6018c01e855d255e1bc437b87bb0e6e0ae432d8351189d000e2338cad01c603e407e80fb17263284630838f03763694014800301dd00a62ae8dc6800b32b40d58bef0076329c002843f013900160d58bef05962e4c07d8c61195a157423380e3000a39e495740058176128401d8ca703562fbc07d8c6105962e4c0148cad018a2cec01f8041183632040028cb1017e32a41978c39096a12b45cd40bf8076205a002c0050012000c05d84a103562fbc07d8c61195a157407e8ca10052119c15a876910461e6461c8db709660f7c65440bb8076329c1658b9303562fbc07d8c61195a157407e8ca100c600a423380e30192031459d80bf1952110405d8cb1056a19443b48011254a1e5461c8003007e010407987bb1fca306c6408ca5036e043c1988c4f0762198c278804a817732b405f8ca9088206ac5f782cb172603ec63080fd194200a423380bb255e091400180ef018e3292077c063037603cc07740bb995a06ac5f780fb18c2157407e8ca10052038c37b8737018e02ec65240c7819a1b4c1908a47018d02fe01d8ca7019a3c2201dc2cb172606ac5f780fb18c232b42ae80fd194200a4233803b165e1bdc37d87370f3e1da45b18cb119560ecc37380bf17960e2c1c78ca50da631446a085af1d6906ae27a8ca7018a033401480cb035631845658ca105962e4c2338cad0e7e284437886fb05060a4414487770f3e320464f8de31e3e32c42eb85ed1df232aa27ac0c5019a00a406581ab18c22b2c65082cb00eb2e4c2338075142111a621f8caa87732cec36041ab85962e4c01e802908ce32b42ae92af0de61bec37f879f08ce32b407180c9035602642318c1b087e1cc216cc64118350b2e0148467195a038c06480f901fe2fbc630855d0596329c16c818b032e063c60d8c4f0c820a7c65584dd087e13d45da42d981f22fbc65682cb194e03fc630855d08ce038c87087030e0a1cdc3cf8463017e39ba165c2cb195200a40668b3b075612ac1f542cb995a110407f8c6101f22fbc014846716be1e643cb8db70f1e1bfc0d58c1b016a00241ef81d3894e055c61c40b581f22fbc07f8c610356306c07180c9013202d40c5818f09ba071e14f8c4e8243328464081c71bc23ee205ac0e3019206ac04c8749100902762138caa807703ec63080fd194203e45c98cad19521104034846701c603340658043113a01e42cd86f10df61bd43bb879f0076193c3288cb11cea191c65285d703762ccc77c8c9f0bda32aa01dccad0f021d1c25080fb18c203f4650844100d2119c0718b3b240211a4655855503a6313c04381b701e600ec3f08ca519620ee464f4029995a32bc2ab802880eb0a0c148828919020b2c64f4029995a32bc221846700ea32a405a8bef0052318407f81031726328401e809d1956204445882d920f5027607f8b93007a040c6508121195a110c23380e308c641ec3cb8e070dfe1f7c14182890c5d00a60428069195a110c23380e3013a00a471a409d824232b422188251726040465082b3055e329464f86e70f2e1e3c37f809d19560ea415b8628813b038c06585ed1f72320478f8283069e209c04e4121996204846508101104a2e4a16ec4670dea1cfa090c08500d232b423382b50ca21da410f879918c21bd407f8580816b01d46548069195e119c65680fd01f6328463081211956022c05a8cb1056a194410f40b599560ea407d8c6101fa328407c8b9300d232b465784670c1e0b7405a8ca685bb110c0218b6320f61e643cb881b04c21df43c782af078a1f1477c40b59956022c07d8c61037a03f465080f9172601a46568467019a032c05a8c9f055e1bac10f859b0c9e17943238e8100f502d602c8cab01f6318407e8ca101f232b405a81c7053632220e3cb931c0e148c64040b5837a01a4656844308ce038c37886f70df602d439b879f05ba11a2090c1210df61e7c0e34121995a110c23380e30242118a26dc009255d071e2338cad0886136a090c0fb18c203e45c98cad08ce038c0e380fd19420abc64f82b5196203e45c98121195901d66568caf088601d44038cab10862fbc07c80fd1726328415a82af0dce32c464f87990dea048605384270c42329c7038120908732bc656844310861c143cf86e6908732bc03a880719560ecc06288251726040407f8ca118c20ad41578cb1193e17b46988fb90356140c6408c1b24c2084c5e44825995a110c23380e31cf22092418c79f08c5209e0c78c4e904b119c39f4807995a110c23386e70f321e5c37a878f100e328407e81010b022fba403ccad05660ad41578ca51962327c40b8bb509be18a203accad195e110c03a8bef01f203ec3738b9318c232b423380e3038d1b9e2338cad09b7038c23141c780c61e643ca86f50052000c03c4075995a32bc221846701c6021403a8c3900ca071c6824075810a)) (q (ReplayFast.packedGroup 6 0x26e32c8299189d004602d84a1195a0fec22083d70006405404d8c39097614fc29d80e1055a00446308161172603c43838c91038a313c652819d06de42ca04dccad00eb01d42ae815518c101d602d84a1195a0fec24484d902ae1dec8468b9280b732b41fd80031676267c25184a7195e30e4099812b026205540ed8e8918c2157444d805b0a0211dc185897f14ba01d42a88a6108aa1174658861914be185c0e540758a0201ec355821080b704bc2a440418aba155c6308caf08b2345a01ecc4f02aa196461c403b8866390c4b540299a162e4a003c659189d0016222844319622bb46574003800e2fbc07c8b9301fa32840018caf00523184656846701c600ec0028c9e8077018c0de855b0886022415787510fc2087c39b86f503d20b941224005800e2fbc07c8b9300c603f46508003195e00a463081bd195a156c22180050cfa19e433f80e316762d441a58c4f194a021c4014007800632bc0148c61037a32b42ad844308ce038c231879b0e6e079c01d8c1b0052318400380c90316063c0e3403b995a000c657802918c2156c221846701c601140cb87b1013100a60018caf019a03240658ac302062fbc650803b18360104394803d0052313c0e18193021605da01ec0410e02032406580cd15862fbc07f8b93007a038c04d40418192032c0668ac317de03fc16e8b928077032406580cd15862fbc07f8b93007a001433c867f08ce32b40628b3b022600ec02082150cc60e8c11c82330b0e165c1418ca71da248e41e240418192032c0668ac317de03fc5c9803d0206328423380e31c0e320439682910de61bfc04d403b8206328406480cb019a2b0c5f780ff1726119c656805b00ba381c6408ca70e5a0a446f08ed0800f000c002867f091e32b40018caf088600141a68ca506a2072464f800717de03e407e80fb1726328463087510ab60e3c39b8bca800f00141a68ca506a2327c0018caf039232b422180e3000e32840808b9300c60b745994007800a0d4464f834d194a0ae40018caf039232b4071828900762e4c07f8c610ab6001c75e403b995a000c657844301c6018c01e8d26800f000c6578cad0ab6110c23380e310621ce2001c00508ce32b40718003008231840638007194e01d45c98b2f00861bc437986f70e4a1bfc39b803b189e029487081e503ce2fbc2aa80fd1742328426e838f02f2329408680be814b001c6538467008201d45c98b2f0df61e7c37b8737000a000c63080c7195a038c05a8bef01fa32840528ba10aaa1da40f48cb1071e0c8465240a5816a2fbc0208c610076313c0c68c1b000a044c00380a51eda2b7201dc007194e119c020807517262cbc3788777014a001465680c9023a062486e803a816b001c6538467008201d45c98b2f0de21ddc0528c61000a32b4064818f016a313c655811d031213745da4075814a001c0208c61000a032407c8bef00ea063c0cb8c4f183604740c4804f1eda04da03ac007194e32b407c8bef02023284002800300823184063846721c21bf438287250f3e1d2c65880750ebe0d341908c391352313a03ac101014a01042338074814b062c0038ca7195a02ec5c98ead014a2fba05dc18b000e329c0028003008231840638467195a038c08080f919422fbc87087030e0a1cdc3cf874b196207742dc407599423184652839911e9001e03a8b9301f22fbc0808ca1000a000c0208c61018e119c65680e30192157405d818f016a313c6558029087e22c41a88001000e206464f40bb80ea2e4c0028003008231840638cad1cde1ce43cf80f301760eac5af8ca881e732b40208c61000a000c0638e6f0e661bfc03a8b9301f22fbc0718098818f06ec0dc8ca5017f1d7c61c40bb81f22fbc00286790cfe031459d8047008a320460d81130df101d6020807300ea05c205ac19705b10276253832e80eb001400180c902320c2c0a940418082329c06280cd01962b2c65080c915862fbc07f80748083031406680cb159632840648ac317de03fc5c980050cf219fc2338cad01c62cec0208c4f1d5a28440c982830522306c640811300b6198c11d83a30b0e2322020c0c9019603345618bef018a2b2c65080ff1726119c0148a108077137405a4029800a19f433c867f16760a240144003800a32b42508003194e00ec5c9928f0de21bdc37d87810e321ddc39b879f0e8e32a42598c39008219646528c4f2262071408e8c1b013a318414c84dd09e602d65da8caa813b15748718b6303164374655403b8006329c2508467195a038c08080f901fe00ec6508bef18c232a404284b31872157403281b90e1a1fac60d8cb1009e027438087031b561e9439b865909b20cb46278489031643b204ec0050cf232b459d90e11da2062c0c782830512313c59f8c9e8077000c65380f917de012465684a10e8e1e0c3c786ff0169000e6568003088a11043248cb080532d4464f40038006001433c867f018a014c01484bf07562b4a014c0ff18c203e45f78053094200142338cad018a12cc65481571836065c02288c119560eb45694003800612840028467195a2e4c0148c610aba027461c8119096605cc654805d211a1cdc3bd84d9091202ec0db803a8177396c737409d995a00a4630855d01c606e40a780418942010400240298942001423380cd0192032c5618bef0e7e1bc43c08719005230e4020c6590077) (q (ReplayFast.packedGroup 6 0x15463081d1009632ac223928f01e21bc437d889d0eee1e7c77c8bb52402184426e91d1196101560258cab000a306c656805501ea15745f7807f172600fc0038407255e329c37d879f018d01fe02a8e6317dd01560028055183501d639d878f176a0f1426e858700f6152202ec4dd0841012e0258bef085610a41dc405b82b62e4a02ac1970029012e0028c1b03360052021ce2300f100f61c085d4802b00540028c1b008a32b401e8029172500f620380ba802b32b46538401195a329c0028c1b21c21c0438b80eb091a397400a83e08053000c76c40118212065c02291f90e361c5409240099cf201e2003d28f1bf62d8a002c011017e001c61c810f195a00240ab8b93000a010a004c50702aa15a2003ccad007a2e4c0148111189e00246548007194e2cec079928f088a1bc465887190b7a128432c403d805200246548011000e02fc0b0856708b204440898035003e00b40198b3b21860fac23f8f751a62142401d4029800e329c0018029080a016a014c139017e00440148ecf1726013c10281368053001c65380bf0022000c59d8029195e07442af8cad02c22e4c00280f317de11148788cb1054220a40d4884f00a900a60148c4f00221554252881f0e4634a43d486f709b2122401e80bf0e7e010e56e8bee8053001c6538029195e010c0b08b93195a110c07940438272000c0214029827202fc00181d721ba0a7c65584dd0052010e29681708053001c65380110aaa05846568a67172500260038ca7017e00442aa83f7001212242838497022a00a461c84a7247e1e8c3c087190952485432c8caf0c7e32aa014c009000e122465383f702aa31840ab8b93008603b403c86f30e760e92004c0bf00122fbc01480a5187100a60038ca707ee129c4cf84a7027200245f783d7000e329c00884bb0a5614d40258c4f005232b2004c009195901063b6865a8013001c65383f70022155422080eb01e6118c5c9879902ae36dc90d8c38800f00442848cad000e32a422083fb00821e643ca86f5001232ac2138bef0e7e2e4c0ab81611872318425381b9013501060038ca907f61104008855500ba01045c9405d97a20042020c0f108c500261fd80bf002215546db86f5242a128c25381d3195e30e45c981550e7e318402e8bee800f02fc0088555075603bc0048b9302c239fc0ab848918720104656856700ea13644cf87a317aa14ac38c829f000d0026656800917de03bc002c4070e7e1bec3cf86f70e6e1bcc37f80e5017e00442aa84630886111421f8caf196232ac86e80930c7a313c650865b000a3182004c0bf000643c42138cad195610fc05a8b9301e2101c08c87990f2e1bd43c7924f00f201fc64080091b7e0a6c20680b70bb103be1d58003020e043c0888c39189e06fc0868bef008204f4391879f01de046665680110aaa03c420380c6821b0eac0878c390222313c0df810700221554020813d1b5634a439a86f70cb631840b08b930e7e101c65640f3802215549478dfb100103be76c8b92818f109c2348462817f004452481f7002102ee39f80e51d5502960878adc813b1174070409b8f021c641ef80150279017607a8003011a43c42138cab011610fc23187990f2e1bd43c792af00fe493c0048c81081a36fc14d903919422b040778ca4807b05845c940298fc61d1a008c01119f200a465380031a2200f47fb8cad0a5a152426e8b93251e1bc43bb8bb51956115454f8f8b0aa100f66578ff70079016e2968b92807b34443598029194e016c01e8c6080b705840aa8b9318721014252899e807b00a4653855903f232a46908cab074e112401e8b930086101407680790d9e1bc426e8777081500f60148ca702ae30e465684a50802267a014c00300ba026c654803d00b632bc251802880b7004401e914b013632a465683fb133e074c2538c3902aa1774325403d8942027404d8ca9002202d45c983ff014a34a465684410176318401e878b0df61cfc0d48bee807b027404d8ca900ba004490a83df19560e8c2128ae317be15e402d803c817711041ff8b5f0f3236dc37a84db07bd02d602e80031a15027604d8ca9021e044461c8c4f013a128432c87231a521e7c0528b9302c231845af8cac814b4234656409d821e30e404d8ca900ba000c2538029933e0ffc014409b80ba004459d8e0d013a313c04d8e7f020e044c0878c39014a15cc8a18dd30d42452a052c1bf07563d9c1f790c319561284657865909be2d9204ec01100ba3834304808f02222bec2f4809b802201747068609167633f202dc111033a17a2008ccad00ea00444d14041894212941f58459195d00460088ca900820eac24a8493195a02745c980f100b630e403a8b3b0aae32bc22c90c307d634b4250809b189e196469486f70e7e493c5f78c81011a12c45db409b80ba023c0888ace808302745c98cad002232a402d8c3900ea12246538f6d251e1bc438c80a50aba010463084a10135029694786fb0f3e1bdc3bd84d916c61284395409d800614b203ac0030802101c6538b9300ba342a02dccad00b6101c0ab8b9280b732b40088ca9013a32bc2ab813102ae01d45c9805b1a4102767698f6d1a5d01d66558caf0e26295c608922880b732b42038011195212cc65785571345004665680750022016c2508cad07f630e404e8b9302c231842ae89a2813b423404e8d2918c2) (ReplayFast.packedGroup 6 0x189c5e68ac51505044e4f48995226904465d68200817702ec0928111022615d42e7411399c2244c4d1811313d20d1c0888119022e4ad408989e9024235a418f41218006044408c8117256a17f409280c1149a044c4f489e304862dd44bd83dd027904660928111046a35f42fe8c3702860464725812117ad046608989e9068e04944a180bb13ce0b844f1811313d235a41f2897a822f02ec4f3812512860b84088811313d2045c09385cf02320c7a08bc1210176049408881391db6045a09cc0bb024a04442e785fd0b3229345ee8b8c824f250c05d89e705c204944f1811313d231fc121897b02330d0c64540bb824a278c088811313d2250c2fd85cb13c2268c489856d21121ef43dc8127027217dc2f882cf0c1e046405d813d9102271209cc11313d219d47b48ce0824f3384092811313d23d9c2e58235256a268c4f18347201a32541ee89c4802b090c00a412599c2044c4ff89e88243044c1a389e8823747a43e487e92395046634c911e817725ec2c3859b1286244c95a823504ae168c05d824307ea3212089c8e52206278467081d9035d044601588e4821b1acc8808cf8821747a44f141079dc62d4207ac8bb126903ce17082e3124103c61218003210e0b42077c63b153903b600e8bd881cb18c40fd854315e902ee2938f7d117102862cb85eb182500c6185833e803f0284145401d803e140c50a85031eae140c30280bb0062007420b8f890c464082063d253120d01f64a889f4803b01f43028503003902fe95b8b2681674ad40f1822680fb007c30280bb006202fc28184370fb603ec07e807d2136208203ec6050a0610dc21880590176007c01880bf0fb603f433080c70b62115c0c3859b016e03ec07183bf12d6193c36080e5170a01f47aa813680fb01f458f819915e501f60598b4f16a62d0c59c8ab3088e09741fe807d1bcd02ce0598b37167a2abc14283fd120502ce12d820b0562091c3a2876305da02cc58b8ab1168e2d240f086ea81cb2cc45568b25165a16b459040318c0a140c20d841f06d2092c1288ea70bea0ca40c2867b043a13dc050854e803b007480a8030818f181421b8ff10fb502fe0c08b7d23e902ee05d841b0a06181405f8f89003e1b043398fc922d609ec50380c71aa62082063cf550a06181405d841b003e02fc36086731f9209ec7c4916b140e104c86284170ce645ac1aa8ac9018e14bc41040c78ce63f240108033026e225c327865d1c02166c2d783d5051625ac410838b152e106430e88d0817f13cc7c440bb8c0a140c3608605115619c463b8f0b003e0d3c28186050fb603f407d87f0803f181428180bb003e13f4360804d017e0aac15280a71052198205fc01f0c0a140c3608f57017602fc14d88aa817f013433990270c0a0a9c1a980a71582198205ac94b1525007e05d86050a0613cc209801f0d8219cc026916b06aa0d6456480a70169007e05d8417082613cc04986050066007c1898afd22d60d645648ac5014e0aac2818f5720f902ee28184fb0c2e3e2428186050a4902d630282a705560a2c13a8b028163181c0c0850521724464339804d1ea2217470b8660814b0dcc10b404b814a012c4f640a5911a491a03fc27106de0d5a03cc47d1f3901d603b84ee80b715bc2b5405580ee06ba025cb230095013e21d80b115221e32025c50d0d0e344c47640438486000a002c005125d00fe7fb8d0b003e013c7d0816c805302a41534015868e000a004c5050981001e5778e50800b1854309892c800700545c98009194e101400380050012306c653848d002a05bc0a4829d009632ac0018caf08920e9c5c9803f00aa31841e187790efe1ddc37d840b056e1cfc26e8c4f11262fba001c007002a000c0028042800f32b40258cab0012329c1d38005183600545c9803f01e2100c947800711921bc437985550b0e1ddc03a807b176a14546574009802a2e4c00183ab005212841f58cad087a116465784070aae0022014c029002a2e4c65680f1009632ac00180b71962112c0028c1b007e101c03c86fb0f3e118c2ab8caf008712cc0b74029995a00545c98407133d0056014804b13dd000e00a800319520154630804b1956001460d8cad02b62e4c5fb803f01e2010a00accad1952000c02a8c6102b62e4c1ff8005183600fc0e684a1009632ac22380f1001201e426286f30e2a00540a98f8f020e313c0ca8126802b32a4001805518c2005402d815b17260ffc0028c1b007e03c403c86f10de61bfc3bb84a3195e128403f8ca71676051c0528f3b17dd029602a8c6100060734654804b1956001460d8813189e49243a4405b995201546308003009632ac2238555195a0fec02d8009800a306c01f80f1001100560528b930316128402a8c6119520ffc2518caf016a07dc654801517de32b402c807f194d02d665484a3195e02945c984a100aa31840fb8ca907fe01546308003039a02d4001811b000a306c01f818b00aa31840258cab19520ea4034808b002a2fbc046819f189e32b408580f100fe01e465386f1075e1b7c1048038816b062c02a8c61143234442a4801509f2067c5f740a580aa31840ad8003995230e425380028137222c0c440039952012c6558c39000648541fd8cac8007001460d8109009632ac1d4844700061e0c3c3878f1a5210344488659226232bc6278ca5011e2b041a7903880ff))))) (q (q (q (ReplayFast.packedGroup 6 0x6de8b681ab007100b601681b7061606f493783e70d6211d43438d23201241f4582849a837b3cfc93784590d0e422c1f6402d829a11d4306846b1ce20f3c01641a385ee1752016ca6d06161ac423a84bf03460eac86184750d0e00b44bf41b78616412c0a687748127024c433402d806600b401a875509020c3c5708f9d02a104662bb919e820f4aec2e286030232041c07e866106160dfc04b86e51e55041e88189230e221aac342830b1ffa00745388433223244142c78106836b0c34015409d83a202720d5c21504263e5c69c41a98ab20dd20d3cd210865067e13a8352802b0d1c00a411187aa016411b410b88fa33aa078c363141500fe5d789f0802b35a47fb8997033e00540788976802b04442e5819f0d7219d433c89971a22042c48d803f034e00540d489008217042c08885cb033e1ae433a8679132e344401f81a7002a06a4265896e8353146417b8607204e06d4277869317ce2692085c1110b96067c4cb8d111ad226bc4c289f507ba090c2d1810b129d04460db819f1a223fdc6b4811112ee261430a8973120e132c00381a9185e1a5440684ef0dda131c8e589751b0224da0d4cff71ad225dc68889850a2614642948006822306dc0cf86b90d1219e46888ff7035218540d58855133e04441b1835306aa40cc1ce8bc10736099c1618175002a09b40ff82d701c2195c71e87e70fca1f3c676828f232a1b1c4e184ef0a26353a088c8550c2a1b24088880b101a271c3e486ed121e26c48e5910309de114c49f41ab836e06a40cf86b90cf2265c6b481bd036e067c30a84cb000e14a45bf8513185e202c3e484c70b4a24320d4c1b71a223fdc4e889af0352132c0d58006835334447fb89d1135e06a42658014835334447fb89d1033e2dfc26381a881e303c448741bd9216282c021836304b20d4a0dbc19f132e35a40de8980835706ac0db41bd81e2245a0d5cff71ad214a410181ab0c9506de35c86751fee35a429482030ad20e8432586bf1c9616620dac1f10ed63c9472f8f22833f06d40cf899716fe26e20dac015036a34444cb89fd0a32067c4dc86b90d1214344d38f6313ee29ec40784ef0fa627e20dac9971fee27220cfc9971fee27240cf803f9ad23fdc10185290c9615a46888ff71ad200fa0d5cedb182e0e820d4c3dd138226f44db84cb096e1b2c086403f89fe0e741d08a21007d069e7fb8d6903ea1d7447383a1020200fa0cfc4c5002906762ea85d10c4a30020cdcb1109922dfc098c4c91622252c0cd85890d560e1c18591190362252409881ec8337066c2648b1112aa133c87f419b89922c444e8868b09de06644e385db077e3db47bb90d1115e21548c88479147d06664468b10809f143450b8057079a18240998f6d009d0656355911906fe44147fe81d71aa21b5a0c9d1fb1a35063e0fd80e10dae0b1c330418d8b5e39dc894418b85c20b944ab418785922a620c2cc3b0b3a31120c0d01909dd05e6019802d16e22b8208cc71112620e14070411182324422052c327014a04420bbc2e5238d05ce286851a82df3a8c19241618d22321a048c09115a5056e300827282af11d41de41358a1e04d20aac0772125053e2c48a26828f012c50241438d0a32ea09ec9bb0ba5034e2bd80d2827301dc5b9412780ee0882092d103134904862cb842d0e3d043605d8bc5002a33e2085c13f0b6a000a00ac113201a0492003c113021613bc00a89e30242113c4f5810d12f61a5c08980bb021613bc00a89e30242373c2bd8007101a3cf413c80bd0c1e1b24363836306ae13b48068792802b00544f08127022602ec08584ef1b9e218409c869f04f245941b9840f24c6069c1ab4139802a166c003880d0176042c27786010c9e044c4f586151fb60d8c13c8f2306da0c44177889e824f044c4f4810d035d0056089812713d235a408584ef024e27a4489811312f60c7c00a4127800e1ff488b4007800e27a409089e3022604340d789e112f61a443e5810b09de193c05d88610fba440c30789130486445c8f387f50cd21d9c18c83630829048608584ef022627a408681af13c202ec327886114520c9a086c10b09de044c94f80ba800f1bb4003810b09de29ec08689e3021613bc2bd80bb1b9e3cf405e860f0852195416b8850821b193c4f5810b09de044c05d88610b36185420a832706c627843228d84800f044c08584ef0176001c05289e0800f02ec08584ef250e26d44e68dcf0f86001c1e089a2800f02ec300811310c2163445c822513c60de431a879d000e10a4890410b8226042c090810d13c2042c05d811310c21834563831b13d50436085831502260e2c42d885f0d0a04342b986af0b8e244c4f48f87152e099c0938107208627ac30991c719de31bc6bd82e705b607243fb87fd06ce1f3c37687711e8e1e243294127975a02ea086c10b02260434090cd6913d104364f1810b02263cc4178410b821627a4090810d13c1042e09389b5022604844f0897b017627344e9891308e2171c08589e30f8e15c434d82430f9e19ac8ca830904ce1fcc1a989eb06c61192093c0bb024211cc4f0410b824227844bd85c70215048608981af13d20484092c1250d06311c05d4125938a45244da410b8216244a090c113035e40344f441138176263c089898f092244d208cc56d0c2a2024405880d0f7e1f2437688b919660fd432941178e22) (ReplayFast.packedGroup 6 0x452a00dc6271a0e15d430186850d5209bc08386d5059a05bc5418349069635546518cdb00363402036c0db01be0ddc31991ce80d71acc035806c83e308bc52c41ed8b2e28ba0bdc6b50d1e05ec0cd81ed0d1a272493d87b5232107b60bd8d7b0d6a1a3c4e8417b840205ec817802d1af6357482d417b840200b46bd817b042607c410d81ec83e305ec100802d1af6135c0f8821304360802109c17b0d6a1a346bd8a9b09ae29920bdc17b040200b46b242019766084c62a820084272e54100421189ae26d2100cd7b0b1504c6491813083e326940c0895e83db2a540c0896883cf18248c4409b8d5246ec6a9837307c600ac3848547031244fc04d401b8d0a34f200cc01b0031050e00d83c6827b006c6d6412f80361e12061c01b0185047e00d8dba81eb006c38740c59992165c64b406d83ce1abc0aa830b066e0d8c2b986850dd244cc7ce806d0b823d343048933018a03d42578f091cee34840a180cd21aa230c45540f585fe33c40798cb907fe2e7a062c12f018a3b62036c1e70d5e055417f830b066e0d8c8998f9d0ae6165c0368cf101e632e41fb8cb681e703d4079895905ca2412036c4af027a066a035c1e700d63a6c2ea81ed12660f442d585c106161abc24586810b62093c01c811f049e0c2c7e48609116e3d12035c5b709161abc1858f0d202601ac0368b7683db1abc0aa906c825f04bc18586af07623b6402980391ae215fc13f87d683cf1abc0aa91de83cb174431685d283b70f3c55241d98a6e10720e7c62d1eae076c0ca41a185ee351c18181a1039707ec4f8418fa51227ea053c14f132a072c05386070d3e032c0c740a7958a03843e680a7046e014419941cb958a181c5a08ac315063d54155824118f60baa0a7c69f0a621594208814f00f2406c0e791f301c106868f2909a832718b4595408586e602145148414830717b42194161838618aa089c1130cda423a089c113033619b450f411b940a28044c1811b1299044e34f8f1911dd02ae34f8d2a81172fcc12a80e0811345948b58b0e810f46040c1408586e6103c13c90912276028c1ab81d70c75020e13c863680f3181c053819280eb14442ff8bad207a29a402680aa803701d41ae81d900f21fdc35a868d10ca1a3c6bd801b010620fc41a8a1b106e135c4194083810a006c3da81d900f21fdc041408583b201e43fb90cc810735ec439407983e201e403a838b03b2020c08981cb1aba133442940839b02006a03cc1f10f5a021400d80830c2d006e04481d900ea0e2c4a58087011613bc78e87d10faa1fe43e087b31af61ad4822819b077e11ac0b08079115a139c3f7801a82c3076442684d302190226277816103b202243e887f91af6231c0cd81d90276228426a88ac8113058404481e510e50226044886510d2171443140898116022486c416183b201d41c5894b06fe080434281ed10ca06843fb87cf03b201d404481e706ba0bc441e883902c21b020f3c1e70116022486c88ca83cf076403a838b129618b47af9071020e0df4307838d21ea022c04481e6840307b443281a10fee1f3c0ec80750716252c0458089118a15c41bf8a890bc507e613a8a2483e3432c03a41ed83da066c0ec41ed83421fdc0ec80750716252c355814d06160dfc04b8d7903e207b429e84c30b7e1b720f8c68724de11d416041a183b201d41c5894b0d661ad4346819b10ca01e418581a117b633e20d0c1d9134a135c45f407983b201d41c5894b041e066a03ac1d900ea1ad40ec868d10ca1a2c34786910cca01e44228087011602240d0887d10f6221c15d83730a263b7c274860f0c6a475444141a1908a0c1c0ec8077033501e642281d900f207c4348868f0d1621ec1f1888680f3076403a8845040207e488b81a10616219403c819a84030764422805503b201d46bd884510e634ec0cd41f180ea07c20fcc1d900ea35ec42281f1118e1a3c69d88b483e31ad40ec407580ea21a400e8f550fee07b63d6808483d30eec07641e78ae2178a042c0870116079a03ac84500ea02120b0c7ad02c2140c45e4161810e022c2738bc5115102160ec81af10c602143fb81610c9e020c05284ee82c31f3c04580891e8e465479988650c1e3c5c439408583b206bc3fb87cf011602240428f47232a3ccc432860f02c23c5c4634161905e0d848818814810b13bc41781d9035e1fdc4318841103a15d42ef87ad0eb60764043808b02c2021430782250be23d3420d81e7909a139c42b4075908a1fdc03a87cf03ca42f47994085810a022414941e583b2022c0448a8483b744642758ffc83b3076442281cb03b621ba0f1ca7f2559076e0ed8aa883c33d2413c831306ae0e0c07740d381a602f20edc5df1ee1076600a886e83a7300c2ea4181850602bc0c081d903b506060c081d3208d06060f081db06c201546bd87f70f7e0a0c2c3818083c3076c0d7828303b1076e0ed81e11aba0a0c08684cd232107860f080af03a60d84141858703c623c46bd87f70f7e01dc0c0cb850301078e057828303b20786057835d03a604341b0828311b6266c4c481dd9af62cac3ab830b0da1076e141882083a704342c384d700f505ee1a0817a83a316744c841cd8c0a19820e5c35f1029071e35491bb06e614f42a3854523021c2417a8b1d03fe426a0e2caf11b0e0d5a0e1cded0555070654981bf841a15f20decd190071)) (q (ReplayFast.packedGroup 6 0x24603a807b80da26b402a812480eb26b403690ff12de212402a89a500860292036c4ef135a01ec03a896f00da2a1c87f8f8704ce05ec3fb87cf05d2351c4d5407b80da161c5b04075935a01b4543817b0fee1f3c3df84ef0ade411480c83bf044a178464c406d89de26b403a90ff011226bc4d289ad00da2f1c03a90ff007e26ac30591c70c260b5c6778c6f0e420d8c086851713421b845e783d1160101d60368bc7175a2692036c88d1349016e13c8074806302bc4d2401b80da006c0188587015605ec3fb87cf0112016a018c0b10062022400d8b2b0122006c05380ab00f60dfc18581b10639029e05380aa803701b404486b301ee1acc00d807b0ba5043e044882080f701b4044807b021e18d43ee8820821f01ec0188089015603d459540f781ee070202dd0f500b615f207bc7b5104103be188898a80db00c403686b30baa1a142fc408d81561acc8818a290b9901e604680a3015207840bf817d01dd01b603680ab03c6022405780ab00364772036c079124601b203cc6b30baa01b48828031244e17f4342910504fe44640bf830b14064aec048845f160a05146b780e080db01e403d806d01ea2a0203dc03100f602d626a8210816300c451c407980da022401880b106fe06546bc85b280db02245958031806201e403686b30a163d942ea407980f202bc01880790156347c04491dc80f301b42c4817b0fee1eb4107837f1ffa4464289817500f202d407b84e31abe11c453740f7841e0dfc88c8ffd0a2616240bd87f70f5a05d403c80b500da276a05ac0910dae183c0ba817b0ffa1bb43fb87ad0b1202241ae865508de138c48e407980f226844b184c712c901e63d084e280db01e4359806d015501e695d80310112211c0984031811200c4410406d95fe28b40f2403180da1ed403c806d0b1202441bf87090dae1eac2d8803080f318b4813806d070a02442988a5b070e162403c80e080db01b4106809f811215f2036c089015628a418f86b30692000c04f806c81230244353869f0ba102ae044894a81232234048409d811645c200dc04300350246354869f2295022e211809101120dcc8f2918103fe0c6c04e808b13f602ac8b286d70c1e20a40fd83570fe624642e680b51eca046a055c373013a24ec089409d86e646040ff81f504064794048809d0cf21fcc69a86e3031200cc14081cb015502761b9918122ca1b5c384809c8123288c04840e5830a3122048c4230ba2024466c85ee812305bc2e9408981ee043c7b28509021e03dc01f80890d4e3512044c115021e03dc01f837301ca459458a8b0f01122e841cf81d70cfa0d5c85380910322170208ac373230203dc3549273022a0bd433381c681ef0484087910301ee1a14072837322ca2efc6a94121821e006c5118d4481ef043c09085fd00361aac35486b301ed0486354819a822b459c36c411198f60442087c99d248e0dcc6bc40e59c8a0dcc8c0831b035e03942c4848311a103961f18e4506e6460408991650a86150436b82f5073e07fc072808b0b9d03de18f85d30d4e1fb205ac34d06a2272a021c0b50086165c30580f7052a0a6c0c1866081ef02d402185910d0a2794740865d1a9a10a471d40b5816a03dc0bd8bad0b8a00fc0538b8e81ef00fc2e58bad152501b60368908816b2eb401f80b521d21bba05ac5cb007e2eb405a40438c1617140878a2b04a609ac2e5803f0c5a03dc4a5834913f61edc4928043125503de0878c9b0c1629b4135857701da171421980ad15f634fc2e5862d01ed043e305810714da2eb42e5803f0c5a1a142c783c9079a0f445258ad30292048409f85e9022a43b4087835502a20c8c0b84151869205c20a4c62d079a172c4ec914a827f18b401f8bad0c16041c53683d107922b4c0908a4b003a04fc608816a827f18b401f8bad0c16041c53683d107922b4c0908a4b0b960d641aa81bd04e23e0c493412196822c64479820716f628c2083c2f9253103de0a8914a807f351c4f88f570242182c17b80f7007e171405089ef020e03dc01f85c5059e187c22d82790c990466731871e820f183c01f85c51fea172c07b890b12e6041c09f800306c6090c4fd8cef14c9041e2e581070c5a11cc8a541078b96182c17b80f7007e171405082cf1c8a403c3168685020e3dfc0c98e0108b61b0413a8121023210cc056829b007216640a484811779064e13c803e820f403c7938303181e07bc08340a1859e340c531403f8e5e03dc8d285c50c160bdc15382311c8a1a147cc86c10cc210a47408439007e2c1c0e2403f9c8a03dc30582f70d0a0a9c33085c50d8210a47408439234a00fc0c4872f201e02841ac403f8c160bdc34282a70cc218b407b8e450b8a1b042148e810872372c23991a50b9600d401f831306b2304481d410782ba2a3407040f7a01e172c1b981a081eb07c42b9830b1d361a140cc90a71109036e07b844303923bc407a40a7820e073a04dc7110d061d94053406d932625c200fc01f0036064a00fc01f0b96163c2e28c711e99007e30186851906180c316801b00da20b400f863101361fcc33c823e803f006c301862d00da20b41b98b0c803718b467f801b079a006c6838575193637a4286827d003e0bf4541401b8b9615d41008c9b1722006c06d4201a4060eec683857521d21a1406d86a907a209fc57b416f8c5a33fa06dc5cb0c5a) (q (ReplayFast.packedGroup 6 0x61e00a8820829f053c16f82e111ed053e46b88d280c3053c0c381b72012061c0a781b704820784894845b0ace1a7c03086d883c314cc73b41b78b8e339c2998a32830f061c0ec814f00be165c8f7814f0b1208e410a907d048207dc0db41d98c3e00c20c3cd1102ce47ba0a7c1d9029e040c8f7414f83b2061c2c48015029e0c120ecc69f03c20a8c5a28ec303c615842c4853903b1078e0f08b45243221fc0f0c5091d86162434f85610a7214dc0f080cb083a29a42c4869f0ac214e429b870903c32b0c2b4404d809a44920e7c04d1055072e0268f00838b013425541bf809a3d7206bc04d01ad06c60268d24835b01341f941a3809a33ca0d0c04d1ed5066e02685a6832b01349284193809a4ab20c8c04d1d05063e0269048830b013485c4183809a2b3a0b8c04d1f8d05be026868082d301342fc415198be312c26f8c5a8297013484741498042008c2c240578292015c04683cd0296495c74981ad014e1f620a5c149011a013e239804e82930234699808d00ae05244a581f5067a07b20a4c08d07a600aa0a2c511024504c600d8d7b143a1ad2091c04d0d81015e04681230ac6015a091c031011a024644680b480af351400fc08d003e00c431680b4803f023400f85c5012215d47a68d7d186e165c30180310a1a179c30f401f811a02448d2801f0a1a015c87881e6803f252c0468091003e171474c852e8123010c046c0af0013048c0048031011a135c520408d8246477404881230012283c52980a4801325f41ae8131024600240488031014a261c04684d712cd04fe31386d48263013409180a5129633748ee400982464774091857d12fa02446ae87590246252c004836513e9002635a87f519da271c00489f5010e14846b14091812200c2091c1af024623440268e97248d048e091812589ae00c2091c0b3035e2782090c04d1ab5046e0268e96822b131c018411389a200c207bc04d1985031e3078615031d021e02683f3010d02fe02690c88173010c0f48603079a1e32059c04d19e902c68748b9d0aea11d4286849d0f2102a643a8092810f238c1af898d10b2250405489d5007e00544ee8089010e0c9c277408791c625041af898d0152275400a89dd0112277c345803f13b6244435a87f519da184c2cf915322c62e644eb83930a2607bc0ae81ff0406021c94687928153238c05489dd06be00544c640a98b0e0834471894102f61fdc3e786b306be27544c6808900aa3e1c4ef84ef04ce3134174860f13e2051a053c583006609fc18880ef01723e5a052c315037d0266026860d0d8214244f04075809a0c2c355910503f21a02026c075009a1aec330848a80eb01d402686bb014a2ea404c40a5a55601d204cc0751cc601d404c8165014e00c405286bd0d061a1c0d980a9016202cc5898acd032e23ec09140b3814a1a1434192b6816301345728aeb05220032054c6831299029e04c816700e9029604c807502ce1af434380310ad202d204ccb5d014a02645ac40a5816e2d5c051c401006102665ae807b87f600c203ac07b0062026403a407b806201d4245804d0d76198405b929c80eb00c4245804d0d76198455f83fb08022aec05b8ab880db16bc2e8404d80f601d403686850d061a1c2ea804d046a028c556895b256d01ee03680a50d7a1a1434186bb0baa013403d86ac814b00c404cc095080e2da204ac3ff006101d63428283046a028c1418075013200c45518abf012a0fec55d4099806201b435e86bb00f62b641fe86ad15ad01ee34286830baa19742e8806d0d7a1aec04b8b5d00f603f401886850cde19b43438b690b860fe41628b671bca3fa4461839105a6236401b8be2812f101c018409580da1af435d807b9a424a542184075850601d4161806d0d7a1a0c343807b1fd22af203dc09700da1a1c26440758d7a01b435d809500f61ab403a80311db602641fe8b4b051a2cc204ccab1051a2ab203dc0950d7a1aec21d4075965a0a345a3406d80ea053404c807500f601b4336867306760e44945409980ea053403a807b0132028c1a08ab481471af434286831db61754731828a813319cc03d807501461a14341807301320d040b48b270346366a051c397072a3d4a04cc06d0b6e228c289807500f616c485b86850ce61a0c0d192b700fa38848de40978d0a1a0c11a80be80eb122c03d806d0b361284342866f0d061a1c02682f305f608d4948865d0062025c1c88397254e026453e83e901c2052c03a8b1316622be45948b35164211145e9409980f60e44339923706a5025e018807b0d0a013411a86830d0e2c9c95b81af012313544db407b80f60244026848a8123024434183490d0a1a1c11a8b27256e089c063801b154201f41b28b5480f701ec048cb6f10ed01ee339807b058e0b1404b407b862a1284342848b009a45446f282351aaa0bf48af8b5b01c60534953807b15462ab45558aa7008e02cc0dc8efb013101ee245804d00621a1411a8ad50062355495386850d061a1c03ac0b5256d01b634286830ba100c60368015006101b6018868307e643fa018c9ad00da00c42fd85fd248d00c64d68091006205ec3fa8ced0fee1efc03d80a50d8601d4036802504f2440c4d280312412028c1b1824906d640da018c075220600c44d640a3814602a4904830b06f63d243b5817f146d01ee03a807b23bd029603a910316c1) (ReplayFast.packedGroup 6 0x1d40058a290f6a01e4048801f044a0224131800880eb1f9c30082790126359c004401b80c6185c04387bf0f5a01b40058a7500360152036d103000228a403c8feb0121017e3df864f00c6017c0058a29010a02440358f812206000202fc7ad00c6185c0438a7500aa010c00dcd5d0036139c8738175021a142c4a240438f5a018c30b808704f201ac059810d09ca05d47a4835700fe19f41b8876b1f32038200ec11b003a208400e80bf19fe0dcc6a9809d0116426c32e865f02461b5c36d84eb0cf2075c6ba8cde803b007475180bf022e1eba00ec043003a1aac34f800f0381007604c81850086181c03680bf003a3d5405286d70daa0e0c01f80750cc2017c0548373013502a61c18a770a9646640548359052e10cc57081910292035a054c34b01520aa40568ae6814b02640c2860700da197402f89d9046e041c21680ad0852029453b8ae6815310b495182a8814b02948b581fa814b1b5436c838303f5027e49c822680eb0624675811d00e90266021902680eb352c0b7406d9af20dcc03685c9007d01b62e48074807f064c01f405f8086409c00e907d048206ac0768039015a017c219403f80d6003e3038099001e00fc17b806c81333d5417b803f0222008c2dd842d0309003e01f8607001e0462036c66100da0762000c00113e5024e00080c6812300044fd408d800223ba044c0011ad501d6000906c80d700045494063800221c202bc00110d5015600089ce809700044cc401f8002260a00dc001137d002e0008a088013000448c400788ee021a000c00b0d661744000800b1a910006000800700160342000c0550012000402a80770af9003e7318e4b02c1001e4108001000e01dc00f400791da043c82d864f0016000402a89f711a2223463e8575000e09a4044400b80160154004830b000215ec02586af02de05ec3fb87ad00161acc02b800f14e601d42ea808708da212c385400f80ae012c000857b0d5e05bc236817b0fee1eb400580550036018c312870b001e1024035808680af000402586af00ae15ec0b7800b0d6602342ea85090bfe15ec312800f170e073403b848719c62b84145408d9eaa018e005924680af000402b806280d71fec27040638002302c025857b0d5e05bc236817b0fee1eb400586b300c611ec539850d010e01ac0e781db00ea02b44258ee480eb002c00080550d66144c3fd813f0ba901ae13b819c80c701540f5404b8002012c2bd818f0ea61abc0b7846d000215ec2ff8087003605ec3fa8ced0fee1eb4005805513ea2e5c04c40578af61abc67b816e809700042ff857b00161d4c02a818f0d5e05bc236804b013e03dc468404b800217fc2bd8087003605ec005805516da27d2005c001001606645ce857b0096429c02b85af04322e748748039146a024c8cf405781523d12025c00100160664025801b0b8a01ac005834122062082025c5fd02ae02c2005c03100ae0242000c00b0002018c025808d00e9018e0008063014a143c0058f650055029603a80630096000435980a51f0e02bc05c80aa815f25e46f4803f0ba5029603a8639009501d602b806380160434269800b0002018c08686b3009600fc0a38075014a03644e081310c261ff437680c280c7002c031802b11d5018e00580af0056018c06d8d7b0ffa1bb40188a3d235a184c53581e281b701d400588b281a3010c6a240c394d600c2052c00b009600040318d45011b0c2c2b9819901ea063c093406380960004005810d007e018c269802b11bd018e086803f06c223fa025c04b001600040218b2a809701d400080af00c6012c5d6894b01ea443c87a859f1a29022628b808680c72cac005c88d00030004044805511a10006000807500aa27d2000c4ef0d66018c0a3800b1af61fd467687fd0dda1a2c1418089015e458c8e3915b1ee605dc17382db0886072400083671a1e0292000cd7b0ffa1d3c02a800080c7002c2848184801701540048089001601546a3857c801735ec3fa8ced0d160a0c057809f011a0c54025851d22c6471c7b981770a3e0b9c16d8d7b0ffa1d3c02a836700031dbc3b8873d0186019c0318001001608b4132409f80aa2782044c08923720232044c07500aa27d4057811b0112012c0bb84ee81131a2c08d894b02f61fd467687fd0dda0c5402a80af1486223c52291c722b63dcc8b182db01b501d6044805500ea006c04f80d10c364772068c075248d027e04f807580362f1403a810e81571acc1e540758156006c185837f25760d540bf812d00ea2554015409f80aa027a05acf550ba902be0928055122a22340864055806201546c780bf016901565e2805480fb4024068405580fa13bc02a80ae80fb02bc0d7817b0fee1efc0448587203201f40aa86050272068c0c0413983a602bc0d7817b0fee1fd467687cf061645740d68139128d074e00e8155815e06bc1a081548243048404341558b0e02bc0d786b30b9a1abc0aa40d389ee021a057c821193202bc410850b0b0e1acc06940af83a6006c8ab8821235602bc0ee8ce083a720842c386b303a5078e67d88d48343068411a8b8a834300c4731816502be059c11a8bed182a30d462b80110212131c62040d383421752014c17f04f2034c05e85f5005215ec917407980f209220f0c60b061608bc13a91731f0e09320dbc49317bd01860308015191e20820c5c18b12d9)))) (q (q (ReplayFast.packedGroup 6 0xdc02383eb00fa026a023c0ff03b2040c06580b7017e4a842cb80c1008e015c12b8091121a044c03f405783b24a842c98021005e00cc57d803700d22b6c0b780570241011e06080b7013e03fc0ec80bf2542165c0338a8f029a03fc08180cd019600bc12b815d1c0e07cc02340c181fe076405f888d254102fe07f81d9017e165c3db40bf816e3d542e740b781fe076407d8037006600bc0108065010a4a8405b8182813f03ec07f80ad013e021404a81d92542143405b8163093102de00c80b6812b033401b802f00420fac5d7807715a600fa048c0910129027e07f80cd006e0fb40ec801d0b9e165c07d8103019600bc0f9927900f1025641d80951425011e466804680c3181430485ce802b005404f400180c2000205ec015029d02e62e580008017002c00040b780020054067401b8036000205ac5dd000102c600a8a8a815f229c00040ad9a220002055c0152449009600a8024812700546284083802a247a03bd129000101be5c4800080d31a9400040678d460002032c6a10001016634f800080a700544c4404d802a0e22023c0151211010600a82fe80631ae40004027802a2832011c345000100360028023004e309c04a8b79182e398c76c815f181a003406480cd180a129c018807d0a1a01b424c8205067211ec4369249185630242ac8040806300040028027184e02545bc802302be301460b8c0d03723b640718e63001a0d1476d8c1f00d20efc00b8c1d0562012460c804704b60744148820b132200c408f81a50e7a01bc11540498b2e4a8a00bc0011db2032c02980170106095a013c0150002008c0138b79009202ac04980df0ee63064026826104ba307c60e8b1b1b22172c950404d802a000401183ab0092430c61580050f4e009c5bc80ab016e30b448d86c518460d14321404980020054011802716f20eac2e485b7183a012403e850d00da3c245d8818d163630ac2b08c1f04be246c29085171251012600080150b6e30742e385c90b36008c0138b79016e30b41d583d518f6016460c800d04ba264483f8c1f0e860bfc37f82830fbd009e00083ab1db203342a68f090b8e01f4470402380023094032806316f2309c73180230b923d9c2194023800200146128063184e01945bc81d5183a012460f82b11cc6003403b80670d6e008c0b38d0b02be303406580cd180a06e401383b7076a0ecc61480ad185a16bc32385cf017a013406040ad9e22112c37e8eef1f720a0c0ca8c18804f0004612806516f2342c0668063184e075460e8049183e398c00683ed0b36171c4c88c19046a1a740df80268047012460f8c2500ca2de4731800d00c6309c0ea8c1d004601445d78c19185a096c4c889170b3618541f683ef0ec2246a024c001002a3094002806516f2398c006804900c6309c0ea8c1d00ce040472581671a1a057c38e8c0d0046301461681b901ce0afc05685c905fe0c140ad8026815b00540068f6707da430c22891510506349a055c065012a30942a68c26815308f40da409d802a3dba04dc09b0aaa044c0b4808c8137043400a8c8f01662082046c08d11bd00d600a918a800b00044cb8001000a00d45d5806519923fdc5dc4035800200540028d1103aa000c04e8c9701360c5405283f107de0374321803502a6314a052cff70001027600080051fee0fc40668dae8137398c5fc809b020208a465e409b8002001468580231fee0fba002cccb012a2eac7318001002a02545d5806319923b6c65e8d11090a00142e58ff70d7205e476c8c170d4a032c06480cd18da47bc62882570aa2054c6628ccf187e314c159844d094a04f2002ccc917f23b6400a8cc91db632f406585e50b9e33440628597052207440018ff519ca226407987410316001204ccad3033d024e286807d17722eea048c07b1075023600a90f6811717240004015802a0002044c65f024502162e380008107171c950407f822a24a203cc187000100b6016815080ab001c02a4001800201e203ec13b016a42540b98475010a01f404184b880fb005409d807f010a01f4095813308ea1a8c1f38083097a02240a08183229d022600a813b00fe021403e83e7025604cc0de4087812e2e9a042c13b0b9d020e0ac8ff680ff00546b24079835a023201dc03b03b101de07580e9183d01d62d0816a80ab0154069406d800e015424c403187b600c2035c3d900610196202803080c70fdc018405f899600c202dc4dd0aa5015e26e848680ab1404043404b89fe021a021c47d010d00fe0b881c4805b077c0d4402981ce1c3200fc1f103c1006e00e8a3a80330ebc0db400f8a1a079a005c061155100260328018800b1b0c0024001801200040c981c700d500265e280b322950006000803f028d00060a580870016183400081a30219000600084ef0012155467c4009806211842658055005a0cd400f400180c600040a3800f00b601aa000c60104f2018c327800100d601dc042801f0016024c00480290af6006c05e82250812393c02182d7212d00a6327809101e2105200dc60104f2193c031800100d60214005809300ee007c34b8617010e15ec05e840900be2024363851701660432000c0630c2e021c327860104f20a0c02b91030002006c1c581fd12c202145c1810d0106002c1128517012216a40a1401b8c9e180402587bf003601b420480291701012e025864f0e9a) (ReplayFast.packedGroup 5 0xfe0648047006600dc010802f15a6000401d803d008100ee0648047006600dc010802f15a6000406683ed07d62ebc01f81b100ee010c04980990075014e019815300ce057c0184013806603240238019006e00840178ad3000204dc009804f812600b2020c007003203e408080470081012612d88a48083082401b80a300f631cc6338be911c2165c2c38c59002e229412d8c62807b15740864001800215a4935809c805b00dc01780210151009e051807b003e31cc6338c3118c601c4024825b18b1002600c80f9008e038c104800d002a30cc6328beb18f2007c4748109057a0114097806b0011005600c80f9020200545f88bf517c20c5c1c780530226009a00ac00d002a007e08a805f1369005600c81010029006e6228063188500560dd801110f230f4089838f00a5003e0078cd700c63352007c0a300f6334a003c019001e01b42868165000e125c1e6803c80270594056400f803203e400780cd0032011c2868569019201f443680f9020201cc00d80130c1a109400f8e71036619dc49e8031046a00b400a87fe805b08d45c2802d034223f404188d4803f00640b2803c802700640098165003203e402383390202070c03c4013819a00dc00c850d01f210dc02e804700260ce405340138036124c0568021005e00cc06680370032143407c843700ba28dc0658ad304fe01940cd8012803700642868497093e19dc0b28030803300642ff8ecb00810066020807d019a00dc02380c90066008400d8019003a47bc4c380ed0aa201549248ad08033006c020850d008e00642b481b4803300640278040803300642e7401b803201842e780610082006400d8093003e01a200dc07d019a032402c8001003633348b04069804200bc0198afb0082143403e80cd01920dfc037800700b61584015804e80cb00cc0178021146e09fc2f940418082033401b801907da02e495081d880c300740578092808300642e78019006600bc0108afb00820194030859880cb01045158595028a01e2020c5930082011c0e581048083033401b801907da03f40ec8065254202e42cb85931aae0102032c50d01121434066803700320fb40ec8435024500ee01b8021005e2b4c06480cb00660274058924904fe00aa00cc019015601a4017803300420a1c0328047006e2b4c568816f0d7e03340648b6b020a0204215810b085e0fac01d40698032183403a80690125006600c80758046015e042808b007900660238057006e033400c83eb095e01f4019802102d6051409b401980ae021402380c903b24a8400c807d0a1a01d2034c00102d201e202bc037004200bc019828700ca2b4c0b74047819a)) (q (ReplayFast.packedGroup 4 0x3e02b80050013002403d8bb9010d002605180971749001e07f8031182e36bc79a4001841200dc019802f0042032c06480cd008e00640808007003a02e404583ed015e024c12b801102ca057c00988e1001e2b4c0008009007a009a009c0190042001c04581010022059400e80af012600dc07c8047019200cc017806d0672492446e86050cc202841ad4011800e022c00c8101019602bc12b801d017203e401886790cea004428688dd0c0a19840508223030a08d2008c0470066032405780a502a6004c0b64007815e001a006c07b18d5001e00380190202011c1048037007e005401d800d18f231a40318c7511c2165c00b858718ba0124632400d802a00640038013007e00340cb803b008a008406580c9008e014c0198037005e2b4c0008101019a007c008801b037204248fc80290e36044c73e4011832e00dc010802f15a600cc4708597002e2bec0429103197e088c008864704ea039461d8c3d017a233a00ac019000e004c01f800d0192011c07c8053006600dc010802f15a600040668beb17c2007c8fc871b0e4e39245f2801507da0fac0d88095009e042a00ac019007e03e40238beb000e004c0068033019200dc010802f15a6000400f805317c247e438d87271c922f945ff806317fa23842cb801715f6088c00a834f17f5) (q (ReplayFast.packedGroup 3 0x240018daf202635f47868051000200e2001c005001e029403d80a30006331c7c68ce68007001400480b5014a2ee460b8b75040a005c001400f814a01ec0518c951772324a003c057014a02b40088e63001e004c00685cf0c16001c2b4804b168a36bc06480cd00b6339a009ce4b1db600c433a80d50b9d003e05280050026040476d807b0146003a009c0b9002a02940568013001900566d78051000208e2009c6070cc2339c22e8e6302522d1415183010ad1004602b800500130294004400f9a16301c663400d801e398c00681a7002201ec0024011801e003466380a30009003676c8005019a03fc784803d0019) (ReplayFast.packedGroup 2 0x1ad0002000c04681130219000e059807880032f14000895500f1000605d80790aaa002c000802b004a03bc5b840018002023c2aa86cd001619ec011802b02fa000c0168134800701341a782d51f5d000602b8007006a02940068005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33191 : (runProg 6 (evenMask 217) (s33191,get4 s33191 0) p33191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s33191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z802 76),(R (R Z5413 u26 26) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u44 Z1829 44),(R Z7030 u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4342,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1072,Z5792,Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R Z7491 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),Z6198,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u126 Z2380 126),Z3375⟩,⟨⟨(R u93 Z635 93),(R (R Z5324 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1594 93),Z6761,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u121 Z2550 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5475,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z7127,Z1923,Z1923⟩,Z2850⟩,⟨⟨(R u102 Z286 102),(R Z4511 u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1121,Z5851,Z1121,Z1121⟩,⟨Z2189,(R Z7578 u28 28),Z2189,Z2189⟩,(R u121 Z3046 121)⟩,⟨⟨Z436,(R Z5126 u84 84),Z436,Z436⟩,⟨Z1373,Z6350,Z1373,Z1373⟩,Z2413,Z3428⟩,⟨⟨Z682,(R (R (R Z5355 u26 26) u90 90) u100 100),Z682,Z682⟩,⟨(R (R Z1658 u94 94) u128 128),Z6832,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2635 u52 52),Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4255 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5632,Z922,Z922⟩,⟨(R u7 Z1984 7),(R Z7254 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2869⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z6018,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2240 u108 108),(R Z7713 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z518 u12 12),(R (R Z5200 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),Z6446,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2441,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z5381 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z6882,Z1726,Z1726⟩,Z2659,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4288 u26 26) u90 90),Z88,Z88⟩,⟨Z982,(R Z5692 u100 100),Z982,Z982⟩,⟨Z2047,(R Z7413 u28 28),Z2047,Z2047⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u71 Z333 71),(R (R Z4943 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,Z6106,Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7826 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3318⟩,⟨⟨(R u76 Z583 76),Z5268,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6566 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3546⟩,⟨⟨Z761,(R (R Z5397 u26 26) u90 90),Z761,Z761⟩,⟨Z1788,(R Z6912 u104 104),Z1788,Z1788⟩,(R (R Z2744 u54 54) u61 61),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z5417 u26 26) u90 90),Z811,Z811⟩,⟨Z1871,(R Z7063 u104 104),Z1871,Z1871⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4421 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5817,Z1079,Z1079⟩,⟨Z2136,Z7505,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6238,Z1235,Z1235⟩,(R u126 (R u102 Z2388 102) 126),Z3384⟩,⟨⟨Z647,(R (R Z5342 u26 26) u90 90),Z647,Z647⟩,⟨Z1604,(R Z6788 u104 104),Z1604,Z1604⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4176 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),Z5483,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1959 102),(R Z7158 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2854⟩,⟨⟨Z290,Z4575,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5966,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R Z7590 u28 28),Z2207,Z2207⟩,(R u121 Z3056 121)⟩,⟨⟨(R u76 Z467 76),(R Z5158 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,Z6366,Z1377,Z1377⟩,Z2427,Z3445⟩,⟨⟨Z689,(R (R (R Z5359 u26 26) u90 90) u100 100),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z6842 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2642 116),Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R Z5663 u100 100),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z7286 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2875⟩,⟨⟨(R u71 Z320 71),Z4698,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2245 44),(R (R Z7743 u28 28) u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z523 76),(R (R Z5204 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6470,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2448,Z3505⟩,⟨⟨(R u7 Z725 7),(R (R Z5385 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1744 102),Z6887,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 Z2697 116),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4303 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5704 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2055,(R Z7439 u104 104),Z2055,Z2055⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4947 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,Z6122,Z1203,Z1203⟩,(R Z2321 u61 61),Z3326⟩,⟨⟨(R u76 Z593 76),Z5297,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1577 u29 29),(R Z6634 u104 104),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3575⟩,⟨⟨(R Z783 u12 12),(R (R Z5401 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1808,Z6939,Z1808,Z1808⟩,Z2757,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5444 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1898 102),Z7081,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5828,Z1088,Z1088⟩,⟨Z2167,(R Z7517 u104 104),Z2167,Z2167⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6258,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 (R u102 Z2394 102) 126),Z3390⟩,⟨⟨(R u30 Z655 30),(R (R Z5346 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1637,(R Z6801 u104 104),Z1637,Z1637⟩,(R u116 Z2590 116),Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4192 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z5589 u100 100),Z909,Z909⟩,⟨(R (R u102 Z1971 102) u104 104),Z7195,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2859⟩,⟨⟨Z294,Z4592,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5982,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2232,(R Z7596 u28 28),Z2232,Z2232⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z479 76),(R Z5187 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1386,(R Z6382 u104 104),Z1386,Z1386⟩,Z2432,Z3469⟩,⟨⟨(R Z703 u94 94),(R (R Z5373 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2646 116),Z3738⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4278 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5673 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z7352,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2888⟩,⟨⟨(R u71 Z325 71),(R (R Z4921 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6054,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2253 44),(R (R Z7762 u28 28) u104 104),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3256⟩,⟨⟨Z535,Z5218,Z535,Z535⟩,⟨(R u93 Z1490 93),Z6506,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2452,Z3517⟩,⟨⟨(R u71 Z740 71),(R (R Z5389 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1757 102),(R Z6891 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),Z5764,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R Z7456 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4951 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z6138,Z1212,Z1212⟩,Z2334,Z3351⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5314 u26 26) u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u93 Z1582 93),(R Z6726 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2518 57),Z3610⟩,⟨⟨(R u76 Z791 76),(R (R Z5405 u26 26) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1816 u100 100),(R Z6966 u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2766 u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5466,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),(R Z7090 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2836⟩,⟨⟨(R Z269 u38 38),(R Z4487 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1106,Z5844,Z1106,Z1106⟩,⟨(R Z2185 u108 108),(R Z7528 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z6310 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2407,Z3422⟩,⟨⟨(R u30 Z664 30),(R (R Z5350 u26 26) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1653 u94 94),Z6817,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2611,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5610,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1975 102),(R Z7217 u28 28),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2864⟩,⟨⟨(R u7 Z309 7),Z4610,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5998,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2236 u108 108),(R Z7690 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z493,(R (R Z5195 u26 26) u90 90),Z493,Z493⟩,⟨Z1390,Z6406,Z1390,Z1390⟩,Z2437,Z3475⟩,⟨⟨(R u7 Z710 7),(R (R Z5377 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4284 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5683 u100 100),Z969,Z969⟩,⟨(R u71 Z2021 71),Z7404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z4937 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R Z6082 u104 104),Z1183,Z1183⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7798 u104 104),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z575 76),Z5246,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6542 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u44 Z2461 44),Z3525⟩,⟨⟨(R u71 Z748 71),(R (R Z5393 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,Z6895,Z1766,Z1766⟩,Z2735,Z3818⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4334,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1058 93),Z5783,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),(R Z7469 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),Z5014,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z6178,Z1224,Z1224⟩,(R Z2344 u125 125),Z3357⟩,⟨⟨Z621,(R (R Z5319 u26 26) u90 90),Z621,Z621⟩,⟨Z1589,(R Z6743 u104 104),Z1589,Z1589⟩,(R u121 Z2542 121),Z3632⟩,⟨⟨Z798,(R (R Z5409 u26 26) u90 90),Z798,Z798⟩,⟨Z1822,(R (R Z6996 u28 28) u104 104),Z1822,Z1822⟩,(R Z2771 u125 125),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R (R Z5414 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1831,Z7035,Z1831,Z1831⟩,(R u126 Z2809 126)⟩,⟨⟨Z194,Z4355,Z194,Z194⟩,⟨Z1076,Z5796,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5061 u84 84) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,(R Z6214 u104 104),Z1232,Z1232⟩,(R u126 (R u102 Z2382 102) 126),Z3376⟩,⟨⟨(R u93 Z637 93),(R (R Z5325 u26 26) u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1595 93),Z6772,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u121 Z2551 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5476,Z859,Z859⟩,⟨(R u102 Z1955 102),(R Z7140 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2851⟩,⟨⟨Z287,Z4554,Z287,Z287⟩,⟨(R Z1123 u94 94),Z5954,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2194 44),Z7581,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 Z3047 121)⟩,⟨⟨Z440,(R (R Z5131 u84 84) u100 100),Z440,Z440⟩,⟨Z1374,Z6354,Z1374,Z1374⟩,Z2417,Z3430⟩,⟨⟨Z683,(R (R (R Z5356 u26 26) u90 90) u100 100),Z683,Z683⟩,⟨Z1659,(R Z6834 u104 104),Z1659,Z1659⟩,(R Z2637 u52 52),Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4262 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5639,Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z7267 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2872⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2241,Z7731,Z2241,Z2241⟩,Z3211⟩,⟨⟨Z519,(R (R Z5201 u26 26) u90 90),Z519,Z519⟩,⟨Z1427,Z6450,Z1427,Z1427⟩,Z2443,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5382 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u38 38),Z6884,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2665,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4291 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5698 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2052 u38 38),Z7416,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,(R (R Z4944 u26 26) u90 90),Z334,Z334⟩,⟨Z1197,Z6110,Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),Z7831,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3321⟩,⟨⟨(R u76 Z584 76),Z5269,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,(R Z6582 u104 104),Z1553,Z1553⟩,(R (R Z2503 u108 108) u128 128),Z3547⟩,⟨⟨Z774,(R (R Z5398 u26 26) u90 90),Z774,Z774⟩,⟨Z1790,Z6918,Z1790,Z1790⟩,(R Z2745 u61 61),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z5435,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z7068,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4430,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),Z5818,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u44 Z2140 44),(R Z7512 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6242,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2390 126),Z3385⟩,⟨⟨Z652,(R (R Z5343 u26 26) u90 90),Z652,Z652⟩,⟨Z1606,Z6795,Z1606,Z1606⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4189 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,Z5492,Z887,Z887⟩,⟨(R u102 Z1960 102),(R Z7164 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2855⟩,⟨⟨(R u102 Z291 102),Z4582,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1128 u94 94),Z5970,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,(R Z7591 u28 28),Z2226,Z2226⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z470 76),(R Z5176 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,Z6370,Z1379,Z1379⟩,Z2428,Z3446⟩,⟨⟨Z693,(R (R (R Z5360 u26 26) u90 90) u100 100),Z693,Z693⟩,⟨(R u65 Z1689 65),(R (R Z6843 u28 28) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2643 116),Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4274 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5666 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),Z7293,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2876⟩,⟨⟨(R u71 Z321 71),Z4711,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2247 44),(R (R Z7749 u28 28) u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z526 76),(R (R Z5205 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1484 93),(R Z6474 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2449,Z3506⟩,⟨⟨(R u71 Z733 71),(R (R Z5386 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z6888,Z1746,Z1746⟩,(R u116 Z2703 116),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4305 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5753,Z1046,Z1046⟩,⟨(R Z2056 u38 38),(R Z7446 u28 28),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z338 7),(R (R Z4948 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,Z6126,Z1205,Z1205⟩,Z2325,Z3328⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5304,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1578,(R Z6686 u104 104),Z1578,Z1578⟩,Z2507,Z3577⟩,⟨⟨(R u76 Z785 76),(R (R Z5402 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1813 u100 100),(R Z6941 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2758,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4058 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5446 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z7082,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1099 u54 54),Z5832,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2171,(R Z7523 u28 28),Z2171,Z2171⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6294,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2401,Z3412⟩,⟨⟨Z657,(R (R Z5347 u26 26) u90 90),Z657,Z657⟩,⟨Z1638,(R Z6808 u28 28),Z1638,Z1638⟩,(R u116 Z2598 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4207 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5591 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z7197 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2860⟩,⟨⟨(R u7 Z302 7),Z4594,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,(R Z7613 u104 104),Z2233,Z2233⟩,Z3071⟩,⟨⟨(R u76 Z481 76),(R Z5189 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1387,Z6390,Z1387,Z1387⟩,Z2433,Z3470⟩,⟨⟨(R Z704 u94 94),(R (R Z5374 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z6858 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2647 116),Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4279 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5674 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z7361 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),Z4922,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z6062 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2254 44),Z7769,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3257⟩,⟨⟨Z545,(R Z5235 u100 100),Z545,Z545⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6510,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2453,Z3519⟩,⟨⟨(R u71 Z742 71),(R (R Z5390 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6892,Z1758,Z1758⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),Z3806⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u26 26) u90 90),Z141,Z141⟩,⟨Z1053,Z5768,Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z7461,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z342 7),Z4958,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,(R Z6150 u104 104),Z1217,Z1217⟩,Z2336,Z3352⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u93 Z1583 93),Z6730,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u121 Z2535 121),Z3611⟩,⟨⟨(R u76 Z795 76),(R (R Z5406 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1817,(R Z6982 u28 28),Z1817,Z1817⟩,(R Z2767 u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5471,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1905 102),(R Z7097 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2838⟩,⟨⟨(R Z270 u38 38),(R Z4488 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z5846,Z1108,Z1108⟩,⟨(R Z2186 u108 108),Z7532,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z6314,Z1369,Z1369⟩,Z2408,Z3424⟩,⟨⟨(R u30 Z669 30),(R (R Z5351 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6819 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2613,Z3692⟩⟩,⟨⟨⟨Z35,Z4238,Z35,Z35⟩,⟨(R Z915 u90 90),Z5617,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7222 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2865⟩,⟨⟨(R u7 Z312 7),Z4614,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z6002,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u108 108),(R Z7691 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z6410 u28 28),Z1391,Z1391⟩,Z2438,Z3489⟩,⟨⟨(R u7 Z713 7),(R (R Z5378 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4285 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R Z5686 u100 100),Z971,Z971⟩,⟨(R u71 Z2022 71),Z7405,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2908⟩,⟨⟨(R u71 Z330 71),(R (R Z4939 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,Z6090,Z1189,Z1189⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7809 u104 104),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z577 76),(R Z5248 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6546 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2463,Z3528⟩,⟨⟨(R u71 Z749 71),(R (R Z5394 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z6896 u104 104),Z1771,Z1771⟩,(R (R Z2740 u54 54) u61 61),Z3821⟩⟩,⟨⟨⟨Z164,Z4335,Z164,Z164⟩,⟨(R u93 Z1060 93),Z5785,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2119 121),Z7471,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),Z5019,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z6182,Z1228,Z1228⟩,(R Z2345 u125 125),Z3359⟩,⟨⟨(R Z625 u29 29),(R (R Z5320 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1590 93),Z6747,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z2544 121),Z3633⟩,⟨⟨Z799,(R (R Z5410 u26 26) u90 90),Z799,Z799⟩,⟨(R u44 Z1823 44),(R Z7004 u104 104),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u126 Z2800 126),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,(R (R Z5415 u26 26) u90 90),Z804,Z804⟩,⟨(R u44 Z1833 44),(R Z7048 u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4358,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5798,Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z7496 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z386 u104 104),(R Z5072 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1233 u84 84),Z6230,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2384 126),Z3380⟩,⟨⟨(R u93 Z641 93),(R (R Z5326 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1597,(R Z6774 u104 104),Z1597,Z1597⟩,Z2556,Z3645⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4170 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5477,Z864,Z864⟩,⟨(R u102 Z1956 102),(R Z7147 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2852⟩,⟨⟨(R u102 Z288 102),Z4562,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1124 u94 94),Z5958,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u44 Z2196 44),(R Z7588 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5136 u84 84) u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1375,Z6358,Z1375,Z1375⟩,Z2423,Z3441⟩,⟨⟨Z685,(R (R (R Z5357 u26 26) u90 90) u100 100),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z6840 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2638 u52 52),Z3727⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4263 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5640,Z938,Z938⟩,⟨(R u7 Z1987 7),(R Z7273 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2873⟩,⟨⟨(R u71 Z318 71),Z4679,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2243 44),(R (R Z7736 u28 28) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3231⟩,⟨⟨(R u76 Z520 76),(R (R Z5202 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),(R Z6454 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2444,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z5383 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u38 38),Z6885,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2693 116),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5701 u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2053 u38 38),(R Z7418 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4945 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,Z6114,Z1200,Z1200⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7834 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3323⟩,⟨⟨(R u76 Z586 76),Z5277,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1560,Z6602,Z1560,Z1560⟩,(R (R Z2504 u104 104) u128 128),Z3550⟩,⟨⟨(R Z779 u12 12),(R (R Z5399 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,(R Z6927 u104 104),Z1791,Z1791⟩,Z2746,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5436,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),(R Z7077 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4434,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5819,Z1082,Z1082⟩,⟨(R u44 Z2151 44),Z7515,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z6246,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u102 Z2391 102) 126),Z3386⟩,⟨⟨Z653,(R (R Z5344 u26 26) u90 90),Z653,Z653⟩,⟨(R u30 Z1608 30),(R Z6796 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4190 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z889 u26 26),Z5502,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1968 102),(R Z7166 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2856⟩,⟨⟨(R u102 Z292 102),Z4587,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5974,Z1129,Z1129⟩,⟨Z2228,(R (R Z7592 u28 28) u104 104),Z2228,Z2228⟩,(R u121 Z3058 121)⟩,⟨⟨Z473,(R Z5183 u84 84),Z473,Z473⟩,⟨Z1381,Z6374,Z1381,Z1381⟩,Z2429,Z3447⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z6847 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2644 116),Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4275 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z5668 u100 100),Z954,Z954⟩,⟨(R u7 Z1995 7),Z7313,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2877⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6046,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2248 44),(R Z7751 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z529 76),(R (R Z5206 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1485 93),Z6490,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2450,Z3509⟩,⟨⟨(R u71 Z736 71),(R (R Z5387 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1755 102),Z6889,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u116 (R Z2714 u84 84) 116),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u29 29),Z5755,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2083,(R (R Z7448 u28 28) u104 104),Z2083,Z2083⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4949 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1207,(R Z6130 u28 28),Z1207,Z1207⟩,Z2330,Z3335⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5307,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u93 Z1580 93),Z6713,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2509 57),Z3606⟩,⟨⟨Z788,(R (R Z5403 u26 26) u90 90),Z788,Z788⟩,⟨(R Z1814 u100 100),Z6948,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2761,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4059 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5447 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),Z7084,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2830⟩,⟨⟨Z247,(R Z4485 u100 100),Z247,Z247⟩,⟨Z1103,Z5842,Z1103,Z1103⟩,⟨Z2180,(R Z7524 u28 28),Z2180,Z2180⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6298,Z1341,Z1341⟩,Z2402,Z3413⟩,⟨⟨(R u30 Z658 30),(R (R Z5348 u26 26) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1640,Z6811,Z1640,Z1640⟩,(R u116 Z2599 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4219,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5608,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7204,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2862⟩,⟨⟨(R u7 Z304 7),Z4599,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5990 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,(R Z7633 u28 28),Z2234,Z2234⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z484,(R Z5191 u84 84),Z484,Z484⟩,⟨Z1388,Z6398,Z1388,Z1388⟩,Z2434,Z3471⟩,⟨⟨Z705,(R (R Z5375 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6863,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2648 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4280 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5679 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z7396,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4930,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6070,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2256 44),(R Z7771 u104 104),(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z573 76),Z5237,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6534 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2454,Z3521⟩,⟨⟨(R u71 Z745 71),(R (R Z5391 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u100 100),Z6893,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),Z3808⟩⟩,⟨⟨⟨Z160,(R Z4322 u100 100),Z160,Z160⟩,⟨(R u93 Z1054 93),Z5770,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2112 121),(R Z7463 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),(R Z4979 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z6166,Z1222,Z1222⟩,Z2339,Z3353⟩,⟨⟨Z599,(R (R Z5317 u26 26) u90 90),Z599,Z599⟩,⟨Z1586,Z6734,Z1586,Z1586⟩,(R u121 Z2538 121),Z3613⟩,⟨⟨(R u76 Z796 76),(R (R Z5407 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1819,(R Z6987 u104 104),Z1819,Z1819⟩,(R Z2769 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5472,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R Z7102 u104 104),Z1911,Z1911⟩,Z2847⟩,⟨⟨(R Z271 u38 38),(R Z4494 u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1114,Z5847,Z1114,Z1114⟩,⟨Z2187,(R Z7558 u104 104),Z2187,Z2187⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),(R Z5119 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z6318,Z1370,Z1370⟩,Z2409,Z3425⟩,⟨⟨Z679,(R (R (R Z5353 u26 26) u90 90) u100 100),Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),Z6822,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2632,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5618,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z7243 u104 104),Z1977,Z1977⟩,Z2866⟩,⟨⟨(R u7 Z314 7),Z4635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u108 108),(R (R Z7692 u28 28) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z5198 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,Z6422,Z1392,Z1392⟩,Z2439,Z3491⟩,⟨⟨(R u7 Z714 7),(R (R Z5379 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z6875 u104 104),Z1706,Z1706⟩,Z2656,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4286 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5688 u100 100),Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z7406 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z6098,Z1191,Z1191⟩,⟨Z2295,Z7816,Z2295,Z2295⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z578 76),(R Z5249 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z6550 u28 28) u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u44 Z2472 44),Z3534⟩,⟨⟨(R u71 Z751 71),(R (R Z5395 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z6898,Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61),Z3822⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4339,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1064 93),Z5790,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2121 121),Z7487,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),Z5039,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z6186,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2346 u125 125),Z3372⟩,⟨⟨(R u93 Z628 93),(R (R Z5321 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),Z6757,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2547 121),Z3635⟩,⟨⟨Z800,(R (R Z5411 u26 26) u90 90),Z800,Z800⟩,⟨Z1825,(R Z7011 u104 104),Z1825,Z1825⟩,(R u126 Z2803 126),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,(R (R Z5416 u26 26) u90 90),Z808,Z808⟩,⟨(R u44 Z1836 44),Z7054,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4367,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),Z5806,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2131,Z7501,Z2131,Z2131⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,(R (R (R Z5073 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R Z1234 u84 84),Z6234,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u126 Z2386 126),Z3382⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1598,Z6786,Z1598,Z1598⟩,Z2560,Z3647⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4172 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,Z5480,Z877,Z877⟩,⟨(R u102 Z1957 102),(R Z7153 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2853⟩,⟨⟨(R u102 Z289 102),Z4570,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1126 u94 94),Z5962,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u44 Z2198 44),(R Z7589 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z462 u12 12),(R Z5155 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R Z6362 u28 28),Z1376,Z1376⟩,Z2426,Z3443⟩,⟨⟨Z687,(R (R (R Z5358 u26 26) u90 90) u100 100),Z687,Z687⟩,⟨(R u1 Z1666 1),(R Z6841 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2640 116),Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,Z5651,Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z7284 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2874⟩,⟨⟨(R u71 Z319 71),Z4691,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2244 44),(R Z7741 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z522 76),(R (R Z5203 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),Z6466,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2446,Z3503⟩,⟨⟨(R u7 Z723 7),(R (R Z5384 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1743 102),Z6886,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u116 Z2694 116),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4299 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5702 u100 100),Z1023,Z1023⟩,⟨(R Z2054 u38 38),Z7437,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4946 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1201,Z6118,Z1201,Z1201⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7847 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3324⟩,⟨⟨(R u76 Z589 76),Z5292,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1574 u29 29),(R Z6610 u104 104),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3572⟩,⟨⟨(R Z780 u12 12),(R (R Z5400 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1805,Z6932,Z1805,Z1805⟩,Z2755,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5437,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z7079,Z1897,Z1897⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4445,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1087 30),Z5827,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7516,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z6254 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2393 126),Z3388⟩,⟨⟨Z654,(R (R Z5345 u26 26) u90 90),Z654,Z654⟩,⟨Z1614,Z6799,Z1614,Z1614⟩,(R u116 Z2589 116),Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4191 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5588 u100 100),Z897,Z897⟩,⟨(R u102 Z1969 102),Z7171,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2858⟩,⟨⟨(R u102 Z293 102),Z4590,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),Z5978,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,(R Z7594 u28 28),Z2230,Z2230⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z477 76),(R Z5184 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,Z6378,Z1384,Z1384⟩,Z2430,Z3449⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5362 u26 26) u90 90) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z6849,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2645 116),Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4276 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5672 u100 100),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z7322 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2878⟩,⟨⟨(R u71 Z324 71),(R Z4916 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6050,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2250 44),(R (R Z7760 u28 28) u104 104),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3255⟩,⟨⟨Z531,(R (R Z5207 u26 26) u90 90),Z531,Z531⟩,⟨(R u93 Z1487 93),Z6502,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2451,Z3512⟩,⟨⟨(R u71 Z739 71),(R (R Z5388 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1756 102),Z6890,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),Z5758,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2086 57),(R Z7452 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4950 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z6134,Z1210,Z1210⟩,Z2332,Z3341⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5311,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u93 Z1581 93),Z6724,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2512 57),Z3609⟩,⟨⟨(R u76 Z790 76),(R (R Z5404 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1815 u100 100),(R Z6961 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2764,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4060 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5452 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),Z7088,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2833⟩,⟨⟨Z268,(R Z4486 u100 100),Z268,Z268⟩,⟨Z1105,Z5843,Z1105,Z1105⟩,⟨(R Z2183 u108 108),(R (R Z7526 u28 28) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6302,Z1358,Z1358⟩,Z2404,Z3415⟩,⟨⟨Z663,(R (R Z5349 u26 26) u90 90),Z663,Z663⟩,⟨Z1649,(R Z6813 u104 104),Z1649,Z1649⟩,(R u116 Z2602 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4227,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5609,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7208,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2863⟩,⟨⟨(R u7 Z305 7),Z4602,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5994,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2235,(R Z7689 u28 28),Z2235,Z2235⟩,(R u116 Z3106 116)⟩,⟨⟨(R Z491 u90 90),(R (R Z5193 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,Z6402,Z1389,Z1389⟩,Z2435,Z3472⟩,⟨⟨(R u7 Z707 7),(R (R Z5376 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z6864 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2649 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4283 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5680 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z7400,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4932,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6074,Z1182,Z1182⟩,⟨(R u44 Z2259 44),(R Z7777 u104 104),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z574 76),Z5243,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6538 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u44 Z2459 44),Z3524⟩,⟨⟨(R u71 Z746 71),(R (R Z5392 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6894,Z1765,Z1765⟩,Z2719,Z3809⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4330,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,Z5779,Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z7465,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),Z4988,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z6174,Z1223,Z1223⟩,(R Z2342 u125 125),Z3355⟩,⟨⟨(R Z620 u29 29),(R (R Z5318 u26 26) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1588,Z6741,Z1588,Z1588⟩,(R u121 Z2541 121),Z3620⟩,⟨⟨(R u76 Z797 76),(R (R Z5408 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u44 Z1820 44),Z6991,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2770 u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5473,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R Z7123 u104 104),Z1914,Z1914⟩,Z2848⟩,⟨⟨Z285,(R Z4500 u100 100),Z285,Z285⟩,⟨Z1115,Z5849,Z1115,Z1115⟩,⟨(R Z2188 u108 108),(R Z7568 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z431 65),(R Z5120 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z6330 u104 104),Z1372,Z1372⟩,Z2411,Z3427⟩,⟨⟨Z680,(R (R (R Z5354 u26 26) u90 90) u100 100),Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6829 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2634 u52 52),Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4251,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5626,Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z7252 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2868⟩,⟨⟨(R u7 Z315 7),Z4651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z6010 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u108 108),(R Z7696 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z517 u12 12),(R (R Z5199 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R Z6430 u104 104),Z1393,Z1393⟩,Z2440,Z3495⟩,⟨⟨(R u7 Z716 7),(R (R Z5380 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z6877 u104 104),Z1712,Z1712⟩,Z2658,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4287 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5689 u100 100),Z976,Z976⟩,⟨(R Z2024 u104 104),Z7408,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z4942 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,Z6102,Z1193,Z1193⟩,⟨Z2310,(R Z7824 u104 104),Z2310,Z2310⟩,Z3317⟩,⟨⟨(R u76 Z580 76),(R Z5257 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6558 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2484,Z3545⟩,⟨⟨Z758,(R (R Z5396 u26 26) u90 90),Z758,Z758⟩,⟨Z1787,Z6900,Z1787,Z1787⟩,(R (R Z2743 u54 54) u61 61),Z3823⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4340,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1067 93),Z5791,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2123 121),Z7490,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),(R Z6194 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u126 Z2377 126),Z3373⟩,⟨⟨(R u93 Z631 93),(R (R Z5323 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),(R Z6759 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u121 Z2548 121),Z3641⟩,⟨⟨(R u76 Z801 76),(R (R Z5412 u26 26) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u44 Z1827 44),(R Z7017 u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u126 (R u102 Z2806 102) 126),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33191 ok33191)
