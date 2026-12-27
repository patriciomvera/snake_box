import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s26441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386246244) (lf 90117) (lf 90117)) (node (lf 3691421747) (lf 1026940568519524406) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 7453250294686092181516) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 13758472325) (lf 1035944469373550632) (lf 13758472325) (lf 13758472325)) (node (lf 127008023109831) (lf 9371927890719907987540) (lf 127008023109831) (lf 127008023109831)) (lf 1876069) (lf 3506539)) (node (node (lf 1237129) (lf 8265096202707324796972) (lf 1237129) (lf 1237129)) (node (lf 14966989007) (lf 1080983765390327898) (lf 14966989007) (lf 14966989007)) (lf 140203907735783) (lf 981879282806915083)) (node (node (lf 55528894341157) (lf 1026937269984591924) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761367) (lf 134701180551200) (lf 1761367) (lf 1761367)) (lf 206716307161176) (lf 1053954470104891403))) (node (node (node (lf 1597587) (lf 131950456012912) (lf 1597587) (lf 1597587)) (node (lf 1392794) (lf 1144042956669141046) (lf 1392794) (lf 1392794)) (node (lf 123710025162911) (lf 8191102048734865047574) (lf 123710025162911) (lf 123710025162911)) (lf 3195211)) (node (node (lf 1433735) (lf 1080987063388209192) (lf 1433735) (lf 1433735)) (node (lf 1663051) (lf 1053958869091172436) (lf 1663051) (lf 1663051)) (lf 16040911047) (lf 3408249)) (node (node (lf 14832328853) (lf 8412697176895033917484) (lf 14832328853) (lf 14832328853)) (node (lf 12396716465226540220432) (lf 9372026976508780085344) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 202317723713616) (lf 9060139060)) (node (node (lf 126455515504774) (lf 1035947767908483124) (lf 126455515504774) (lf 126455515504774)) (node (lf 8191327264458147414166) (lf 1103512761596231716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114710238) (lf 1080980467862077524))) (node (node (node (lf 13221666949) (lf 1053936877918584872) (lf 13221666949) (lf 13221666949)) (node (lf 8338874188302428700867) (lf 8486484170782192386124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 999917870841004064) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 1543675923) (lf 94561624293420) (lf 1543675923) (lf 1543675923)) (node (lf 8634004080183119200394) (lf 8486529212276024311894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407546245323) (lf 117656804573195)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 1728595) (lf 1080992561483350122) (lf 1728595) (lf 1728595)) (lf 679987) (lf 128651921014836)) (node (node (lf 15771984035) (lf 1053968763756265524) (lf 15771984035) (lf 15771984035)) (node (lf 1777879) (lf 1103503967784779846) (lf 1777879) (lf 1777879)) (lf 3162383) (lf 117655797940235))) (node (node (node (lf 1138699) (lf 116553870131240) (lf 1138699) (lf 1138699)) (node (lf 15369674949) (lf 9371981929517390020684) (lf 15369674949) (lf 15369674949)) (node (lf 6778806339) (lf 8191291208715307974694) (lf 6778806339) (lf 6778806339)) (lf 3514795)) (node (node (lf 14295408787) (lf 1026915279751790636) (lf 14295408787) (lf 14295408787)) (node (lf 114912724033677) (lf 8634085152666482901082) (lf 114912724033677) (lf 114912724033677)) (lf 15906676941) (lf 123151745089547)) (node (node (lf 11208532131) (lf 131948911968308) (lf 11208532131) (lf 11208532131)) (node (lf 14698569923) (lf 1103472078591655956) (lf 14698569923) (lf 14698569923)) (lf 8523817079) (lf 119855827861558)) (node (node (lf 4228243495) (lf 963886874261880886) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (lf 3178785) (lf 1026943867054456843)))) (node (node (node (node (lf 548875) (lf 1053968763756265483) (lf 548875) (lf 548875)) (node (lf 3557187605) (lf 1035951066443415606) (lf 3557187605) (lf 3557187605)) (node (lf 69825498701911) (lf 999880487445200916) (lf 69825498701911) (lf 69825498701911)) (lf 3522871)) (node (node (lf 385041) (lf 1144030862041055272) (lf 385041) (lf 385041)) (node (lf 1712327) (lf 8855446078252865290324) (lf 1712327) (lf 1712327)) (lf 195719848296484) (lf 3375473)) (node (node (lf 1777801) (lf 8855392013067104190508) (lf 1777801) (lf 1777801)) (node (lf 16040714443) (lf 8634103170363527299168) (lf 16040714443) (lf 16040714443)) (lf 131407411994831) (lf 1035922479140667403)) (node (node (lf 125355869642914) (lf 116556286296116) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232641470535) (lf 134703328296992) (lf 52232641470535) (lf 52232641470535)) (lf 1941725) (lf 963886877550231636))) (node (node (node (lf 1409359877) (lf 139647037456504) (lf 1409359877) (lf 1409359877)) (node (lf 69823216672815) (lf 7896161338824648720460) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 7231862351899992031258) (lf 140202699612375) (lf 140202699612375)) (lf 3391821)) (node (node (lf 1695919) (lf 1080989262411497512) (lf 1695919) (lf 1695919)) (node (lf 99739700883462732043010058) (lf 1144030862041350228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1892581) (lf 3506553)) (node (node (lf 14765211788) (lf 981879284820557868) (lf 14765211788) (lf 14765211788)) (node (lf 16174948559) (lf 1035953266674679908) (lf 16174948559) (lf 16174948559)) (lf 24696987728) (lf 116553870114827)) (node (node (lf 1333088032240467976) (lf 1144034160575987764) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (lf 3260675) (lf 1144030862645379156))) (node (node (node (lf 73735) (lf 3624304680) (lf 73735) (lf 73735)) (node (lf 55531042086981) (lf 9371927886321861476428) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 7969741127546529169444) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 3422740499) (lf 981879282806980652) (lf 3422740499) (lf 3422740499)) (node (lf 1679437) (lf 9371972927815693402198) (lf 1679437) (lf 1679437)) (lf 1071986469458690250) (lf 3489988615)) (node (node (lf 122056462254230) (lf 1053936878858616876) (lf 122056462254230) (lf 122056462254230)) (node (lf 5704933395) (lf 1103464381204840456) (lf 5704933395) (lf 5704933395)) (lf 2007251) (lf 131948911951883)) (node (node (lf 3020251149) (lf 1080992560946430004) (lf 3020251149) (lf 3020251149)) (node (lf 1843417) (lf 1103503968992739416) (lf 1843417) (lf 1843417)) (lf 3293455) (lf 1026940571136852058))) (node (node (node (lf 614411) (lf 954875276826345512) (lf 614411) (lf 614411)) (node (lf 125908377182341) (lf 1080976068808933452) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024035) (lf 972891874627551294) (lf 6913024035) (lf 6913024035)) (lf 3457381)) (node (node (lf 14295408773) (lf 1144008871808253996) (lf 14295408773) (lf 14295408773)) (node (lf 8707854107422429315212) (lf 8486529214475047567450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999) (lf 131950455947304)) (node (node (lf 11476983971) (lf 963882476215304244) (lf 11476983971) (lf 11476983971)) (node (lf 48933972369429) (lf 134700240994326) (lf 48933972369429) (lf 48933972369429)) (lf 8523800679) (lf 126452897726518)) (node (node (lf 1433767) (lf 1035944469373550646) (lf 1433767) (lf 1433767)) (node (lf 990912328639266970) (lf 8191327221019652587528) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407) (lf 1053965465221333003)))) (node (node (node (node (lf 1138821) (lf 126453166309478) (lf 1138821) (lf 1138821)) (node (lf 34638307680279) (lf 1144037459110920246) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451415) (lf 8191264177221939052564) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 1187975) (lf 1080981565829988392) (lf 1187975) (lf 1187975)) (node (lf 1712325) (lf 8855464092651374805076) (lf 1712325) (lf 1712325)) (lf 1892455) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 8265105209906579554348) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1712209) (lf 8634112177562782056544) (lf 1712209) (lf 1712209)) (lf 140203773452495) (lf 1080958477629521964)) (node (node (lf 1368103) (lf 1026938369496236084) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215151126) (lf 134705073340448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884563640414) (lf 1008922873824018516))) (node (node (node (lf 4630814725) (lf 94561624227880) (lf 4630814725) (lf 4630814725)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 114354578505760) (lf 140202699579599) (lf 140202699579599)) (lf 3178833)) (node (node (lf 2214731785) (lf 1080990361923141672) (lf 2214731785) (lf 2214731785)) (node (lf 120410282221763) (lf 981902374564741206) (lf 120410282221763) (lf 120410282221763)) (lf 1925227) (lf 3416479)) (node (node (lf 2214846491) (lf 8634085127377715462188) (lf 2214846491) (lf 2214846491)) (node (lf 14027432081) (lf 1080989262948466788) (lf 14027432081) (lf 14027432081)) (lf 16175177937) (lf 119855827861556)) (node (node (lf 10994466657705893576714) (lf 1080987063388209204) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 66526963769429) (lf 134703462531134) (lf 66526963769429) (lf 66526963769429)) (lf 3514795) (lf 1008923970718318603))) (node (node (node (lf 1122439) (lf 119852807651368) (lf 1122439) (lf 1122439)) (node (lf 11953940561512599404548) (lf 9371954907919625748556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 8191237164420267802660) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490139)) (node (node (lf 14161207443) (lf 1080958476085526572) (lf 14161207443) (lf 14161207443)) (node (lf 1495239061920104516) (lf 8855491115348650704982) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1071985919098699946) (lf 112155286634503)) (node (node (lf 1297089471455674384) (lf 1144008871808794668) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6107586579) (lf 1103473177297993736) (lf 6107586579) (lf 6107586579)) (lf 2023603) (lf 8053489675)) (node (node (lf 11611234445) (lf 1144046255204073524) (lf 11611234445) (lf 11611234445)) (node (lf 1558297154224209946) (lf 7674521149379438624776) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277077) (lf 1080983764853276683))) (node (node (node (lf 1663115) (lf 1053954470104891432) (lf 1663115) (lf 1663115)) (node (lf 12027664488512300269574) (lf 8412679184486756958292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772459235) (lf 8191327254005001420868) (lf 15772459235) (lf 15772459235)) (lf 3408231)) (node (node (lf 10256632915856606773254) (lf 8265060173910305767468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449747535) (lf 9371972930014716657754) (lf 7449747535) (lf 7449747535)) (lf 69826572574799) (lf 94561490010123)) (node (node (lf 8338730055520019054755) (lf 1035940071326974004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531272257522515988) (lf 1103490770423824406) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 7986798647) (lf 9060679734)) (node (node (lf 16040452263) (lf 1144030862041055286) (lf 16040452263) (lf 16040452263)) (node (lf 1810651) (lf 7305604284502109274124) (lf 1810651) (lf 1810651)) (lf 3457321) (lf 123153356161035)))) (node (node (node (node (lf 1335431) (lf 128651921129578) (lf 1335431) (lf 1335431)) (node (lf 11437512780695877238806) (lf 126451891093558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862875) (lf 8191093041535610290198) (lf 140202833862875) (lf 140202833862875)) (lf 3211591)) (node (node (lf 1302667) (lf 1080983764853276712) (lf 1302667) (lf 1302667)) (node (lf 1777873) (lf 8855473099850629562452) (lf 1777873) (lf 1777873)) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 14698111123) (lf 8855401020266358947884) (lf 14698111123) (lf 14698111123)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (lf 8855513644349823500462) (lf 94566053412875)) (node (node (lf 88858040197222780681601030) (lf 117655797940276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609976631447) (lf 1103490771363348516) (lf 122609976631447) (lf 122609976631447)) (lf 140204310388959) (lf 1026937269984591883))) (node (node (node (lf 10000375941) (lf 981879282806915112) (lf 10000375941) (lf 10000375941)) (node (lf 13624729795) (lf 8265105227498765598796) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 999906875724562464) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3473749)) (node (node (lf 1187981) (lf 1144042956669141032) (lf 1187981) (lf 1187981)) (node (lf 129206509461699) (lf 8634085150467459645526) (lf 129206509461699) (lf 129206509461699)) (lf 1630363545429098538) (lf 3441023)) (node (node (lf 2080595991) (lf 8634103141776224976940) (lf 2080595991) (lf 2080595991)) (node (lf 15101206673) (lf 1053968764695822438) (lf 15101206673) (lf 15101206673)) (lf 974931) (lf 125351036878859)) (node (node (lf 15772000427) (lf 1053967664244621364) (lf 15772000427) (lf 15772000427)) (node (lf 14564384981) (lf 1103496271069052996) (lf 14564384981) (lf 14564384981)) (lf 3227913) (lf 1053959969609433174))) (node (node (node (lf 1122313) (lf 128649974415400) (lf 1122313) (lf 1122313)) (node (lf 125908377182403) (lf 9371972922318135263308) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709823844560) (lf 7674737338654227218470) (lf 123709823844560) (lf 123709823844560)) (lf 3408225)) (node (node (lf 46732801122309) (lf 954857684640120876) (lf 46732801122309) (lf 46732801122309)) (node (lf 130306155323595) (lf 9372026971011221946454) (lf 130306155323595) (lf 130306155323595)) (lf 15906726061) (lf 117656804573224)) (node (node (lf 2885984291) (lf 119852807667764) (lf 2885984291) (lf 2885984291)) (node (lf 14295916691) (lf 1103496267042521096) (lf 14295916691) (lf 14295916691)) (lf 1108019663920054450) (lf 139647305891892)) (node (node (lf 15906218125) (lf 1053954470104891446) (lf 15906218125) (lf 15906218125)) (node (lf 122610379350171) (lf 999873890375434248) (lf 122610379350171) (lf 122610379350171)) (lf 3326231) (lf 1144034161180262490))) (node (node (node (lf 9731940485) (lf 963886874261880872) (lf 9731940485) (lf 9731940485)) (node (lf 14430101703) (lf 963886876543598676) (lf 14430101703) (lf 14430101703)) (node (lf 15504007363) (lf 8191327257303536304202) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 14429708439) (lf 918828890037256236) (lf 14429708439) (lf 14429708439)) (node (lf 7449731143) (lf 9371981937213971415130) (lf 7449731143) (lf 7449731143)) (lf 132507192090855) (lf 954857684640038923)) (node (node (lf 29140078370853) (lf 1144026463994478644) (lf 29140078370853) (lf 29140078370853)) (node (lf 9003002018649834406084) (lf 134700509429786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975) (lf 139646432886795)) (node (node (lf 1974445) (lf 1035945568885194806) (lf 1974445) (lf 1974445)) (node (lf 14832804045) (lf 6272631652368769122316) (lf 14832804045) (lf 14832804045)) (lf 3522861) (lf 1053967664244621323))))) (node (node (node (node (node (lf 155653) (lf 125352379449355) (lf 155653) (lf 155653)) (node (lf 3691405347) (lf 1080983764853276726) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701915) (lf 7305793435686459179020) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 13758734477) (lf 1053958868151468072) (lf 13758734477) (lf 13758734477)) (node (lf 8486466157489704943750) (lf 8412724220483030745172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 195719848542276) (lf 3539307)) (node (node (lf 1777815) (lf 8412670155297269645356) (lf 1777815) (lf 1777815)) (node (lf 16040730831) (lf 9372026973210245202010) (lf 16040730831) (lf 16040730831)) (lf 140203907735759) (lf 981879286095626284)) (node (node (lf 125905692565667) (lf 1035944469373550644) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775721031) (lf 134701314785312) (lf 52232775721031) (lf 52232775721031)) (lf 25233924184) (lf 112159246712908))) (node (node (node (lf 1597603) (lf 131949449314315) (lf 1597603) (lf 1597603)) (node (lf 11946770586) (lf 131949449314358) (lf 11946770586) (lf 11946770586)) (node (lf 140202833862863) (lf 8191246163922941165590) (lf 140202833862863) (lf 140202833862863)) (lf 3293515)) (node (node (lf 1695879) (lf 123153356161064) (lf 1695879) (lf 1695879)) (node (lf 58829979623499) (lf 9371999948313946046548) (lf 58829979623499) (lf 58829979623499)) (lf 16040911015) (lf 3424633)) (node (node (lf 14832328845) (lf 8486484153190006341676) (lf 14832328845) (lf 14832328845)) (node (lf 14027448525) (lf 1144037459111116896) (lf 14027448525) (lf 14027448525)) (lf 24696987758) (lf 3624304651)) (node (node (lf 1035923583015338118) (lf 1053962166686400564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371) (lf 1080980466318344203))) (node (node (node (lf 13221798021) (lf 1080958476085461032) (lf 13221798021) (lf 13221798021)) (node (lf 1613893) (lf 8634058123372137234508) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7305658340891777351716) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 1812111379) (lf 918828887084269612) (lf 1812111379) (lf 1812111379)) (node (lf 8634058124478226456714) (lf 8634103164865969160278) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 130307900137643) (lf 126452897726475)) (node (node (lf 10671579287) (lf 1035922480349102124) (lf 10671579287) (lf 10671579287)) (node (lf 5839167571) (lf 9372026982006338224234) (lf 5839167571) (lf 5839167571)) (lf 1666396739890462770) (lf 128649974415371)) (node (node (lf 8633859947400709554314) (lf 1080990361923141684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101272277) (lf 1103500669518282826) (lf 15101272277) (lf 15101272277)) (lf 3211535) (lf 1144031962157006934))) (node (node (node (lf 106507) (lf 117653515976744) (lf 106507) (lf 106507)) (node (lf 14295801989) (lf 8855491109851092566092) (lf 14295801989) (lf 14295801989)) (node (lf 6778806307) (lf 8781587019075087368230) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 1220741) (lf 1053936877918666796) (lf 1220741) (lf 1220741)) (node (lf 130306155323533) (lf 8855446081551400173658) (lf 130306155323533) (lf 130306155323533)) (lf 15906676909) (lf 125351036780551)) (node (node (lf 11476967587) (lf 8053506100) (lf 11476967587) (lf 11476967587)) (node (lf 14698569875) (lf 1103490770289606676) (lf 14698569875) (lf 14698569875)) (lf 8121147495) (lf 119852807667723)) (node (node (lf 7449468967) (lf 981901273039798326) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867210) (lf 7305793433487435923464) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211553) (lf 1035951068658057312)))) (node (node (node (node (lf 548883) (lf 1080990361923141643) (lf 548883) (lf 548883)) (node (lf 3557072917) (lf 1053965465221333046) (lf 3557072917) (lf 3557072917)) (node (lf 53332690001951) (lf 7305658332095684329492) (lf 53332690001951) (lf 53332690001951)) (lf 3178813)) (node (node (lf 647199) (lf 1008923970718318632) (lf 647199) (lf 647199)) (node (lf 1777863) (lf 1008922872817385556) (lf 1777863) (lf 1777863)) (lf 15906676901) (lf 3408241)) (node (node (lf 118757323341960) (lf 954857687056285740) (lf 118757323341960) (lf 118757323341960)) (node (lf 14966972615) (lf 8855464099248444571744) (lf 14966972615) (lf 14966972615)) (lf 131407411994799) (lf 1053936877918584839)) (node (node (lf 125355399856260) (lf 1144030862041055284) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834326425623) (lf 134703462531104) (lf 47834326425623) (lf 47834326425623)) (lf 16376496348) (lf 963886874261880843))) (node (node (node (lf 2483101701) (lf 139646433427467) (lf 2483101701) (lf 2483101701)) (node (lf 69823216672799) (lf 8265096220299510841420) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245099679) (lf 747687700647411744) (lf 122610245099679) (lf 122610245099679)) (lf 3440973)) (node (node (lf 7600842271574581133446) (lf 125352379449384) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99740291179273090748661770) (lf 8412697199984778100822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974503) (lf 3539321)) (node (node (lf 120956615032972) (lf 9371927868729675431980) (lf 120956615032972) (lf 120956615032972)) (node (lf 132506252353743) (lf 8855491123045232099428) (lf 132506252353743) (lf 132506252353743)) (lf 16175194349) (lf 116557561364532)) (node (node (lf 162730472685576) (lf 1026943867054456884) (lf 162730472685576) (lf 162730472685576)) (node (lf 53332287348821) (lf 1103503965637296166) (lf 53332287348821) (lf 53332287348821)) (lf 3285391) (lf 1144030862041055243))) (node (node (node (lf 188423) (lf 112155286732840) (lf 188423) (lf 188423)) (node (lf 46734412128261) (lf 8634085144969901506636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 8191102056431446442020) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 12013707411) (lf 1008900880973856812) (lf 12013707411) (lf 12013707411)) (node (lf 44535388921925) (lf 8855473100950141190230) (lf 44535388921925) (lf 44535388921925)) (lf 1071986469458690218) (lf 9060122664)) (node (node (lf 158331889238032) (lf 9371999926323713490988) (lf 158331889238032) (lf 158331889238032)) (node (lf 6107619411) (lf 1103466580228128776) (lf 6107619411) (lf 6107619411)) (lf 2007219) (lf 131950724382772)) (node (node (lf 3020201997) (lf 128650914381876) (lf 3020201997) (lf 3020201997)) (node (lf 1794139) (lf 1103512765085892696) (lf 1794139) (lf 1794139)) (lf 3326223) (lf 1035947770123173978))) (node (node (node (lf 1155211) (lf 981896874993221672) (lf 1155211) (lf 1155211)) (node (lf 8412670172895966150788) (lf 1144026463994839116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459523) (lf 999913472794427454) (lf 7181459523) (lf 7181459523)) (lf 3506533)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 8707854109071898083468) (lf 8634103167064992415834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856929895) (lf 9060679720)) (node (node (lf 12013854883) (lf 981896874993221684) (lf 12013854883) (lf 12013854883)) (node (lf 46734814781461) (lf 1103472078725873686) (lf 46734814781461) (lf 46734814781461)) (lf 8523800663) (lf 128651921014838)) (node (node (lf 1958063) (lf 1053958868151468086) (lf 1958063) (lf 1958063)) (node (lf 15101305051) (lf 8781650052977196253192) (lf 15101305051) (lf 15101305051)) (lf 3260711) (lf 1080987064931844192)))) (node (node (node (node (lf 1204357) (lf 1144040757645852683) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 1080989262411497526) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 999881586956828694) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 1302673) (lf 117655797940264) (lf 1302673) (lf 1302673)) (node (lf 14027366537) (lf 1026937271326900308) (lf 14027366537) (lf 14027366537)) (lf 61029808365639) (lf 3506545)) (node (node (lf 1302683) (lf 8412679162496524402732) (lf 1302683) (lf 1302683)) (node (lf 53331750412365) (lf 8855473106447699329120) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452463) (lf 1080958476085461003)) (node (node (lf 30239321546787) (lf 1035945568885194804) (lf 30239321546787) (lf 30239321546787)) (node (lf 103367511405016791359471638) (lf 1103473179177041956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563640382) (lf 1008922871206674443))) (node (node (node (lf 9463472261) (lf 918828887084204072) (lf 9463472261) (lf 9463472261)) (node (lf 6644359235) (lf 8855392030659290234956) (lf 6644359235) (lf 6644359235)) (node (lf 140202699579551) (lf 118753161887776) (lf 140202699579551) (lf 140202699579551)) (lf 3375445)) (node (node (lf 5435957257) (lf 1144040757645852712) (lf 5435957257) (lf 5435957257)) (node (lf 129206375243971) (lf 9371927891819419615318) (lf 129206375243971) (lf 129206375243971)) (lf 61030076801099) (lf 3359103)) (node (node (lf 2214846487) (lf 8855446056262632734764) (lf 2214846487) (lf 2214846487)) (node (lf 132506252353741) (lf 9372026978707803340900) (lf 132506252353741) (lf 132506252353741)) (lf 1974509) (lf 119852807651339)) (node (node (lf 11745468587) (lf 123153356161076) (lf 11745468587) (lf 11745468587)) (node (lf 1549291054346977364) (lf 134704133701694) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3547567) (lf 1026938371845161046))) (node (node (node (lf 1237127) (lf 123151745187880) (lf 1237127) (lf 1237127)) (node (lf 13758931139) (lf 8634103159368411021388) (lf 13758931139) (lf 13758931139)) (node (lf 123709958095064) (lf 8191291207615796346916) (lf 123709958095064) (lf 123709958095064)) (lf 3277151)) (node (node (lf 7748434236364146507923) (lf 94566053478444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1495239061920104460) (lf 1053959968602800214) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175177963) (lf 112159246352424)) (node (node (lf 158336117121040) (lf 112155286749236) (lf 158336117121040) (lf 158336117121040)) (node (lf 14430150867) (lf 134699301715976) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 9329115188)) (node (node (lf 15906218155) (lf 139646433427508) (lf 15906218155) (lf 15906218155)) (node (lf 1558295504352788506) (lf 8191029983444245594120) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543) (lf 119855828107354))) (node (node (node (lf 1155085) (lf 1080976068271767592) (lf 1155085) (lf 1155085)) (node (lf 12027736546106338197510) (lf 8486466160781729382484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 8191327255104513048646) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 10256777031044682629126) (lf 8412634126500250615852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5302214727) (lf 8634112174264247173210) (lf 5302214727) (lf 5302214727)) (lf 69826572574767) (lf 918828887084204039)) (node (node (lf 1351717) (lf 1053954470104891444) (lf 1351717) (lf 1351717)) (node (lf 1531270608053633044) (lf 1103496267982045206) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 7986667575) (lf 8053506059)) (node (node (lf 1433773) (lf 981902372551442486) (lf 1433773) (lf 1433773)) (node (lf 15101305045) (lf 8781343810401557757964) (lf 15101305045) (lf 15101305045)) (lf 3522857) (lf 1144037459715145824)))) (node (node (node (node (lf 1597575) (lf 128650914381835) (lf 1597575) (lf 1597575)) (node (lf 12013887643) (lf 1144040757645852726) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195679) (lf 7305658333195195957270) (lf 123710025195679) (lf 123710025195679)) (lf 3227975)) (node (node (lf 1433739) (lf 119854821228584) (lf 1433739) (lf 1433739)) (node (lf 1712265) (lf 1035944470581657684) (lf 1712265) (lf 1712265)) (lf 13208400242012121219110) (lf 3506547)) (node (node (lf 1794203) (lf 963864886311043116) (lf 1794203) (lf 1794203)) (node (lf 53331750395921) (lf 1053965466160939104) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762365821102) (lf 94567329103916)) (node (node (lf 88859811120685952352403462) (lf 1144031961552699444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122609976533143) (lf 1103496268921569316) (lf 122609976533143) (lf 122609976533143)) (lf 140204243271902) (lf 1035944471588290644))) (node (node (node (lf 11074117765) (lf 1008900880973791272) (lf 11074117765) (lf 11074117765)) (node (lf 15235342531) (lf 8412679180088710447180) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 999907975236206624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490133)) (node (node (lf 14026940557) (lf 131949449314344) (lf 14026940557) (lf 14026940557)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (lf 1630363545428901930) (lf 3473791)) (node (node (lf 4228112411) (lf 8855464070661142249516) (lf 4228112411) (lf 4228112411)) (node (lf 16174948497) (lf 1080990362460094566) (lf 16174948497) (lf 16174948497)) (lf 974899) (lf 126452897726516)) (node (node (lf 11745452195) (lf 1080989262411497524) (lf 11745452195) (lf 11745452195)) (node (lf 14564384981) (lf 1103500669115629636) (lf 14564384981) (lf 14564384981)) (lf 3260681) (lf 1053959967663112203))) (node (node (node (lf 9740061023700435124228) (lf 131948911951912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 14295867589) (lf 8634112166567665778764) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 7969885243834116915238) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 1243022085866012676) (lf 963864884029079596) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 114912724082829) (lf 1144031961552978006) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957) (lf 119855827861544)) (node (node (lf 3422855203) (lf 123151745204276) (lf 3422855203) (lf 3422855203)) (node (lf 14698602707) (lf 1103500665089097736) (lf 14698602707) (lf 14698602707)) (lf 2007269) (lf 116557292929078)) (node (node (lf 130303739076749) (lf 1080976068271767606) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510733373595) (lf 747672309095251976) (lf 121510733373595) (lf 121510733373595)) (lf 3195163) (lf 1144034160575987723))) (node (node (node (lf 11611021453) (lf 981901273039798312) (lf 11611021453) (lf 11611021453)) (node (lf 15503843527) (lf 9371909876321398472788) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 8781650092559614853200) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 963857191810515078) (lf 9371864818334892130348) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7449862223) (lf 8855491117547673960538) (lf 7449862223) (lf 7449862223)) (lf 140203907735787) (lf 963864887317676076)) (node (node (lf 55528357437477) (lf 963886874261880884) (lf 55528357437477) (lf 55528357437477)) (node (lf 9003002018649834406036) (lf 1103472078994309146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139654554501334) (lf 1026932871938015243)) (node (node (lf 1974417) (lf 1080981565829988406) (lf 1974417) (lf 1974417)) (node (lf 1810645) (lf 7231862344203410636812) (lf 1810645) (lf 1810645)) (lf 3391797) (lf 1080989262411497479))))) (node (node (node (node (node (lf 548869) (lf 125353654681700) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 119854821228598) (lf 1466531) (lf 1466531)) (node (lf 53332690034719) (lf 7453367388276404027404) (lf 53332690034719) (lf 53332690034719)) (lf 3408183)) (node (node (lf 7527046280383705464964) (lf 1080980466318344232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 14027382981) (lf 8486511196778003169364) (lf 14027382981) (lf 14027382981)) (lf 195719848542244) (lf 3285391)) (node (node (lf 1220745) (lf 8486457131592242069548) (lf 1220745) (lf 1220745)) (node (lf 13893198023) (lf 1144034160576233562) (lf 13893198023) (lf 13893198023)) (lf 140203907735727) (lf 1008900880973791243)) (node (node (lf 125905692565637) (lf 1053958868151468084) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232775720983) (lf 134701583253536) (lf 52232775720983) (lf 52232775720983)) (lf 2007277) (lf 112158239719435))) (node (node (node (lf 7158066364012550996100) (lf 131950724448368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434221) (lf 1144046255204073526) (lf 434221) (lf 434221)) (node (lf 140202833862815) (lf 8781587010278994346006) (lf 140202833862815) (lf 140202833862815)) (lf 3342667)) (node (node (lf 1433759) (lf 1144037459110920232) (lf 1433759) (lf 1433759)) (node (lf 58829979639883) (lf 1080980466855444564) (lf 58829979639883) (lf 58829979639883)) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 10335977612) (lf 8634058105779951190060) (lf 10335977612) (lf 10335977612)) (node (lf 123709085573325) (lf 8634112179761805312100) (lf 123709085573325) (lf 123709085573325)) (lf 202317723713616) (lf 112159514787892)) (node (node (lf 22542605918217) (lf 1080983764853276724) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139) (lf 116557293224020))) (node (node (node (lf 7231862348606289805445) (lf 94566053412904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 46734412128323) (lf 8855419052257054507084) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018337) (lf 7453232293481722200100) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 3422724115) (lf 954857684640104492) (lf 3422724115) (lf 3422724115)) (node (lf 8634058123378647646346) (lf 8855464093750886432854) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411962027) (lf 9060679691)) (node (node (lf 14966579355) (lf 9371981911925203976236) (lf 14966579355) (lf 14966579355)) (node (lf 6107603027) (lf 1144042956669255786) (lf 6107603027) (lf 6107603027)) (lf 2023669) (lf 128652189450292)) (node (node (lf 1417261) (lf 126451891093556) (lf 1417261) (lf 1417261)) (node (lf 15101272277) (lf 1103500669920936016) (lf 15101272277) (lf 15101272277)) (lf 3244303) (lf 1008926169741606923))) (node (node (node (lf 221195) (lf 125351036895272) (lf 221195) (lf 221195)) (node (lf 15369543813) (lf 1053954471044661324) (lf 15369543813) (lf 15369543813)) (node (lf 7181492323) (lf 8191327237512327004198) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 1745045) (lf 1080958476085542956) (lf 1745045) (lf 1745045)) (node (lf 8707854109071898132676) (lf 1008926171352268890) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906480301) (lf 125351036780555)) (node (node (lf 12013838499) (lf 139646432886836) (lf 12013838499) (lf 12013838499)) (node (lf 8043744303020015894674) (lf 1103496267847827476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479) (lf 123154362794038)) (node (node (lf 7449600047) (lf 1008922871206674486) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867162) (lf 7453367386077380771848) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244321) (lf 1035951066443415563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897874022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387137825643986964) (lf 1080987063388209206) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701903) (lf 8191102047635353419796) (lf 69825498701903) (lf 69825498701903)) (lf 3309885)) (node (node (lf 81605370723245044590002182) (lf 1026938369496236072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1630345) (lf 9371954912317672259668) (lf 1630345) (lf 1630345)) (lf 15369543845) (lf 3441009)) (node (node (lf 1269787) (lf 9371900847131911159852) (lf 1269787) (lf 1269787)) (node (lf 16040714439) (lf 1026943868396666976) (lf 16040714439) (lf 16040714439)) (lf 140203773485263) (lf 1053936879865249836)) (node (node (lf 1026915284114751620) (lf 981902372551442484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232641372183) (lf 134704133701664) (lf 52232641372183) (lf 52232641372183)) (lf 2089087) (lf 963886877818667092))) (node (node (node (lf 4630585349) (lf 139647305891960) (lf 4630585349) (lf 4630585349)) (node (lf 1432213954964602910) (lf 8412670172889455689804) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 140202699612367) (lf 891803990382395424) (lf 140202699612367) (lf 140202699612367)) (lf 3457357)) (node (node (lf 1140957193) (lf 1144039658134208552) (lf 1140957193) (lf 1140957193)) (node (lf 120410416455883) (lf 8486484176279750525014) (lf 120410416455883) (lf 120410416455883)) (lf 1974501) (lf 3187075)) (node (node (lf 14765162636) (lf 8412724198492798189612) (lf 14765162636) (lf 14765162636)) (node (lf 15101206733) (lf 1053967665184194660) (lf 15101206733) (lf 15101206733)) (lf 1974511) (lf 117656804573236)) (node (node (lf 162730472669192) (lf 1035951066443415604) (lf 162730472669192) (lf 162730472669192)) (node (lf 66526426882133) (lf 1103512761730449446) (lf 66526426882133) (lf 66526426882133)) (lf 3326211) (lf 981902375571374166))) (node (node (node (lf 319495) (lf 116553870114856) (lf 319495) (lf 319495)) (node (lf 55531042021381) (lf 8855446073854818779212) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457315872) (lf 7305793448880598712356) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 10403111059) (lf 1035922479140732972) (lf 10403111059) (lf 10403111059)) (node (lf 42336231399437) (lf 1035945570093285462) (lf 42336231399437) (lf 42336231399437)) (lf 1071986469458493610) (lf 3489988619)) (node (node (lf 1297089471455674384) (lf 1080958476622889004) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5839151123) (lf 134699301470216) (lf 5839151123) (lf 5839151123)) (lf 2023651) (lf 8053489671)) (node (node (lf 1351104630041640972) (lf 1144042956669141044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558297154224275530) (lf 7231799291609604079624) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157) (lf 1035947767908483083))) (node (node (node (lf 1269899) (lf 1008918473160097832) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 8043744303011894837332) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 1071971067906097214) (lf 7181459491) (lf 7181459491)) (lf 3539301)) (node (node (lf 47832446984211) (lf 7896125292435443646508) (lf 47832446984211) (lf 47832446984211)) (node (lf 1695823) (lf 8855464095949909688410) (lf 1695823) (lf 1695823)) (lf 69826572574827) (lf 8053391371)) (node (node (lf 15235080355) (lf 1008918473160097844) (lf 15235080355) (lf 15235080355)) (node (lf 48933972254741) (lf 1103473178237517846) (lf 48933972254741) (lf 48933972254741)) (lf 8523800631) (lf 128649974431755)) (node (node (lf 11745452199) (lf 1080980466318344246) (lf 11745452199) (lf 11745452199)) (node (lf 14832853205) (lf 6125012663782550487052) (lf 14832853205) (lf 14832853205)) (lf 3408169) (lf 1080987063388209163)))) (node (node (node (node (lf 1335429) (lf 1080992562489983082) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578662) (lf 125352379449398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195735) (lf 6125057705276382412822) (lf 123710025195735) (lf 123710025195735)) (lf 3178821)) (node (node (lf 1433745) (lf 1144031961552699432) (lf 1433745) (lf 1433745)) (node (lf 1777861) (lf 9371972926716181774420) (lf 1777861) (lf 1777861)) (lf 56631493189671) (lf 3359091)) (node (node (lf 14698143899) (lf 8486466138791496826924) (lf 14698143899) (lf 14698143899)) (node (lf 62127843434573) (lf 1035951067651424352) (lf 62127843434573) (lf 62127843434573)) (lf 9372026984762366017742) (lf 94566053412871)) (node (node (lf 30239724216359) (lf 1053959967663112244) (lf 30239724216359) (lf 30239724216359)) (node (lf 122610110882003) (lf 134701180764196) (lf 122610110882003) (lf 122610110882003)) (lf 1720444884563509310) (lf 1008922874092453972))) (node (node (node (lf 10000343173) (lf 954857684640038952) (lf 10000343173) (lf 10000343173)) (node (lf 13624713411) (lf 954875279242330188) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194702) (lf 122052099424288) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391829)) (node (node (lf 5436088337) (lf 1080992560946429992) (lf 5436088337) (lf 5436088337)) (node (lf 129207314784459) (lf 8412724221582542372950) (lf 129207314784459) (lf 129207314784459)) (lf 58830516477995) (lf 3383707)) (node (node (lf 4228128799) (lf 1008900882584829996) (lf 4228128799) (lf 4228128799)) (node (lf 123709085556881) (lf 1144039658134372452) (lf 123709085556881) (lf 123709085556881)) (lf 1974481) (lf 123154362794036)) (node (node (lf 11611234467) (lf 1144037459110920244) (lf 11611234467) (lf 11611234467)) (node (lf 1549304248956297302) (lf 134704670638142) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3383707) (lf 1035945571099918422))) (node (node (node (lf 1368199) (lf 125351036878888) (lf 1368199) (lf 1368199)) (node (lf 14295802051) (lf 8855464088253328293964) (lf 14295802051) (lf 14295802051)) (node (lf 123709958095056) (lf 8191327236412815376420) (lf 123709958095056) (lf 123709958095056)) (lf 3318163)) (node (node (lf 1220629) (lf 1144008871808237612) (lf 1220629) (lf 1220629)) (node (lf 1495237412451287052) (lf 9371999949413457674326) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15906726117) (lf 112155286634507)) (node (node (lf 1335331) (lf 116553870131252) (lf 1335331) (lf 1335331)) (node (lf 14698586323) (lf 1103489669972656136) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 139647037456436)) (node (node (lf 95119232770189) (lf 954875276826345526) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765570287405265141786) (lf 7231817306008113594376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927) (lf 119854821228555))) (node (node (node (lf 9887652990688889487364) (lf 112158239719464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12027736550504854511622) (lf 8634040113371674230868) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 7969930299621600002122) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 84023517546408279781031942) (lf 8633995055385167888428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449731147) (lf 8855473103149164445786) (lf 7449731147) (lf 7449731147)) (lf 69826438324327) (lf 918828887084204043)) (node (node (lf 29139809902627) (lf 1080976068271767604) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531272257522401300) (lf 1103500666028621846) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 17114783975) (lf 9329115190)) (node (node (lf 1974447) (lf 1008923970718318646) (lf 1974447) (lf 1974447)) (node (lf 15101305037) (lf 747674506507845644) (lf 15101305037) (lf 15101305037)) (lf 3244331) (lf 1144037459110920203)))) (node (node (node (node (lf 1335435) (lf 128652189565034) (lf 1335435) (lf 1335435)) (node (lf 1458346) (lf 1080992560946430006) (lf 1458346) (lf 1458346)) (node (lf 123710025162959) (lf 7674593214670058078230) (lf 123710025162959) (lf 123710025162959)) (lf 3260743)) (node (node (lf 1695883) (lf 1026943867054456872) (lf 1695883) (lf 1695883)) (node (lf 1777801) (lf 9371981933915436531796) (lf 1777801) (lf 1777801)) (lf 13208400238163494748198) (lf 3252619)) (node (node (lf 14698143899) (lf 9371909854331165917228) (lf 14698143899) (lf 14698143899)) (node (lf 62127843418129) (lf 9371999954911015813216) (lf 62127843418129) (lf 62127843418129)) (lf 9372026984762097385646) (lf 1144008871808172039)) (node (node (lf 95668720124038) (lf 1008926169741606964) (lf 95668720124038) (lf 95668720124038)) (node (lf 135804653068439) (lf 1103500666968145956) (lf 135804653068439) (lf 135804653068439)) (lf 17114775790) (lf 1035944469373550603))) (node (node (node (lf 13221601413) (lf 1026915279751708712) (lf 13221601413) (lf 13221601413)) (node (lf 14161633475) (lf 8486466156383682871372) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918370892693662) (lf 972888576092618784) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359063)) (node (node (lf 1187977) (lf 1144046255204073512) (lf 1187977) (lf 1187977)) (node (lf 129207314768067) (lf 1008923972329013334) (lf 129207314768067) (lf 129207314768067)) (lf 1630361895557480490) (lf 3506559)) (node (node (lf 4228112407) (lf 1026915281094344748) (lf 4228112407) (lf 4228112407)) (node (lf 132506252353681) (lf 9372026979807314968678) (lf 132506252353681) (lf 132506252353681)) (lf 811091) (lf 126450682724363)) (node (node (lf 129204361715875) (lf 125352379449396) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101272279) (lf 1103496271203270726) (lf 15101272279) (lf 15101272279)) (lf 3195149) (lf 1080981567373705302))) (node (node (node (lf 1188959098322862084) (lf 8053489704) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369609413) (lf 8855473095452583051340) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 8191246172719034187814) (lf 6913040483) (lf 6913040483)) (lf 3473761)) (node (node (lf 1220755) (lf 981879282806997036) (lf 1220755) (lf 1220755)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 119852807553035)) (node (node (lf 3422871587) (lf 125351036895284) (lf 3422871587) (lf 3422871587)) (node (lf 14430134467) (lf 1103503963624030216) (lf 14430134467) (lf 14430134467)) (lf 2007253) (lf 117656804573238)) (node (node (lf 1062944631225090188) (lf 112158239719478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066955) (lf 7305658325498614562824) (lf 122610245066955) (lf 122610245066955)) (lf 3244315) (lf 1144034161448697946))) (node (node (node (lf 13758505101) (lf 1008922871206674472) (lf 13758505101) (lf 13758505101)) (node (lf 15503909063) (lf 8855419056655101018196) (lf 15503909063) (lf 15503909063)) (lf 15772442819) (lf 3441003)) (node (node (lf 10134659209) (lf 7896161321232462676012) (lf 10134659209) (lf 10134659209)) (node (lf 14027448523) (lf 1053962167626055770) (lf 14027448523) (lf 14027448523)) (lf 132507192090831) (lf 981879282806915079)) (node (node (lf 29139809902597) (lf 981901273039798324) (lf 29139809902597) (lf 29139809902597)) (node (lf 9003002017000365523092) (lf 1103475377529241626) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 206716307161176) (lf 1035940071326973963)) (node (node (lf 131953073684624) (lf 117655797940278) (lf 131953073684624) (lf 131953073684624)) (node (lf 1810637) (lf 7453223273088327909388) (lf 1810637) (lf 1810637)) (lf 3473717) (lf 1080989263955099748))))) (node (node (node (node (node (lf 155659) (lf 1144039658134208523) (lf 155659) (lf 155659)) (node (lf 1466515) (lf 1026943867054456886) (lf 1466515) (lf 1466515)) (node (lf 53332690001999) (lf 8191327223218675843084) (lf 53332690001999) (lf 53332690001999)) (lf 3424567)) (node (node (lf 253969) (lf 116556286296104) (lf 253969) (lf 253969)) (node (lf 1630405) (lf 8634085149367948017748) (lf 1630405) (lf 1630405)) (lf 1603336999258325028) (lf 3309935)) (node (node (lf 1777813) (lf 8634031084182186917932) (lf 1777813) (lf 1777813)) (node (lf 14966972619) (lf 8486529217773582450784) (lf 14966972619) (lf 14966972619)) (lf 140203773485287) (lf 1026915279751708683)) (node (node (lf 94569074278532) (lf 1080980466318344244) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106488855) (lf 16442179616) (lf 48934106488855) (lf 48934106488855)) (lf 2007261) (lf 963886874261880839))) (node (node (node (lf 872488965) (lf 1144046255204073483) (lf 872488965) (lf 872488965)) (node (lf 21206827052) (lf 139646433427510) (lf 21206827052) (lf 21206827052)) (node (lf 122610245099727) (lf 8191327228716233981974) (lf 122610245099727) (lf 122610245099727)) (lf 3375437)) (node (node (lf 1695903) (lf 1053967664244621352) (lf 1695903) (lf 1695903)) (node (lf 58829979607107) (lf 9372026969911710318676) (lf 58829979607107) (lf 58829979607107)) (lf 16175128805) (lf 3473785)) (node (node (lf 14765211796) (lf 8855419034664868462636) (lf 14765211796) (lf 14765211796)) (node (lf 15101206735) (lf 8855473108646722584676) (lf 15101206735) (lf 15101206735)) (lf 202317723713616) (lf 116557292929076)) (node (node (lf 162730472685604) (lf 119854821228596) (lf 162730472685604) (lf 162730472685604)) (node (lf 9076798002144061472918) (lf 1103496269055787046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907) (lf 116556286296075))) (node (node (node (lf 1105927) (lf 1144008871808172072) (lf 1105927) (lf 1105927)) (node (lf 55531042021443) (lf 981896877006602316) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 7674593222366639472676) (lf 53332689952801) (lf 53332689952801)) (lf 3342681)) (node (node (lf 1812127763) (lf 963864884029063212) (lf 1812127763) (lf 1812127763)) (node (lf 8634058124478159274122) (lf 1026938370838528086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411765419) (lf 94560953106443)) (node (node (lf 14966579351) (lf 8855491092258906521644) (lf 14966579351) (lf 14966579351)) (node (lf 5704933443) (lf 1144046255204139120) (lf 5704933443) (lf 5704933443)) (lf 2007267) (lf 131950455947316)) (node (node (lf 3020251173) (lf 1144040757645852724) (lf 3020251173) (lf 3020251173)) (node (lf 1777877) (lf 1103503968455868496) (lf 1777877) (lf 1777877)) (lf 3260687) (lf 1026940568519524363))) (node (node (node (lf 352267) (lf 131948911968296) (lf 352267) (lf 352267)) (node (lf 125908377247941) (lf 9371999943915899535436) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 8781623047872106397734) (lf 6913024067) (lf 6913024067)) (lf 3424613)) (node (node (lf 14295408773) (lf 94566053494828) (lf 14295408773) (lf 14295408773)) (node (lf 8707854109071898132620) (lf 9371954915616207143002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356) (lf 126452897726504)) (node (node (lf 15235063971) (lf 954875276826345524) (lf 15235063971) (lf 15235063971)) (node (lf 1744981) (lf 1103500665894404116) (lf 1744981) (lf 1744981)) (lf 8121147447) (lf 125353386082358)) (node (node (lf 1433771) (lf 1026937269984591926) (lf 1433771) (lf 1433771)) (node (lf 999920078253801626) (lf 8191246156226359771144) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277089) (lf 1053965467167572064)))) (node (node (node (node (lf 1106053) (lf 126451891093515) (lf 1106053) (lf 1106053)) (node (lf 34638307680295) (lf 123153356161078) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701855) (lf 8191246162823429537812) (lf 69825498701855) (lf 69825498701855)) (lf 3277119)) (node (node (lf 1187979) (lf 1053959967663112232) (lf 1187979) (lf 1187979)) (node (lf 14564335813) (lf 8634103163766457532500) (lf 14564335813) (lf 14564335813)) (lf 9003074083391570215076) (lf 3457393)) (node (node (lf 1270031589404983306) (lf 8043744281021662281772) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16040845519) (lf 9371972933313251541088) (lf 16040845519) (lf 16040845519)) (lf 140203773485231) (lf 1053936877918584843)) (node (node (lf 125355869642884) (lf 1008923970718318644) (lf 125355869642884) (lf 125355869642884)) (node (lf 103367511432038939215151174) (lf 134704670638112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983) (lf 981901276059746388))) (node (node (node (lf 4630683653) (lf 94561490010152) (lf 4630683653) (lf 4630683653)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 999890383049900064) (lf 140202699612319) (lf 140202699612319)) (lf 3490125)) (node (node (lf 2214731789) (lf 1053968763756265512) (lf 2214731789) (lf 2214731789)) (node (lf 129206509478091) (lf 8855419057754612645974) (lf 129206509478091) (lf 129206509478091)) (lf 16108011748) (lf 3219847)) (node (node (lf 1302559) (lf 8486511174787770613804) (lf 1302559) (lf 1302559)) (node (lf 16174948557) (lf 9371999957110039068772) (lf 16174948557) (lf 16174948557)) (lf 16175194321) (lf 119852807651335)) (node (node (lf 1400875) (lf 1053965465221333044) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 134703328297022) (lf 66526963769431) (lf 66526963769431)) (lf 3482023) (lf 1008923973335646294))) (node (node (node (lf 581639) (lf 117653515960360) (lf 581639) (lf 581639)) (node (lf 11953868503918561476612) (lf 1008918474770874444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179345) (lf 7453367401470543560740) (lf 123710025179345) (lf 123710025179345)) (lf 3473755)) (node (node (lf 12013723795) (lf 1053936877918650412) (lf 12013723795) (lf 12013723795)) (node (lf 44535388872717) (lf 9371981935014948159574) (lf 44535388872717) (lf 44535388872717)) (lf 1062978719843958954) (lf 9060139048)) (node (node (lf 158336117121054) (lf 9372026947921477763116) (lf 158336117121054) (lf 158336117121054)) (node (lf 6107586627) (lf 1103472077786349576) (lf 6107586627) (lf 6107586627)) (lf 2023635) (lf 9060679732)) (node (node (lf 11611234469) (lf 131949449314356) (lf 11611234469) (lf 11611234469)) (node (lf 1558297154224275482) (lf 7305586267904576503816) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227925) (lf 1053962166686400523))) (node (node (node (lf 1400971) (lf 1026932871938015272) (lf 1400971) (lf 1400971)) (node (lf 56630687883331) (lf 8265105231896812109908) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 999917870841004094) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 47832447049751) (lf 8043699245025388494892) (lf 47832447049751) (lf 47832447049751)) (node (lf 5436465223) (lf 1026940569861783642) (lf 5436465223) (lf 5436465223)) (lf 69826572574823) (lf 139647037456424)) (node (node (lf 15235113123) (lf 1026932871938015284) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522516036) (lf 1103489670912180246) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 7986798679) (lf 131950455947318)) (node (node (lf 16040452267) (lf 116556286296118) (lf 16040452267) (lf 16040452267)) (node (lf 14832853197) (lf 6272586616372495335436) (lf 14832853197) (lf 14832853197)) (lf 3424553) (lf 123154362990688)))) (node (node (node (node (lf 1597573) (lf 1080992560946429963) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 1144039658134208566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 7674584207470803320854) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 1695889) (lf 1035947767908483112) (lf 1695889) (lf 1695889)) (node (lf 1613961) (lf 8634112170965712289876) (lf 1613961) (lf 1613961)) (lf 61029808136231) (lf 3391859)) (node (node (lf 1269907) (lf 8634040091381441675308) (lf 1269907) (lf 1269907)) (node (lf 62128917192783) (lf 9371981940512506298464) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017710) (lf 94567060668460)) (node (node (lf 56628540153895) (lf 1080981565829988404) (lf 56628540153895) (lf 56628540153895)) (node (lf 122609976631495) (lf 1103489671851704356) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884026638398) (lf 1026937272333533268))) (node (node (node (lf 11074084997) (lf 963864884028997672) (lf 11074084997) (lf 11074084997)) (node (lf 14161584323) (lf 9371900864724097204300) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 972885277557686304) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424597)) (node (node (lf 9731940489) (lf 128650914381864) (lf 9731940489) (lf 9731940489)) (node (lf 120410416439491) (lf 8486511197877514797142) (lf 120410416439491) (lf 120410416439491)) (lf 1630363545429098570) (lf 3408255)) (node (node (lf 6375612447) (lf 9371954890327439704108) (lf 6375612447) (lf 6375612447)) (node (lf 16175079633) (lf 8855491124144743727206) (lf 16175079633) (lf 16175079633)) (lf 974947) (lf 125353386082356)) (node (node (lf 129204227498147) (lf 1035953265466703924) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709622509781) (lf 134705073340478) (lf 123709622509781) (lf 123709622509781)) (lf 3178761) (lf 1035945568885194763))) (node (node (node (lf 1630343) (lf 126450682724392) (lf 1630343) (lf 1630343)) (node (lf 15369543875) (lf 1026932873280389196) (lf 15369543875) (lf 15369543875)) (node (lf 123709958062288) (lf 8191237165519779430438) (lf 123709958062288) (lf 123709958062288)) (lf 3375457)) (node (node (lf 46732801122323) (lf 918828887084285996) (lf 46732801122323) (lf 46732801122323)) (node (lf 1495239061920055308) (lf 1080981566367072342) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 15906726093) (lf 116557292929064)) (node (node (lf 2617548835) (lf 117653515976756) (lf 2617548835) (lf 2617548835)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (lf 1728691) (lf 139646432870411)) (node (node (lf 11611185293) (lf 1008918473160097846) (lf 11611185293) (lf 11611185293)) (node (lf 122610379350219) (lf 882780298318970888) (lf 122610379350219) (lf 122610379350219)) (lf 3277079) (lf 119856096542810))) (node (node (node (lf 81000834017446539126980612) (lf 1144026463994478632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14430036163) (lf 8855401042256591503444) (lf 14430036163) (lf 14430036163)) (node (lf 15772475619) (lf 8191291228506517274698) (lf 15772475619) (lf 15772475619)) (lf 3539303)) (node (node (lf 14429642899) (lf 8855355984270085161004) (lf 14429642899) (lf 14429642899)) (node (lf 6375989319) (lf 1035947769116541018) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422) (lf 954857684640038919)) (node (node (lf 55528894275619) (lf 112158239719476) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311307415701) (lf 1103503964563554326) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959) (lf 139647037456438)) (node (node (lf 1417361) (lf 1026938369496236086) (lf 1417361) (lf 1417361)) (node (lf 1843421) (lf 882782497342226444) (lf 1843421) (lf 1843421)) (lf 3391789) (lf 1035953265466703883)))) (node (node (node (node (lf 1335443) (lf 1144042956669141003) (lf 1335443) (lf 1335443)) (node (lf 1458330) (lf 128650914381878) (lf 1458330) (lf 1458330)) (node (lf 140202833862871) (lf 7969741119849947774998) (lf 140202833862871) (lf 140202833862871)) (lf 3342663)) (node (node (lf 1302663) (lf 1053965465221333032) (lf 1302663) (lf 1302663)) (node (lf 972891882010476680) (lf 8855491114249139077204) (lf 972891882010476680) (lf 972891882010476680)) (lf 13208400242012120989734) (lf 3375481)) (node (node (lf 14698111123) (lf 8265123224305089069100) (lf 14698111123) (lf 14698111123)) (node (lf 62128917192721) (lf 1080987063925211232) (lf 62128917192721) (lf 62128917192721)) (lf 1974385) (lf 1144008871808172043)) (node (node (lf 126455045701766) (lf 1026940568519524404) (lf 126455045701766) (lf 126455045701766)) (node (lf 9076798002144061571270) (lf 1103503965503078436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114775774) (lf 1053958868151468043))) (node (node (node (lf 11074183301) (lf 1035922479140667432) (lf 11074183301) (lf 11074183301)) (node (lf 15235375299) (lf 963882478497087564) (lf 15235375299) (lf 15235375299)) (node (lf 9371950412022486253726) (lf 999910174259494944) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408215)) (node (node (lf 1712273) (lf 139646433427496) (lf 1712273) (lf 1712273)) (node (lf 8043708269824413548682) (lf 9371954913417183887446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355938164155175485482) (lf 9060122635)) (node (node (lf 6375596055) (lf 9371972904725949218860) (lf 6375596055) (lf 6375596055)) (node (lf 8855446076609906966672) (lf 1144040757646000230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811059) (lf 128649974415367)) (node (node (lf 15772016811) (lf 1144039658134208564) (lf 15772016811) (lf 15772016811)) (node (lf 15101272279) (lf 1103500669249847366) (lf 15101272279) (lf 15101272279)) (lf 3244301) (lf 117656804851798))) (node (node (node (lf 1122437) (lf 139646432870440) (lf 1122437) (lf 1122437)) (node (lf 13758931077) (lf 1035940072535146572) (lf 13758931077) (lf 13758931077)) (node (lf 7181475939) (lf 7969930279830390702118) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 14295408787) (lf 1008900880973873196) (lf 14295408787) (lf 14295408787)) (node (lf 130305886871693) (lf 8486511200076538052698) (lf 130305886871693) (lf 130305886871693)) (lf 16175177901) (lf 123154362794024)) (node (node (lf 6644097059) (lf 128649974431796) (lf 6644097059) (lf 6644097059)) (node (lf 14430134419) (lf 1103500665357533196) (lf 14430134419) (lf 14430134419)) (lf 2023543) (lf 117653515976715)) (node (node (lf 4228243499) (lf 1144026463994478646) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 8191102041038283653128) (lf 122610245066907) (lf 122610245066907)) (lf 3277083) (lf 1026943869403299936))) (node (node (node (lf 11610988677) (lf 1026937269984591912) (lf 11610988677) (lf 11610988677)) (node (lf 127008023044291) (lf 981901275053113428) (lf 127008023044291) (lf 127008023044291)) (lf 15772442787) (lf 3457387)) (node (node (lf 1237141) (lf 8043735273822407524396) (lf 1237141) (lf 1237141)) (node (lf 14027448519) (lf 9371999951612480929882) (lf 14027448519) (lf 14027448519)) (lf 132507192090799) (lf 981879285827190828)) (node (node (lf 55528894308389) (lf 1008922871206674484) (lf 55528894308389) (lf 55528894308389)) (node (lf 9003002018649834291348) (lf 1103492969715548186) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 25233924214) (lf 1053954470104891399)) (node (node (lf 1466419) (lf 1144031961552699446) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 8191093036038052151308) (lf 1826911) (lf 1826911)) (lf 3506485) (lf 1080989262411497483))))))
set_option maxRecDepth 524288 in
private def p26441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ba69ec47f1a7935861fc8d5f8aba162a6aec3fb0b151a760ec869c9ab719cc32683cc9ab3140c2cd4685804e1a122f4cc990b7601720ccc1eb0b39016e0ab805b0bd20662683c14b1a0e17926abc577083e167a6aac4d7099d354e27d84cc9a5707ac6954d5185e20c826a7c02b00b9353626e8c929a97179c2d44d4988ee133a6a3c3b906a616ca6a2c22f04e113f627e80aa8b7b16f42f14d2f88e2133a686c4d3099d341e2dc805c8d6b008c0c5414d88920532358cc990b511abe298858a8643184c19046ad82ca061a2e8c5d10b51076e0ed858a8d4b08bc139469d85c6021234dc45d191d1a661fe81268d2b135c2c546918c920f32170c0bb05c20212343c65f0895093e1a7824e8d0b018c683467f826634ba17fc05705fd18c6177863080ef018c03b405d80920172087c065021d06660268198822301940884273809e09ca03ac06300e90aae03482aa84e3013c1384275809e09d20cdc04d033503d602580f481e7012c07940f1809603c2154c069055119e618c82d08ce71a9434c46678d4a19ca320c6a50c81181e35286068bdf1a942f746618d4a199a314c6b10c5117de35885f68b4f1a742d345cf8d3a173a309c6ad1a19168e35685a28c03184c30045f98c2617e22f9c6130be5197e330865e8ca31984328463b8cc218ea317c6610c5d19d6348867e8cdf1a4433a462d8d2218b2334c6910cd1182e35a860a8cab1ad433c46478d6a19ba308c6110c8d16b632a85ac8ca7195434346458d0a194a306c6850c89179e34285e68b4b1abc2d245438d36150a305c6950a85089e30582268b5b1834113400d8b5a00322d4c5a90019169e2d3800c8b4b169400645a38b4600326a1c3fb198934fe0988d3e99fb015467e4cb180de32c2656c06f19590afe03882be810b01ac042419d80aa0672160c07105810b1603882c4833f01540cf41a180aa06820e1c06f03850dee2ae837a81f7014c07d448f8ab6123a1bfc55d06fd0de62ae837886fb15741be41a380aa068a6a0c5e5029534fe03280c3021d34f623e80249a7713842c5428380ae0a0a69cc43b087a34de1ad83e89a6b13ec2d04d338812243a312c6110c4934c619782e49a5f03040784d2d80da051468f4d2b8a5a07f2694c17f191d349e011826a9a4b09f41d245c786161292046c5c70119348e1df84589a430f2422c42ff817e0bfc0554d1f817e0c0405545d18d0a174268ec0ab017204b268dc6170b6d34661e484509a2f1a5c3384cff99fe0542310c6af0c41339e03781e701550b0e03882c28c37012468b45c5811a339c07945c1811a17042e286ad0d3a16dc30d8d1780ba00141384d1581723442163c071058d344e45888b509ea22f2688c05503d202aa687c0491a1d01de01380768c63012413943218c620c82687c00500b9172e2e5808c9a1b170404646978d621a5c2a1405b80920694015805a8c1f1a1430745c3801a02342e185a48c3f184430f4d0b80760754684c163030d341e02480ad00ea01742dfc5b90b7d34161a58401079d340e2008b0e82c301540b04d01868a0dba0d8c067036117c666c86a70d2217c40d34cff8baa179267ec1e9033933ee34885f099bf023466f805c99f3192c1e7416183d2058267bc6b70c971ac43254ca1889a32842c046a38d4a1a8a2e4c5c90119190e32186610d7918d6358863499eb15ac20485948d671ad43598cd299e70c0c0554cf18bca16e634e85b88b7b1abc2de4cef9906198a676c48519c3150c6708662806b00cc01a812a99d717140464ce98d3a186a2d5c5ab0119175634e85d499cf175434e85c48b5716ac2e348cd89ea2332671c05b011a337e66f85b68bbf1a142ef45d78c2e17822d5c5ab0bae03c22f4cce30bd1176e35785da8c2f1ab430b45c38d5e170a672c14b011a337c2f045eb8bae1a142f54ce38d5a16da2e6c14b01b6178c35785cc99c31ad434a467b8d6e063e358867a8313062400a818e99bf1ab42e0416182c2067266ec6bb0d1f148c2d7c5af0d1d336e00b8023030d33662b0857e99af0ea42c045b58d6616d4304c69f0afd16ce2ae825b07f20de20b6c5b30c1105ae0b5816d0ab116c61b8863b0b0216c43544ccf999e1aca66ac5630af9334e2b0859499a31a842fdc6b10bf5333e2da869f0b0133362b08580999718dc1b84cc98ada1652301c6b50c05331e22586350d621962662c0e5024d330e2ae835307760fec072837a99830d141b84cbf87de162a34cc6990a8518de3528636997b108c6594cbb8c66192635a86489973192435a869e996f0f3c2a1864d0d4a1a6231ec6b50c7932d610f8221040a070a659c1fb03ea02aa658c16f03de070a657c547192532b60f681c2849f0d141a8824f001a185435685a29957135c1f782b505c932a62c88ca78a421acc35a8688994b15f4651c44b19431a8c352865a993f0d0c1b7416582ca058c11143a784720e9a64ec071060a08e41634c9b8c3a326634285d6992f02740518024887313942c543a780e20c1415f43a1874e153c1d044358872029c21a4c958a92324e1fe858a99230a8c25d4c8f8afe1214646c6a10ccb1ac43324c8b89ca32261fa858a990f0a8c1e94c85864e0ce40554c838d6a1aca55dcc8315120eb455d4c83875e0ec453b4c818ace16021acc35706b200920d1c16903da068a63fc40106960f3263ec197034d) (q (ReplayFast.packedGroup 6 0x3ea6fbc1e903f937d625c8df3835e08726f8c6510d7a193c33a84ed096e37be29b85909bd307646f3c0b9010937661fe8de69b8f0f242294dbb8596112a6d9c319195136b62778ca89b5711742424da386860eac1b84d8f8686363a6cac665090933b622e8cec9b23197c35e4d8f875633d41b886370d7135ee1f9858a9ac70fcc1bc4b7d86b60f92409c3550b65203e1aa83789017134c2c5480981760cfa3fbc4e30b151f9624186610cf91f3626c858a8f3b02ec04240cb8196203a3bec40308991c261f6835506f50a163508ccc8197032c3508d94819737643fb818f0196364c40440cb831e032c6bd864b00ca01a414287e51b66162c2ae8dd31b550a160c780cb1af61df43258285102601940348dc50f9a363c384858b00ca019c0dc811b16f91df63258629050a204c03280690ef9032e3258629050a204c0328069019636cc3f2877d9b5a371a065c80b0f3a1f9431480cb1b3e363c6f4877c8f6f18d433284830a7a0dba3cecdd90fee18a4065806900c61edc3be8d630f3a092416a4d638c9636ec1e1837a8f6f37643fb818f0c9619940658285102601940348da31ac61e746dd837d06f6090c1db84830f6e116c29e8d910f9a0ad426784c907c607bc20b851c9b2310441ea4d638c9601940348d170f9a0ad46b182431b21358e034864b00ca345c3e68d630f6e0eb46f6c3431bc718d41b74dd99b2a1a840c78de3050a204c034806709b613546ec880a9bc73654350864b1bc61f946d98deb8ab6162a6f1cd950d4218a46f1877d1b3e12b44054de380d23654350864b00ca032c6f1879d1a2e1f341f78d8f1bd31c246f3c0830259379608d812a9bc70a14409806500d236ec6e287cd07da09841be4dcb9b96375a6f0c26106fd377e19b84589bb70ffc2c84da78cea12f26d2c35306f536561428cd9102536461968caa9997099c24740cb9b2236543e680cb0fca0354032806907ee162c2ae855b0f3a1fdc68b8345199619341d4863708b20dcc19682490ef936466ca87cd01961f946d2880b1b22162414288130ac20194034806709b220242768dd70cfa1a040c786a30ca21a2c6ed83d09b2b377c6ca8da69bbf032c6e987e49bbb06e41114d9581961f941f582851026158403480671b2a20242768dd70cfa19d40c786a30d761a2c2c88ddb87fe14842be8311075211426ecc8091baf13b425d4dd588e213226e9c3eb0236374610f8dcf8a96162a065c0e501961e726e6c3ef056a0f8a6e5c6550c4d372632c844a9b8f1f346e2c40307a136ee032806906820d546dd40cb81aa0ec466580cb0f99332e03280691a2e0d14361cccb0c99032e1f883b1050a204c2b0811b025200e42c080d50d86018403480670d4218d40c78371068214f41f4821f0196081401282bd097a20226e1c25d05d5370635085809b430fbc69dc55b1a75365e1f88d8582360f9239ec3b106e2035409642d986aa0f8a142c2850c9e19d46e082d90e7a162c404855b1b410b66142864f0cea0b646cb87f685b33704142864f0cea18b432686a31b0a1f94034806300ce135427088090efa12f4169853706220b6422c4dc19b0a0fdc3f24dbf80d2019c25d4dbd8a8a162a6ddc3d30f99335e28280aa898303941bd42d98752160440742859b0a1f946d982850f9a106416c8db707c50b6616c877d19ae1e746c287e5083236ec6de859b09821cf26dec06900c615142af85770f6e203c1d685810d4218a416a82490fee13542c54dbb80d2019c40485a109d212ec33e86a30b3e157c2bb87b7101e0eb42c042d99b0a1f9420c8dbb07c6167c2a2855f05b2203a6ddcd850fca10646dbc54f0b3d335e6c287e5083215741aa83e31b6e157c407857f0d4218a46dd877d05b336143f28419056a20246de867d0d46162c16c8cd708a136f66c98d3b0fed36ee034806305a60c446dcc3c308a136de6c287e50832167a142cd850fca36cc03280691a2e0f441e9879d07fe0d041a587b70aee0edc1cf8451050a0de26d9c06500d20fac1f98dab8f9a345c3ce4d898372132a6c2cd8900ca01a46d588091b0a162c2ae854b0ab61e743fb8d930d02087c328811b1a2e1f326c2cd8500ca01a46d986810c5e19446d687cd07a236d61ff859e9b5b01a403183ed07de1e743be8d9f05aa36b44054db39b5620246c2806900ce366a6d8c107024d36ae6d58d890e7b162c2a5873d044a1c246d7c1b9043936b612484ad0fed36ae6c2859d09f6202c032806907f60fc41fe879d0f9a1df468b8d9f1b5318b43274d899b12369e4058da589be36426cec163038536266c28d891b39368e26b84e1101236866c987f69b3f01a40318d869b3b01a40338d970fee13544048d9b89763666274859c9b2f364c4048d9589b236426c9c06900ce35e26c4c06900c61a043178d8909ca36463848d8f844a1cf26c6c59f0b3a08740f7830f0a31362e351867c9b131df46c3c31905a536162bb87b7101e0ebc2af855100ca35fc3e68d839a0a36066be864c9aff046c10f4d7d8d4616026bdc06900ce136c26987f7101235e622f84bc9a2f0d141e945bd9a2e126a03ac14b0b7a01d26bbc03f031535d62ad818a9ae711dc2644d7187ee04b26b7c02d04e635b668d805c860707ac29783030a3135ae27282e89ad315dc2ce4d678792115a6b2c13d042603c26b1c35b07d610541f14d2f89aa) (ReplayFast.packedGroup 6 0x1eec1a083ab06dd1a4e25d86d51b3e18bc34986270c920c642c4806500d21f847538eb509b2207c6e287ce9d6b089403280690e3e371438047f58aa208723f0c5a10f8b13a429247ab8b12371a3c9c6e10e0e1354387475787521b54034806304920b5431586610c6e0dd41b7820b1c991b8627184d90ff11b763f484d9044a1c1225dc6d50b1201940348063044a12ec36e84e30eae19f434086a30c5e19446cf82d505a6090c18886e11d7a092475a87f50f261eac1bc834106aa0f4c3e247ab875233343f846e18daa12ec11286dd09c61b843abc06900ce364c6eb88068dc30ffc36a822509761b74271806500d2018c33e86810cea198431786510d76367c16a82d307a20c4437084ed0eae1fd2370c7ab0fc2117c37886e08f570ffc3ab85911cfe15ac3e084150fa91d5e2c4875704921eac6cdc3c308b11b762c4806900c6019c38f84ed1bae1a0433a862f0d76367c1698705062211541ff8e7f0e3112ee36a822500d2019c36e84e309763afc35486811d76366a75fc3ff00ca01a431786511b3e0f4438284190e013aee2af857f0e3112ee03480670b42167c274855f09761c6475bc67d0f631a8c2bf46dd8daa0194034806300ce3adc25e867d0d02198431786511b3e0b5416983110dba3af475a8ebb07a60d2c2cf85770f613af66b387e09d7716241248eb50f8a1e4c753c11b1d4d3ad62c484548dbb019403483ff07a23ad437886e108321b7275bc06500d2019c29e846508be032c2ba859d0b3e13a425d86810c5e19446cf83d31d6b3ad43f047578e3e138c40346d58daa138c27087568dab1b543bd84e5044a1c1a75ac4190f8d35b611287128eaf089437a46d5844a1d5c26c84e50f02364c22f867d0cc21bc436a47578dea135c3878d9308be19f433086c70de305fc24246839b0231fa2fcc06300ce1d5c3a484df09a6136c37887430e72364c34185f9039a05ec36647578ea21b3475a8d6d09d21c8c2b3857f0d4217dc75b874309da13ac3ab80cb1d7315d42ce4eb780c6019c75c4d6d80d2018c0338d6d0a4612ec378868b0e8617dc26a8eb69d73136426a86f11d6f1ce40bd81cc9d6b19f4351857f0ace1c8a6b6c4e309be136439c87490e86364c0c7868b0a450e861e083a08b8305ec6d540018b8200040048d6c9d670afc6974eb18a5237fc2c14eaf861207bc26385189d5b09247024eab89123aa671d85229d4f0d541f24e998ac23a62656c16919593a9618383e108753a8e26b847d0566132228bc3f71d15145628a80a90a2d3a8627785930d72181c33382150a7e126a72bc065018e04e42e147af8ac6117472b857e8f231ebc3c883af0f111ebe1d883ad0f5d3a7e742857e9d3b0ff40964e9b89c2156c6444de3868a378a74ccccf0b2102be1e5843680eb02bc03a4e97814202440fe4e959bf61efa749c6a70b05126627784989d2315942c04e8f9bfe336202dc1a500b53a363598cd89d17137c2c54e898a0e16720aec15f02ba182a743c57d1d0b182c34f4c998c3a33a464c8ceb000e03ca741c1970dd53a062a9854d074939fe2b085909cfb0ad42644e7b89ca020c1754e778146006c73b4e7987da162a73bc4dd09a60b0273ace61086d39ce22e84829cdb39b436b46d386321b4a738c2011ce135be1178d6e9ccf028c04f805700a610f4733843a9ce311746d5857119c139be02b805306a60e92736c79b032e1d6a735c7650fc6065c36f4be980ae014c0288be917a60e1c5f34e698f6a1d740cb86d89ccf0d6c1d24e658b2a398e34386bc9cc30fc408d81269cbf10dc2cf4cbf87e2162a329c4e5197d186e2dd861d0c35188e1fd837889ef0aac27b86530c4503d609c80c701e93976048808f046a010401249fb9aae27ea69bc3b71a6d27ee2b2856713f5396e33a864e9cb3014c028810a9caf1a8433284829cab14fc1064e5388be120a668ce530cd2121429b853f0afe33441064e538bfa1a9c106853b0afd39462018e510a7a14e425b867b0b2139462018df11c85393e0bf820d0bfa17fc334863b090a14f41b84e4d8a7a0dac2434e4b8b123926094812700720212174c2b505d1391e317866a9c8b13b43f2c45f0fca12da721c403079939062758465096d38fe12b8265004938f61e287089a9301c40378d489c7719843464e398c7a0e4271bc17b091138d6038806d07e20f9a6a9c4d31aa538ce1248e318a8638be31d836e9c5b0ff41734e2b899e1344269851c9c530f0c1bc4e278ace323a712c5670afd388e1f983b71b49388622f84849c3f0a8c25b4e1d85460f3260ac17f032e305270cc07100da0fb470c4e1b854612f270cc35507d1385e2c48128803b0ffc1e7401180d60044037801d0b1635d40ee4e15802200740c546ab8d5615fa6a9c07100de354a10bc567042e1604355c16d0d5534de20f84528b7f100c1e7407780e201b469b4027804e01742df80769c2701ac03683f7025131e604d808f03f931c601e808496fb0fbc5be4c3f8072384261ccc3f0886112461c4c3f98e2111c61b4c3d987e31e42238c3c987f110c2248c3e9c2302e40e880849c1f15a42c946b38d661a7a706c345079d382e2448e09991a15fa6fdc0531bf5381e1ad8d849c0b117c2434e039b1612e2700c5231bff16bc3534d6d9ada09c26feccf7079d37ee02b83a09bf3135c26545c580961712066c143019a))) (q (q (ReplayFast.packedGroup 6 0x8827b7c9291dc224d278cc3f51e313db608681ff04453dae7a789a11dc226b275fc17910fd1fb675f84df09ba1fb2726c1af1af1338619b8d6686d3092422f820b1c9a3ab41b48ce09ed305fc42341cb8492072a7b3c4090b211fb62c482d50fd93d9608e8db707c9191e323869e9ec711742b18c8e9ec308042b8860a9ebf0ec44d647bb87de1eea7aec9491eb708944e548cd895623327acc57904fa0e7a466c8cd11a93d5e3348e529eab13a425b4f53920e08944c24f43890607247a147d187e21f427a8c3ad07622ad27a7c46509ea12da7a6c66109050b5631382d49e97089448342d5823604a20e5c67d0d0219843178ead03960b527a4c34106e13c1e78386b89e8f09247a2c483191a33327a1ce4705a93d061f5858a9c9b160435086650c6a39341b74f3f8aa2087a79ec2fd05813cee12487ae9e732c341d58ac69e6f092464f4f3584720c141604ebf87e2046c75f4f338fea167a798c3451d3d3cbe1d68ab89e5b162c795c54b04393ca625480ca9e4f15dc2ac4f258af21292791c07106b20de41bd823501c20092790c41107992aae2048aaa9e3f19f43308e529b93192c6e44f1d8402083278dc33101553c5e1a28f169e330ccc2284f13868a3c4a78bc3b10e7a160a77fc9cf1dfe26ca6d3c9bd13a6369c4d94f1582263b3a789c5810d4218d432583711a2e0354086812a9e23044c094473d87fa1a8431a873c9d3f11942b18e9e897f11942b484be9e1f18ec3354f0d8aea1292776c97d1dda2612785ceef1d4f3a9c35c4f099df2345a783c6a319993c162a083709e070c2428d4f018d4215fa361cee1068a0ec43614eed9dda262a77fc9a71802274a6d3cda71dc13bf635185829df70ec46404e959d2a390277cc10d043d3bde08686731deb07fc10f4ef3831e3bc634585209ddf15a427785909ddb261c600897e9dd7117c3784ee982fe36aa773ca9f09de2a5a772c4ed09ea2c4a771c4ed09ea2a62770c3451c853b7e1a28e430ac232e276ec025040e0d7c2ac4cbb868a32ec68b4edb934626bc4e589cd068a0ec47218cbb99760dba76cc411156d3b5e3db86a09dab2c6c2018afc9da7192432b4ed1802e062a65cccb90afd369e22f8da70c9d3b3e2a5821e9d9b15d42574ecb87620dd2752c17f19a112fe75284be9d9313ac54e46b38d66160225fc46509ea12fa763c4ed1d313b16339867d09793b0e31d86a91999383e6418e0e9d8309742474ebf87ca3af62a4858a9d77010c1754eb5830a123a753c6a319b13a96339867c9c1f13bc7074e959b16335273dc3a907620eac74a4e518ac2323a714c5a10b3e15d47574e078c76368a6eac2891ba9097e12f82ea9b0b36142218449172137de0f7851a9bab12942574db98ac2159c4b24d9b87620eac4cc4d93999a32044b24d85971e111c5e444f785ea13da24cc5690931186e059861a9963155410f4c0189da3942174c3ef05d12ff61f98e2897f30fc46cd4bf187da3a9a5f6c1451d49209e1fe8e7a903f02f46fb47cf87e2381a34ec0bb0d3919fe025867e8dbb13546ea46d5898a32c2363c4df09a6137431386c7012e02143f6801705891b1e26f84d309ba189c3f682c28c4f207c4138084897717e425d862709a613646b64627897617e431386d50d8e35b4031806700d2074c60046c78c4e1b54031806909be136c2fc86c703122ff2363c4db09be1b1a36ac5f909761f3c36e86d51ad91c4e16182c106aa08d41be46d589b617e425d87cf0dba189c36a82c90b12018c0338bf900ca018c6568d8501520c2418281c3004605bc162811b07ca2fb45f98bf10a9e1c4a6c2c2c3058208f46c24bf983121b1c5fc4827802a005c0e180a90581189e2fc84bb0f9e209c05c862703b235b436a82c9010a00e4638858900ca01a426d82250e0e366c6c987010d0219441e98d1706820df437c4d9b82360f9a413c5f909761f3c36a82c9104e025c161807b103e1fb2413c6d505921b740428015002e0b1416080a903861fb62c487d182360f942ab82228d8f1b1c0bf81790e0d1b7631386d505921624034806309c6137c3ff8d930d0218bc16a82d304920c443d18d9b0fda1b7475387d10586100c18485a1104d189e11286269b3716246dc481f812a025c0e1802305811f3e25d85f907fe1b723d5c30f0dcb07bc05546c78dca06043634713892e129406546dd844a189c36a858900ca01a403187ab0e26136c3838d930d0218bc32882d507a2090c12487010dba1be23d5c6d50b120194034806309c6137c3ff8d930d0218bc32882d507a2090c12487d10f461b761aa869381ca0df2313c81709be1c3a25dc5f900ca01a425d869307fe189c36e83d10f9e08943878757823616240ec81288dc30c6422546dd89761b542c4806900c6193c3168d9f05a61b7432ec3111a41189e34985f909b20ffc2c4806500d2089437086270c5a192432e83d10e02046c3ab86f906aa0fa4261c4c304411d5e25d87930daa0b243ab87ab0dba0c6422583b10e311eae2c48459025202ec72546e189761e4c26c86d500d2018c16a86e104921be2370c06900c61b5416983110976367c36e85891b351a4e2fc84bb0daa1eac36e8d9f0c56189c35186370c921a4c370881f1d6a167c1128eba903f16243ddc11b07ca1e7e2ab821e8dc31624032806909b21b843cf82491a2e1f3c08d8e0707ca) (ReplayFast.packedGroup 6 0x405e4be8dc912f540567fa821c837700640b881bb015534c6036821e858f0b1c6984a1b8ac2159c2b18a1aa027273420189a2a023269c1d7898c9b9334142008dc8a01f0f347fdc10d1ff5403623284eb0971255e2b3856512ad402e2258ed307a1402680389a90802266a803c409080626327dac2a31f69401664089609fff25cc7ff896aa0070874800c1e7017207f27ffcd05190e25a277fc9cb134e25dc1518efe9ffb087c110806f1fe93fee1ff8fec98eb24a447c894d05460c6463a4ff980da01bc1104c6b87f60dec2a78c6b0b3d3fde09680b918e131ae096812718e2044c634c097086d30d64948d05123530c66188c6b089230d2618c445088630c2619cc3318d2111c6374ff5840a081c0124ff383c2016a7f8c221043e01bc2a88fe69fdf02a404b81fc9fdb3cfc2cf4feb83ce070a7f4cd99096d3f9e65a822103de16727f2c5650ace27d27f1c4371fc30c3c2ce4fdf815210da36ac21d0daa15627e4c4ed06323f227eec4ed1cfd3f6e1518c011fb308944a64fd78ab6081423a85589fab0a8c6004fd3844a24d27e8c4011b9231fa7e7c3fb07523e727e6c2611f8d37d623284f51be936ce2768db29f9713b42904f718a7212e41e781af1ee13f267318e7e9f8f0fec07283c706fd36b62b08dac9f8b03940964fc3844a249a4a0c4a912813f060868c868f631ec43464fbf89de14827dec3fb1bd7136c6f54fbb814a32d27dcc4a912453ede0d782209f6b0d2c2088df107993ece2768fb19c023362790c10d07a51eee1a58f2085ab0fc43e887bb05a93ebe2ad84e11925314e18c8c529f5b08944924fa38c821932714ce291e6528862b08567144135862708d609f3f03546684d5d8aba35727cec0e506fd3e6e112890e9557100c5554f7b830205fc41d4f75830205fc42247ed8822100c55e46938fda3dd41628235047a0b1c1fd86929eeb0b1c7b9c4dd1ac12ad62088ab49e8f155410e4f1382f6217a76dcd2910613ade0bc889c9a3305ec4294c9d878e0dea628c55d09be39e2363c64d1df23712163c6c7058e07e47a94bff844a24124f1c22512190b1e25682c6859f25f44c5897f1db6260a163c6c7058e07e44ea81f90d8e3d1c2b3857f0d42199411289031dd620d2163c2cf058e1b1c3f682a112fa262c7b9897f08063462167c2c70d8e1fb464e82a105860b1405482fd0612008c00b823f046a07e40e18f13059e07e44eac22512150b3e17e8d67054202a417e83091e26025c0fc8085031a0b3c2b3830903f202a415089d51ef615442bc8223021a3c0432589e307a608941a588fc93c7089447f49d583f23ada167c9e713e227544f189e511b206042018c5318a20b3c5ff4f47844a236275bc225121a3adc4824f1392fa26244c585611ace25fc2018bfb13063dec2bc868312f53b6e2018bfa9d6f158475b8f4e9947328c6664e2f9c12394a341c3af0d0534665fd84ab13052fee7a7867b1f051b1e36382c78fda07e416349459c5e19aa282c34315610b1e2d08f33061214147ba82c68d8f1fb44a2858909ba1b1c16182fd1a311b1e3f6894509ba136c26f82a10d8e3e9c7d48fa313723b6c12489728d8f0a843f6894509be1b1c26d84dd058a08d400b8023031a16247898bfb1e8e3e6c2b08f9d068a3e2c112845f11e2237c12482010c160da431983729f3b3e4411283b10ac223bc46e8249040216041b486a10c6a3b2a7c4c5511ef706742524f479f123e525fdcf7b17f626cc4bb88d3134e369c2018249038e31425fdc45f1f3a3d1c7c5896d0492072c6bc81c703922fea7cec8cb1f1623227bdcf7b13793c4e1508f9d1efa3c247bf83b1044a23a42b38f129f3b274c4bc89bf136a23544d4824907620d141b781cb0c7235e433481c71d5925164a287ed1f3d25164a287ed03f20a847d38fa91f463e747d44fa39f463eae11289309f53249411289a29f4f27347d2c22512953e8e76f8fa1844a25227cec9cb1dbe26ba7bbc34508ca15a47a78f770cf93dae32486551ed53dce7b98f9c928b1fb44a28f9f9ace3dce17e8f729f3b0fd422a4f8f8d4233627c1c4f50ad216424a2c4ad0fda0a840fc89451f063e3c7ca8f9b9f320d147cd82251edd3e6e22f8651044a239c100856d0a853e6611289289f2b089449e4f8f854215847c48f8f1f163e527cbc2011d0d3e5622f8f93844a34a441d4f8f9f1e3e46112891e9f1f0a841d882250ac21604350818f1e9e12ac4914f8d84921eda7c4cf851dbe08944964f85844a24827c1c94505423e0c4de89a71366369c22f83451dc206bc32689630ada3dde7bb86729f0732741508f831f0a3e247c588cb192a0ff42c585451f0e0ea41d6839f131d3e2e1a2845f0ac23b84326864f0ce619d40ff8df31af13e264ce88c907623e1e22f8ccd0d4219940c78485038e35e27c2c2a11ef53e0e2b082a11ef6117c7a38edf1196214c7c0c17b191d3d1e4ce896b07623d1a7bdc99f1dbe26aa4a2cf7b1efa25147bfc22512a125161a282a11efe2514784c225126d25161d8822507fa162c2a58f090c9a1a8c66a84ab12893dfe7bf8225126e23ec1d88f789eff089449f4f7d844a24aa7bdc9bf1352274c4da834507623de44bc83fd0b16152c7bd864d0d46335425589c69ef726a41508f089ef309247abcf570c720dba7bbc1ff04393dd601181c29ee70ccc1614f71821a)) (q (ReplayFast.packedGroup 6 0xb4c70642d185460b42381c2a30492340465d8639021a19d472682228dfb192433146158492340478784888c1315946c145f58c9a193c35186750afe14dc25c45d1815207bc13b45b582260c3c21b42779ad210dc2d0424186ba09dc12045939bfe14a2253c2fd058511b612182e488d70434813440592ce25f44c282a31dd90dae6638d0085a7193431b8d00836300f4095415989d62c5a03ac07502363fc403a8faf06d60b4c0ac89cf136625dc18c89cb13a606c427683ff12c6329c25f415980ea046c7f881591f9a01d47d7836b05a606c41ff8405076211ac2368ec712f2259418c8567194911b64b98a21094d11ae08d8cb107e227442b08ccf13923e0c73f846d138510161ff8967130a262c235898682b301d408d8fcd1f5e0b4c1f8897f036205641d483ad131e0d6c213812702520fa4071879d1e6a0b040428257016e0a7a0acc07502363fc40ac86b90d460b4c640895a82b301d41b582d3136226bc0d8815913690b4e7d78fcd00ea0dac08d83f11fe206c41ff84051fa60894485894911f225444a688e7063212fc35b86bd0c52197c22583ab123604a41ad807307d20a8416944bf89da15b42c8446d8442087c2748cad0aae15442528f3507d110167e6807502363fc40d883ff1f5e0dac202822508da0ec425f85930b6a159c2c0869f0d52320c32f8fdd08960c6447d45b591ae3f244744593897e23944a785670b021a7c6418f83128112fe510894711ea129e18c8ca488db0ffc483890d11d62424235c5611b65101603a811b1fe206c41ff836b044a24dc49889330ac216d47ee436b87e237aa16ac3070581092e06a81268363046c1f882d507cd05661ff8fdc80eb3ebc7e6807502b225ac4be899d134e0ec40d88959095a32044d286a70d520c642d7865f08960ffc3f041b1876226a425689a5063206c40e4c4a9134106c67df8dff19a905660d88fcd00ea05644c4834513963ebc4bb82a311a626cc7fd84ad0c9e273c31686750632390416989c5039215d46cc8c90836301d40ac8faf095a3bfa0accfaf00ea3f340ac824b06d606c41a283b1021e0a8c7fd864d0c961a8c32c84ad200a0c646da855f0af9043e1d883450e4a254c0878567021a1604350864b1c1a40d47ff41b18e56259c08782a3021a12b44c38319080a0ebc4bd85771ad2167c0f584310361101680b903520150dae4c2874512e60d141d8810f021a12b44e483191b9226542bb859f07fe112c76983ce86930ffc22542cf89d2166a125cfaf00ea056412582cf076212b41a482a32046274474a84a9138d0d261d8897912ea100c76343478406174406d42cf9f9a259c15184a9059d092e4b989cd202612b44e483191b5a091625489c082b33f344b6897f135e0a8c1a281591ff6193c33a84ad1362390425489ac82b33f344bf89af12da0a8c4da856109523dac304410f9e7e3f9a03acfaf00ea3e647e68225121624d438b871b11f2043c4a888e702b20eac48d85771ad23f9c2cf81eb02260c3c65981b1895214620acc201129223e415183451ff6192c32c864d0c6e1c6438d87150e2e34041b8824b048a035c0ac891b078215dc6b48fe70b3e07ac089830f1a5a0b0c6598c7482b3190415184010ae60e447e8844d0ce604cc18d814b08da352a087c949095a3f6a03acfcd1f5e043c7c8822511fe23bc37f89250e060ec446e82010ace160435086a90cbe01d42028343121e15dc6b4859f07fe0c3c219844b063232cc49340758762160434f8c830d42063c31a86290bf61bf438088ef1256101429e8347069201d4765820d0496056427a84ed1246129c49341598972164c0ef81590b4e17d40d840758686243c29e892b0e061bfc06c836b07823ee427a8f8309720ffc20781af0442087408b82051c7e30dc61c807505ad101634b84651f710a9e0b18fea821f3ebc24089e3097e0ec4112810f054e1014326864f1afa19d429b855f0ace238c1518fe8880b0d14807822507620d1447185671ff635f42c0865b0d4218d41b782cb08960ffc200859f0aee245a153c225068a235c37988f50dea08042b38d7d0b0219343508ffb0c6a1a5c153836f06e211b406b80d904a3168c30a8250821f08941d88345205624bc1518edf0e3a23a410085671afa160435086350d2e0dbc1b8846b08da1c7c326824b01ae16a46dd83cd0bbe1014087492f844a0ec4510894b1afa160432d86a1125e378a6ddc225068a4084643894a925f0ec42018dbb1dbd12fe1a284bf1f56089447882a31ff619343518e2511bd12fe7d5822511e224dc15188df040212fc254892e9e030ffc1d044bf868a3ddc0d784be93c73f3481c903b13c63d2c151822511b2159c780903d8c96063c63f8ffb207a23f27aacf551ad140f66b4853d1ea9278e81d90391f9a3d2c15189e3180208942568908a0773f3411288eaa0733f3480e5037818640a281ac3ff206715dc2cf4ffb879a3fec1e9503199022552817c1131965403e151900f190d40b631686389b6b36d4225502b868a0ec411288d711f623d410085671dbe100c6be85810d721a842c884b30d2d40a608785df0b5136a66d482d0a0430ec48105027868a321a812c3191f9540862b09020a0470a8c76f50219b02407e1a285be885310a43e74e039c0615fa4eac9d5131140761128900a037081410e4fbb81323eea80cc3070879) (ReplayFast.packedGroup 6 0x25640d78c810d4219940c78c7509d216742ba8db31341243e33a80c5041e35fc6fa8fa914da117c11288dd91fe23744878e0586861cba6fad009134629b42b08959199e12fc7c189a5095626826dacf0719e9369e1d78d9b12f529b61d783b114d932de1d783b111f91f8671c869e8ceb05dc6618cb702ee087c0868675021a3dc41e5834b0fc119d61fd89cb1332117c682864f043a19d407281af097a04b415190031ee625da67bcf7f13a51b562bb86d51ad132de6bf8cb19d2624a2304c3af0c1127ce2b2856713e52db670282a30cc619241e84a0184863f1a107c177018a083c7d383b1140236d46464a01876208947898c8c8e6324ac1a2867b91aa1cbc47444b9844a05ec4ab8f1a868f217c197c225108d083e062820e858f137419782c705ca0ffc15083cc841f24340e5c225131505de0bb8f4b13aa03140e5895111a6252422f83470aae152c2a8855511ce12e44948345041e193433e86b91ede32c4151894d1a9a23e225cc94908be1c6c4a8811b07e2365c1f483ff05422fec4a18cb5044207bc0d78cad038e12944a68d4d1e690d1e4a88d7f12520d1410f810d203e1934473820f840215b433941cb93aa0314107854b03fe155c33d82251396258c22f856d0396269c1a284030ce6193433e86b9079a32c415189cf1a9a25da0e5c9cb08be046c1f88d9707d20ffc1508347039625da1a3cd4d139e3edc0e3420f93aa03146bf8f5b0cf6089422f807512c6269c2b683450806087c086901f068e12e4326864f0ca219cc33a86bd043a083c1088df5097e16440d78cad138a273c2748da7054625dc6a6854716da2eac1cd8f248cf708944e944b98806407c67b8cc8838f13b425f867b0971031603a80c51dca071c06280751fe2043408d87310762280449088e10ace360c65b90351225389e2818cb294030ec450085770b3e0ffc65b8567044a257265bc3b1049e37aa500ccb7140218244fb4cb78ace37ac6c18931844a2642398c075018a0b4e48182251301071e062817780ea043e49e82251379031606285770852043c0bb81c71fe2167c6b4806d021a044c1ff843105a624c4465891f11be117c1a285670e610b4e1698eca8e63080465b42d389d23cfc74a8cb3044a1cd20e3c177021e2a1c480845f12fe060471389e482ef3d2c087c0c5085215dc0bb81c70762043c7f8859f1ad201b4086811307fe10c416986ff9c1a3bf432642d389d21bfc46e8cb30ace249c7008580821f05dc0e380c5085215dc2cf8d6907fe10c41128ff10226043403683b10e620d1470682d30c9a09243518637021e0dc406a8e9d03d601f42c080ab0ace1c82398c4e90e62268c6598f3f1349071e0628177038e3c7c4694f43854619e278fc94908be10a449485771fe2167c08683ff1c1a193433086f11089071e0bb80c51e3e0d142bb8ff10b3e35a408683ff079e193432786610cea13a411281c713953c7e2148e93844a269a6c0c6691d250aa67c686a0849f360470641cb8492072c7a184bc82ef0314214857713aa3fc42cf806d021a044c2ce84311e3e236448386f90dee231447f856708be15fc7178c8f0d4200c40bb903d05520a8c1274f1f89d2089478f89851e7f148c3458665031e071e71081c718e93c7e3938cb3130d393678f8c74991b32342c140c5818a39340628f3f1e960eb41a18f771f0a089446f4f858e5e117c7d54f779e7e03147a583ad1fca26bc4658d199a323c6a7a5c935044a26ca79fc0c512021896112897e818b3fc408d8f3f1e960ec406286251eee089448b4f7788be3e6c1a2872f044a236a397c5671f2d18961d88ff1023604342b28d831f520d0c2b2845f1f2e089446e40c587623fc408d810d12ae03144ca898d08be0d146e082a98c96063c34b83cf03fe0ffc10e85a1035e13a425c40c58762360c4d1895908be0d0c1d8872f0e6632043508635031e1a5c6d1836f03fe080c0628249048e093410e800d035e189425c84bd05ea0aa27a5cf3f1fe2046c08683471e963dc6112891a9e970d0c3f0c7e108be3e823f0c225186a3ddc47343479332269c3a8874d1396258c6cd83430802341422f857305a61f843268247049a03b431b8673068e368a79fcff1023604344ea8f711e7e3d2c22f822511fe23641a58d051eef37fc3264f7192fa25ec1d78d050c9a1a8c8184f6b844a2622742ce8519013da60bd8f1a9e7f089447e4f1b8afa32366468e208d070a8c34146fd8dfa38123f0c7e1079d3bfe33685f318f91a4634886629ddb25147564ee5925a08944d54ed392623b2e11289ae8c8b0d2c20883ce8827023432284129d2b08944d84d1983023462726c911044a263a590c22513691eee15187ba93c7020474e42b187e2046c15889e282b33b940ac8b209bff08042b986729bdf04340934deb9f0a267a6f1c93f044a26fa6ddcdb5044a3c4a6dacf6911a936ce2e088509b5b26344be896b1afb0eac79b4c91992208948034d33844a26a24a7c225129d32ee6f784b89963100c22f84ed1ee21642653c243090d32462018d3298eb117c25c4c3989d6271a4f1c9e31fe903f607e829e986f0fc408d8d9707d23eec80c49e381c6020409542df85be04a24a9c22512752506232857109d624be0cb849a924703fc093425b84b63f1a3f0cfa307211cae183843686470c8c78d47259a2e1c7672d84b685a7)))) (q (q (ReplayFast.packedGroup 6 0x3f40bb80c307623d4a061c17701fa031451080c305620894492894b0e1e1c2c48388e3068a100c397858108c2118c350869f0c6a192c6418d0106e2407c669824d01ae0aa2158c13101fa0314061855707e230dc03b855702360fc41f482250e1a088409482858562189a061c13102ee03f40628a2103fe1d0c39f89cd130a0a144d19013068a364c350869f0c6a192c34b87b719060dc480f846108c6093466980c3055304ec8144285826203f44c28177018a1d043a2855702360fc41f482b112e60aa46c940fd8cf6330c142871308be031407e83b1044a24342b083219a5220d207ec0c5050a03f4389845f0262152c0ff82250d92243c22f85611a521cbc7d98835068a23fc49383691a9a23ba142c67b19861c4c06282850762236c4624285818a03f438981310a9607fc14288c911aa23142018f8b1d8e0a8c25c428588be0c842b08f6910a221341a2869705090c864b285670642217a07ec67b1986046c1f881310aae0fa433d87cf084e01dc21487130aa2233447683a91cce0ac4093812905823cd40718235074a1e7407e48ed844a23b4487c45f11d2158476d48ed82360fc42ab83e90542159c3418580919b046c1f881310aae0fa41508713119a231446086831df5233633d84290e2623341d888db9316158463548cd8cf610a438988cd12ca15847b48848919b04c4389811b07e219ec214855707d20a842b383211f0e217a341c6a1031e3edc6bc467b8e2604c42a881ff0aae1b542da8683119a089448788ed08be19ec2b084031d8e34a448e88e511b63dcc1a588d70ce60a8c3268c7e923b1cbc1a588368cf724741a5867a921f243c49548cd8d0604c42a885570daa16d4389845f044a32dc36485611a5220c441b8e0510691b26398890c8d0704c42a885570daa16d4389845f03fe255c80486831192231c46088cd06963a12341c1310aae1b542a885b520121b24389895708be07fc53688cd1ed2304476383fb01ca049c086868298230fec4ab8c11133529b64ab90111ed22142364c1310aae1b54389854b03fe03146d390090d92232446a8ec714da353446846c992ae117c7b48d1910be30f453683fd1a9a1b22536c95708be29b46d6c3451d0d1b264ab86c9130e265c0868345024e150c06a8e069a33117c4be89a9131a30f41a189a50a86353431d8dac91db0ebc476891c998b03941ba4c77896e396c1e847138e26330c0bb4c3587f6152c299858a8e2705dc1fd845f026207fc2ab86d518ee239c48d89290ae60d2c339864d0e2630d263bc13103fe117c0bb85570daa089463b45b59fe2167c2da859c98ef0fec4b189990ae6269c608c34b0ce619346828713821a331236ac11b1fe230da1bac3fb06fa04ac16e8712826304c41ba8fab18ee117c608855d06ea04c468c83530daa3dec6d98e51126d346663b81311a320dd26d9c22506e9346622f8fe51f2531de1ba81311fa530461ba81311f56117c0bb8375026230442b08f92982303141ba81311e112db61d68abe86eb04c41ba89ae8c87158468c43758262232c1ba86430ac2245e19088528d6710446c046438c861acc1fd8c771f9d190e09889af0262190c359855d06a61b544da46b3826203144da467587fe1682321c3750262232c4c785651a310dd609889b2841f190c1c841318cea04c410783af07620dd411289171986241a1bac675041e0ec4098837508be1acc2b08d29044a23b4661883491db100c2c683af079632dc21a8fc701ca096c1218d4304aa23b4162810d05462db41058c1098ef039412d8ff6841f04c41ba867518ee083c11284030ac216046c0853d1a522102107cc7702620dd433a820f0aba36cc1a986d51f4936ce11282a5122d31de09883750cea117c35985611a5236cc1128cc3106a0d1463b4db388be15846948225106e0d2c63bc72f10611ace10783fb0aba03940969003043a35340f38e11002a070a098c67502620ebc1d886b3132a1b3666189848d670dd436684030cea15842c68131075e0ec435988cd198631ae190884c987b13b479f48cd875e0ea41e58da71f9e10d41fd80e504b60954131812d12d20b143ce82a3187a31da366c67502620dd41e5820f19860ebc1d48fcf1336039412d8c6a82630dd433a8131119a1b342018cc3130a33346c1c3451b031a843258ccf9df20f3a366c67506ea04c4466820f0d9a2732466c2a5132904c61ba867502620a944638cc3199e03142018ec711a2233474c4ccf841e2354366c55d06a61b52152c565054912e64688d4d118504c61ba8675097204c2341c5610d061b26304899689730fec072812d1986255c25c90030d073dcc4258683109d0a964f9821e82630dd433a820f0ac23da442484031d8e1584190884d0d9a1b247c58703054a04c42c0432188be3e02098c6a10d3e1aa43258c830cbe407c669844d089604c411480b5064129b64bd868312cd27ce0868d828d67231c66188c4849f087c086824e8d0f158435943758d0e330c1ba48399b0212121bacd7f1f5219d410789f30ac235fc41c43698b021a8431a824906d20dd24f9cd7f1346117c46485611f022142487cfa90ac220e2343c675121e35fc34389f31f5220e622f8d29044a20e2343d01114da40244d489a308be23246678fdd134a3dcc4b58f87199a3d1435482cb0d0d333e4c68565199d29b64d188c9043a) (q (ReplayFast.packedGroup 6 0x1d41fb8d7f0a96162c6a6833c803b05bc03a824b07ee3d4c0dd8a210afa1a8431a864b050a155c2a5858b09ce0b7c7d4834506e2035400e4285944215f43508f531afe3ea414287b7049223d41128972850b0d145108075127215f20ddc24b02de3d4c7f8810d023606ec2a8859f07fe1bfc7d441bb80ea3fc40898e1307ee08740f381c3002a00642da84e71c22162c6b88545056100761fb8127025a043400e8712826301d41fb81310a961544466858a82df117c03a824b07ee05bc0ff854b0aa2162c0dd8d4d119a0cf414283210d9215846d68542864335343578225068a117c236834508be259448b8978850b0fdc2a5858b0aa2233422f8285118a23642b38320837701d41fb816f0a96162c2a881ff0aae117c12584e705be0ccc0dd87030d9224742b08dac8e071c3411283450592117c476846d8ac23a1a199c45f1aae167427485830d421a9c2d7852313f61a5c1638a7d069629da163c34506862aba0b7c45f00ea092c1fb8d7f02de04c416386c90ac21cc42a183331db62302199c3450e06117c03a83f70e5e230c199846d1901150e22f88c90a862372398c56108be0c8446242c7826235fc14286af058e15847b482250e06212c2b0807507ee0ccc48942c780ea35fc09882850d5e0d1438183f7044a364c7ab89790d42090c32582c68d5f34cc2b08f69044a2142142c1cb0ac23da4112884c826301d470986af043a15140fa81310032070a0b7cd7f08be01d412583f702de06ec4a58731123a1c0c1a289310e5e0a1446b493191a2230c4988ec6929735fc0dd80750e1a252c4f98c3d044a25824f9c22512c9252e3818567044a23b461e89750b020d1449ccd8112630ffc1968d6691db0fdc14289788e1b08944d288df135106ee22f81bb12123ecc36441bb844a23b44c3416f80ea384c12583f7066a08740d78cad03ce070c2c1801902de058c350818f18ea13a42ce85a10a8a108c68f858b0376116438684e68d5f01d470983f7066a08740fa86af0386359c00c8cbc923b249c46f892a912f340444b49178ace38ca489c58108db13741a286a11b0218d41ff8d010d2611b2487cdf318e923b661e898a91bf13b47008ccc849701d412588db87ee1a0e1e48dde867b0fdc08d8e4b067a1a0a466c52b0b39092e125854b00ea0fdc313870a8e270fdc2c582e31acd0b7e08d82df07d11c3603e867b820e35c2125c24b1eb9150e1de8dde849701d4125867b0daa150c658870311f208944bb470b89ce162a2a1c24b0cf601d436a83f7154228d453f82a30a860ef419b832709ce0b0c5e1858a8dab10543e7467b849601d419680750a870fdc69142a58cca3bc2125c2a50c4e19ec6bf824b15a629945a28afd06860924208836f0c661924667424b80ea0fdc22f86d504961c0c12489291562150c4d3424b948e28fc4bb80fd082215ac12589dc8dab2c143818a6a8d0736c422c467b8c4e29e45508a3508be087c086811b14fe03f4643864d13de37fc4c44643844a25e22a1c34303023bb2125cdff040219342a183cf0c7604341258370841f15ac10785908c4f01d42dac3f7050912e62b5856d13f912d61ff8d668967089442143758ad610441a58dfd0b210da604b843e866b044c10f42a580ea34c41fb82a51fe2044c10e81e70386005400c8e11025a0ac42a2858b09ce14ac659832588461682158c21d03ce167c68f810708b10aa61a18e32854b01d469883f71fe2044c10e81e7038600640628d6708b2108c055807d020e3a72142c32d1a4103f61a2834b14f1031619a83250155030e72d8c8680eb030c03b80751dc901de03a80c300ee24e411289b880ef0aa46618075054a07fc07e80c3018a378c03b83691bd60b4c2018345096501de15282a907e201dc2ab83f102360fa41108cb50252028414242a980ea0a942a881ff0aae03f406186d5055216d41fd82b11bd6378c25c8561155616041a586a10d3e192c0c7869719060dd463f42a9818601d415285570daa03f42a885b51bc62aac1548deb03fe0b4c25c8343096715842c08edf0d421a7c0c7869719060dd625a84b319750a961ba8cc300ea35fc07e80c3054a0ebc25c42a59bd60a9425cc93112250dd66bf80c501fa030c03a8de306d237ac2018561049e0b4a1b4c3b105a50aa67a88177875e29c207ec075021e030e06180fd1da504c67f8859d0226389a07ec1310aae03f41fd82b106d20aa40bb80fd018604c411289371f6630d44994369855205dc06188cb0c8626d2154c2a901fa12e4098417781863d2a07ec0fd02ee0314061813103fe0da422f82251202237c48f89370ace0d1434b8f8e86d303f411283f10262155c08d83e9054203140bb80c3126e1a0c66c40fd82ee030c465895b0ace245a061c1310aae030c1fd80fd05630ea426040fd826203f406182b106d20dd43138a21044a24944a5870f0e16238c20185810d3e1aa4641865f1cfe334c226844b045208ac05a82f119c9189e09880c306ea12e62a88cc30b690dd62ab811b07f60fa46cb830719890da615880fd1f410ac606180fd13960ac466189a312be159c1fd899501ca27cc09342b1826203f4158874101860fec1028557023630dc6cb83e9084e0dd407483b91e450ac607e81310e821d1406183fb0aa2152c03a82a91fe2167c2da858b022610c46598d4709cd0aa608d8ff08187) (ReplayFast.packedGroup 6 0x3a42302c74f0fbe09dc051809f0fd61efc699864117ba181421b8599182e15d4406877104021e941a1855f00aa014c0288c0b18ce124c30586331b4603540854c0b8a8a0284048800f020e0fc4096858b1bd2076426e81fc97bb1f7c3f586410ee215d440687bf1a661e9402b805500a63a0c62d8c1b01de1f9e02b805100aa2f740838c0b185a1bf606c865b8162341a302c7eb0fbe1efc13b865b08021f4c32087710aea20343d28d330abe0154029838d0dfa305c302845d08ca200440c8299052a12b46558c1d0fce2082302c20106861a5c3028218982f15d44068e830ee11bf6406805500a63a0c60f465b8fd619043b88575101a1f7c3df87a5068634cc2af827700aa196c31f83910dfa31941098c6e8dfb1f7c3f587bf1a6609dc32087710f4a0d0c2af8575101a196c31f839101de0e3c32c82010896113405a8c170c66310c37e8055020e3032621c05500a203640a585e50dd616e40cb805d17bd305e05a834300aa01441b7814b0bca1bac2dc8197182b335c5ef465b84020d0c362805700aa014c02880470c6a368c06c80d70dd6065c62e8bdf184230bc13780ef0d2e02c40a584691a9519063ef87eb0f7e1e941a182771a661b142af80a3013e01540288047087a20a43f18c150fa6310c14c8c530b2a16440f287f30cb2196c31a864b0c82368c80f8e4307220e3c06c813905e6305c5ef8c610166337a629c3430d6e1af431a864b0cbe0dbc80f8e4308960434165878307fa36c2621c34300ae0154029805118ca309c60b86b70d7a18d432f836f0896090c188829e982f157c2ca82130ee130563ef80a3013e2f4621e88d78a9e365a3f9c1e50896113417880b5026a33923f7c27711ae102420187ac8fd71bac3ef87bf001e00643f587ef095612b44068801031605fc3f981970ee11fce02b805518860e1c1e38c488fdf1f7c37587eb0fde20843df854f04ee028c048805700aa0f1c2d98783067e0c6462c838718bd1fbe3ef86eb0ee220842a782770146027c048800f0032065c40683c70aea12a42d9843d0fc620040c58783067e05fc62947eb8a9e09dc051809100ae01540298051001e00643b883c70b661e0c3f58821067e0c6414f8bd1183a09840d2818b182d1fae02a8053001e006425584ad101a20040c58c148fcf0c643c147e3905210243df4737901e090c13087af0e6d1f7e0518577013e0f046fd843b0f6315446bf47658762328239ac0b10266052c2f285b90baa017400180f287730ee473746df8f62148a13bc6df0fde09dc25687df0e6a1f8c22e85631a6d1cd625582768d1f33346f686a084ef1a3c39a87ef09521f7c13b87e708be34a42b3876484ef1a3c3f587ef04ee13a42838fb10fe51a3e3f782770fc6158c3f583d78afe1a9c274868e84ef1fbc3f58d6b0fc6158c2bf86a70cde35e43f98da70fd613ac3f380a3013e167413b85a10a8a153474b84d90b160f5c2644da79cd61f8c051809f00aa126c5d684af08ca1f9c36e84d504ee16841eb858a9b2736240dc8f469af313bc7d84d6b9ad61fcc3f58d791f661f9c050809103fa362626c8d889af311dc7d987e69ad7015402b84a90fbe3c3422d87650ace34da6a3c481095d34de69487349a670e043c887a507561fba30dc2ef0c3524e626989388e27020c38941bb87e206ea665c4e119950ba626b82e8901f0fb44074d2387e634da2d5c04b0b5532660258c989a3304cc3864cd7805a0172667c33300e90c860fb8320998b07dc7f84cbb8cca1222656c5750a2616722c9c5930afd325e18185a099030fdc6904455884a1152635c1b30441140e2818cd6987b0f142294c37839e088261ac4031991034e7fa802501ba045c1af80d2816f02dc0424c11868a0dca557c4f5130523763f688dd15c929b654d84f51541288601281171ff927ee4bf8d01133927ce0728e3c9297136c381493989f2132a498c0e3008911ce0388472923b34e41f345e183ce07ac2654473846a0092162c2c508e608d4247458f90fa065c542400783ca163c226844b026a02d40a585e50bc2179c2ea891d009603cc0038612923b308c30d8bd28e1b0304079423d847a0afa282c3fb1f390da6049836881ef40641f440d381ee034a08cc3f106c6046428282d507d114161f8870d07ca0b0408c8c9681fb03f42828a7e922f04541f249139a02247a170c03d05c123d649a8403125123b629c836e91bb102455848d78fe61f6420087c2919b1ea41d587c291930fec1ac802501c20dea428c0831c59000602780008973158425c473187fa370a389c3fd1ad51c361f883e2819f033c1d2470b9146065c58a47038ab60cca37fc07b02511bf624a860a8d933a9c73f46af98fa2bd227bc4d90a8613dc2ad84d91925150e2ad8cbe89ef06e423884d9099e132c18481f700e20afc00d822102260c82236c11304410cf626c833387ee162a190c1f301550b7e007801b00a2015c135829e856313b4654424f9a522212123ccc313350076123801d00ea0fdc6ef401d803a157403a83f70e16091c03a832d04970fdc22c4247803a0f1403a41bb82360fa20b7c6fd190d04c622f84b6803b007409881bb0a3e05bc03a824b14423d4c7d483371ace0ffc12781ff1f4e0d142be8e990d421a7c32587b70d2e320c1e68249048e117466981e509ed0a161128840849f28841278fa88377))) (q (q (ReplayFast.packedGroup 6 0x1540288047078e1c9c1a18da3193e1d942258391071e085c09980b505de33ac2d585b90c8230520a5c15d027e001c07680ef04ee06543bb83a91d22102474c84e9029506560ae800701da03bc1d480a3013e10f413b81070eee10243f5805500a601442048e99032a30846178bdf02be30320cac05700a6125c17b8c3b1846303c0afc0b10cfe00a42f4415d827e001c07680ef075209dc748869f19061594051809f087a015c029820102ba102467a8e9909d2052c0af8213092e308a0afc05700aa014c62e8c2109260e2c305414b881215941d4814b00ae01541e386d70f361294237845b1a521e5a0aec00701da03bc1d48107078e159473080a3013e10f413b87ef02bd03be076800707521cb407780d50f86028c04f843d199a1a8434f86351906089437d815d0fde3a6427481f90f7a3f7477787b90f6a064e23b8d8882bb2fc46cb8f490f1103be00380ed0d821f0c13b83a9008e03bc6668e990d0e1aa432f87f281df39843f740ed8f7e001c08380070146027c21e82770752015c02a805300a2011c41487e30d8a1d3c1e387a502ba0654362805700aa014402387710dd603bc076821317be1bf460640ed81da08041a18d8f01b2064a0cac3430ad6015c02a805300a20e441078bd31842308c31f82f9092e02c431a8d6f193d064e077865b17ce2f7c077856b042606540c98cf51cca1adc05a82ef0d2e08cc2e1415d97b230246178c3b182600a406b838b0ad6102422686590cae18d4641815d193e33d411786b11ac9001e72c80e5000e1f0c06a8277119a1ea46d1863b0d521f0c748882880b7046c3cf400781aa028c04f843d04ee0154007801901ca001c2048be91a66319462080b1045a0f640f0805b18aa061c0e281d70d0a301a116c4090d0e363c3d2400781ca09dc06a80a3013e10f43c48007045a0d343f14001816200021a6c3b10ac216043508d970c6a3d22116c2770146027c21e8e7b0b461d72003c2770146027c21e805700a601443f787ad068a39ec3df8c7306e2158436186330c6a0bcc64186590b2a001c73f421781820d341c842038542132209fc495071a028c3ef809f042e10f409f820304ee18142af8047098215ec1c484910b021aa432f815f0d0e3a6411686c10fe508b62af855102961e3c1a58d8082bf1604354865f0d3e18f4350864b0c6a011c3e187a90fb21bbc6d183430eca31fc682844b01b21cbc1c8838f016a04cc11882f3045a057c0ca8e5687131ddc3ad83890eb9168e1ec8c6e8983153c20344958fbe18142a783a90f22102e1fd84c087b301540298c650727084c613438d81461f7c04f821717a10e262bd84910abe16040a5c3430d421a7c3548635190618f432f8c9f19a639fc1c7844b089a08bc09a82f9016a052c2eb8272842f1f7c2a285510146027c10b84370712087c1ec858a87130e2426c84d31d2d0e262a880a1003208740e981c285ef015c0288be7092e2faa116c05500a2341c5ef42178aea3ccc2d080a301420244695852d0372146209fc20304ee18143ef8217045a0bdc2ba840107fe04fc46b87ca827f157c1d785810d4e19bc1c68401027e0ffc1c4854f07261e3c203c3fb01ca32721c9c5a109d215d42af839307da39b424f43938a8a153c2d14389875e1cdc2a7805700aa0e240cb87e718b50e266cb86da85ef15d42af87b50726160435086a70c6a19bc1c487890f6a04fc1ff8e690b4213a424f849b05ee14f4119837104e2326c386438987123f1a1c9c55f0a9e028c048805700a20ea43c885b307120a7c19f84ad0db21ecc0bf869a8713090c13087af0f6508b63ef822c842f1f7c10b822d8fde0ffc46b4217840618143ef855f0aea085c3ae82011cd21aac10c42178aea16341ff820304ee18142af83af0816100420383890ed21f2c1008e91042e1a7c3018219045a0d0c365879a845b078431e83930c1608cc139861d0c1e08b21c4c277080218141d783ff0406157c1c485810d3e180c31e83930e6e080410c84950e5d1cde46b8760871309dc200857507fe015c02a805306860e2460d87370d9639b239bc05700a6015460d8761032e1b6a365c5450a9e0fb42d1c3e30b1639dc71442038fbe1cb413b82030fc218141ff83af0abe1604353869f0cde180c2d18bdd0e4215d439d855f043214fc2d084e90935168e2af85750e761c841ff838d0d960ebc2c086a70cde1684274849e84071f8430282770fbe1cb41d7855f00ae01545ee820318b63a441e3869f0e4e18f41a1838e840709dc3ef86050fc22f7439085750e761cb41d7855f00aa01442c0869f0c0618f42d1839104062f7c2cc8be117b6124c108860a8b4715041c582188407157c30282770fbe1cb41d787e10aea1cec39085810d3e18f413786bf008e0e4407685a304061c9a2d1c7df0e5a181413b83af0fc215d439d8bdd0146027c02a83c718ca1cdc21b4203875e1a8434f86a90c6a197c64f844d005a02c402e85b70b46080c234860a97bb1c842ba873b0d97065c36547e18c0a09dc3ef872d075e028c04f843d0eaa10243f0805500ae31740298c230d0e084c39047e184ee1f7c39687550812028c04f843d0c0a0ebc02a87e118ca3a6417c805500a22f7c14c829518c2315c2bd80b3092235ba3f0c55f0e4219041a1838b0fc21c9a3f5c4e91d311f8602983c7184d190634382130fc2) (ReplayFast.packedGroup 6 0x5cc1b689b310ba17640d285d508922e0c0fc81f30342273c24882748bab16145d381690baa077213ac44901660c5c5c58d4f1a3609d202ec55b00ba0ec44de885d02f6234a02ec55b008f214c4d5817b119500a60aa815d06da0ea4006855b008e06245a78b81172e00a40588611050e0a4402e8b99173616dc22482ef0c2e26cc4d587af04e918462c38640808f0034023815c8bb32d345aa844905222d62023c36d01aa161c2ad855d025a376403f804700522d545a786b504d5163e3f0839b1b3505560ae836d07520354006810b0b0e036409686c502aa163c2ec8dd900fe011e02381d7172d011e2ad855d04d6008c0c580468bb3156c0c48b4f17022e5c05882e117360a1c2248b9902a6179c30d458f8752042c36280cd0286161c09687c300a6156c2a385450a92175424e858f073e176465987b51a2a07ac79284ae8bb3151c2c28307061e132403b458f8736163a2eac54b03a208722c7c55b0baa12767bd8eb7125905560aa80cc85030b5c7238488845f075c0c44047969e2e040238b94829b0e6c0a6416d80ba33c40a9414d8b0e114c22c8301029905761d480d5001a042c02985450aba15240ae816d050208bc2c787c313c203e41cf855d10c2156c4f3817f13de15142a5849d0b3a27c466c82250d42236410e8665037238844f5458f8aba2552117c3a901aa0034085815d02da0a0402985470a8a152c2ae85850a921f0c117897b131203e41cf83ff0b1e262c36484e9043e08745f6816909923c9455789848b1f15742ad8981109a1514218859d06421f9c24e422f87520354006810b02ba05b4140855d045e29e42ae88870ab62a4c0bf80f90f86014c2a4854507520e7c2ae88870a8e152c2c2849d0b3a087c10e8bed02d21324792869b1536065c5d6449d8ab60c3c0f583211a3e06245cd83b388922e02117c20107520354006810b02da03ac2b3857f0d3e180c10c810b0b0e15142a4822507660e7c11743b38322042c3e18053028e0ecc24e855d03f220d40cb8904893b156c25743b38a8e1514252830f03d61ed2140c05301d6151c2a2855d0a921e545458a6f12fe03e41cf89e50402159c35582190322163c792830f093905b60ae83a901aa0034085805301d6156c2ae826d0766176407c87c30baa2a2c541897f13ca159c100816d05021276190901c82db2a142c7845d093a08640b686768bb3157453785d585121f821d9c3a901aa00340858587073608be066892282bb0ea406a800d0216014c2c38453028e05742ae897b0f1a161c22c84530602089419088fc82bb0ea406a800d021605563e1858708a60e6c22c8301028e05363d98ddf0f96156c2a384af1a2207ac792400d801a0db40aa829705362ee40808b6f1a3204cc2ea85e50299055614b8b88809704040aa400d801a040402583a90a8a15240aac28d0749012e2ad855d10f229c40bf897a801b1fbc006804b02022dac68c85d90c220a6c1d984491735012e2ad80370316055414d828d052e04041d485450aba15241d287870f1629bc2248bb9177a2dcc017822f01821ac4361400d8ab62e04080829b006e2da45c6818b009603040aa8163170a019c1468b8b052e2e24017815d045e00323f7c3a90b0e0a6c22c47e782f623123f1c55b0aba2a0c43e817f12fd1f861d48d85171a11142248bc685bb0b7413547df8166335a3ecc4311ab11f2e3dc858708a611642108c848f87152c69847b98a8a1524029805707491ed62c38d1c8f67161c19c8458870b0e1c1c28bc08f5b0a8c63b47a984fa3c923cdc4d908ee132a3cbc571125d1e3e23284eb1c051e26265816909490fe63db8dc086f306d4111426787f2099c1bc4777856a2fe23b0c5770866167a3aac30f060e35ca39dc145043d013e024804b009e2f3a39bc55d1cf11cbe2018e7e8e5b15942008ca487b30fec1ec40b7806602da348c34508be092424182a30d211c9e71183f3076e1c3602083788dfb0d2c70e46fb88ee24e21bec3fb06f91b6e277856919511b2e27c8d728d8b161c09346c3870e3462360c135016a172a35fc5150a320c3c2cf469b89d229b42ce8aa881f7051c16182c1082a008407d468f915621740c088448cff05e40bd89bc8caf195c4ae817911c1195e0bf817b1181190614884588c3b11c426a861c8c7f0fcc6af4633818e04420dec50b037a132a30ec5e11a3d1236099865a831b12340c6460f83c2184a118c23105e609ca305ce2307e60f14229810b06f6051c068c0d101f51816033806517dd17a60998cff01e1053605a814c83db30c4619416982d207b40ce4283860a08e414142fb85f60bc422540ef89aa03ba079c21901e6012c35845d789e210342c841f183e206820c6c0430319170e1d78db48b470d0c1d68ec306e108562a983e507d208fc16a40f3842a086409e80f28b2b0c1c15f44c189da0a9471044958a4238ec24143d986b20de21c6c66f0d750e2e77984b685b70b6c4044389875619e48168c9e869b0eb434742f98cca18d424482f784160dca116c21f0a9608840378c9309ae139465a41b3837e06cc03a400d8c3e00320cfc04919c506560b5819e82bb0bbc1c38d448297131c6fb40ef88e2132a076c4fb0995011e09a865a800f09dc051809f087a001c07680ef02961d541d48e910d3e320c67a84091d32079435f86a90cbe18f435086350aca)) (q (ReplayFast.packedGroup 6 0x11444d184151cc2265406a85a288a30d1466083cf04df03546f7421187ee114a0d4c95f0422272c06481a9139108461888d6682b7117409ec2491e6e3c3c24140f18c6a1ad2064c3c9066e032422883f3130a3c644b989cb095612b44e08f3b1371032619b89cb0e821d1406480f1130a0eb44ca841d084232ca078c0c907520fcc22c40c9893e272c242869f0c7a320c3538cfb0d420ffc42c80f10936106c2128421019103c642c849f1396121434f863d19061a9c67d86a107fe107420b8423019326544d189cd0aca0d2c669838f072204f439f874309562704249849704de1a5c0d581a701920844015815b0b4a174c078449f93960ffc3a087451d3227342128cbc89371d043a28cb2890b33344e6841f1d222652207c40f167613d45a0440f89da13bc59c4317967e2d1c2758b44855715e41d242a588ca13d424d4137826e04d4343426d89da0a9472941ef899e13240f7851c846713bc24a4219838205c20f8ce0f0cc5030e15180c3096d03ae26b8c9280ef03ac1d888d9088207c438e8cb703520c6422188eb08821b2427484ef00ee1f8448284770af209f43c441f181d60ec446c8cb70ace15fc35385af0a4613a46b441a98ace164a075c90b0756246c22088d301d612a4422893d02fe08cc1d5891b04fa15e4469844100ee11dc252819102fe0aac2f681a681d7242c1d580eb09d2148c34686070bde250c469884503e2239c0cb81ab040215c469580b90d0a086439a8bf481d7242c1d5891b08822dbc4a188d312160eac48d856909de239c1008845032e3a8411481a9063e149c34686890c0e199c6418219093e3bbc075826d1e0109c626a878a8467242c27485231d561a2c34482490cca320c47c84851c4214dc4a485070e3a09c42c841a9888201d41d883ab12360ea422081a907fe23d41ad82331eb2250a0d4c56d0762234c42283ab1236147c220831711f22304654823309d2250c2bc84a904fa11dc252893d032205fc124828105561a142f681a8862f15b41d888450756246c26b8233128615e4254827d08ee24f40bf82ab0d6e16442748788855732ec1b688cc84e30ffc5cb88f4846712c42b688450e2a1c6428f84410922065c27784af081e3bbc65486b70d720c4418c83171182192c333825d093e1e5c65582330a7a24a413883cd05561862207c4ef032e15b4207840d0886172c290861f0d1a199c24f8797046609c25cbc35b1b992e1634686670f2d2dbe6b4871c955f0ebc78d4aad875e3a422cbccdd0b2d2a6e1a185650b6129e6295858a94e31d842814a6f894607c2536c575084614442cd49eb8aea167a4f3c2fd057d066e0f081a5033500e60948039024d264601f803b025525761e08d2492ab13ec6b447eb8fd6129249cc8dd164524be08d8e61187e04a248ec41b0d89245e26b8e7c91fb151421c475589be1d52470c4d90372077246bc3190a41233633285fb1caa121227fc4fb0b3913f627f84fc91970924241435d86ba09fc1d248c78a720dc2460c94d126a0c6447c4861955a102456f472b828a1caa1e8c2a31be20f4224ac45d092921461518da90df9099e1a98266901313ac29047f389c6123a359c34b0d651fbe1d68f368f371e6c27485228fcf13640dc84ce8fc70ad46aa47e189ae139403a47af89ca21423c6c8dd0b21021605c803b192602121edc5150a3a0c2426742c383ce0b0a005c16902c20772004c2ef02660e1c1ed800900150f6e099838707b51a9617786a48f1711c424745eb817e17aa3c3c2f103ca33aa2f5c1eb19e502b62db80ac87b7326413842c3839e07f20cdc0b3033d03d6109819b0bd603d2160c051017a02aa0e1c1ef0612131c75782c10586008c1ed8e8b03851d5626e8e4a8e3b254449b83b112191b161f889168c630d2c355462187fa0b922d5cb9d16d62e643108b60818303042d54621870e0032056cd0f0c61009e056802685bb00f42ad855d05b90aae31082aa85bb08d416e45c58ab6157400a8d268053157401485c507560ebc4c445c5805217143f140298ab600a43f183ad161a05fc45140298ab615741d583af00510e165b88bbf16c60e1400645c5875a26ca005c5c51932002c138443b8876026405546c380e201bc68646b586860eb41b846b18786377a355c2a30e3a0f3204cc09d013201c4036891c8d3701ac03681288cef13646a4409b813a026c038806f1c55186e1a0853d194e0df230bc34b054637fc33e84b68c231394649411f804a047c7fe42ad855a105c1f145d988e200840dc82071b1234bc1118309023e0afa2eac06f00e234ba2c7c4e304d23ad21cfc55b0fed09d610d8558845f156c117415d8492394a0a1c143131105561de841508a1053615784c8828709244bb405d8a6a2e6a014ca9302fe221a006c3a901aa161c006810b00a60554014805d08a6051c3e1814d0752161c22c84530602156c4c8884f02f60c84463405d82ba0554014805d07520354006810b00a615142a487c302860a241cf82751b350e7e02985450a92263c13ac0f9073e0c04190414387520354006810b0f8605740aa802900ba014c13a858f0d8a263c0a18279064109d61d480d5001a042c3e1815d02aa00a402e836d00a615142a482750762263c4ad80f9073e17540fc89b08bab159c2ad89ab0b0a147c2578e2f135e1d54190427582aa00340ae802900ba) (ReplayFast.packedGroup 6 0x1c461e487110e2f0ffc10847118792396407287110d421adc7128821105215b47778591097e2034274881903263a5a388c3c91cb20fdc06a85fb0e221d3c100820d044a05fc38b839f10011c4631a85fb1cb20fdc22c80d511aa1e843a38201041a089435a817f0e221ef43fe87b90fed23562b387b38622164a298c4dd0a621eca467c3cb057d1f162718d5c892f015c0298dfb1d020ffc24b422384461f1242cc56310b1231e27580c89117015c02983a107fe107c78586ee90b313ac36f47c58b6a1f12409c33f05bd1f6609f805700a6001c1e08e6707411f161e483370f6712b416f47ab8ace1b7a358c41f1bf5119e23b85071e1909462338250892f015c02a84971e49088e1f986b0836307041114041808206c23c7c4d91b9e37723aec5650ace1d723c5c2a118fd18861fd837e8a43188429047898ab63f5c76e474594e235a23a1ccb712220eb4480449d87622312023c49d008d0f765778403161908f61ee830704791d065958ac515da1bf452a473f96562bb4548902714a916ce2b285b28e7b0f0c1f9837e8e6b2c3459a8b31165a300457747318aca2aba1b1c36306c20092395c3b111091c9e1d683b111151c7631a88c68e2b158c3c746e58fce0c246c446cd95762c7c56b83ab15491b2e5858ac508122cca35cc4d908fe06dc265469982b22c6233ac06f0f5518f655a8b0e8c430b2c25b461999aa362c806460782f605fc46a460581ba0492207c99b075a262a18bc40f062d17b618c85288baf09c406445d388de1fca2e8c2430fe5173e232879684bb097413845cd86120afa2e5c3531ac5172627788d68b8704fc73745b38ace15844ff45ad897215cc51345a58aca158455940e791ba2c1206fc0df01ce0092152c569054904ce07581328b3715e44ae4009816a002200fc56b1ecd004e00f80128a371384398401d89020072279c0a50ba113c619c8d6687eb0fd447e447b83a24002156c3eb055906f623d81bc893f0f243d942db85fa0b6a0a5c309029503b626980ec85b30fb416c449b8aee1f62249c4d30d9511a6031860482330d4c393401380260462223c42f1ec90c3626484cf061a1b92214c3e10e5502160eb8084852f0a6c14b882687f309241d883f8872303941e38de0871f112c1e683110542188218fced70b05099e1a1873c848b16bc46b422788ba35f478788ca842f137c6ae41338c2201d2064c0c9135e09144ca8133075e272a099c0c9135e09144ca8133139a10244e5838f0d0e257c11589c91d3213c4279873f0e86328c18f861300ea0714113413393960e440998549042e099c4b94217819226bc1c789c90632085a1efc5570a9e167c1ef821e872309144ca8565019226bc1d789a3072225cc2be872d0d420c443258c7f054203243d78074872303244d7838f13920c6424f4133826609144ca8565019226bc1d7838f139215f435386a90b5e197c22583ff042e25cc3e2849a842f03244d7838f139209144ca83af0aca15f4354865f08960ffc35385af11ae13a42d04133885209144ca8565019226bc1d7838f13920c644b9857d07de1aa432f8133089a0ffc71483e2826703244d78245132a0ebc1c789c90aca15f43508635078e261464f83430b6200bc34f863d063e111c1c8821702661732128c45d08d20942214c429048a26542b280c9135e0ebc1c789c9092625cc18c857d0d52197c33a844a893f03244d78245132a0ebc39689a2892709144ca8565019226bc1d7857d0d42192c2d98985068616c406a8493134634140868698892710a41f784930a8a167224dc59b0a8a099a214c4e9048a26542b2838f0dbe2722122c6cd0936272c24f80c9048a10a44d18075019226bc27280831aba3c5c4c24245939627342b080c9135e0e3c4e48ccd0d3e320c2eb86a90cbe091439f874300ea1f3c0e289a308061cbc225844d09e60c7c09b85ad0b91127e4b989cb019226bc1c789c90632160c35386a90b5e197c22583ff093e273420187cf1345127e1c789c9019226bc2bb859b09d2235a1c7c0c9069b07e403a426787de124a06dc3430aca0ec42c087650d421a7c35486350c7a197c35a8c9f0722085c225802f0266036c05a85cf1a8109161ff89cd0ac203241228381086a26bc4e6873f0e86099c4e489cb075e170c7488e990d3e1aa427884ef09e618f432f849f078e26141a1834d0eca0e3c225449f819226bc1d78e910d52197c22580c9135e0ebc748869f0c7a3a6427984ef09e2170c39f8743063225cc409898506860d343b2838f871e1b0430f86a484cf091406489af095612b44e589c110b226e41d78266892f13a43644245932a091425589cb095a26e442c89c1019226bc13383b10d99099e66a86a10cca17040fc88ce848b26544e689c9092e26e44e58245019226bc77784ef0d763a642d783a90762261413388d712e5125e4ca86cd019226bc4e489cd092e0c644b983110936272c66680750d421edc12188268937032424d89ae892f03244d7849709370ec44e54497819226bc65189ca819303244e543c589de337477741a9878a102a064c1a90e821d1406489cd084a108c19080c9139a06a420c89a3083e26541a5856507fe3fc40868cb9079d124e2c584e50c4d1216187851a819303244e48cd90d4e16bc350864b0c6a0fdc294831108b20ea424283c5130912161fb81a907fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1cda2a1c4e30a85282654a83ad159127fe51583af145125ee271870292ab25544bd83af12fd037e69880df13f308140da821c87230fdc1c849f78d9e1fca4fac24301aa18824e6c2490445272e37481b51371272611280c888e7209c23987ae938325fc16f896c8e8b13ac46b443388661d12007ce35001d0ee61d883b8892f0ff424b45ad8aca16b2010c3f11bc9004e0108012833700ac0cd492f87e224ba369cff90da5047e7fc811e8f970ef43e540fb860e03ea30ec5d50c3926e67fc86ea85270f0c1498fc68257090c09549af86b2101a4d1ccc10efa34fc80f499589da007a4afc3bd12bd045604981148527039412582930c1526161e483f70b6a35c409380cd02160e7c05b497383ae379a147cd67051e0842431c56710c5257e1ad84151eb1257642983b11099232e4ae88cb13c925761d883af13c125561d883ad131d25161ff8db6858f0b1c1b7492995220eb4562491193620ec44c348fd8aca159c4fb437f84c600fc1bf433b95560cea47ac9ab0762260246ac3b1075e29d2465c3ad13e91ee63dc83b116d9047608e88cb07ce155c39d48cb823a0fa2464c4251acd1d5634983e68a57024c3aa81450a5616820bbcf5102ed172e2b185ca90c321842018ed891170d1470e4859953a0ec458b48299ebe260a410ca09076227a207cc0f90b351da650883b113e11c5e1e3880e8b9715942b389f8876f0ffc3b4411988de15e41a983b70232172c12c87169033182457842e184960b846b848159a022692409c83d044a2152406c0a51fbd200612c86e68ffb00ec01f812c8fb325d406482a313491f4e2c086a10c6a17ec782820c8fa3089441f472b8e5622823dfc0a5012607f2393c1e9017e07f2386c7270e191ef61d883ad14711ee654683af14f518f612a86e6867718f456e411587e20454724403d807a04b2194c329067602aa3dacded0d6d0f8e1f185870ab11e9608e821e82ef05dc541470d90f20ebc43e437b8e1a0dea3d0c561080632923b4c2a105b113c620480da88370f243b484178b8611621b4c3eb08b2114c20d85c2856f0da427842ad882e0f8c1568d67056e0aec79e479f88061f3c5764791861e0c82289c5130a2202aa070c0e10049142e1fb85610f661162236c1930a12142c23680aa8f130edc2e5478381060ff4094412b87fa04aa3b8c5090a1602aa3b7c4ff0b3e1c840a281f91fe11dae1a58d5a842f3bfc2e0409189f6134c4aa84ff1a6a15442a68091043d054e10b855d07f6054a3b4c42508a51d9e35f859c8ebb198c32a8c748eb7001c2ce474f9ff20764094874782260c823a2c43101551cb63ce84588a5f1094192c1fb0649140e29785a0864b181428183248e433f8c2cf46758422092c212869080a710640294007800e19d21b1c00706c51c5e003878881bf001c06f430d800e0c3227ec00709f91c4600387448bd7001c2f5411f800e047a21dc00708751bbe00387b48c3b001c30e43d9800e0f62375c00720290c8600383208a07001c28146e9800e2882069c00701a511ce00384728dcf001c46440c5800e0312191c00706451b660038ff48daf001c7fe46d3800e40ba367c0071c7d1ad60038ce68d63001c6964691800e347a302c007196502ae00380aa8b87001c6424025800e00921acc00706b116c60c786708a2f0fdc28b880b003914c60868ddc892f10e40758626877714f446543b984920fe429b8539128a120a16fcf8d1b810b3e0bf8e708257020c389812b05423c8213bc4e501060772111c2a30fc9070e2ba8e88835306e47a387e680b7016c0dd413f861e34e2078c5590147001c69e409f8a0e064a048c4290991015e287859c80a7167c2a2854f13d616847998fed07d60f8c1998e2909ba070a028c1170c09003e00387d11b2e06d41b14007801e0244051805100a609dc36c8565075e15f4350863500ae04fc003859d059e14b469586e91bb21b4a02bc0d501ca368c36b4053801e028c02886d90eba03c42bf80d50d4218d435a80e50dad0146051800f00a20efc35886ef092e088c373888b0dd10146051800f00ae014c0288277013e1b5c09f83c10352042c1d883a501aa0d042d842cf8b3e0ffc65241a98ace1b3a051c00f0dd5027e1dd85c280371b8446b83ff059d003e00783f1001e006c3ec813f0146027c72f805700a601441e0810b074a04843cf40a186323ac202ac2ef1add00661d7872c801f003c00d813f0772006c09f800f0146027c00383c701ca1c2472f400f80321e9400d87d9027e09dc05180a10122167c2ce8055001e0eac3df87b9026629e419f81fd073e0b7a00cc01b0fb204fc2cf859d00320156051809f0782041c73a401989d209dc00783b10f221d6c3dc87ab14f21e82007c0a301420244007858b0a6207f427186111025003e02a8051001e00646ba8b5b175206945ce4153901601d20a7c40308a1006e111801b0ee2053c3b387710e4203c40bf8f9e829f0fdc3b7855b0b1613543b5885909521da2078c3c91cb1021e0a98087029d006e1e487110e2e028c00d8211083216d415f8e5901aa1ac474b87470b3a13a4348821d0aae152c2aa83330fce06a427180f08d231d1c2ce84e90d6202840dc81d30d7e12a431f80f18e9e03c43d287830fa61a4440040f18ace15fc36f86a10f4203c43de474f90321eac40a47478aa2151410e81d30665) (q (ReplayFast.packedGroup 6 0x4c07984b3050a3ecc19740f38192217c7d9885a8027004c07981750f8a01d20bac391002503ce009826104e1004e00982010ace156c19c84e306f211440fb82c701e615fc35083330e061fcc22d85550a9a11bc0be8175043a0cd43ad859e82fb159c1d88be711d505d6256845101e612a42b3892a81e70b1c19c84e306f2114416284ad002608042b3855b0e061fcc2a9854d08de0ccc0ca8a4d15760e0449287a3153e29f454c82a30afe3a7c1a78351032e1a7c622860302fa05d4079492587622c645718f3116250b1e19c8451095a1c0c3f985550a9a11bc6c683390e061fcc23782c70ace11442568925125724e436f49258ace15f4350801304020ce438187f308b61a5c237855b09c60de422882c706660d1447589251486191c52049258ace244e2be89078d4e16bc2f648eb95c2191c56f47038672101613282571ff2272a163c4510672138c2ad801306f20ccc25685670afa1a8410082c704861fcc22d85550a9a11bc34b8d8d0ace15f4353866f080a0d143818aa6880b2c0c57d84f515e90b1e2b3857d0d42063c325863511d610141638a9f151229f41518ffb18fe14f47aa8a76858f3fe41638431a0661d84218832091d728cc52244058ace15f43508635080a1a9c33787031a022bec27a888b89522bd2381c5670afa1a9c3378a9f09ea12a454c445189ee0ce2212c1d1024910165818d01154d0de62a183398026089419c8075080a0ea412583110ab60ccc1bc821107fe12b42b3857f0d42192c2c9894711ee24244458926880b156c256833900ea11ac199837907ee004c2b3857d044a1a8431a864b0e06101421283f708a20ffc40acd6705320842381c94711ee24241378926884b24347d98906880b24947d9892a86f301d41fb811b1c2e00e46f44339895a033c138824308e2175426a80130ab603bc1bc8cbf06710de611280d38e86099412b80d28673159c2be82250d4218d419c837917f22e14475437992123404493433992262402067c4d50e05004e00983fb0ab61fdc0678013072201d2009c0cf019212b419c897b06f2004c4ba864718150de625484250762261c32389828027033c19c80130a86159c256897b019215f435086a70d52192c2d7865f095210941bc864700361b844d085770802264a1bcc9870fb226941a28ffa842b20544c340138ace033c256833912f615fc35086a70c9616bc06482150952004c21283b108090856064821512ea237c4bc4215819212a42128013080a08543239025138d08563ec89a51dc22742009c3f10026026408d82150fe6099412b86cf0db20de219cc0cf00ea12b40678703067211ae70983f7083606640f387f486cf15440cc43398192159c2bf86a10c960d9c6068c0f0752092c19c898f1c9611ac4ce4c0f8192159c1b38c0d0afe1a84325863507ee09bc4c7899c981b261c7d9898a84df409c1378cc0933b26947d989a8931f0fdc08d81290f3b00e43ce8d2086cf25d47d98978819f09c412184d50ace156c19980cf095a35744c3896712fe2fe42bf40cf89aa156c199827108e21754256836707520ec41d689b1131e12a414389ad133a26d406780ef0d9d26762b3845589de1b7a1b3c367095a13542ad833304e2090c2b3857d0d4218d46808cbf134a11544ce8bf98d4e16bc350862917f1302e25489708a0712a442b445592ce34044b544259362191c4d64325864a115421285029813261c66089a486bf109405540cf86be15dc0678f26980f051405540ef840a03ba434c8691a0221aa5fcc67911ae086615084e90db903be0778218953b2a7454a88890b8224325facac715de2cb437e8a5685d70c8c1754bf18762240a5f7c09318d110a62148e2897d7295c57782a316590abe15780aa945720cc42188d710751d7644c88910c122282287c75d1c411436287850d0155275e219859e92e700ec4b9487b940e279416f89d6906f20f44198835145620da43cc879110621a437e887a97d313ac151838a97cf0d1434b4be1854616c25efc90b12360eac49a48638aca218a2d8ce410b622502323ce250c8e25025eec34307563de25edc1f3082d279e4f38a4e977b2ef44f74bd99e722a4a5decbbd13f915ce2b989fd0ade28622b9c5710ae62b325e8cf2f150d2f3e5698b1b07562a825dec3ab141d2ee61d589ee975b1c3445188930756221a436c89d10da0b7c43e49e7875628fa196c32d13cd2e6e5458249149d2e665588da315c92abe5578a6882df09240b746c5885e1b125cbc2b90a1a1322519cd01146516662cc85950991103626b8c8885f70bec2068e98970b34044774b6f923a02aa5b6ce3506c60f9258bc11b07e20d8415e83e8927324e47718ee692732a9c7648aa291bb24e446e4add954209245324acf87fe3c2a54bc8611fba3bbc58883b1152d293652683b114652b166818af081ef03dc1f24ab5952233045764aaf84922a9249cc86115f2100456748dd90c22c5a073c8dd1272039c2008ada9557286c2bf441d8842107430240ef82d229bc07743db87b6132a53dc4cb099a01c405142a7839e0a9a53cc30108a529d643a82a3113514660f5851894e32e1446b42478aca15841234a398cca18d424183bb8a7a0dca17cc3bb05f128ae1d682de94530c6c672412b9982340406a812a8f2f0ff41cf44f588ca13d43cb4a2192ce0ec44b6473789c6) (ReplayFast.packedGroup 6 0x1a9c2d78561037206440dc8cd90d4e16bc2b081ad0dbe1e6c2f684ef135906b64d883b9130d06ae2768520832325d43cd86df09de25c20beca531f662952096c4d91af5036e06d802c82130f2428540db8026336435385af0ac207e44dd8fb3019206e43cd86df09de26da04cc24911da0b7a02fc9710492260a016c05f005900f60e0821c805f222445283b910ed00b601e8013005a0d1c66c88130d4204b4112884b10a60ee4426402d807a004c0168de3005e072c32183b9164100be49b88fb07722432016c013007a00b42b08099005e08940bd8c8f08b6036c4b68967095625d47d885f109d206443d484f112d1036e112856119b21a8435385af0cca036c4bf84ab0bda261a017c01319b21a84354865f0c9618d43328561005e036c46188f10dea1bcc0bf8d2907622334230846301aa036406b8e610b5223bc2ef89a2805f336434f8c830d42192c33285611202231446c86f90dee05fc69488cd091214f4230846301aa00bc73088ff080630d41e7822b206d036e1fc8249008e122204cccd90d4e16bc04c8109044a01d44d589810bda26ec24984d30542016476f8dea8133336435385af125a23cc2f684ab127500f606d8013007a0d1c66c86a10cca18d41fb8813025a0894426884b1f1a1fbc124815d075228e4064850b001a0262096c665106620bc41a811584920be206dc03d01b6004c6f18607025a045471b81cb0492190a096c8e911f624342b382491c15045633486a70afe08946dc40db807a004c66c86a10cca15841fb80db022a089471b812d04921a0c69087b312e904b61fb85610d0634843d98986822b0fdc2b082250229048e2e184b4822b1a0c69087b313750426112896e81b7036c66c86a107ee19942b086831a420c442c9890911a223dc0bf80f18492122206dc3f70ac21a0c69087b312750266405885a805b00b402fc3fb198601160728257024e02dc06683c7021500f6072828f0c1500b615b8a1b002600b470482bb006300f40238031076225741128834807b12246d5882910b233643508225119a0db44824031808e05ec0bf849c805b0adc50d80130afa1a9c2d7802d10da0d1c0848013056e286c2be86a1005a21b41a380750cca00f4018805f078214b429a80750062011202fc099106e089442780db1099011603a84d31ff2011405b805f020204141468051014604940968a7b0992048c369858704360ae42bd836501e10426084822510b6215c2e4884a8213210c41f84ef1455016608d8ecf197d00b600982b7005a01d402c8031095d016650d857d0d42199454e82851bc60924162402d802612bc02c81090059026664888610676011c6d5403189a60fc404c8114805b01641e082b7002601d450d857d0d4e33ec0818ff9058e0a1421a8031034e06b4016817d10f63244650848d183105f621a819711ba3a341098c18806315f434f8c830d4e33ec02380310cae32446508cc9026e196c0d5821317a5016600982b700ea286c2be86a719f600f40be852d0a6a134c7fc804500b202dc0808105051a06ac0d68125008e195c091843519220e4c0f6412387423a045f684c8808b0a7c1d384cd099207042aa85470476162c10f86e90242048c02242c789a604520bec2b707e202642998075022b07ec08a8cbf0c0a13f42a3817c858b181c6d58a60856f004c46d84ae851f02dc0828d70846f004c2574155877e114a01ec1550486004c147803d14360a143868e09057638dc3a1403d80260fc401e826b046e08d40dd428f82aa0b141e482b718e20a3c1fb812904960514193843e858b004c1f58683095d055600984af0486286c009815511b6382415d8e73091220a40bf8181107d0aee47a822517e224b20aac1550486004c142ca1b0afa1a843328635050a39cc3db8bff13050a166f58d0105a5055614284d300ea0cdc1f58154850b0d6c08d83f1197e06ec16e812884cb01fc498403d81c600f212cca7908b1080e274820284af0fec7e24195981a03220bec2bb099103be14a86408027004c3e2817c81a73a3c812401381de12b40be801303e6034c254876681a73fe42a8854d043a1fcc0da80f28027004c07784ad02fa034c2a1819504ae1da4254856108aa208212bc01301de034c256817d0a8606542c186a70b5e095c7d98a110bda277a12bc9d90bda282a0cac9ed143a276c5068a252046280a0bec0ef00ea034e2ad83f70fee11ac077894b0026034c0be822501923ecc4b2417d91c63ecc47440ef84e211c42ea80ef01e7099412b86e881a7258411288e48027034c2718d5d002603cc069817d032a159c12c82850dbe13a42ce854d0ba215fc35385af0d42192c31a85290dbe09a427484eb0b4235a42ce83ff0e1a15d444b8878850b096400980f302fa159c254857f0d4e16bc29486df04d23ecc27588b284d3227c18c887084b3159c00980d302fa06542bf86a10c9609640fc8885116a21cc44c8345201d096600980f302fa06542568885116a22f44398899204622820cac54301a505f627b80d381e601d40be8567095a03cc2bf8271048611c42ea801301de09640ca80d3044a216c4258bf910a509661fd826904b21b9c0128377022e049a0cac6a10c6a21a40ca84b3044a2fe441d41958d4218d44fd8bf910b505f62ad84d5197d03ce2ad83f70fee03ca0bac58f100103ce23580cf1296))) (q (q (ReplayFast.packedGroup 6 0xb40b982fb1b7215fc35086650912323c22f80c90d3e320c35385af0c9614f422d8f63025a0ea424082f900be059c123810914421364240824912fe080c46b897d09d20fc435c87fd0315059e26c822f07ee092c19e87fd0a92062c0b181bd03ee133c0e8832c825b00b40b985830d4219942448a0105f604b4016817309020be42c186a102ce20e422d88cd01aa1994710822f064e02661268098864f3984147422f80463b420b3c02d02e6160c35086650912090c7e382fb025a00b40b988390a7a116c24082f90b061a843328e21019213646dc869f1906192c31a822f02122704101890712ce25ac1b880d51cc104b60968481005a05cc17c85830d42233406a81d71ae104b6016848107ee1ff40c5816302ce008c709817305f236e42bf8f631e361a84064866509b20cf409686b90912133c0fb854900be0c243b8891d057d0c7e2868d92848f25e4117824713690b7616e86e88133026453342fb83f2120417cc18900590b7e1d88a0a85bb07044dc42d79a2e0a840d442038e5e080c72142d389d2064a163c2a11c850b162088630857309241b942b78dc2294a140c433206508be4da898b077225e20f6ceef070612620d6c3f116d906ae23e8b9683230e042d6408f811e0c820bec5890e9d037e7098674810b08bc042402d805a004c06f81ed03ee07cc0d6817d050208dc2748ff9035627ac2888433086e0cd408981ff0442350c21281af01aa06442b2856712ae23f446589e11c9e218a0c8c6df0afe2aec3508635031e2ad463a819085030fc41ef811b1b2e111c0038220846f07cc70983c90ce907b606f817d035a31e40f587bf0bd607f405c8075039719ec12541ad805a05f406f8507046d06ae06f823682fb00b4009811501bf07e406f807501be024401640df805a00be709802f01be384c280852f192e359a08acecd0b3904260d6897480370ec400d40df8a5e168206dc1c3095d01ce7fc849b0ec21812017cd530a5e34d2016c0db0026042408a8073005a00bc0be887714ce117c06f8d2882fb054c0be88a5117a02841d78cc3112905f60a983fb02fe05f422f8e211072323c335866d075214ec2b2862f0c02083406a86210e12369412185a515b23d0c55f417d82a605fc58e8b430632334406a8cc315aa398400c8afe805f2c3c0728cc31a863984564810d103100b603981150212036c016802f02fe05f45288a3714ce0ec4646417d82fe026422f815d9072323c2b3876881332c741dc8aa2805b0424039802d002629645878a950762160c35385af03f217b459940738526384c0be8115021200b40398877111222e40ae866b0c761fbc04c88950752084421081ca80e705f408a810901b605fc0398a6708be323c06fc56713bd01ce1fb80731546117c7108cd1191e198c06a85390c9239840938fc1150101ce12480df063e122435083a90cda15fc12586010a760c44106828101aa01cc6b8417d8212004c01683f703f22ccc50b85670cba164a08ac2ad0059042608481ed01b600b400982ad02fa0adc66c86a10c9619940728d4304ae398408680730356045415c817f1c42186c2df8a4a8357330c66c86a70b5e1a840c78561058a117c7178d2903561d72162ccc319b21a843258629058a0b1c18c8a0105ad0b1e55c864515c10b1658c8ad10c122bea15bccd90d52197c350864b01ca330c730833b0d921d042768b09049f294c56183af0dc105f60f6802d055a042406d817d049b3364354865f0d42192c31a86650ac2093c08a817f1a52388424488cd08c2118c5258a310f021dfc12680d506da035c73085a7057217744d1424f99b21a9c2d786a10cca158406f82b7058a117c812824e858b3364350866501be0adc35385af0bda2a7a0bec013055a05f400982ad19b21a9c2d782d3058a3ecc16342d395062a448128a8e858f3364354865f0ac22c2c3ff87fb058e0ec474686c9089a329417d81e5026a28a2163c3ff16161e7c36542c5965617b458442ad91c201ac1424109852604220e8ce1307ee0ab45b74109858e07b4016823b19b21a8433280db03a204540bf8e210212298a0e8c02d058e07b411d8cd90d42036c06f81d1058a07646b880d5119a05fc4418fb311090b1e00981ed005a08ec15d8cd90d42192c0e882c503b2385c08681090e7d0b161fb8f2c85771d5c02c42b994863bac43542b7950e3bac43e428f8fce1b9415f411590e63ecc43840df8cca045206dc0db005a004c4df897901be26d41dc898b048f350c6618247021a266c2bf86090d4e26a42d78c510bda274206fc0db002625e4016828f01be0322147c0db002626fc016897909b235744c58249067a1d640f9831f0f96103a06fc9bf1b7238bc121824913162ff439e855706ae037a096c55d0259072e1fb83bd17b5065639d843c83232c6453183b9153d036e06d81ed032a064406481cb19b21a843328a011ca5072e66c86a10cca1a9c2d781cb1f6625d20c8c02d09b206540f680db1aba0642142c1b9035208846c983090e8d06560f6802d01b63364350864b0cca0fdc14281950aba04b40648e531f66090c3c483c3187a265c40783ff0dfa2672142c02d03da25d47d9823b0191065666c86a10cca08ec064815d032908ee19e854b1b5d07460f983f703a235c4094810708b21ac410841ed83f200b20e5c15d035a40944bf419199b2) (ReplayFast.packedGroup 6 0x26440d68997083227442d180d50042342c110418383060d442ad844100ea138c65f418386a20d64009874b030634bc0b1818506c606ea0c2c35906a20614009418386a20d640098183030b00fc01d802083070af43a586d9007a0d443a583590026061c23887e7030606142ec82bd00490d661f78d3b06a1080e1a28202823304641ac89bb06cb0fec6ae839f09aa01d21acc3fb04b604644d8855d1986265c240802d03121f340b98731019104661a8811907520fcc12d874b00260984131837f0647336c68486ea823304644f989a482330d4419189d1199a1a84325818f04b625d41e5874b019e03243ec8f4f138604643dd899686470c8c1a8c01113750c8e1f98d5d1a46265c1a5825b12ea033c1cf80c90b061a843258c870dfa04341ff8e4b025202ec6b3431f8b6a05da095c345025506ce0d98d1280a301445e74217842e0c7c54142178c4a2404545887d13ca085c54685670afe1a9c33784f7150e13d42548a84842f18944808217063e13dc541431f80222a2a10bca8b150e189448082170aa215d410e8a85035e1c540fc8a88842f189448087950b3e16741878217085e0c8210bc2171516167427489e50ace1dbc36f8a88842f16742cf830f0c4a24043ca87610641048e1f8812281a30e640684199833207f20dac56306a106ce27784ed115d068e4aa81b282f705ec10b412382361e3a07bc05f00e903ce1218eaa81bf0d940fc836503e62cec1b280f306ee145406f8093014e044c1ac8b150f06297c19f83190345037e1b280f306ee2ce440880df07ee170c69040df81be155c0798b3f16762c5407b82a106e5037e1b28811043a087c0da811701be048c52f40df89ca0c8c06f8472824735fc57b821f021a03cc59f8b3b10220a8c1e8812301ed03ce50c89c504020d9440883790642025c18f8b390ece15442a2854d0abe1ec42bb821d0c222bdc56681af036a297c1a582a31d8a117c59480f305861fca1bcc113066a08842a881b90ecd068e1b28113044206e40d18359162a087c2ab8a19167e0c5c6318c6d042630940a38d9718f6100c57b437789b236bc0dc855507b503de59f8b3b06ca204458a8c0115ee0fc46bf811b0aae1bfc07b8d97084e02aa1b9c365102206ec57b8fd514be0dc619187ae86db121c31d83ba86cb0d944e24359938a0d640fc836486b30d641b2c22512850d661fb839f095d05b6058816c86a315c42b48a26869f1024731801e86770f842ca425f8696097a19cca230022284a197c32f0d1d0cc63fe8186865f0cbc33f8f7511a50cbe455867f12790cb61a584111ab50cae27b8766864f279c51a430d92063afc4c040e781ce0044159c2b306762b220dec1bd1ddd0c2e6ee85550fcd0c1622f8c871e9a1932136c24904d90bfe1de821085f7138476042eb839e0622101c6a10d3e192c641820285cf0e6c06642b386762b1207ac38701e90abe2708c8881ef0fc407b42ab85fe129214bc30f0b8d09fe5f5873484c709fc1318bfc84ff138c23a8183091d098e2a9858f06b1097e20086aa84a7090c1c7424d889636447774247860a0c32120c4ed0a1d07c66d584ef1d5104760f6811c81d30fec074804106f907b6074826306f907760f88e7283a31ed400f41bd99de39ca0d9c9b31b3626220b8ca6b04922aa20aec7bd13fd053605f80ab065607f20a4c5371b2904fe2a5861080d701b4037806b1c2e0772096c6710d6e07b208ec63d07b102061fe80811d75037e1fe808104bd037610985e880bf135c1fe8ebd02b9014646a8bd080630acc129847d04810046008855d092e017a008c05f07fa00c402884e5002236f421c80a38a96026e19a859f0f22167204ac4af04f60a7a028c03101be017c028807d00ea0ff426b8caf1b7a178427f81fc80a3017c01880df02ce0ff474e81290d36037403a84d70d2a028c6de854b0bc2167c2ce86b105ce131c10e403180be00c46ec80d501be01441d480950e1a3a944aa409581060ff40948dd909ca03fc0fb81f3192a36f41d283a3028a0c2c21d40518106071414b809500a2184204ac2950532209a028cb5b0d0a2d7a018c0df00ea017c26b83fd0366017c26b80311a92026a018c05f01be04742408189025a135c1fe816702920534018813f012a01f41988e9d00a20bac17381bd04a6131c72e86d914de05c2018c48114363824018414982ce0ff405280a70226087c4918db10dae05242ab8ea3086a147413f82aa829b017c0b380df023a04b41fe81d1027e01f474e805101aa06f4274814c837b3a8c0de8df883a304b46a341bd8382009209fc771027d06ce2a3858a82cf038c4f1415d856a06ea0a6c5830d421a9c31a864b0b5e148c604894f044a2424499814f124d04fe26b8df9099206cc157411d87fa0ad448b87770236047409f412d80be0ff4405854b043e07ec08984d7195e1b0c27e814d0c09037e2da805f890200b417c805f02ce3fe40fb81f3039e087479982210aa20514219811b0e4102660f980de80bf00b40b9812d0752017c04c815d191e330c2d9415d8a6e15fc35088cd13ea32ea04cc05f05f6059c0de802d02e6057422f8098837b017c0168173090208bc17c8cd101aa3984147845b08ee286c647415d9ca205720b3c481021300b411783f70ffa062c0b18e130dd5017e09683a9005a05cc6dc857f0d42199424482430a0a)) (q (ReplayFast.packedGroup 6 0x73617d84ae837713ac7ae416383ce0872065cb07113a065c50340a585f6004a051c301180d01a60528113024e04a41168c3f0441019e2548aee80cb384c20e821080c706e4236406182620edc2c8403b8956037a003c007007615fc0038563019615842b285670a72058c032806900ce1d8c3af877913d60ffc6b483d509d2141c2fa876c8077018403180a30076058e25d805880771a84325800700ca01a40b1801100761f1a0b1c6a10c96063c00381630022019403387c70ff23dcc3bd8c870a7a386a0b1c4d31ab9028e00380110ffd018e350818f095a1d246b6806900ce13dc40b84bd08ca3ca2030c6a10146058c003801100c2018c14287f880c7156c00380110146071435081630f2618a403480630f2e0ccc27b87e91b0e1e020b1c0070022063c03480671bae12f48068dbf0a7a032c2748eb9100e138c2ad864b00ca01a41e98cbf0fb5028e00380110d42063c034806702c6375c8068dbf019613a40518eb9100d028e7d78007002605cc0c78dbf09d2019c80680cb00d2375c0518eb90e3d028e2fb80a282c7058c4e4870e82c7019400380110d42192c03481bb0e0e1e4c238816300260d4437c8d171b421c020b1c55b0d42192c032806902c61c0468b86f9039a358437a41cd80d20194350864b1a2e1be43148d9f1af61c120b1c55b0d4218a40b186f51b3e3d0438241bb844a001c00886a10e721c8c23885f90c9617dc003806500d21eac05184e902e613240098351056a1ca468b87328147018c03381cc8077345c3cc40078ea2001c1fb8067007620ac1ab81f9073e208c376880302fe08ec120881a8077001c1fb8061044a12ec38c8dbd01460cca003c06100ca01a400387f10faa00ec3d38d170c9a18dc0dd8751044a1c641c881f703e603546d182810f8106ee3a8806900ca001c3ea803b0f4e345c32886bd105606ec3b9856d0b2213a41ab8d9303f2206c6f888228723001c3f8806900ca1f5401d87a71a2e193c31680631bb207e43c28d87104506ee00387f10faa0ffc20084030f8240cc415403b89763572003c03b10360fc43f8800700ca01a403a811b18d61bfc0dd88231d161d542a58b7f0e760c1c21d41bb823620ac03280630a3e13b40dd87850106016c110814b17e500ee3a88061162e046c112871903720ab46ee846900761b621abc2250e3106ee034806300ce372c6c3400787be046c0dd87b11b2e1b14110859d000e131c662428f8aa60d541ab828e836f008c26c847f036e0db626585cd099d010e4fc8074806f010c01b829e832312e40c88ada809b0134307420d82fe092410685fd0bfe19a41b6432388ca29c218fc19708ba05fc378866d0be6069a170cdaf019100fe170829305c20c8c1d6803f00222a3c18f8391141200b40c48fb303f224a21c8c31f075200b404c818886470b8401f83a900220c7c56188db005a24a40c48fb30132282201fc2e107ee16d47098985005a00fc1cf832285c30b84008817703460e4400982250e860e4c0fc82a703e6087425485510ecd0e4e170801102ee068c1c8801302e61ee466c86a10bf60e4c06a8f1d11950e4e1708cd90d3e320c00881771cc212b42548abb1af22a5a1c8c797071f08943a142e1875215741fd80e504b6095c17081db00590de6112818c8123024403a426391760de4131885b044a210c008802d11520e7c0fb82c3024208821bccfaf1152004445d426391760de4131801106ca22a2131c867110a22ec1318891002222a442d838f117a15dc1128843095207cc195438f90b622ec1bc88a1110a0e3c43982251086398427b8899204622d21c7c8bb06f21cac2b385810d42192c31a88a1110a0ff40a7812702362262131c01111520d0c42d8201044a210c27b84a9116a3a7c458426184c2098a09cc1390c650e362e58572870700844e740d1828e03421bfc54d0b310df61d68a9a811f024c047437990b622ec1fb822510860e7c00888a886ef1c2c50742e988ca387a095c6350c9604aa0c6c9b3031a3ebc009817305d226b42b1857f0d4e33ec4ad8c7d10a50ba6254818d802226aa0b1c4710fc6058c0c68d0b05d10dce4a484eb12990afe4d382bf13310d8e46389ce86b305fc44d42bf857e25da1a8cccb00250b8631082e100e904b6124845d1ce604f4332812c859b331c6be42bf8dfa0322157c0cf054b3ecc064426f82fe185210accdb1a123aca101ccdb057d06b67c1838d0549060632b88491062060443241799b7622b449f8179137d061e1f784dd030e0ad46e883e10d25061e26e83ef030e162a006cb61001a2e720c3c5490375061621387ce82cb1dc40c9411993be0c64512402180420d440b284f7019100861a881650192135408c8987004226941a2855b11a2061419989110b061a842fb86350c960854121827102e63ebc4ba8ffb05420b3469781af039906161a88165019213542ad89d106660d4423884d50042269408c8987136224441018ccc8307097400941658306059425883510f2e01d20c1c11902ca244425885830d42192c4d88987004226941a289750fb2408c7fd89d082cb0fdc258802106a2156c15787d902ca27442b089750232261c4d283450afe1a8431a864b079a09bc1ff83a90421059608c8987004226941a28d571ff6265c32683ad1df900860c189b107d604644c3835906a2004c08d86d502ca) (ReplayFast.packedGroup 6 0x25dc256815b13790316469857501be217406286610b8212b44de40c5831a193403a84dd0aee26642a684fb02cd02962ba80df01360ae442e89890aee26644b1818d006e153405288d3018a25dc09e864d0d1a148c27481bb09ae059e48b84c90f16269a09ec85d01be19842f786670b82069c4a089bd02e6097406440c5844e17b44de868b0d1a18d42f78667193e069c4a0824302e6175a052c09b031a262401b8577133215d406f8551014a26f4113897705c221742ba80df0aee26641a189631eae16c412182a10e25029642e89630aea037c2a887970a3e25dc6d780c906c60c8a04dc57501be15dc2a8809b014a031455e8a0f044a24d43cb8a4f1b5e2c6c3d884eb08ca185c57240c5814a00dc062813d0f623e6428f85771ee2154410f810d044a23046e4413d818a02942ba80df006e15dc2af85511b5e1ec407e813d15a6299457e83191df2372209ec4eb08ca04f40aec2010ce61a5c33e86711c82250453a413d93fa281412f89dc818b3ebc04d40a5813602942568aa4814b026c2ba80df0aee157c2a880a514462b5c1008343018a2d0423286730cfa08944a6821d0f621e5c0d78b011c3629a2062c825050a3f62052c4ad0137026c2a28132813700dc04d88ab0aee2b1c5868a150aea037c2a8858d14ae02945988225127a03143d8801a818b0c645f08dc90a622cb2052c1f91f29026e062809b110e15dc4498201006e02942ba80df08ba157c154409b8aea037c2bb809a818b15d406f845d006e15dc2a289ef13fa04f409989dc814b21d42a28496806f15d42bb81a300d6037c5de803717b20c7c5d640378aee068c035803700fb3dc411289350756242a01bc57700d615d427180a5175a153417d8037177a037c03e86cd0a8a163465f801b17c20ab402840a5839e1fd203ec57700fa0044256817680fb01f42568577175a0a042ba80df03462f6404dc2cf0f6203f203ec07d095a2c3203ec2170aee2af41a18a0f0aea037c0d182cf114500de0ae8326806300dc018897b00d700c401b84ad00d615442a68575043a073c0e6801280d701ac0188037095a0b0c2cf880d09520caa035cff9086200de0188faf00d600c4009807d00ea015c23884d5095a04542cf855b0586336c10a836d12e607f43df861d01c62fbc092827507820e5c01b407d813600c2035c03100fa004c04d806a80fb00c474d806b80fa00c403584ad0aee157c2a882c30b1a087c214810d0dba006c30483d70042089448c407d806201ac25685770abe15440c6821f08521b7411283d7126501ae2a68031014a0b0c2a8821d09e63672018c03100d60ff4034406b806200443b088fd00fa0b0c17c81f9018a095c0bb85810d421a9c32585af01b612bc2ba89eb0b3a0ffc27485230e8100c6035807d00ea01f416181d707fa1a542a287c302ce1c8401882dc83af0be4035c06b03f20c8476681159fc2167a062c1d7005901f611b82f9018a01f41fb8e13064a0452062c3f71c260c943df407d83d6384c0628d67084602ac03e81ca811f29b465689eb1ff2023c1af433192a60082161c2c30662014c07b82f886633fe4180c7b10b3e10bc21683208587156c65f84e10916004a15cc963032e217215ac0df056a004456042b59326089448a82b512f62ada15ac2b515820ae44c982250f8a245215cc99301be29cc1d882b51582089448a838d0b021a9c2d78797147a17b42568aca856b004406f4281977227f2130c55b0916162a128c4ad055e0082003c0071aa10136003804c8183001c0604241800e09420cdc007033508360038412835b001c3c3419f800e1b0209fc007033d0236003808c822f001c30940a1849205fc106853f0a82121c78782b880d738540354073832e06b2033c3c106420a5c7ac401b8036019c580823f0036019c25684ab15de01cc0a9855d07e63a2c6584073934e226c06f8073014203f41678a0480e7226c06f807314fe269c774866b0c7605fc55880fd173215bc1048cec80cf019c2568011133e08940fc892081430cdc1de841f08ad019e0088aed1f5e004c033809b92f60982033c01115da3ebc00981731406159c571836514fa0ec42c086a719f6226425486ae803708fc050801b046e3fe4033859f0b3a026c187813f0642051461b802c80cf3fe4008851f050a010c2a8854d0aee15d410e821f066a00fc0d781170642025c0338aeb0c322ba2033c2c313ed006e050823f00361f5c1208afd046e010c502820100ce153c2a8855f0aee15d410e80df035e1194806867d0ce603f408ec3c70239019e11b824115ca2bf43eb851f0b3e167404d84e9061e04fc52383191de2199428c889b1dd6019a120c7d70509028611f801b04823e640508e9b005a098606783f7054e406c19840a19f323ebc7e68225123e23bc03b80a084833e640088dea8037269c00d8faf0022267a00dc9a7003600447e6899e8037269c4be895912d6389400886a7133e16bc00d898d06fa09042f6818c848303544c2401b8aee006c6ab818c80371aa432f86a70b5e006a11fcb0513523df40088af10f2e0044578823f14922a04271855b09ee2bfc1998ae70762160c35385af095a2c0c18c880909522be211fc01115e21f74254826119862be45738ab3155a1a9c2d78797149212b427b8b030e8a2bfa11cc239047e1292116c0c902fe2cb20f3c2c30439)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c5b48b790093055c07a40279a9e16ec2f3860d02a20ed45c5838716d100365bd8b4f16d62e4c5c08b95018e02c406e4009800215142a58009004e0a34144828709420a2c2ce8049005208743d2873b019600345cf404996b62eec5e28bb5009202cc3ef85b901cd009e25580090f7e071409780a7012612442a38545094a13a402380c1015a013419f829905922d6c5dd8b8f177e009c0588d6f16be0bcc16d8bc2809b0a7c0838103009a2e345ac8ba717662d940798b72809b01345a68b89171602cc02a404d809e01345ab8b6316e22e945d880f38426057a026c0b505de03cc0268ba31ade2d42079cb531ade2eba026c2ef016a0784026819f0b6e187c35282731a1e2d52056c29505222d6c5c78bc517522ed45df804901660784177819f022e187c05640c1895600042ad855d075200a4366807d018203cc14f40c18aba00042ad807d03461b34188833f0a4e1a2c46680d51bb1011e000854b02020a6c14e8105008e00a42d580cb0439011e5ba8b8f178a2ea45da8bbf16ce084c05a81e105de0302004c0ed0002151c2a2854b0a9204fc0238101051a0a741608105094a0454184830f07c60e140068bc717222eac5db8bc916ee07840044047895600042ad85470a8a011c0ad84a509d203e401885b3002215f4350863502c20c840b38fb106610586008855d0062151c2a284a50922156c2a5854905da0c2418783e3001a1fac5c88b5d1782006c54a80b11ade340207cc5470a8a011c0ad84a509d2157425580010ab603e45988a15158e2a4c586834302c204541878b350812165c1078213175505862ad89bd06423e520adc0ed027e1514250828b04f61674190813c81f303b409f80010ab6151c2a2854b0a92129407c832f03ee0c8428982ed06120c3c1f1800d178e2e445d58b5d176e04d40cd40f98a8e151425284e9008e03b409f84ab0002152c2a480f90322056c755852304861a2c344829f0cca320c0838e210dde0c24187850907c61e345a2415b89d2157407680010b0e161458f8ad7168e2a940e88243155e0a7c172810706121bba07cc54508ce04541908074808f03b409f84ab0002156c2a385450aba0ea401486cd008e129414f84e904863aac03ec17717b1011e000855d034609ec190804700f903b62a5816281cf2e3c5e28bcb026a06b2014c55b0aba068c5d6802902fe05dc56340678ab606241978b4f1702041c08180ec80970f242ad85870a9616d46e382f90e762f6a023c55d071e068a006c55b01cd002e5c78ba9176a2e740588ff28003056c02585470f86002c3df8fef0002207c16081eb0f5100062ad800b0312058402583810aba15241e0800d065e060417c80110ac23364186869f190609f47ac85b507fe011c6648e7f07621d94651822904560bc45df800116b5002e025800b0a9204042cd400b83e61f0c0ad804b0ab616142a480f9014e0f040338f5919fa002c34880950106171207cc7c30096152407c832082c31f0c0ad804b0ab6151c0bd81f303ee06940d080111666285c2b381a702c20f5c3d441a78f8605ec02581f303ee06940d08f150642151c016827702d21ea409f83090f5d06962a289d680cf012c2a385450a9203e403341a182b6156c59a89d3117e05fc0bd81f70096152c0f3800d870215242cd83c101fe00320bdc16719ee012c6ab8d690a0e01d20b3c55b02bb00c40088de282b712ac025414f8b0e156c2ae8047061a053c2ad8dea827f151c2a285eb0555012e2ad804b095d032e2ad82ea8097032c2a28549053a012a003c1e3026a001a065c55b03f206243e181fb0e2203f42c383c10d06032c1978b9300ba2e741d98376819714b429a85870d06156c0fc81890aba004409e815b019604fc02340cb8ab62e4c5c084490195056e2ad81890aba2e9c02e80cb027f0ec4186413d8ab606245e28b9d17522d6c5e580b305e206040d281790056078c09f822b176903f60f481a081db2dac0af8b60818713b406140c5868a100c1298d00818719f448740bd855a07dc0b9806303e2037a05cc0b90395029608d83f118d61bfc21d409f840a06c204dc09f095d01ae01b806b013613542a28332813701ac01b8545081a01ac76684d30a9a13ec2648037014a08d404d40a59d9a01ac01b833709a613ec2bb85750a9a132414180a507920a7a052c0bd066e134c2a680ed013606ac46486b48137134c029837f19c101ae01880a51d9a030c018857501be029404d803700a615dc07e858d0b6a006c0358a15158e2fac6ff864d1ff501ae01b803100a6029419b80c30aee03f4035813d0eea031209ec1f90aea16d401880df01363d841678663065e22dc7568874818700c401b875301860e0c19b80c58a8a0ccc6b3852b08461812061c031019202944de857501be00dc02989a712c613ac06183f511a605ec42e40c38286088c4bb40a5814a00dc256838312f63f62052c0a51d3600da052c0a5006e030c4bd8948818700dc02980a50aee03f42ba80df0abe030c4b189a712ee2f8442e40c388ca014c0ae897b11cd029601b80530aee03f42ba80df095a154411289a706c603242328e9b12ee3be4061406b80d600c44ea406b806e25ec01b80530aea15dc01880df01fa26244f78a93059e221a01bc06b006d026e22e8465165900de01b809b131202941c181f90aee26642ba80df018a) (ReplayFast.packedGroup 6 0x100c046825b095222042568f0b04c50236044805f011613841d88ccd0d421aa431a864b0cbe0312045c08901160ec466686a10d3e1aa431a864b1906197c04c800d080634044d1901f1dbe1e84397877d0d0e177c09d82f50596079405a86d10119026602f80870025022e02f80130112022c42680871f7a003413184031e16140a045c05f0026022404384ad001a098c20184a91e161f42043c3f10236022a02fc01100be00c4456405f80be021c00683f1023608840948d0b0059021e0438ccd0d52197c34f8c830d42192c31a801100be21bc37180890882100c3d0872f0efa1a1c3708313063604d40f28263011a177c4d1815310fd021e044801107620ebc43f8cc31119017e04484410022026401888ad199a1a8435486350c96197c3f0805f001a0314043405f802200c445680b104c6017c7d988a68133022400883b1010d022e4c886ac811300c4008808910aa063442f84ad055e098a044c011044a022444e80031079022611280310112211c41d84ad019e098c7d98840811300c42568263000613dc4528fb3113d021e12d887e80b30ec4095403b80b20032015ca23143e3f544ee400584f20e82001c3f7073e000c1e483f71a420c442da80990d060a4c11d800702120012003c173005a00240a1817f000d00160048171155e130456e40038b6a0f2410883f71a421a0c11d8441038a039c04385e50bc633a42ed803b0d0a05b41cf8005000600ac07784af051212440458c4d0112300a045c23104e6022c07a8c4f0112301207ac4a71e7a0f2c1f0822f022230a201dc44101ce021c2f185db0bca33a41e4821107ee34842da8683047600ec14d839f095e0a242488be304622f9425380fb07960f845e6813917a9039e1fb8d2101ce03bc14d8bd681cf0fdc0e28685009a00ec0ec8bf680770fdc077400981ce041c4de80f5142a00340048cc315260d14082807501f202c426f803a81f3002459a83dd165a0034598827f097e1e0c35b810d19f103d608780e701ea2cb4563800d02062c3407c8009166a20141fe808301623c4459884ed18020dd4150810d18d60dc207cc009020607e413f40f5937a2b1c50a820101ce040c00684d90372002459a856b161a03d427484cd0542362422d832c81eb0d2c00f83750d6e043432582c70615002608788050602002458680f5100a0a145968b31001a01f452b8a15063207dc0f988ab17c2037c2ba89eb0b3a0ffc21984e91de2192c5fa40f583f2043a073c10f01ce040c07a8b0c80772cb459a8b0d01f201645f5827f17f600ea083c9bd100a0a147ca41059f2a040e1fb804d00d220141fb832103b219ec12c40f988820ffc20483dd0f9e2b1a07ac44100f900264028053011e00240068a1501be295c0fc8b31050a2cb45f088aa81d7137c02c40e7823624bc11040d38062034c50b8a590ace244c1d483b101ce2a52069c0d301d613b474c80f387fe100c076c7cf001903ae1d483b1145a039e1a9840a81bb003415986fc8003000464440cb8002145a063c00101d50306000880a817b000430840b38002333a058c0011a9902b60008e8a812700040b540898002076a040c0010ab101f6000813280cf06fc10e405d8002194a02ac71d0fa5013e1fe804d8002162a024c1230019011e08d800c807b00040234027807a047a00dc4ed0191003600680110092006c0e480268093003402480311af208fa024c04d0037089400d8027001a060c0248cdb006208fc2b084ad124e15fc35385af009e3efc7dc404f819e247c26a85d506220c64477808105b9006e00d804f001a00c4152823e809f006c026c027095a269200dc0270092006c2568fc28037006c024c4e30092012e000833280930034018823f00921e5c0258d7909522902025c00d006208fc024804b1af212a456f404b89ee01240068031047e336435385af204a0c647df84a915e5012627b800d095a098c018823f15f63364353866f111613d450140479a9a0be2013cdeb001a00c411f81f915da009c0068fb315d5009e0068031047e1f240fb80631af22ba200dc00d006208fc03a82511f663eb2006c9a7001a2bbc1ac8001004e2b941fb801b19620034577800b148e0cf457e82930d06348453f8b0100530c4413640278036002c523800d15de009c57e802916020c64260402983f232c2013c01b1962003457787d7017a07e4580400d801a12a406f400d8002006c65884f7095a2c040058a4709c60ccc572831915fa3f2c346866711362504502400b8002125a004c0011915001e443824910e900063e1800102d23caa000c00100120e3400585870ab612bc341800d05160ea40fc81890a5a1514081859d009e009c008857d005a1a8416486350c96001c0bc8187029d001e28f805d169e2e4c5c08b95174202cc00340278ab60624197806717262e541098b6a801b156c25781f9031214d429680010a8a15742ce813d005201f402e8b931702004422483768017156c00484af03f2062429685870536348414e828d000215140808105008e16742d5817900520cbc09b8b8e801312ac24880ed0b0e156c2a385450012110424f83c9083634842da845303fa012c20b836905360a246ea80a3028e1214097810b036e35dc006802716b62ea45da8b750426002a013c02716a22d5c5a98b49169607840244027804e02240588b831716)) (q (ReplayFast.packedGroup 6 0x1aea0a3c6510d7a050e777813e827b3f540738797027a03241a284030012117c069856d097e071c35b81af0c961a5c7b6901e827f12a406f413d9faa096c073413b83f20e0a09cc103050903ce12c8604803f007c2c880f301e10186641865500c1024622f84831c8a198c1508c831bb60b62013c3551c320f0c5fe837b0486095436c8e73037a198c1ff865505b20a847208027001d00be01781f9012104ae09580ac826f039c11280ea826b0d140b740078012143c0038e4c805712ac06f4011802200aa004c011001104ce00882b8825f00445ef412b80223daa091c01106e5047e00881908237004415f40df8022037a08cc011065d045e0088170822300440a1410f80222e6a084c011062d041e00888c0820b00443f6410380221d4a07dc0110e9903e6008882c81ef004456b40f580222af2078c011133103be0088a3481db00444ee40eb802223e2073c01112ed03760088a3e81b3004453440d78022293a069c01112c503260088988818b004445140b5802222fa056c011121502ae008894c8153004449a40a58022254204cc0110e3502360088b1e81170044507408980222d1a043c01114d502160088ada81070044591407f8022289a03cc0111551017e00889d280b7004447340558022288a028c01110e90106008891a807f004446940378022211201ac01110b900b60088aa4801f01040088037007e29940078d43154222dc064881d043e081c008821f04421554153842513ee03540508008801f004401f8a65005a2d14007803700063b5401a800d021a0154550834d00a101560088037103a095c03f8041135d0146008802d168a15b4706864d0ca2198435e8591062e12a445b8009045a03c2020c0370006010a01fc0bd006d00d60088a1e801f00dc1f8811b00a2003c01a804104c9003e0088037023603ac016800f07fe2d040018b1b168a1e0c53283190db600fc06f405187e2046c09481d5044100de0088f5c806301e46f4402d802200b406480031f4100b60188075069a00b43e2806b0b3a07cc25486be8063014c15d8074805b0044004802d0096002c00184e6805b0044018802d012e20740548433014e1c842a78407006d00c60088075001a032440e807d14ca05f41908d5d0ec222dc550805104dd00b603a859f1e6600dc0e98d5c804300444a6894909da254200dc01113a6006c1c1401386aa0032008c031002200840c184f70baa12b43df8fef08e213542f080ab017e021428d80870026080c0f740218042004406382f8804307e400984ae8033100c10b40138032004c25482f88033031c0084013802219dc0fb80628023004400983fb005a0e7c03a4013802212a402f80110f2e004c0b98031005a12b455586a10bf6016c00c80210192020c78e82df00a9020e016805b0022017c256803115561e5c00981730032008404186a719f6022463e8a1c811300b402d801100be12b40188aab0f2e004c0b98019004203240418a1b04121a8406a808d0d2e035c06c80891af22c72044c03115561a8431a83b106de241c3bf824081072cdc52d89071621008655586a70cde286c041802101120ec43e980d50412023474f8a5d167a408c045408d868a022e730800c81132c4c34c85cf1419020e55586a70b5e020c0ac852281072aac34f8c830d4e16bc04180891fba26541ff840301da0ad2044caab0d4e16bc2f68a60810735e432381191011017e016807480b700b403a8031005a2aac35385af0cde085c0088019095a24e402d879700be235c54f85cf1531017e51785cf1461016e4f889e91af227b202cc8d7204a30e2016c02d07ee00441308012807b13b41518c870a7a12da016ce9b0023004400185b505f1004603a801100be3364354865f0d4200f40168b2b1612016c006840300b22a3c12d8cc3049d016600883b100b20ada02dc011005a00c401e805f165635fc01f8557164a2b3c6cb402d8022017c66c86a70cde00c401e8019005a00347d9833909ea2c9c01fc11b18d635fc02d80430442155c2a8814b033a365c11c878305a900b602f8011007a00b47d98b0a805b004402f8cd90d3e320c350803d0e5e13b40218083005a295401f818b2046155c0f68a908107004402c825b1521017e01e803100222cbc599815d00062c3c02f800d142e3894350864b0106016412d8a94810700445878a5901a6022202fc44107e200440188a171bc63894045808304b62a54133811b1e222b2402f8b7c811700f401880111666285c712890714b1022606e8ac880bf0614052403d869a0fdc056803c807f1a8c00884030d661b1c6c1803f198628ec1518ac2807f2a3c1518a2c8033022c018834700be13dc00c805f095a098c0458089006202341d885830f2e241c43b401980be12b413180890882096c661803f04d2223c00c8737001902360458031111100fe02f84ad04c6022c04484a904b6330c01f85830d4e16bc0468319101200c4459408d811600c443b408b80be0224045808d09ee12b466c82630d4e16bc05a809911ae03147e5844311bd0316441825b10e10266045805f09ee12b42c68098816b017c04584f7095a16343648099895206ca046c05f011613dc02f808d01120ec466686a70b5e12b413180990bda21c204cc05f095a3ecc131408d80be1e5c045c0890882022c04680f700190236045805f0112) (ReplayFast.packedGroup 6 0x402580750b3a167c02b8115009a3fe401684c50006087c19a8081024202bc16080d1072a042a001c001009601d401482a1005a3574035859d09d200640038003005e07fc103821b008611ec09280e30021010e06f800908ba148c34586650d2e36ac2b88180805b3d1c267402980023574003806b0b3a3fec274864f0b5e148c00cc02f01a900460e0806f0d9e1ab41384007868a04aa001c0010096070c03a4001800202f400884b10006010c7fc801900520c840be81131aba088405d84e9035e001a014c1150a9e04740354011800200bc00c809b001d0006001807d03f200440078001011e011c0288ff9043e155c08d800d013a0a841ff8bfb01bd00460248001800202240fc800f00fa00440008051011a015420180190012117c2b68ef50059004603e8051000200640048011001e13b402e80d705463ed409880f50cfa330c3308637021e085c7568c11041600a202ec00f0032002422f84031faa08840d781c701d9004604480018022031403e801900a204340fc80110002023400480d700ba330c08280f507a20f141ba800f05a6037a02ec0d7021e085c24481350cc6003c32482d6802307e4086805100320024014805d001e117c03e800f080600442b68201005a3f5427684bf06ea1adc06e864b19863834077402d81b20a8c6ad8061068a03dc661802c80bb01442018113021a06a46c982a109d2371432886bd0b2206d406f81f700b901460fc807f011e01ec03e808700e6020c07c8019001231ac37f8063001e0144042809d00262f7403c409d811e31ac37f805100c6046c0068f351e060b54183802308f23e240ca405180da0144006407f80fa021c0a1801900120274007845f054601fc0148201016a330c03c8117068a0b4431586610c6e0bdc75640b5820a021408f876a813b01ec044c1b9044101ee03e80730032044c0238089037211dc26c805d0dca133c03d88cf045e2382044c047021a01f40438143003200240078089198604140428a0110a102260438079022e04ea039c0b5013a023c02380df0032002416481f90112050c061800f021201cc24a82a10282045a04ec09d001e07e4061c019001201f404384d901be117404180890bda1a2c33284831aba045a04ec09d016b01f4043409d80320a8c0fc80738962002406f845d0112050c084838a803300640964051818603ec21d40198f8a04fc27b84ad013a12440848003001e1e5c00c80d700a203b4043840300e5006600c8089016a2f8403f40198546051c00c8bfa8287022418c8082813b138c6ae806b0b3e101425684e309ee35740358ff9022a02ec1908519013a174a096c08f073d029e023808f025902760a282a70441025e0538097013a091a06ac0ab019708941c140bb80d61672051c81501aa032c1e4803280a7000c0fe8fef08f60efc0a28047043a0d9c09c403387ee049c1ff810d000635c412583110176014c0f5847b0e4e012c34e82e3002e00cc19d810b019a0b9c6ab80a3073a08742aa84a509a2037c084800f036a11943d680d90562021a065c0d519c207d41fb81270d62092c1d484ad01960022000c00902fe000408c41418026046a09ec2fd119d041608280830802021209dc345060904e61e5843e801b0f94006412d87ce003208dc3e90019040e15e800c81f7109c00640c388560032051c415001902461b0800c811f0fc4006406d86b60032030c56b0659017633b816480b315e41ae405380da028a014c0bd000201742ba8d99000200bc1c180e700a6063409c800f0052002422f805902621a0431786790486044466180f104be1c5c00640598002039c09c800f02060a8c02c405d800200bc1c180e700a6063418c8139001e00a4004845f0206037c5f4805986020032029c0290012039c09c800f000200bc1c18053001a0a8c02c80df09d60ba44e687e50d02032412186511986046c4a28bfc80b3023c0004029827e039c01a8001005e0e0c09c800f09d6119427180d317c229c40068dd303190006000813a804f0c6446b8ca902921a2a000c00101ce00a4006851f0286002401381390192003c00d89cc800300a4006805f09ca04e4007813d00020632014c02900ba039a014c3cb059200a402f80df09de050c00480e701f6009c09c80c90222003c0968233037a07747268319062a0c740a081df0419009e073805f0a3e050c0048139001e006c22f8cc301e215ac162800d00520fb403080df004e1a2402c818c8053039c014851f0296330c078835500be02441218bfd101e06341d4814e8123017c0a180090a3e052c66180f10ad604e4048800e8053039c0a1800900be03240888139001e05442c4815701e215ac1a180c30752068c014845882af039c0648143001204e4007815700bd054602f81430012039c0648139001e147c0a5815102af257c0c6831904d9030e22f836f1c6218dc0ff80c282a303c46e9818d0346053e18c834e829713a40c9801a828712b41c184a901be050c07384e300be13bc27b800f006a052c0c68dd30c7e00340a380c88297037c232805f09de29c4069414788ca15a417482a3068a19f477b872482873a6c0fc838300be06340a18da10019050e09e800f08e20f2c081879701ce06dc18c81430192330c14780f1028e0ea41a782191fa1051e0ba86228287100c0a38ee105421b742748143048a))) (q (q (ReplayFast.packedGroup 5 0x1f200ec001000e01d400680170386004c03e84770f5213a408c8009044a04dc02f818d0706100c01340178af211dc26980b10df6124c27c803b02d208e446780971e49003600980df095e3fe40fa800d0012001c06f8cc3000201d4269801100760d1400e802f036a03f408c818918560f04624801703fe33b200ec0c501160b3c0c64017889211146238c4b0e760ca2006c2250265001e1fb804b0042005c00680c1000e12bc70983f7018205541df803301c603fc02c82dc800f012c0108017001a001c1fb80c10b1a01a4257801d08ee00942a8820519fa00a46b38297027100a62278814804b00040258021002e00341fb858d000e01a47098067004a170c6b3402587ee03047f78138803b00ac2294017802e00040258021005200bc06d401780be08940094007808e087c023809f07ee001c2ab8207023601c401c8024801b0fdc0048001003a0ea40188047006e155c006811b05aa005c3968128806f011c10f403180021634004801d0752012c27383f704220194034802b84b204e2014c02f09ce012a010c00109ae189a009c02101be004c01484af019e003c000804b09c203ac091805b01560fdc01f8201006e11942b885b1032e2f8415085bd008e0d0408d40218002004c051804b0042033c26b800901d600dc14980ad014200fa010c021005500b61258d6707ee072c6d8803100a500ae640801280430c4400080130c4e03ac007802901560fdc034804b013217ac05f8eb91c960294010810d008e1494345864b031e00f2014c01307ee01a402580010132136c0608009003a0ea40794013805a00ac000802d095a002400980ad00520d1402d803f059e00da016c041000200b40278106808300040168041009e03aa020c001005a000c05280290152010c00484ad01560104201824d027d010600084ad0156004c0204043800202a4014802d000602942018013015a0d1402d824906d600fc02180ab095600dc16780de8087004c000804180ee02a2016c0290026000405480750fc2134c26a80eb020e0024016804107fe100c81980a48083000400980290fc203ac03a84d3020e135400480ad049202ac054807706d500b605680a9008204bc20082cc8053004c00080ad015201d4047803b01821f8426a80ab01d6041c0048249005201040978d7d071218d415086590692029a014c00100ea006601d808f008e01b4261811a8027000403a80990026000403a80c7000202a40a9810707f6095c0728cc3016e049c02080cd021604341d48dc88027011c00980e907f6011c003809f01c2049a008c0010255000e001803a800f0244081811a800700a41508d5d00d6) (ReplayFast.packedGroup 3 0x842c480070f3a385a003c0050006136c00084d500ea003c0108013021a011c00382250706006c02f837507a203c41ff82fe800700147d780090026032c0098003000f08940734003800a001c001804b0076357400883450026003434586890c96320c112805f01a60634721856d0432007a006c013009617b41bc4009895a0012003c001016500160098225004a001c000800507f60112003c025000a001c0048013034603c408880c9193e18e43348e3700690016000800700ea0064000800700ea003400b857908ee330c00e8169004a0f0467e80150046024c13584a309a2233c11e813d012a04040024025800e)) (q (ReplayFast.packedGroup 1 0x3fe40178003000a0024149802d001a0c0c05d400d805e1efc2ba8cad0332053405c4009800a000403a4005800a135400140078002001400184d500ea) (ReplayFast.packedGroup 0 0x3800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26441 : (runProg 6 (evenMask 217) (s26441,get4 s26441 0) p26441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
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
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h93 h95 h96 h100 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u78 (R u76 Z796 76) 78) 96)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u24 := (R u88 Z1182 88)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4686 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1239 57),(R Z5482 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z6976,Z2402,Z2402⟩,Z3570⟩,⟨⟨(R u78 Z291 78),(R Z5152 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1808,Z5767,Z1808,Z1808⟩,Z2560,Z3808⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z5270,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u71 Z2012 71),(R Z5835 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2856,Z4223⟩,⟨⟨Z882,(R Z5376 u90 90),Z882,Z882⟩,⟨Z2189,(R Z6294 u80 80),Z2189,Z2189⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4539⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4722 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5505 u91 91),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2434,Z7224,Z2434,Z2434⟩,Z3663⟩,⟨⟨(R u71 Z328 71),(R Z5175 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1871,(R Z5784 u124 124),Z1871,Z1871⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨(R u78 Z685 78),Z5286,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z2053 u36 36),Z5851,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5392 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2237,Z6398,Z2237,Z2237⟩,(R (R (R Z3261 u95 95) u125 125) u128 128),Z4578⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5069 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1706,Z5727,Z1706,Z1706⟩,⟨Z2454,(R Z7483 u80 80),Z2454,Z2454⟩,Z3719⟩,⟨⟨(R u1 Z389 1),(R (R Z5193 u90 90) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1920,Z5802,Z1920,Z1920⟩,Z2748,Z3939⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2083,(R Z5869 u124 124),Z2083,Z2083⟩,(R u57 Z2947 57),(R Z4298 u90 90)⟩,⟨⟨(R u93 Z1067 93),(R Z5408 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6642,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3382,(R Z4615 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5092 u84 84) u91 91),Z194,Z194⟩,⟨(R u100 Z1752 100),Z5746,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2515 57),Z7624,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3763⟩,⟨⟨(R u78 Z473 78),(R Z5216 u91 91),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1963,Z5819,Z1963,Z1963⟩,(R u126 Z2815 126),(R Z4163 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5324 u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3019 57),(R Z4338 u91 91)⟩,⟨⟨(R u7 Z1146 7),(R Z5464 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,Z3469,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4695,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1294 30),(R Z5489 u91 91),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2407,(R Z7079 u80 80),Z2407,Z2407⟩,Z3579⟩,⟨⟨(R u7 Z305 7),(R Z5156 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5771,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3826⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z5274,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R u71 Z2019 71),Z5839,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863,Z4235⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5380 u90 90) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2200,(R Z6318 u80 80),Z2200,Z2200⟩,(R u126 Z3207 126),Z4554⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4730 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1571,Z5708,Z1571,Z1571⟩,⟨Z2439,Z7312,Z2439,Z2439⟩,Z3672⟩,⟨⟨(R u71 Z332 71),(R Z5180 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1893,(R Z5788 u124 124),Z1893,Z1893⟩,(R u116 (R u100 Z2695 100) 116),Z3863⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5290 u124 124),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u100 Z2062 100),(R Z5855 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z4275 u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5396 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,Z3323,Z4586⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1729,Z5731,Z1729,Z1729⟩,⟨Z2472,Z7497,Z2472,Z2472⟩,Z3733⟩,⟨⟨(R u1 Z401 1),(R Z5200 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,(R Z2766 u125 125),(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5308 u124 124),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u57 Z2093 57),Z5962,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2952 121),(R Z4303 u90 90)⟩,⟨⟨(R u30 Z1084 30),(R Z5412 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6690,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3388,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1758,(R Z5750 u124 124),Z1758,Z1758⟩,⟨(R u57 Z2522 57),(R Z7787 u95 95),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3780⟩,⟨⟨(R u78 Z484 78),(R Z5221 u91 91),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1975,Z5823,Z1975,Z1975⟩,Z2825,(R Z4178 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5364 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2140,(R Z6174 u80 80),Z2140,Z2140⟩,(R u57 Z3029 57),(R Z4350 u91 91)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R Z5468 u91 91),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2346 u125 125),Z6878,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4704 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1353,(R Z5493 u91 91),Z1353,Z1353⟩,⟨Z2413,Z7160,Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u71 Z319 71),(R Z5162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5776,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2613,Z3830⟩,⟨⟨(R Z621 u14 14),Z5278,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,Z2868,Z4242⟩,⟨⟨Z917,(R Z5384 u90 90),Z917,Z917⟩,⟨Z2212,(R Z6338 u80 80),Z2212,Z2212⟩,(R (R Z3232 u61 61) u64 64),Z4562⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5058 u84 84) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,(R (R Z7456 u80 80) u95 95),Z2444,Z2444⟩,Z3689⟩,⟨⟨(R u7 Z339 7),(R Z5184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1902,(R Z5794 u124 124),Z1902,Z1902⟩,Z2719,Z3875⟩,⟨⟨(R u7 Z707 7),Z5294,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z2069 100),(R Z5860 u124 124),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u116 Z2916 116),(R Z4282 u90 90)⟩,⟨⟨(R Z1044 u29 29),(R Z5400 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2254,(R Z6574 u95 95),Z2254,Z2254⟩,Z3337,Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5080 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1735 u36 36),Z5737,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2501 u128 128),Z7543,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3739⟩,⟨⟨(R u65 Z428 65),(R Z5205 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5811,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2771 u125 125),(R Z4145 u84 84)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5312 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2957 121),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u88 Z1105 88),(R Z5416 u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3417,Z4639⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5144 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1787 u36 36),Z5755,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2538 121),Z7812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3786⟩,⟨⟨(R Z514 u12 12),Z5261,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u7 Z1987 7),Z5827,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2833,(R Z4191 u90 90)⟩,⟨⟨Z859,(R Z5368 u90 90),Z859,Z859⟩,⟨(R (R Z2159 u46 46) u58 58),Z6206,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3033 57),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z1174 71),(R Z5472 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6925,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3512,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4714 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1365 u28 28),(R (R Z5501 u91 91) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2430,Z7212,Z2430,Z2430⟩,Z3644⟩,⟨⟨(R u71 Z324 71),(R Z5169 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5780,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2634 u52 52),Z3837⟩,⟨⟨(R u78 Z632 78),Z5282,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,Z2874,(R Z4247 u124 124)⟩,⟨⟨Z938,(R (R Z5388 u90 90) u124 124),Z938,Z938⟩,⟨Z2228,Z6374,Z2228,Z2228⟩,Z3254,Z4567⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5065 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1698 65),Z5718,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,(R Z7465 u80 80),Z2450,Z2450⟩,Z3712⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5189 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1909,Z5798,Z1909,Z1909⟩,(R (R Z2741 u54 54) u61 61),Z3883⟩,⟨⟨(R u7 Z716 7),Z5299,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z2074 100),(R Z5864 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2940 57),(R Z4291 u90 90)⟩,⟨⟨(R u93 Z1058 93),(R Z5404 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u100 Z2270 100),Z6610,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3353,Z4606⟩⟩,⟨⟨⟨Z141,(R (R Z5084 u84 84) u90 90),Z141,Z141⟩,⟨Z1746,Z5742,Z1746,Z1746⟩,⟨(R (R Z2506 u80 80) u128 128),Z7613,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3759⟩,⟨⟨Z460,(R Z5212 u91 91),Z460,Z460⟩,⟨Z1953,Z5815,Z1953,Z1953⟩,(R u126 Z2807 126),(R Z4154 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5319 u90 90) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2119 121),Z6010,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u121 Z2964 121) u125 125),(R Z4312 u90 90)⟩,⟨⟨(R u88 Z1118 88),(R Z5460 u91 91),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2325,(R Z6790 u80 80),Z2325,Z2325⟩,Z3430,Z4646⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z5148 u84 84),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u100 Z1796 100),(R Z5759 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2547 121),Z7837,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u76 Z526 76),(R Z5266 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u7 Z1996 7),Z5831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2852,Z4215⟩,⟨⟨Z875,(R Z5372 u90 90),Z875,Z875⟩,⟨Z2183,(R Z6234 u80 80),Z2183,Z2183⟩,(R u121 Z3058 121),(R Z4367 u91 91)⟩,⟨⟨(R u96 (R u88 Z1223 88) 96),(R Z5476 u91 91),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u126 Z2391 126),Z6947,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4687 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1250 57),(R Z5485 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2404,Z7009,Z2404,Z2404⟩,Z3572⟩,⟨⟨(R u78 Z293 78),(R Z5153 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1817,Z5768,Z1817,Z1817⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3809⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z5271,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R u71 Z2013 71),Z5836,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2859,Z4224⟩,⟨⟨Z897,(R Z5377 u90 90),Z897,Z897⟩,⟨Z2194,(R Z6298 u80 80),Z2194,Z2194⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4723 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5506 u91 91) u124 124),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2435,Z7275,Z2435,Z2435⟩,Z3668⟩,⟨⟨(R u71 Z329 71),(R (R Z5176 u84 84) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1879,Z5785,Z1879,Z1879⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R u78 Z687 78),Z5287,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u100 Z2057 100),(R Z5852 u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5393 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,Z3317,Z4579⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5070 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1712,Z5728,Z1712,Z1712⟩,⟨Z2459,Z7494,Z2459,Z2459⟩,Z3722⟩,⟨⟨(R u1 Z392 1),(R Z5197 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1921,Z5803,Z1921,Z1921⟩,Z2755,Z3955⟩,⟨⟨(R u71 Z742 71),(R Z5305 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2086 57),Z5870,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4299 u90 90)⟩,⟨⟨Z1072,(R Z5409 u90 90),Z1072,Z1072⟩,⟨(R u100 Z2279 100),Z6658,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3384,Z4618⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5093 u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u100 Z1753 100),Z5747,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2516 57),Z7626,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5218 u91 91),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1966,Z5820,Z1966,Z1966⟩,(R u126 Z2816 126),(R Z4165 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2128 121),Z6142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57),(R Z4339 u91 91)⟩,⟨⟨(R u7 Z1148 7),(R Z5465 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2342 u125 125),Z6856,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3470,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4699,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1305 30),(R Z5490 u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2408,Z7100,Z2408,Z2408⟩,Z3598⟩,⟨⟨(R u7 Z315 7),(R Z5158 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5772 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u116 Z2599 116),Z3827⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5275 u124 124),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u71 Z2021 71),Z5840,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2864,Z4237⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5381 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2204,(R Z6322 u80 80),Z2204,Z2204⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4555⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4731 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1572,Z5710,Z1572,Z1572⟩,⟨Z2440,(R Z7398 u80 80),Z2440,Z2440⟩,Z3674⟩,⟨⟨(R u71 Z333 71),(R (R Z5181 u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1894,Z5790,Z1894,Z1894⟩,(R u116 (R u100 Z2698 100) 116),Z3864⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5291,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z2064,Z5857,Z2064,Z2064⟩,(R u88 Z2908 88),(R Z4276 u90 90)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5397 u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,Z3324,Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1730,Z5734,Z1730,Z1730⟩,⟨(R (R Z2475 u46 46) u64 64),Z7498,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u65 Z421 65),(R Z5201 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1925,Z5808,Z1925,Z1925⟩,(R Z2767 u125 125),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),Z5309,(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2953 121),(R Z4304 u90 90)⟩,⟨⟨(R u30 Z1093 30),(R (R Z5413 u90 90) u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2295,Z6698,Z2295,Z2295⟩,Z3390,Z4630⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5140 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1763,(R Z5752 u124 124),Z1763,Z1763⟩,⟨(R u57 Z2524 57),(R Z7788 u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3782⟩,⟨⟨Z493,Z5258,Z493,Z493⟩,⟨Z1976,Z5824,Z1976,Z1976⟩,Z2826,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z5365 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,(R u57 Z3030 57),(R Z4354 u91 91)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),(R Z5469 u91 91),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u126 Z2377 126),Z6882,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R Z5496 u91 91),Z1358,Z1358⟩,⟨Z2423,(R Z7199 u80 80),Z2423,Z2423⟩,Z3620⟩,⟨⟨(R u71 Z320 71),(R (R Z5163 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u100 Z1857 100),(R Z5777 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2625,Z3831⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5279,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z2032,Z5844,Z2032,Z2032⟩,Z2869,Z4243⟩,⟨⟨Z919,(R Z5385 u90 90),Z919,Z919⟩,⟨Z2213,Z6350,Z2213,Z2213⟩,(R (R Z3233 u61 61) u64 64),Z4563⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5062 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z1675 1),Z5714,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2446,(R (R Z7457 u80 80) u95 95),Z2446,Z2446⟩,Z3707⟩,⟨⟨(R u7 Z341 7),(R Z5186 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1903,Z5795,Z1903,Z1903⟩,Z2731,Z3880⟩,⟨⟨(R u7 Z710 7),Z5295,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2070,Z5861,Z2070,Z2070⟩,(R u116 (R u88 Z2917 88) 116),(R Z4283 u90 90)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5401 u90 90) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6582 u95 95),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3339,Z4598⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u100 Z1739 100),Z5739,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7558,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3754⟩,⟨⟨Z436,(R (R Z5206 u90 90) u124 124),Z436,Z436⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5812 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2800 126),(R Z4146 u84 84)⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R (R Z5316 u90 90) u91 91),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨(R u121 Z2112 121),(R Z5994 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u88 Z1106 88),(R (R Z5417 u90 90) u124 124),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424,(R Z4642 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5145 u84 84),Z247,Z247⟩,⟨(R Z1788 u36 36),Z5756,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z7827,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R Z515 u12 12),Z5262,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u7 Z1990 7),Z5828,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2834,Z4209⟩,⟨⟨Z864,(R Z5369 u90 90),Z864,Z864⟩,⟨(R (R Z2161 u46 46) u58 58),Z6214,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3034 57),(R (R Z4363 u91 91) u124 124)⟩,⟨⟨(R u96 (R u88 Z1210 88) 96),(R Z5473 u91 91),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u126 Z2386 126),Z6931,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4715 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1490 93),(R Z5502 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2431,Z7220,Z2431,Z2431⟩,Z3645⟩,⟨⟨(R u71 Z325 71),(R (R Z5170 u84 84) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5781 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R Z2635 u52 52),Z3840⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5283 u124 124),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z2045,(R Z5848 u124 124),Z2045,Z2045⟩,Z2875,(R Z4248 u124 124)⟩,⟨⟨Z943,(R Z5389 u90 90),Z943,Z943⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,(R (R Z3258 u125 125) u128 128),Z4570⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5066 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1701 65),Z5719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R Z7471 u80 80),Z2451,Z2451⟩,Z3713⟩,⟨⟨(R u71 Z364 71),(R (R Z5190 u84 84) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1911,Z5799,Z1911,Z1911⟩,(R (R Z2743 u54 54) u61 61),Z3884⟩,⟨⟨(R u7 Z719 7),Z5300,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z2075 100),(R Z5866 u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2941 57),(R Z4294 u90 90)⟩,⟨⟨(R u93 Z1060 93),(R Z5405 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u76 Z2272 76),Z6614,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3355,Z4607⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5085 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u100 Z1749 100),Z5743,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z7614,Z2507,Z2507⟩,Z3760⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5213 u91 91),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1954,(R Z5816 u124 124),Z1954,Z1954⟩,(R u126 Z2809 126),(R Z4158 u84 84)⟩,⟨⟨(R u1 Z819 1),(R (R Z5320 u90 90) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u121 Z2121 121),Z6014,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4330 u91 91)⟩,⟨⟨Z1121,(R Z5461 u91 91),Z1121,Z1121⟩,⟨Z2330,(R Z6809 u95 95),Z2330,Z2330⟩,Z3443,Z4647⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5149 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u100 Z1797 100),Z5760,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2548 121),Z7847,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R Z545 u91 91),Z5267,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u7 Z1997 7),Z5832,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2853,Z4218⟩,⟨⟨Z877,(R Z5373 u90 90),Z877,Z877⟩,⟨Z2185,Z6238,Z2185,Z2185⟩,(R (R Z3069 u91 91) u124 124),Z4531⟩,⟨⟨(R u96 (R u88 Z1228 88) 96),(R Z5478 u91 91),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6951,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3564,Z4681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4688 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5486 u91 91) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2405,Z7010,Z2405,Z2405⟩,Z3574⟩,⟨⟨Z296,(R Z5154 u84 84),Z296,Z296⟩,⟨(R u100 Z1845 100),Z5769,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z5272,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u71 Z2016 71),(R Z5837 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2860,Z4227⟩,⟨⟨Z909,(R Z5378 u90 90),Z909,Z909⟩,⟨Z2196,(R Z6302 u80 80),Z2196,Z2196⟩,(R u126 Z3204 126),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4724 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5507 u91 91),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2437,Z7286,Z2437,Z2437⟩,Z3670⟩,⟨⟨(R u71 Z330 71),(R Z5177 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1885,(R Z5786 u124 124),Z1885,Z1885⟩,Z2665,Z3861⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5288,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z2058,Z5853,Z2058,Z2058⟩,(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z4272 u90 90)⟩,⟨⟨Z973,(R Z5394 u90 90),Z973,Z973⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,Z3319,(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5071 u84 84) u124 124),Z87,Z87⟩,⟨Z1717,Z5729,Z1717,Z1717⟩,⟨Z2461,Z7495,Z2461,Z2461⟩,Z3729⟩,⟨⟨(R u1 Z395 1),(R Z5198 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1922,Z5804,Z1922,Z1922⟩,Z2758,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z746 71),Z5306,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2089 57),(R Z5871 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2949 121),(R Z4300 u90 90)⟩,⟨⟨Z1076,(R (R Z5410 u90 90) u124 124),Z1076,Z1076⟩,⟨(R u76 Z2281 76),Z6674,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3385,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5096 u84 84) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u100 Z1754 100),(R Z5748 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2518 57),Z7627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5219 u91 91),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1971,(R Z5821 u124 124),Z1971,Z1971⟩,(R u126 Z2818 126),(R Z4167 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5326 u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2131,Z6150,Z2131,Z2131⟩,(R u57 Z3021 57),(R Z4342 u91 91)⟩,⟨⟨(R u7 Z1149 7),(R Z5466 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u125 125),Z6857,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3471,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4702 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5491 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2409,Z7104,Z2409,Z2409⟩,Z3603⟩,⟨⟨(R u7 Z317 7),(R Z5159 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5773,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 Z2602 116),Z3828⟩,⟨⟨Z599,Z5276,Z599,Z599⟩,⟨(R u71 Z2022 71),(R Z5841 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2865,Z4238⟩,⟨⟨(R Z915 u90 90),(R Z5382 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2207,(R Z6330 u80 80),Z2207,Z2207⟩,Z3211,Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4732 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5711,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2441,(R Z7416 u80 80),Z2441,Z2441⟩,Z3675⟩,⟨⟨(R u7 Z335 7),(R Z5182 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1899,Z5791,Z1899,Z1899⟩,(R u116 (R u100 Z2704 100) 116),Z3866⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5292,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u100 Z2067 100),(R Z5858 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u116 (R u88 Z2911 88) 116),(R Z4278 u90 90)⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5398 u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2245,Z6446,Z2245,Z2245⟩,Z3327,Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1732,Z5735,Z1732,Z1732⟩,⟨(R (R Z2477 u46 46) u64 64),Z7539,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u65 Z424 65),(R Z5203 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1931,(R Z5809 u124 124),Z1931,Z1931⟩,(R Z2769 u125 125),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5310 u124 124),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u57 Z2099 57),(R Z5970 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2955 121),(R (R Z4305 u90 90) u124 124)⟩,⟨⟨(R (R Z1099 u24 24) u54 54),(R Z5414 u90 90),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5141 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1765,Z5753,Z1765,Z1765⟩,⟨(R u57 Z2525 57),(R Z7790 u95 95),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3783⟩,⟨⟨Z509,Z5259,Z509,Z509⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,Z2827,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5366 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,(R u57 Z3031 57),(R Z4355 u91 91)⟩,⟨⟨(R u71 Z1167 71),(R Z5470 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2380 126),Z6919,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3509,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1363 u28 28),(R (R Z5497 u91 91) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2428,Z7202,Z2428,Z2428⟩,Z3632⟩,⟨⟨(R u71 Z321 71),(R Z5164 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5778,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2629,Z3833⟩,⟨⟨(R u78 Z629 78),Z5280,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z2033,(R Z5845 u124 124),Z2033,Z2033⟩,Z2872,(R Z4245 u124 124)⟩,⟨⟨Z922,(R Z5386 u90 90),Z922,Z922⟩,⟨Z2216,(R Z6366 u95 95),Z2216,Z2216⟩,(R (R Z3234 u61 61) u64 64),Z4564⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5063 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1692 65),(R Z5715 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2448,(R (R Z7458 u80 80) u95 95),Z2448,Z2448⟩,Z3708⟩,⟨⟨(R u7 Z343 7),(R Z5187 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1905,Z5796,Z1905,Z1905⟩,Z2738,Z3881⟩,⟨⟨(R u7 Z713 7),(R Z5296 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2071,(R Z5862 u124 124),Z2071,Z2071⟩,(R u116 (R u88 Z2923 88) 116),(R Z4286 u90 90)⟩,⟨⟨(R u93 Z1054 93),(R Z5402 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6586 u95 95),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3341,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u100 Z1740 100),Z5740,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7561,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3756⟩,⟨⟨Z440,(R Z5207 u90 90),Z440,Z440⟩,⟨(R (R Z1949 u46 46) u54 54),Z5813,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2803 126),(R Z4147 u84 84)⟩,⟨⟨Z811,(R (R Z5317 u90 90) u91 91),Z811,Z811⟩,⟨(R u121 Z2115 121),Z5998,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121),(R Z4310 u90 90)⟩,⟨⟨Z1108,(R Z5454 u91 91),Z1108,Z1108⟩,⟨(R Z2321 u61 61),Z6771,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5146 u84 84) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1790 u36 36),Z5757,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z7833,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨Z519,Z5264,Z519,Z519⟩,⟨(R u7 Z1993 7),Z5829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2836,Z4211⟩,⟨⟨Z866,(R Z5370 u90 90),Z866,Z866⟩,⟨(R (R Z2162 u46 46) u58 58),Z6218,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3055 121),(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u96 (R u88 Z1217 88) 96),(R Z5474 u91 91),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u126 Z2388 126),(R Z6933 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4716 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5503 u91 91),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2432,Z7222,Z2432,Z2432⟩,Z3647⟩,⟨⟨(R u71 Z326 71),(R Z5172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5782,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2637 u52 52),Z3854⟩,⟨⟨(R u93 Z641 93),Z5284,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z2046,Z5849,Z2046,Z2046⟩,Z2876,Z4249⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5390 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2234,Z6386,Z2234,Z2234⟩,(R (R (R Z3259 u95 95) u125 125) u128 128),Z4571⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5067 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1703 65),Z5720,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2452,(R Z7475 u80 80),Z2452,Z2452⟩,Z3716⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5191 u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1914,(R Z5800 u124 124),Z1914,Z1914⟩,(R (R Z2744 u54 54) u61 61),Z3885⟩,⟨⟨(R u7 Z722 7),(R Z5301 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2076,Z5867,Z2076,Z2076⟩,(R u57 Z2945 57),(R Z4295 u90 90)⟩,⟨⟨Z1062,(R (R Z5406 u90 90) u124 124),Z1062,Z1062⟩,⟨(R u100 Z2273 100),Z6634,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3373,Z4610⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u100 Z1750 100),Z5744,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),Z7615,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3761⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5214 u91 91),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,(R u126 Z2812 126),(R Z4159 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5321 u90 90) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 Z2123 121),Z6018,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4334 u91 91)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5462 u91 91) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2332,Z6811,Z2332,Z2332⟩,Z3445,Z4648⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5150 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u100 Z1799 100),Z5765,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2550 121),Z3805⟩,⟨⟨(R u76 Z574 76),Z5268,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u71 Z2007 71),(R Z5833 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2854,Z4221⟩,⟨⟨Z878,(R Z5374 u90 90),Z878,Z878⟩,⟨Z2187,Z6246,Z2187,Z2187⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4535⟩,⟨⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5479 u91 91) u124 124),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6953,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3568,Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5488 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2406,Z7031,Z2406,Z2406⟩,Z3575⟩,⟨⟨(R u7 Z304 7),(R (R Z5155 u84 84) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5770,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R Z2585 u54 54) u58 58),Z3824⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z5273,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u71 Z2018 71),Z5838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2862,Z4231⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5379 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2198,(R (R Z6314 u80 80) u95 95),Z2198,Z2198⟩,(R u126 Z3205 126),Z4553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4727,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R Z5508 u91 91) u124 124),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32)⟩,⟨Z2438,Z7287,Z2438,Z2438⟩,Z3671⟩,⟨⟨(R u71 Z331 71),(R Z5179 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1888,Z5787,Z1888,Z1888⟩,(R u116 Z2693 116),Z3862⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5289,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u100 Z2061 100),Z5854,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z4274 u90 90)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5395 u90 90) u124 124),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,Z3321,(R Z4583 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5072 u84 84),Z88,Z88⟩,⟨Z1720,(R Z5730 u124 124),Z1720,Z1720⟩,⟨Z2463,Z7496,Z2463,Z2463⟩,Z3732⟩,⟨⟨(R u1 Z398 1),(R Z5199 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1923,(R Z5805 u124 124),Z1923,Z1923⟩,Z2761,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z749 71),Z5307,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2091 57),(R Z5872 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2951 121),(R Z4302 u90 90)⟩,⟨⟨(R u30 Z1081 30),(R Z5411 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6678,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3386,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5099 u84 84) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1755,Z5749,Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z7629,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3778⟩,⟨⟨(R u76 Z481 76),(R (R Z5220 u91 91) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1974,Z5822,Z1974,Z1974⟩,Z2821,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5363 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,(R u57 Z3022 57),(R Z4346 u91 91)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R Z5467 u91 91),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2345 u125 125),Z6866,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3472,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4703 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1352,(R (R Z5492 u91 91) u124 124),Z1352,Z1352⟩,⟨Z2411,Z7155,Z2411,Z2411⟩,Z3610⟩,⟨⟨(R u71 Z318 71),(R Z5161 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u100 Z1855 100),Z5775,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2611,Z3829⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5277,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u71 Z2023 71),Z5842,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2866,Z4239⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5383 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2210,(R Z6334 u80 80),Z2210,Z2210⟩,Z3231,Z4558⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5057 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,(R Z7420 u80 80),Z2443,Z2443⟩,Z3677⟩,⟨⟨(R u7 Z336 7),(R Z5183 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,(R (R u116 (R Z2714 u84 84) 116) u124 124),Z3868⟩,⟨⟨Z705,Z5293,Z705,Z705⟩,⟨(R u100 Z2068 100),Z5859,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u88 Z2914 88),(R Z4281 u90 90)⟩,⟨⟨Z1023,(R Z5399 u90 90),Z1023,Z1023⟩,⟨Z2248,(R Z6570 u95 95),Z2248,Z2248⟩,Z3335,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5079 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1734 u36 36),(R Z5736 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2485,Z7540,Z2485,Z2485⟩,Z3738⟩,⟨⟨(R u65 Z427 65),(R Z5204 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1937,Z5810,Z1937,Z1937⟩,(R Z2770 u125 125),(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u32 32),Z5311,(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z781 u12 12) u14 14) u32 32)⟩,⟨(R u57 Z2100 57),Z5974,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2956 121),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u88 Z1103 88),(R (R Z5415 u90 90) u124 124),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6757,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3415,Z4635⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5142 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1779,Z5754,Z1779,Z1779⟩,⟨(R u121 Z2535 121),(R Z7791 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨Z512,Z5260,Z512,Z512⟩,⟨(R u7 Z1984 7),(R Z5826 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2830,(R Z4186 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5367 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6202,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3032 57),(R Z4358 u91 91)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5471 u91 91) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2382 126),Z6920,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3510,(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4711,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),(R Z5498 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z7210,Z2429,Z2429⟩,Z3642⟩,⟨⟨(R u71 Z322 71),(R Z5167 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5779,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2632,Z3835⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z5281,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z2038,Z5846,Z2038,Z2038⟩,Z2873,(R Z4246 u124 124)⟩,⟨⟨Z926,(R Z5387 u90 90),Z926,Z926⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,(R (R Z3235 u61 61) u64 64),Z4566⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5064 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z1694 65),Z5716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,(R Z7464 u80 80),Z2449,Z2449⟩,Z3710⟩,⟨⟨(R u71 Z361 71),(R (R Z5188 u84 84) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1908,Z5797,Z1908,Z1908⟩,(R (R Z2740 u54 54) u61 61),Z3882⟩,⟨⟨(R u7 Z714 7),Z5297,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z2073 100),Z5863,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2939 57),(R Z4290 u90 90)⟩,⟨⟨Z1056,(R Z5403 u90 90),Z1056,Z1056⟩,⟨Z2269,(R Z6590 u95 95),Z2269,Z2269⟩,Z3351,Z4603⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5083 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u100 Z1741 100),(R Z5741 u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7609,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3758⟩,⟨⟨Z450,(R Z5211 u91 91),Z450,Z450⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5814 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z2806 126),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5318 u90 90) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2963 121),(R Z4311 u90 90)⟩,⟨⟨(R u88 Z1114 88),(R Z5457 u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2323,(R Z6785 u80 80),Z2323,Z2323⟩,Z3427,(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z270,(R Z5147 u84 84),Z270,Z270⟩,⟨(R u100 Z1793 100),Z5758,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2544 121),Z7834,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3792⟩,⟨⟨(R u76 Z523 76),Z5265,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u7 Z1995 7),(R Z5830 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848,Z4213⟩,⟨⟨Z873,(R (R Z5371 u90 90) u124 124),Z873,Z873⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,(R u121 Z3056 121),(R Z4366 u91 91)⟩,⟨⟨(R u96 (R u88 Z1222 88) 96),(R Z5475 u91 91),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6938 u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3528,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5504 u91 91) u124 124),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2433,Z7223,Z2433,Z2433⟩,Z3651⟩,⟨⟨(R u71 Z327 71),(R Z5174 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u100 Z1866 100),Z5783,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2638 u52 52),Z3858⟩,⟨⟨(R u93 Z644 93),Z5285,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z2050,(R Z5850 u124 124),Z2050,Z2050⟩,Z2878,Z4251⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5391 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2236,Z6390,Z2236,Z2236⟩,(R (R (R Z3260 u95 95) u125 125) u128 128),Z4575⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5068 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z1704 65),(R Z5723 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2453,(R Z7476 u80 80),Z2453,Z2453⟩,Z3718⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z5192 u84 84) u124 124),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1919,Z5801,Z1919,Z1919⟩,(R Z2745 u61 61),(R Z3911 u90 90)⟩,⟨⟨(R u7 Z723 7),Z5302,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2080,(R Z5868 u124 124),Z2080,Z2080⟩,(R u57 Z2946 57),(R Z4297 u90 90)⟩,⟨⟨(R u93 Z1064 93),(R Z5407 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u76 Z2275 76),Z6638,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3375,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z5087 u84 84) u90 90),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u100 Z1751 100),(R Z5745 u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2512 57),Z7623,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R u76 Z470 76),(R Z5215 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1960,Z5818,Z1960,Z1960⟩,(R u126 Z2813 126),(R Z4162 u84 84)⟩,⟨⟨(R u1 Z827 1),(R (R Z5323 u90 90) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2125 121),Z6086,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3018,(R Z4335 u91 91)⟩,⟨⟨(R u7 Z1143 7),(R Z5463 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,Z3446,Z4650⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5151 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1805,(R Z5766 u124 124),Z1805,Z1805⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z5269,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u71 Z2010 71),Z5834,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2855,Z4222⟩,⟨⟨Z879,(R Z5375 u90 90),Z879,Z879⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4537⟩,⟨⟨Z1235,(R Z5480 u91 91),Z1235,Z1235⟩,⟨Z2401,Z6956,Z2401,Z2401⟩,Z3569,Z4683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26441 ok26441)
