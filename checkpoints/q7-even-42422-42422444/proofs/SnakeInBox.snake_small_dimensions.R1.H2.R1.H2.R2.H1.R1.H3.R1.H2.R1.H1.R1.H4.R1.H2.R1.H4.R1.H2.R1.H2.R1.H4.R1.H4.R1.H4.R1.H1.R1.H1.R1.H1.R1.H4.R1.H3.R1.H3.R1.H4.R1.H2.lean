import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s37093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 253979) (lf 918817894384107544) (lf 253979) (lf 253979)) (node (lf 8486466157489772093574) (lf 1053968769125007462) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 7674638245168773726220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 684626317392527492) (lf 11543707659) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 109959216431144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 8412697194487219961932) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1044923084546768918) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 981894678989979720) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 109962706485320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 8634103167064992415834) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 1044949473497317408) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 126452293746699) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325087) (lf 954863184077553718) (lf 12819325087) (lf 12819325087)) (node (lf 1040415) (lf 828759097586614280) (lf 1040415) (lf 1040415)) (node (lf 3260747) (lf 1071984266475061296) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597573) (lf 83572212170776) (lf 1597573) (lf 1597573)) (node (lf 1319071) (lf 963853891597418520) (lf 1319071) (lf 1319071)) (node (lf 119311039013063) (lf 918844283200045128) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545428901930) (lf 8781541968785162420236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887797105876965343236) (lf 100063611633675) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129204227498147) (lf 981902372551442472) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 112158642667596) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 127555698081814) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 112159515197516) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 981902378054402134) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1053967664647323748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162407) (lf 972867685371641892) (lf 3162407) (lf 3162407))) (node (node (lf 119309428007063) (lf 954846689523728408) (lf 119309428007063) (lf 119309428007063)) (node (lf 104465954111648) (lf 1053942376819408950) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913024067) (lf 891787497708224520) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 972891881070067792) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 83572212826136) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 100067101294632) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 1044926382947483668) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 117660227125255) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 126451354222632) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791167120) (lf 1026937271326900308) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260675) (lf 7969786158045244817434) (lf 3260675) (lf 3260675))) (node (node (lf 10268876947) (lf 1053959967663112203) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 1053968768185483366) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 7305541231908302716936) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309873) (lf 1044939578295173158) (lf 3309873) (lf 3309873))) (node (node (lf 7969822190145161560200) (lf 1026915283241828376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 1026932877709574220) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 5682263784414951669772) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506533) (lf 972891874627551300) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 9060679720) (lf 581639) (lf 581639)) (node (lf 125355869642884) (lf 109963645616168) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 109959619412040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 936830091722784788) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433759) (lf 12483354736) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 112162669690956) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 101165807730720) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879251) (lf 119854821228555) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 7822320307239519846454) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 7674521149379438624776) (lf 1794139) (lf 1794139)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205))) (node (node (lf 10805797013) (lf 102264782848024) (lf 10805797013) (lf 10805797013)) (node (lf 98531217785703672605851654) (lf 1035945574522470486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 7969669056758351577100) (lf 128108608643271) (lf 128108608643271)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964805) (lf 128655343616106) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 101164465553420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900803498022609030) (lf 11543863422) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663433) (lf 1026932871938015272) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 981896877006602316) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 6494019608349008805910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456905) (lf 109960223457352) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 981896880496263244) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 8634112174264247173210) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408153) (lf 1071984265401319456) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 128650914381835) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309471) (lf 963870383869182006) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288354633530064926) (lf 1044931879700398088) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3440973) (lf 108863999754308) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 102264783036440) (lf 1204363) (lf 1204363)) (node (lf 1319057) (lf 8634103130781108699160) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 8486457146985404858440) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962027) (lf 828744804740546580) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940485) (lf 100064014286859) (lf 9731940485) (lf 9731940485)) (node (lf 129205167055019) (lf 117655261069352) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843418185) (lf 8634040113371674230868) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161176) (lf 891795194289618966) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 1053958868151468039) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 117659287879766) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401685) (lf 1053968764158951526) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 1035911484024356888) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 954873084648259656) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 127552476184584) (lf 15504023779) (lf 15504023779)) (node (lf 3162463) (lf 1071975470918910040) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630814725) (lf 100064618266664) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 116559775957032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 981894678385999944) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574767) (lf 7010555462912068419604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 119859250782298) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 128650914381864) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1035944470984310868) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 1044925284241145888) (lf 3350935) (lf 3350935))) (node (node (lf 14295441557) (lf 1026940571136852058) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 128654404206698) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 6051198663690790535176) (lf 8120901657) (lf 8120901657)) (node (lf 3522869) (lf 7969885243834116915238) (lf 3522869) (lf 3522869))) (node (node (lf 1270064574955216906) (lf 94568201568280) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 55531042086981) (lf 112162669264972) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 6272559594774731063308) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424615) (lf 7969930297422576746566) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 12483657739) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 125356808634408) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8412670172889455689804) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 7969885233938512265236) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 12483354744) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 125356809224292) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1026938371241181270) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 127555698163744) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 119855223881739) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155389082) (lf 8633977046484216512566) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162439) (lf 7305766433879904206896) (lf 3162439) (lf 3162439))) (node (node (lf 87971266199692) (lf 7822320290746845429784) (lf 87971266199692) (lf 87971266199692)) (node (lf 113812943986883) (lf 117660227453014) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 7305631306099873546252) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 954846691940007960) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 12483281008) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 972878683977744396) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 352267) (lf 900819985864507403) (lf 352267) (lf 352267)) (node (lf 1333091880732508168) (lf 112158642372648) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731143) (lf 1026932873280389196) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7305703369191469744150) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 954875276826345479) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 963886880033259604) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 1053962167089184858) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 1044926384021225508) (lf 3277083) (lf 3277083))) (node (node (lf 84122774184073) (lf 8053981195) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 981884781841825846) (lf 1564857) (lf 1564857)) (node (lf 5973352481) (lf 972878683709308936) (lf 5973352481) (lf 5973352481)) (node (lf 3211601) (lf 15570763844) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 963853888912556043) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 8634112137980363456536) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 954873080621727816) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857656139946) (lf 7305631310497920057364) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112711552868493) (lf 112162668904455) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1053962166686400552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965201) (lf 8412697198885266473044) (lf 7583965201) (lf 7583965201)) (node (lf 8523735103) (lf 7969885235038023893014) (lf 8523735103) (lf 8523735103))) (node (node (lf 7748434236364146507923) (lf 116557293224020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 1053962171115716698) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 126452293894246) (lf 8120901719) (lf 8120901719)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 119307817394313) (lf 83571339755544) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 1035937877941076040) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 7674755336560062316552) (lf 15772475619) (lf 15772475619)) (node (lf 3440993) (lf 7969885257028256448574) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 109960223064104) (lf 10000375941) (lf 10000375941)) (node (lf 6778298403) (lf 126455380754472) (lf 6778298403) (lf 6778298403)) (node (lf 120410416439491) (lf 1026930674659786824) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438291535) (lf 101165002424340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 125356808634379) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8456699944) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 116556689178708) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 6494019613846566944800) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 1053962166686400519) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 918836590779400246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441666201) (lf 666607516205088776) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162431) (lf 1071984265803972646) (lf 3162431) (lf 3162431))) (node (node (lf 14698143899) (lf 900822190256619544) (lf 14698143899) (lf 14698143899)) (node (lf 97926090784102505085681668) (lf 1026937275756085332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369781412) (lf 666609715228344332) (lf 15369781412) (lf 15369781412)) (node (lf 3441003) (lf 8781623065464292442182) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926016521) (lf 119858310889479) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 12483231784) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920055308) (lf 954875279242330188) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 8781587009179482718228) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 12483354750) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 12483657848) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 1035945570495938646) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 936836688792551456) (lf 3260687) (lf 3260687))) (node (node (lf 7896026202252887867526) (lf 125351842578443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216672815) (lf 7822338321638029361206) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410617757850) (lf 7969732104954111623176) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293511) (lf 936845484885573680) (lf 3293511) (lf 3293511))) (node (node (lf 10738630796) (lf 900803495874592792) (lf 10738630796) (lf 10738630796)) (node (lf 127007486189767) (lf 119859250593882) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 7674593209172499939340) (lf 131407143526599) (lf 131407143526599)) (lf 3473779)))) (node (node (node (node (lf 1106053) (lf 109960223064075) (lf 1106053) (lf 1106053)) (node (lf 2214846489) (lf 8486466127796380549144) (lf 2214846489) (lf 2214846489)) (node (lf 48933703852041) (lf 8043699260418551283784) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 972854491232108556) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 981884783385329718) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 1053958868151468072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040730831) (lf 1035940072937799756) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 101165136642070) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1053954470104891403) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 1053958872580833364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116066455) (lf 119855224062042) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211553) (lf 101166076166180) (lf 3211553) (lf 3211553))) (node (node (lf 101715631349911) (lf 9329164408) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416589985) (lf 8634112154473037873206) (lf 12416589985) (lf 12416589985)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 127556637884486) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 83571944325144) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 1053925884144992280) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874296258696) (lf 8634040106774604464200) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 116560715481095) (lf 13758734477) (lf 13758734477)) (node (lf 97318390292621) (lf 125351842578472) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199944) (lf 981901275053113428) (lf 114912791199944) (lf 114912791199944)) (node (lf 3195139) (lf 8781587010278994346006) (lf 3195139) (lf 3195139))) (node (node (lf 1677893637) (lf 981902375571374166) (lf 1677893637) (lf 1677893637)) (node (lf 105015777091735) (lf 1035953270164340836) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 8456700016) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867))) (node (node (lf 7969714099905612644488) (lf 918828892184739864) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1017928978064261315) (lf 109963646058568) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15772442787) (lf 1044953869933281288) (lf 15772442787) (lf 15772442787)) (node (lf 3375461) (lf 972886377069330500) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 11543756840) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1035937873914544200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 127555698065428) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 128655343566855) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 981884785868357686) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8634058128869695373398) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 119855828041818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 102266796113974) (lf 12416639129) (lf 12416639129)) (node (lf 119311374647448) (lf 5903633718300100444168) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309887) (lf 7674755355251759988778) (lf 3309887) (lf 3309887))) (node (node (lf 120407194820755) (lf 981886983549435928) (lf 120407194820755) (lf 120407194820755)) (node (lf 47834058006599) (lf 116560715776084) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012121219142) (lf 7969660049559096819724) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260783) (lf 1044953874765119568) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760605864921497911300) (lf 125355869110283) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 963880277192015912) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 8486466156383682871372) (lf 114362968260748) (lf 114362968260748)) (node (lf 679987) (lf 720658408315027478) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 62125695639569) (lf 963880282963492936) (lf 62125695639569) (lf 62125695639569)) (node (lf 118761551708308) (lf 117655798153302) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195157) (lf 7674737335355692335136) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 1053968765970890854) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070564040734) (lf 918834387998048310) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 745503) (lf 7305658325498614562824) (lf 745503) (lf 745503)) (node (lf 3490121) (lf 7969903263730184568880) (lf 3490121) (lf 3490121))) (node (node (lf 4228128799) (lf 7896125281440327368728) (lf 4228128799) (lf 4228128799)) (node (lf 127008023109831) (lf 1053967669613379684) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 8781415867995595816972) (lf 135805726941351) (lf 135805726941351)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 918817894920978456) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 126456320360550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 7969786150348663422988) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379382255801213173892) (lf 11543756807) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 109959619084328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8486484170782192386124) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1044925283570057238) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 109962706534472) (lf 11879702701) (lf 11879702701)) (node (lf 5973401671) (lf 1026940569324912730) (lf 5973401671) (lf 5973401671)) (node (lf 3277079) (lf 8781587015776552484896) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 126453166358630) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 954863184614424630) (lf 12819292335) (lf 12819292335)) (node (lf 6107619407) (lf 792708305771692040) (lf 6107619407) (lf 6107619407)) (node (lf 3342667) (lf 936853188446388286) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204359) (lf 819738698689216519) (lf 1204359) (lf 1204359)) (node (lf 10805829785) (lf 981868289167409176) (lf 10805829785) (lf 10805829785)) (node (lf 128107132035271) (lf 918844283602698312) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630361895557480490) (lf 7969930265536739541004) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887797105876965343236) (lf 100064887242806) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167038635) (lf 1026938369496236072) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465225) (lf 112158642733132) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 1071957876451164182) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1026938374328189014) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270018969750) (lf 1053967665586847844) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211559) (lf 1044949473765752868) (lf 3211559) (lf 3211559))) (node (node (lf 88520954912905) (lf 963853888912687128) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 100064014762038) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 909801896486141960) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 127557308973136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 83571339624455) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 12483657768) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8634058121173113978952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 6494019607249497178132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 117660227526742) (lf 385055) (lf 385055)) (node (lf 96768634470540) (lf 126451891093544) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912656949392) (lf 1026937271729553492) (lf 114912656949392) (lf 114912656949392)) (node (lf 3285391) (lf 127555698114586) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235091) (lf 117656804851798) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841239) (lf 126455380901990) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 7453115184498247565320) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391797) (lf 891803990382641190) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 1053936881006100504) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1035940076964331596) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 5903624713299868942348) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 127557308121156) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 8456044551) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 112162668904488) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 109959619477576) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 972858889278619668) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 12483166219) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 116560716202068) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 8634103164865969160278) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 891813892027105312) (lf 3244301) (lf 3244301))) (node (node (lf 100615985504407) (lf 119856096542810) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816351084699) (lf 7896107283534492270646) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107586635) (lf 7969669054559328321544) (lf 6107586635) (lf 6107586635)) (node (lf 3227973) (lf 972878686393663536) (lf 3227973) (lf 3227973))) (node (node (lf 10805797005) (lf 102264782913560) (lf 10805797005) (lf 10805797005)) (node (lf 98531217821732469624815622) (lf 1053959973031985238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643239) (lf 8781325796003048243212) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 8486457120597125791768) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 128655343681642) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 891813890684928012) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1138699) (lf 102266796335158) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 1053954470104891432) (lf 26940786647049) (lf 26940786647049)) (node (lf 647243) (lf 981896877409255500) (lf 647243) (lf 647243)) (node (lf 2023543) (lf 8781415873493153955862) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 109959619084295) (lf 14026940553) (lf 14026940553)) (node (lf 450611) (lf 1026932876770050124) (lf 450611) (lf 450611)) (node (lf 5839052823) (lf 1035947768579670106) (lf 5839052823) (lf 5839052823)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 128652189565034) (lf 48930482233353) (lf 48930482233353)) (node (lf 860289795624386718) (lf 963870384271835190) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 729169) (lf 101164197117960) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 111063023042628) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 900803497418096664) (lf 1335435) (lf 1335435)) (node (lf 10805780625) (lf 1026904285441196056) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147913) (lf 8634031099575349706824) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411765419) (lf 7969669061156398088212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112709673787525) (lf 109963645616135) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167022243) (lf 117655797940264) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 963886876006727764) (lf 7583965261) (lf 7583965261)) (node (lf 25233924214) (lf 936831191234412566) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 1053958868151468043) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 117659287928918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1053968764695822438) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247))) (node (node (lf 119307280490633) (lf 1053925882802274328) (lf 119307280490633) (lf 119307280490633)) (node (lf 5570617411) (lf 963880283903017032) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 7674737322161552801800) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 130857454469230) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 100059182333963) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 117659287601192) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8634103157169387765832) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 7305703368091958116372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 119859250413579) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 128651317035048) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1053958868554301524) (lf 5704933443) (lf 5704933443)) (node (lf 3482023) (lf 828753601639006240) (lf 3482023) (lf 3482023))) (node (node (lf 117108257235077) (lf 1035947770123173978) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 11543756912) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 6124985639985762959368) (lf 66526426767385) (lf 66526426767385)) (node (lf 3359031) (lf 1044949473899970598) (lf 3359031) (lf 3359031))) (node (node (lf 10404368998033136959498) (lf 819738702581776408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412128261) (lf 112162669314124) (lf 46734412128261) (lf 46734412128261)) (node (lf 15571132642) (lf 6493920523659648335884) (lf 15571132642) (lf 15571132642)) (node (lf 3457383) (lf 1044949476047454278) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 12483657867) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 126456320278568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713584) (lf 8781541973183208931348) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 12483231755) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 126456320852070) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8634112172065223917654) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 1071957877122252832) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 119856096591962) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 900819988549009462) (lf 102816283967642) (lf 102816283967642)) (node (lf 14698561738) (lf 7674566185375712411656) (lf 14698561738) (lf 14698561738)) (node (lf 3211591) (lf 7674701315354766327856) (lf 3211591) (lf 3211591))) (node (node (lf 10738679956) (lf 7896107267041817853976) (lf 10738679956) (lf 10738679956)) (node (lf 118210990497987) (lf 1026940574290968666) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288199) (lf 7969714092754625363980) (lf 135805324288199) (lf 135805324288199)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 83571943604235) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 954846692342661144) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 12483281016) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 127555697999884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 614411) (lf 918834384642424839) (lf 614411) (lf 614411)) (node (lf 1333091880732491784) (lf 963886874261880872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 909391) (lf 1026932873683042380) (lf 909391) (lf 909391)) (node (lf 8121147447) (lf 7674638250666331865110) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638256168252833928) (lf 954875276826345483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 981901278542774356) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1053962167626055770) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 101715094462613) (lf 9329115248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819243169) (lf 981884782378696758) (lf 12819243169) (lf 12819243169)) (node (lf 193519952724000) (lf 127555697967112) (lf 193519952724000) (lf 193519952724000)) (node (lf 3342673) (lf 130854232637508) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 981868290710913048) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1035911484695953432) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906121) (lf 8043744296414825070664) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857655943338) (lf 7674566191972782178324) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11610988677) (lf 112162669387852) (lf 11610988677) (lf 11610988677)) (node (lf 8633913990596238000266) (lf 119854284357672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901283135817486237712) (lf 8486484175180238897236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884563640382) (lf 8781541974282720559126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 116556688949255) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 119858311069786) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 128650914431082) (lf 5973401625) (lf 5973401625)) (node (lf 3195179) (lf 101166210383910) (lf 3195179) (lf 3195179))) (node (node (lf 119309428072601) (lf 819749700382408728) (lf 119309428072601) (lf 119309428072601)) (node (lf 15235342531) (lf 1053952276450590792) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 7969930263337716285448) (lf 15504007363) (lf 15504007363)) (node (lf 3473761) (lf 1044953873557159998) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074117765) (lf 112155286634503) (lf 11074117765) (lf 11074117765)) (node (lf 2751766533) (lf 128654404042792) (lf 2751766533) (lf 2751766533)) (node (lf 129206509461699) (lf 8634112164368642523208) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361578709332299202606) (lf 891813891221798932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695889) (lf 126456320278535) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 102266796605494) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 116556689244244) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 7305676353091263610912) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 1053962168632688730) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 954865387798429750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307448473) (lf 7305577260705321746440) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211583) (lf 7010555475006696325162) (lf 3211583) (lf 3211583))) (node (node (lf 12550627475) (lf 918836588766134296) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1035944475010842708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15571132580) (lf 7305577262904345001996) (lf 15571132580) (lf 15571132580)) (node (lf 3457387) (lf 1071984267951456326) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134926082057) (lf 119858311258202) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 12483280936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 954875279644983372) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1044953870738587668) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 12483280907) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 12483657854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522401300) (lf 1053959968065929302) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 972865486348386336) (lf 3293455) (lf 3293455))) (node (node (lf 7896026205551489900678) (lf 125352782102535) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 69823216672799) (lf 8043699250522946633782) (lf 69823216672799) (lf 69823216672799)) (node (lf 120410617757850) (lf 1044925282630533128) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342663) (lf 972874282441408560) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 900803496411463704) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 119859250659418) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 7969741114352389636108) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 112159246352395) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 8634040080386325397528) (lf 2214797329) (lf 2214797329)) (node (lf 12101460473106039095364) (lf 8486421118188385828936) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076604459) (lf 1071933684510654476) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1026920777309929483) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 116555749425192) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1053954470507790412) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 112157702848523) (lf 1812127763) (lf 1812127763)) (node (lf 417813) (lf 116559776186452) (lf 417813) (lf 417813)) (node (lf 1108004270019068102) (lf 119855224127578) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321))) (node (node (lf 119307817394327) (lf 94568200863768) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515697) (lf 1035927977907241014) (lf 1515697) (lf 1515697)) (node (lf 6778806339) (lf 7674701293364533772296) (lf 6778806339) (lf 6778806339)) (node (lf 3473749) (lf 1071965575314260038) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 83572212760600) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 83570937692184) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769480) (lf 963880278936961096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856929895) (lf 6493992585651732906004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 116560715898964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 125352379449384) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 981901275455766612) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3219847) (lf 1044953870872805398) (lf 3219847) (lf 3219847))) (node (node (lf 5704458261) (lf 1035945568885194759) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 125355869208676) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 5460866824533992112136) (lf 8120901717) (lf 8120901717)) (node (lf 3178801) (lf 972878685722574886) (lf 3178801) (lf 3178801))) (node (node (lf 7969822190145161576596) (lf 954857689203769368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734143692867) (lf 954875283671515212) (lf 46734143692867) (lf 46734143692867)) (node (lf 8634112179769926238370) (lf 8781623031379431981064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391845) (lf 127556636950596) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 117656804573224) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 981884780365135912) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634004080183119200394) (lf 1053952271484534856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 1071957876316946452) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302663) (lf 128655343804522) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1026920782142144566) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 981902374027870294) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 119856096477274) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416630936) (lf 102266796179510) (lf 12416630936) (lf 12416630936)) (node (lf 977398781112287384) (lf 828744803935240200) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3350935) (lf 8781623050071129653290) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 1026922979823222808) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630151028807) (lf 116560715825236) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 1044916486805815308) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 8781623070961850581072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014209030) (lf 128654404280426) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 819750800901554310) (lf 1026930672914726952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758972044) (lf 8634040108973627719756) (lf 13758972044) (lf 13758972044)) (node (lf 1666396739890462770) (lf 7305631311597431685142) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 963880277192015879) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842846736) (lf 981894681473007688) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 118761551708308) (lf 117656200806486) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 7969885240535582031904) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 126452897874022) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070564040734) (lf 7896161326730020814902) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1040471) (lf 7674593206973476683784) (lf 1040471) (lf 1040471)) (node (lf 3162443) (lf 7969930285327948841008) (lf 3162443) (lf 3162443))) (node (node (lf 270367) (lf 8043699234030272217112) (lf 270367) (lf 270367)) (node (lf 7896134315035445444742) (lf 125356808732772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 253975) (lf 918817895323631640) (lf 253975) (lf 253975)) (node (lf 1646665) (lf 126456320426086) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1044931879968833548) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900799099506311300) (lf 11543830654) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663461) (lf 954875276826345512) (lf 26940786663461) (lf 26940786663461)) (node (lf 663631) (lf 8634058123372137234508) (lf 663631) (lf 663631)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 109960223391816) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 954875282731991116) (lf 11879686289) (lf 11879686289)) (node (lf 5973401623) (lf 1026940569861783642) (lf 5973401623) (lf 5973401623)) (node (lf 3293463) (lf 1044953871543894048) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 128650377510919) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 954863185017077814) (lf 12819292319) (lf 12819292319)) (node (lf 8523571287) (lf 7674638242969750470664) (lf 8523571287) (lf 8523571287)) (node (lf 3375437) (lf 127556101013566) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 819738698689216523) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 981868289704280088) (lf 10805780625) (lf 10805780625)) (node (lf 114912455614601) (lf 7896161336625625464904) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355938164155175485482) (lf 8781587004781436207116) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1207006482650996746) (lf 100064014286855) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 102816082649251) (lf 1035945568885194792) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 8412679184486756958292) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 1044939577221431318) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 981901276059746388) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1035945573582946390) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 125352782200932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 1044953871812329508) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349909) (lf 981868287690604568) (lf 101715631349909) (lf 101715631349909)) (node (lf 4765294659) (lf 100064014827574) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 936823494653018120) (lf 7181459523) (lf 7181459523)) (node (lf 3440987) (lf 1071971072872398928) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 83571944439832) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 109962706092072) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 981894677446475848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 8781415872393642328084) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647199) (lf 117660227125259) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 126452293746728) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 8634112170965712289876) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 891797393312874522) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 117656804900950) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 126455380951142) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 7674476113383164837896) (lf 8120901705) (lf 8120901705)) (node (lf 3473717) (lf 936839987327434790) (lf 3473717) (lf 3473717))) (node (node (lf 1270031589404983306) (lf 94568201453592) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 42336097181701) (lf 1053954475473846348) (lf 42336097181701) (lf 42336097181701)) (node (lf 1603336999258325028) (lf 6051198665889813790732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 1071971067906097220) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 8456044555) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 116560715481128) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921925) (lf 7896161338824648720460) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 1071938082557165588) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 12483387504) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 117660227829846) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 1026938370301657174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260685) (lf 936849888300892192) (lf 3260685) (lf 3260685))) (node (node (lf 118208171548823) (lf 119855223881735) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466155454634) (lf 8412616117599299239990) (lf 104466155454634) (lf 104466155454634)) (node (lf 6107521051) (lf 828750301493461000) (lf 6107521051) (lf 6107521051)) (node (lf 3293509) (lf 127555698294832) (lf 3293509) (lf 3293509))) (node (node (lf 10403094669) (lf 102264782962712) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821735768226848774) (lf 117660227338326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 6272586616372495335436) (lf 135805726957799) (lf 135805726957799)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 12819112095) (lf 8634031073187070640152) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 128655343730794) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 909828289194442764) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 106507) (lf 900819985864507399) (lf 106507) (lf 106507)) (node (lf 1333091880732508196) (lf 112157702848552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 8634103159368411021388) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 828759098526138390) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 109960223506504) (lf 11879587985) (lf 11879587985)) (node (lf 417827) (lf 112161729740876) (lf 417827) (lf 417827)) (node (lf 119311441748167) (lf 1035947769116541018) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195163) (lf 747687702660694052) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 128651317035015) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819308721) (lf 8486484158687564480566) (lf 12819308721) (lf 12819308721)) (node (lf 729121) (lf 891813890416492552) (lf 729121) (lf 729121)) (node (lf 3490125) (lf 114361557975108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 963853888912556039) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 1026904285978066968) (lf 1335331) (lf 1335331)) (node (lf 128107668971721) (lf 954873079682203720) (lf 128107668971721) (lf 128107668971721)) (node (lf 129207851638955) (lf 828750302298767380) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11611021453) (lf 109963646132296) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 117656200593448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448785) (lf 963886876543598676) (lf 5436448785) (lf 5436448785)) (node (lf 206716307161176) (lf 1071939182068793366) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 116557293158484) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1026940573351444570) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 126451891175526) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 7969786164642314584102) (lf 3457321) (lf 3457321))) (node (node (lf 119309428007061) (lf 83570400231448) (lf 119309428007061) (lf 119309428007061)) (node (lf 6644359235) (lf 981894682412531784) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7969885227341442498568) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 891817184522174526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 12482576391) (lf 10000343173) (lf 10000343173)) (node (lf 2751766563) (lf 119858310889512) (lf 2751766563) (lf 2751766563)) (node (lf 129206375243971) (lf 1026930673720262728) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324303) (lf 7969786154746709934100) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 119859250815066) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 8053981224) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1053958869493825620) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 7305658338692754096160) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 1035947767908483083) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 11543756920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 6493920521460625080328) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424567) (lf 1044953871946547238) (lf 3424567) (lf 3424567))) (node (node (lf 10671579283) (lf 819738703118647320) (lf 10671579283) (lf 10671579283)) (node (lf 55530505150469) (lf 963886880972783700) (lf 55530505150469) (lf 55530505150469)) (node (lf 127558718603428) (lf 828743704692031500) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359083) (lf 8781587036667273412678) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134925950981) (lf 109962706608200) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 128655343566888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 8634031101774372962380) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723467824) (lf 7674755343157132083220) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214731789) (lf 12483387512) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 128655344107626) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 1035945569556414550) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 1044939577892519968) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 1053967664244621319) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855786745484361882) (lf 900819989085880374) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698561690) (lf 7969714090555602108424) (lf 14698561690) (lf 14698561690)) (node (lf 3227975) (lf 7969849220534656024624) (lf 3227975) (lf 3227975))) (node (node (lf 10738679948) (lf 8412616101106624823320) (lf 10738679948) (lf 10738679948)) (node (lf 127007083520195) (lf 1035947773545726042) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288167) (lf 1044923083875680268) (lf 135805324288167) (lf 135805324288167)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 9060024331) (lf 548899) (lf 548899)) (node (lf 855771900802187414) (lf 8043744270026546003992) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249672) (lf 7969849200743446724620) (lf 15638249672) (lf 15638249672))) (node (node (lf 1155211) (lf 954863182198259719) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8634112166567665778764) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 7969786155846221561878) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1026932871938015243) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1026937274816561236) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1053962168028708954) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326235) (lf 7969786163542802956324) (lf 3326235) (lf 3326235))) (node (node (lf 119307280507029) (lf 9060728952) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564849) (lf 981884782781349942) (lf 1564849) (lf 1564849)) (node (lf 1859683) (lf 1071957875511640072) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 936857586492899398) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 1035911486239457304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 1035911485635477528) (lf 3422904355) (lf 3422904355)) (node (lf 972891882211819656) (lf 8412679177889687191624) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207784521898) (lf 7969714097152671875092) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 13758472325) (lf 112162668904459) (lf 13758472325) (lf 13758472325)) (node (lf 8633913991695749628042) (lf 119854821228584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858317001) (lf 8634058127770183745620) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 8781559988681230073878) (lf 3162371) (lf 3162371))) (node (node (lf 1677893651) (lf 116557293273172) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957911) (lf 119858311135322) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 128651317084266) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 119309428007049) (lf 102266125352984) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161633475) (lf 109963645943880) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1044949471886704648) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 8781623061066245931070) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 112155286634507) (lf 11074183301) (lf 11074183301)) (node (lf 6778331173) (lf 11543642152) (lf 6778331173) (lf 6778331173)) (node (lf 129207314800843) (lf 1035937872975020104) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361574202983892762670) (lf 936849887495585812) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302667) (lf 126456320548966) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 900819992575541302) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 8412697199984778100822) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 8781415878990712094752) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 1053962166686400523) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1035930181091246134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647496) (lf 7674512142180183867400) (lf 119311374647496) (lf 119311374647496)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351))) (node (node (lf 14698111123) (lf 954865385785163800) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1053958873520357460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 1044949476315889738) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79790579942186610048679940) (lf 119858310889483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 918844280247222312) (lf 100617059360931) (lf 100617059360931)) (node (lf 13960323274) (lf 8043744298613848326220) (lf 13960323274) (lf 13960323274)) (node (lf 811091) (lf 6493974572352735019030) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 918844284206678088) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 918844286689706056) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1053959968602800214) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 1071944679626932256) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 125352782102539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1432179319744348190) (lf 8633995060882726027318) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 745559) (lf 828753600028393480) (lf 745559) (lf 745559)) (node (lf 3424585) (lf 7674737344151785357360) (lf 3424585) (lf 3424585))) (node (node (lf 2214846491) (lf 900803496814116888) (lf 2214846491) (lf 2214846491)) (node (lf 118211393151171) (lf 119859250708570) (lf 118211393151171) (lf 118211393151171)) (node (lf 127008828350631) (lf 1044926382410612748) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 126452897726475) (lf 1204357) (lf 1204357)) (node (lf 1297054836638023696) (lf 963853890657894424) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12101460473106039095304) (lf 8633995070778330677320) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545429098570) (lf 7674737324360576057356) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155085) (lf 1053942375476805639) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 116556286296104) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1053954471447314508) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 112158239719435) (lf 5570224147) (lf 5570224147)) (node (lf 303125) (lf 116559776251988) (lf 303125) (lf 303125)) (node (lf 972895731106496662) (lf 1035953266674679908) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277089) (lf 127555698196516) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462601) (lf 102264782258200) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515681) (lf 1035927978309894198) (lf 1515681) (lf 1515681)) (node (lf 6778806307) (lf 7969849198544423469064) (lf 6778806307) (lf 6778806307)) (node (lf 3490133) (lf 936859785516154954) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 83570936971271) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 83571340345368) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 963880279473832008) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 6494001592850987663380) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385041) (lf 116560715481099) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 125352782102568) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 8634103163766457532500) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907))) (node (node (lf 5704425477) (lf 1035945568885194763) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669479) (lf 125355869274212) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 828739306377019400) (lf 5973385241) (lf 5973385241)) (node (lf 3211569) (lf 127555698212902) (lf 3211569) (lf 3211569))) (node (node (lf 7969822186296669536392) (lf 963864888458526744) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128323) (lf 963882482926272588) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 1071984263790706696) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 1071965570347876420) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 126453166161960) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 100063074762792) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478226456714) (lf 1053952272424058952) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877742) (lf 1044939577087213588) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1433735) (lf 128655343566859) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 100067101884470) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 981902374564741206) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 1044931881311010848) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 119854821228551) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 102266796228662) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311374549144) (lf 675614715459846152) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 101166881472560) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1035930179077980184) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 981902378993926230) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 8781316788803793485836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309935) (lf 1071984268622544976) (lf 3309935) (lf 3309935)))) (node (node (node (lf 84122371432581) (lf 128654404042763) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 1053952271081603112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13960323212) (lf 963882478497087564) (lf 13960323212) (lf 13960323212)) (node (lf 2023651) (lf 7674566193072293806102) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 963880280480464968) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 1053952275511066696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295908500) (lf 117656200872022) (lf 14295908500) (lf 14295908500)) (node (lf 3162391) (lf 8781541979780278698016) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 126453166309478) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 8486457137089800208438) (lf 12819325111) (lf 12819325111)) (node (lf 712735) (lf 7969741112153366380552) (lf 712735) (lf 712735)) (node (lf 3195211) (lf 1044953872617635888) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 8412634115505134338072) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 125356808798308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 7010555458514021908492) (lf 135805189808295) (lf 135805189808295)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 516127) (lf 7896161310237346398232) (lf 516127) (lf 516127)) (node (lf 44535120453701) (lf 126456320475238) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 8781442889593360089100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 11543756811) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 22542605918217) (lf 981896874993221672) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 981896876469731404) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 109960491827272) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 963882481986748492) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1026940570264436826) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 8781623044573571514400) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 128650377510923) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309487) (lf 8486466144289054965814) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523538511) (lf 7969786148149640167432) (lf 8523538511) (lf 8523538511)) (node (lf 3391821) (lf 1071961177267748926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 102264782127111) (lf 1597575) (lf 1597575)) (node (lf 1319065) (lf 981868290106933272) (lf 1319065) (lf 1319065)) (node (lf 128107668906183) (lf 8412670170690432434248) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962059) (lf 1044953870201716748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1207006482449645572) (lf 100064618856502) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 129204361715875) (lf 1053959967663112232) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436448841) (lf 8486466160781729382484) (lf 5436448841) (lf 5436448841)) (node (lf 135805122822326) (lf 8781505945485701529622) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1053959972092461142) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 125352782266468) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 1071984265669754916) (lf 3260711) (lf 3260711))) (node (node (lf 119307817394325) (lf 1026904284635398168) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033730115) (lf 918844287629230152) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 972852292208853000) (lf 7181459491) (lf 7181459491)) (node (lf 3473755) (lf 127557845844056) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 83571339624459) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 112161729380392) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 981894677983346760) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897071) (lf 828759098391920660) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 119859250413575) (lf 647215) (lf 647215)) (node (lf 96768634421388) (lf 128650377510952) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 1035944470044786772) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 7305649331493499338784) (lf 3326211) (lf 3326211))) (node (node (lf 10268876933) (lf 117656200593419) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 128654404092010) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 7969624018563054534664) (lf 5973286937) (lf 5973286937)) (node (lf 3506485) (lf 7674737338654227218470) (lf 3506485) (lf 3506485))) (node (node (lf 10404368998033136959498) (lf 94568201519128) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 112162669199436) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 6124985642184786214924) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408231) (lf 127557845057604) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 12483657735) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 119859250413608) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 8043735291414593568844) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7674737328758622568468) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 12483231751) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 119859251085402) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1026938370838528086) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 972878685319921696) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 119855828156506) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466155454618) (lf 8486403093894271664182) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558295504352788506) (lf 720650711733633032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342661) (lf 1071957878195994672) (lf 3342661) (lf 3342661))) (node (node (lf 10805747853) (lf 7527172385566955733016) (lf 10805747853) (lf 10805747853)) (node (lf 98531217821735768159698950) (lf 117660227403862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 8781343810401557757964) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 954846691403137048) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 12483231856) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638249700) (lf 936849886958714892) (lf 15638249700) (lf 15638249700))) (node (node (lf 221195) (lf 900819990092513334) (lf 221195) (lf 221195)) (node (lf 1333088032240467976) (lf 112158239719464) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 647239) (lf 1026932872743518284) (lf 647239) (lf 647239)) (node (lf 8121147495) (lf 7010555464011580047382) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 109960491941960) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 112161729790028) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 1035947769519194202) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244315) (lf 7969741127546529169444) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929301) (lf 128651317035019) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819308705) (lf 8634058111277509328950) (lf 12819308705) (lf 12819308705)) (node (lf 663585) (lf 936849886690279432) (lf 663585) (lf 663585)) (node (lf 3178833) (lf 118759604551748) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 963853892201398296) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1026904286380720152) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013001) (lf 954873080219074632) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857656139978) (lf 720657308803399700) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 13758505101) (lf 109963646165064) (lf 13758505101) (lf 13758505101)) (node (lf 8633859947400709554314) (lf 1035947767908483112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965257) (lf 963886876946251860) (lf 7583965257) (lf 7583965257)) (node (lf 25233924184) (lf 7674737329858134196246) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161240211) (lf 116557561593940) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1035947772606201946) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 126452293828710) (lf 5973401673) (lf 5973401673)) (node (lf 3522857) (lf 1044931881713664038) (lf 3522857) (lf 3522857))) (node (node (lf 101715631349897) (lf 83570937102360) (lf 101715631349897) (lf 101715631349897)) (node (lf 13624729795) (lf 1026930678686318664) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1044943974328483848) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 972881979022803006) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 12483354664) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969251) (lf 125355869110312) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314784459) (lf 1026930674257133640) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324271) (lf 8781442893991406600212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 125356808634375) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 8456634408) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 116556286525524) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 1044926383752790048) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 1035947770391609434) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 900822192269885494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 828743704423596040) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522871) (lf 8781623047872106397734) (lf 3522871) (lf 3522871))) (node (node (lf 12550660251) (lf 819738703521300504) (lf 12550660251) (lf 12550660251)) (node (lf 55531042021381) (lf 981901279482298452) (lf 55531042021381) (lf 55531042021381)) (node (lf 127558718603428) (lf 7010429357724455305228) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391851) (lf 1044953874094030918) (lf 3391851) (lf 3391851)))) (node (node (node (lf 22541666230281) (lf 112161729380363) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 12483166248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920104460) (lf 954875278705459276) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 12483280903) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 12483657840) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 1035945570093285462) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 891800691847757856) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1053967664244621323) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 900819989488533558) (lf 1564735) (lf 1564735)) (node (lf 14698496154) (lf 828752500516749320) (lf 14698496154) (lf 14698496154)) (node (lf 3260743) (lf 1044939578966261808) (lf 3260743) (lf 3260743))) (node (node (lf 10335977612) (lf 8633977029991542095896) (lf 10335977612) (lf 10335977612)) (node (lf 118211393167559) (lf 1053962172055240794) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608413863) (lf 828753600296828940) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8412679151501408124952) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 7896125307828606435400) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638233288) (lf 1044939576550342668) (lf 15638233288) (lf 15638233288))) (node (node (lf 1269899) (lf 981884780365135879) (lf 1269899) (lf 1269899)) (node (lf 1342097980609806346) (lf 1026937269984591912) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027448519) (lf 1035940072535146572) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 8781442895090918227990) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1053954470104891399) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1035944474071318612) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 119854821408858) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 1044931881579446308) (lf 3178785) (lf 3178785))) (node (node (lf 88520954929289) (lf 8456699915) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564833) (lf 1026920779055136822) (lf 1564833) (lf 1564833)) (node (lf 6913040483) (lf 855758700554993672) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 972886383511928902) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 1053925885017407512) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 1053925883742339096) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 8486466154184659615816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071985919098699946) (lf 8781370836397368541204) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552835717) (lf 112162669420620) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 119855223881768) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724066449) (lf 981901274516242516) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 1044949472826228758) (lf 3187075) (lf 3187075))) (node (node (lf 5704425491) (lf 116556688949259) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 119858311184474) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 128651317149802) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 6789122479188201341064) (lf 900814493675225112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235375299) (lf 109963646009416) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 8781587002582412951560) (lf 15772442819) (lf 15772442819)) (node (lf 3514795) (lf 936857579513495620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 738671712145571973) (lf 116553870016519) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 125905692565667) (lf 11543707688) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 1035937873511891016) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 972878684514615316) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 126456320278539) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 954863188104085558) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8486484176279750525014) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 7010555469509138186272) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 119854284357639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1053944579600760886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 977398781112287384) (lf 7969660047360073564168) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277119) (lf 127555698245674) (lf 3277119) (lf 3277119))) (node (node (lf 14698373275) (lf 963872585039921176) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 116560715710548) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 8781587038866296668234) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 125355869110279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 954873077803057192) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 8412679180088710447180) (lf 114362968260748) (lf 114362968260748)) (node (lf 811059) (lf 828750302432985110) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 918844284475113544) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 954873083708735560) (lf 62125695688745) (lf 62125695688745)) (node (lf 14497259730) (lf 1053959969005453398) (lf 14497259730) (lf 14497259730)) (node (lf 3178773) (lf 7453376406470775062560) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 1053968763756265479) (lf 1253401) (lf 1253401)) (node (lf 1432213954964602910) (lf 918834387595395126) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1040475) (lf 747672309497905160) (lf 1040475) (lf 1040475)) (node (lf 3457353) (lf 7969885249331675054128) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 1035953271103864932) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 6494019602851450667020) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 83571943735320) (lf 1335429) (lf 1335429)) (node (lf 10805829785) (lf 963853891194765336) (lf 10805829785) (lf 10805829785)) (node (lf 12101460473106039078920) (lf 918844282663174216) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545429098538) (lf 7969885229540465754124) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1206973497100812292) (lf 1053942375476805643) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102815948431523) (lf 116556688949288) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 112158240014412) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 972878684648833046) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 112158642372619) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 116559776301140) (lf 169328146415636) (lf 169328146415636)) (node (lf 1108004270019068054) (lf 1035953267077333092) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293473) (lf 1044939578160955428) (lf 3293473) (lf 3293473))) (node (node (lf 119307280507017) (lf 918817891967893528) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450145) (lf 1053942375879884854) (lf 1450145) (lf 1450145)) (node (lf 7181492323) (lf 1044939576281907208) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 127556906319946) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 83571944390680) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 83571340410904) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 963880279876485192) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 828753600833699860) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 116560715931732) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 1053968763756265512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 1026937270790029396) (lf 114912791199888) (lf 114912791199888)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 10182981044251920580612) (lf 1035945571368353878) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 125355869323364) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 630578719186059272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))) (node (node (lf 7969822190145161576584) (lf 981879286968041496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 55530505150531) (lf 981896881435787340) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531981545509) (lf 5534689831825006821388) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457381) (lf 936859778536783940) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 128649974317063) (lf 319495) (lf 319495)) (node (lf 125355399856260) (lf 100064014286888) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 109959216758856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 891794094777991188) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 12483166215) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 109963646435400) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 981902374967394390) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 8781442900588476366880) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 119855828107354) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276699) (lf 7527172402059630149686) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311240331416) (lf 7305586267904576503816) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539877081226) (lf 1053944577587494936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98530627489893313900199942) (lf 1026938375267713110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 5903633720499123699724) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342703) (lf 1071984269159415896) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187370117) (lf 11543642123) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 109958679560232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 963882478899740748) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7969714098252183502870) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 963880277192015883) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497424) (lf 109962706419784) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14497259668) (lf 8486529214475047567450) (lf 14497259668) (lf 14497259668)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 126452293746695) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325103) (lf 8634031089679745056822) (lf 12819325103) (lf 12819325103)) (node (lf 1040463) (lf 1044926382142177288) (lf 1040463) (lf 1040463)) (node (lf 3244363) (lf 8781623053369664536624) (lf 3244363) (lf 3244363))) (node (node (lf 4228112411) (lf 8633995044390051610648) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 125356808847460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 7305703363693911605260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p37093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cca844c04b01fe018c84445838b0a160c870837a880701a4201511b89b615c23acc7ad0eb144662bd8b208f071d6c3c1502d809e40b2040c04d01011c2e401870aa22f045c0bc8156a22b09547fc511380ce082c19d816ca223082c073510f846e097a378c063009e0212064c6f10191403e027900ea21b044424b80e6a217142c63a40a38d92028a883d10702d944260cb806502de441e00e90ba8103064404051058cce12ca881c7690da5440603384230bde1002874c3a921d1336668a857b19b1422e84580c8a0cb0b4c83250ff822243ea87ec76b0efb20143be50fb81320b7c073445d81361172375c05b01921bac40186d300f2001483350f98d621622849c0c921260562230c09b08c12b065608ac70c962b3a87bc06705c2039a87ac1ff011e43d2394c3250e5143d608d8325215943ce01c80a2a1e3016c20783e08ddf1bbc06450ef8f1e12ca876c6c9013d1bbe37786d700f11bd637a80c8a1d7016c0bf8158a1d3186c22246bf80b61afa863c17f218d439e37580c8a0cf419c13650e1a1c203223f7c8070fde19ea872c05b050e00f403a50a182fe03cc14482cd0e5141ce0f990e28e53016c85087ad0e5209ac008800520e5428602d86db0e0a4282845d08b04e1438e3588378a1c31bc43abc7db0ead071e00b80c9038e1ae239cc7ad0e7141e604c90788ec71fcc3b150df84be437611c82c28ee71d6c3b946c98d92032286dc0530576436611c825a8ddb1bb406446bb81921aec0e250d7a162087286ac2372109434e02a90b6a1a3016c075809f00ee433e36b86e2a0b3019c82c50cd899213b214bc091052d432e14690c98e5a1ff2863c05b01e607dc10e81570e021c6a862c7390f5a1b9a861c2e104f51cb63f4872c901313242a188088d9b1b343ce505985c24162860c68d0d5542fe15e81f08f47201c3d147f98ff61fe2379c6f301911e5e4038796a17b08441c550bb820e065c04050b98932039a85bc23704b542d60328213067205b2328c05f0de21c9c064865104e51cc64018730a057013c81550b38466175c13947258fe61c92858c71b0daf1fcc36b506180be0a2483050af82fe0872856c05d0192424c0ae50ab81c60e2a812c04d2049418601d80748dc3201437042fda0c20bf2852cfe90f7141b62e1867b20da1ee2848c8050e65422e84887248e43017c85246c98dd6200c36f46c58ee6032436486f48d6f1c8439486b70d8a1b4c3b8908a8edb1bbc06446bf81921bac37786b70d7e1b4c3b6908ba11601e2854c7f30ed9429e39487ad0ee14296119826ca1470ea428583e6a14301d40018156a13f013c806508da11a032284ec09f05f61b8439ec8050e79426e04d9099892a039a84bd0930191423e84780c88e031fcc3805095935a18f44d850938e0242463f986eea11f1bc48108156a11b1bcc17fc2ff0e831b143a0508b800e0f8237ec8030df942260bb8080a10f017401e80f302fe417e03a80c920be1b4a842c2ed00ce0cdc13d47118fb61c42837d06f0e41420e0fe8156a1030bb41a9507f8c16097a83ec8030e4141ee03180808e1b2014386507984720ad23b4c8030ed11b0e06486bb8e1a071e40286ec8013071c38687110d761b0c376878101920024220507781f20874064905f0e2d41d608f816c8e071c0c3ed8726a0e7055c03a90718dfa41be40186d28df3201437c506d90161fb2130c09904c141ae3628728a0d320343e7c8070f9d419e39480c90d8a1bca130c2e90561097612e801f04c1077e04b81dea0cb08cc13541df824e077a831c2fb20c3032439d905f90061baa82ec0cf01a20e2a82dc06705da416611b827a810f018c04347e780ce0bb411b827c8d971b2c3f346d18d1a1b443595057804200cc12d505582120c1a829c4a108e93fae04b81de8e9f1a347f546cf8d9e1d3a828c24104861a22404c4ef0f3a1ab4366c6cd0ffd1b463688808a09f059c1a9504d815e11f2825c7f70e87201c3a146d18da21fd435650498d1a1ab2823d01900691d2e405874aa08b134c2a7814909f1410e26484ee8f430c2c133832a8f331fec3cc47958f2a202c3d05041805e00c42dd503f848e0bac157503d845202bc0f6503b85d20ab281cc2e7055d40de1e880170ebe200c35a5035889e11d2261c7f90ff61ec225cc4b901a6130a295c52b2067131c2765031847608e41b5502f86ce0dac04c823905d20aba816c06302120202815c0630866021a803c3af200d40a604d849b075e11823a8c8030ea1409e03483fd0d420fea812c063020e068c04150238ede40863ed8702a03f0ff480ec5e10bd61a2280dc0d901be00d280cc23b047a1a2228ec6a10a3a01a424d83fca02f01a424d83faa02b06cc2af501380c6043c0d8842f0105404633e86830a3d403e0838063035e02020d3c1a70abd1ea640187a8a01b018c2188084a017018c0848084a0130b9433150078136126c22c45238a4619fc28e5001892e4002802c063092e10941fe5003892e10941fd5001884a13027ffc6930a921ab27fec23f05593fee21f86209ff31aac2e18ff78fee1eee40387ba9feb1a1c33f820f04220d427f9c43f0acd3fc62fd8fe09fdf049409781ea9fdb1a3430486391fd71aac35987f51fd3202c40445378d2214dc3564cab8a6214ec6554fe78a8a1aba7f2c6930d593f8e26b84d900693f8611f82e70505) (ReplayFast.packedGroup 6 0xa5a906c2cb04620a62905c0e501a609f400f8084a413199c1805207841e049c0ba51e58936479284bc1f7212e056a902c3612075480e30f920186de0a541b251ff820602ea8fec37d061e0d928fdc0b903e147e6171838aa3ef165c2e151f5898e14a427751f38bb647c63e287b8a3df1eec2e1506d8b2e41b28f6c4db0ad947ae31e86b2a3d3135427b51e7820a12fa8f2c3af07f9478e3de87d0a3c3135427c51df8f2e1eec2e0867509d9477626a84fca3b702e48ecc1d703dd475e0b391d58d4a14928e9c6a506a11e163c291caa3a3134c27c51cf8d4a059c1a851cd85460daa8e5c63d0c4126062d5862e929b113c2b547858f9a1e1249ec1d70ad91ec64c0857b127a15dc3d8894c91af1fdc35647b189b615b40eb88d68f5f1ebc3d887970ff213bc33886aca393053427e51c78b5e16b401a51c58a7613bc09981f108fa085c2508592a38713542b551c18126024431051bf854618c28dec2a306c946ee049808d236946e60498091236146de3fc87d0a36b12ac23751b38ff21ab28d8c5990c4546be2648566a17b0ba41b090bca35b017c3b890a920d61db4006826ca357024c24687b6a353025408080e6a34f007412d51a5a07a039c04a81ec8e33087438c809ea347015412f51a18dc21daa8cfc3e1220601e26fec2d105ba37f28cec05d0a162014811815ca337010402e80ed013e1fec8ccc6fd0dbd465e1678374a32b16c43175193859e4646379875906e9463e0778469008a02828c6c0450145462e01f840b07c246268818076a20f049c883518789b615aa8c2c203064a055a898c2d3046644c28a9c0f1008a454a8c1c04f0866021288fc42f011117de2dc911e8be317c42fb8688a303100c21b517f87660ec4344517d8ee60f7a35dc09105aa1aea8bdd06f04d945e624b83fca2ef10a4041517580ca084c073517380721054235917180ee45be86780a0a27f042489f50b5833a42d400e907aa2db16ac2e5513f809a44fa8b5c2e5060d45a621981baa2230194888516785ae1db28b2c30f06d5458e1c080e6a2c3198c330915f8b6218d28aec54d22b7134c27b5159874a0f7a894c21300ca44a28abc16f00620fea38cc6e10e310d2e1a583430d1145562d58634a2a711ac050500d821640328a8c49707f5453e0ac914da0421b028a5c4970975452608084c0a28f1edc37a86d30ee601e400383dea28b142c0ae50ef8f6e43ba8a1c2f10cc54506275813ea06340c412d513f835241ea89ec5010baa100a89dd06f20c944e6027907aa26f0e941f05135823e05b2899c6e50e3a0872898c09f218a0a62897c07520e2420a88bc1070346444e026907aa21b03bc021909ca1f3043c25d50f586aa05ba879c4c921e30f0427650eb8a2643a62138400a1cf05fc84143558d4a0d3a1a6c34d0d020d52868d0a707c142ce39b875706e900260498008a13b023484e40a3811a028a833c05f20cd422e02f908a8ca30b6c328501f80d2407a35bc0610d6d421e0fb90868a3b147428f50a3812643a2850c49321f1202e16c90f4900f018485948058916428a401c08d21a11fee0fb91168fe701a488647f183ee43aa3f6c1f721411fa624190f08fbf023487947dd80aa096a03cc05b00f101d602d807480ef016c03b407b80b601ea0e2c08f038909ae02f826a814f023405341cb811e072a1f1c06107c50f8603083e0813f023404f44438126110a1efc06107bd0f9e03083e687cb01841f241c9811e0722137c05f04dd09ce02f827284db017c136427180be09c20aec05d02b9056602e815882b701740ad415780ba055a220c0930881028604680a0814b023405247db895611b214cc0910531111604984448103019404047d58332444a3e4c7fb0f911dd63fd87748e9b1fec3a647bd8ff61ef23c3c8070f0d1af63f986bc8df71fcc37d47b79006439a35ac8030d691dee40187d48ebb200c3bd47498eba1d22397c75d0e5d1ed63db87b48f3b1edc3ce478d8f6e1e323bcc7b70ef11f4e3f487d28f971fa43e5478b8fd21e2a3bbc7e90eed1efe3f487be8d8f202c36347cd90161f323e2c80b0f891d6e3ad87de8f271d6c3c947678eb61d9a3d6c7ad0fb91eae3ed87aa8e3b1f6c38e46b9900a1ae23b0c8050ec119ee3f8867a8d8f1fb433d40178d8e005a360c6c1002d1af635e80168d731ae400b46b58d6a005a891c0f300b6448a896c1ff05aa0dd2832c05f20c9420e08d805d210544860fa9120a25703fc025907aa203125c88050c380ce430a81fc099207d40e604c9038a077026481d500380d2400a800c10b2001116604d84588177025405d4ff180ce3fc213dc06704f5116e04d845a88bf026c22f428380ce0a0a13fc06704fd09f6033827c8503019c14042b581320ad2156c09905590abe04c82ae856302641584ffd81323ff2159c09905650ff603483fc82db01940b6417380ca05ca0bac06502e9020e03180828113018c044417180ca05c20b7c06502dd0216031808487ff01a41ff440180d210021fdc06907f5405e1d79016a017013c805509f8216427a7f0c0671fc144a617890b8a177019402590baa24f0194105819902d944962d683b8a247435c03a5075841601940c79074a243023c08c81c4a23f16dc01a511d8a2613da830c0f520c1441e032820b032e05b2870c2cf01f20bea39ec0650416065c88347338e7a)) (q (ReplayFast.packedGroup 6 0x3566032806303f608146ac5381845e09aa9bec6430bb14cee03480650d0619f429247798ef2106a6a9c6870d02149242dc85b1b1a105c7c4485b882210246c543ab8d221ab20d2c06327024d8c9be8d530756216c0d28db3080e369a0d2c85b06621014031840d267606949c1485b80d2018c6d5858b1b590eae198806900ca4e141d5938708323abc7ba850510b54e1e0348fc9082a3ee29c2c40b08224dde2078fc09cd303d414482cd0f6e424c369800300e9216e144885a9aa701a46a993771cd2106473353778822103c7374d5380d2018c9bb8d52a70716346b55381880a037c066839b09824df6034937d270210442078fa0a7033e5c20c8f94a6ff08cc833472185a61c829bec06900c636346c8840d1b1d4d86392826ca68b0a1498c4db19b6211a46a2531383ae4c4a997ceef081e3bc27a4c1ad265d35e62028614875b4d0c9b043ab80d2019c7a48d791e8d0c9e9a28d548647175c16d876d21520f9c00983ad075642b4193832326f71aa49bcc6c70fe94dde6ab840d1aa94dd63b790a920421db40058158a6e71a0c33e8520a65b4cb46bf47798ef21ffa9b8c6170c2a4dbe2d485d08c0f0b6439446038c0e19f4301536da64639829b5c4c11f2a4da62058f8ca6cf10149b0840b26cb3e349b1c40526454d8603493231f294d7e37e81569d8b3eb44058ec4a6bb01a40328e7b02f638c29adc4d309f94d66227862ea6af0c9416c9096a6ab02e423e53538752110292ec1fd24b94d469a18d8ca69f0054002919ea69b00fc03b934b87a61d8436a53498b2e17029a2c069268a4d1e20784151cbd4d1603480631aa3354c2038d50a66701940319332a687103c20a8f88a6834684050533f827613ca8c5c3a5231535e6034806700c6103420c8d78a67b0a141438d86a6774cec299854711f94cee415852f105d4ce6034806509a6148299bc76107a14cd66c881811ab54cce71693331a9e019403181791ab54cce0328e2d00c63592716ce2d02fe06147144e2d9c5a05ec73b533184e61c0c0ae532f804600640a7532d850a3622995c1d703d54ca645d813b10513c4e14482871e254c9e0348067264b16a4302532381be03342605321827647d298fc43301114c7600f827aa6371b643b7840f07be001c03b519783f2465a98cc2cd20cd1ade35b826ca62f1a0c3438248a62b0ad4989c30f06cd4c461078513033e05ba987c3a508120f7a986c22f26170b6c136530989ee053a983c04b01fe020a982c021004e00b40198fe309f54c0e3b1877ea603406c1fe52ff893e0ff297ec5ef24cd4bee06980d10cc94be616880ef0ed9489e828827a8e271c4c0e280030022489a389c7130e221ce43728297000a027a97bc5650395438e10382dd21c5489e1659226a5eb07f408d815ca5e70edc344418f831e05ba978c2d304e54bbe101815ca5db111c8c352eb81fe0212974c0550ba14b9e0f692e583e204847f552e38fa61e9a970c06704fa00ac07352df8fee1eec2e052dd8d1e1aa296dc4d325b31a9434452d7809a021a96ac677063d4b4e2cc85c0a5a3136c2b591e50a494b3e1e185c0a59b4b343df85c30cde19dc355904ba0960c7a966c7450ffa0c7c33986aaa597095418f87450e8e1efc3ce85c30cea13ba964c539078e477a963c67509d21712962c44f08f54aae2d492aaa5871e343e052c18d4a146a95fc44908f14af62cc87b90f9a187295dc63b0b3e187295cc0b90585457e04d809922bd4ade17a866aa56b35d4799840b1e694ace7948f370c363cfa958c7bd0fc94abe3a1831ea55b04cc18f517ba2f601e2955c60b0b954aa62548668a54f026c04b856ea54b3fa435952a38f3a13b2950c0950052006c04b814f03dd4a7e31c86b2a53b025400d80990056097c162529b87364a6604a809905854a5e3df8744911723b4445886b250e092c94a813306160c7c3a4880125254a5604a809703dd4a4e34986aaa52316642e1528f8a7a410a946c09b012e4a22945c43f0c454a2626a8570a50f025404c82c4a50b006c941c02b04b54a0601c80748bbf177c344527f803600ac12f46cf8d9e1aaa93ec693065a1ab4367c6cf100149ee2608478a4f3026c04b911aa4ef025404b81eca4eb025404b822703d149ce06b80cb060d1b1636283dea4e30b9c11f827ca4df41c40ab526d85c2499a54bca97150a0f0c53b526b848a091c344526981220b2c3795267846e09f2222c48907520f9c87e8444a4cb044425f526380be08bc35a5261891a0ea42eb83e6a4bf175c1f2525d8236424a92dd1ed08c14966049848b0f6d495e16c82070ed949560289250a4a7162c2c78ef2a4a3040c15c80baa49f1a54359524d841a039a925cf8f082a3e82924c49f0801491e11c82aca48b041c89c52439c26010472c5241809e020a91fc5c7247b3fdc355523b87d600d2198c065066148e626d893ca46f16642e2523588ce11946e85233a36e187a918c66b245f1b2c3fe5189a3120f7a916cdd9030636fa198c0690a45040608781011bad0ca61948673066148ae2b28440a45301540a75227813e431414b52258bf60a0a911c7110dca0282910d0cf013d45060239140a43f026417480e6a43b18c4814521b85da09ea90cc1170236370290bc12d1fd5485633384eb1635424e02e9092a42716cc908c6a30d11483e18280b105851cce16582fb0e66) (q (ReplayFast.packedGroup 6 0x14ec27953ed8276277a9f5c305058d4fa631d8cc8a7cf08e42e853e5878e14aa9f1c79d0ffe41229f0d38518b54f7e06e8034a7bb18f436853db896e11f29ecd1cb0c7a1f4c40886b2a7af09642e853d58c86493a9e9c20901cd425e02e9096a7a346dc96e53cf8a7214ec62753cd8d1a3fe29e5d1b7239523e60d288f8a79308fc17382b4a78f14e429d852918794e2e9c58a11140f14c450353c585d619829e1c58b2786163477853c389d616347194713859e1c4a35dc1ff0d754276077909ca78303e404f537d8d2a4df298dc0f726354be604692f8a41303f4904525780be495a8cec20523390dee16a837a9037128440d53bf8086028297bc20125ed497e248925ea77b044418353bb8082027a8b9c0f122e54e7616a8296a147122485150a1840e4282403c2d7100d20160308804900700e4401530b84824e72240c481261547ce0d891f2a77301046db418f8416063a988c127262148961779224a16b042485a47fb80ba1fea3efc0eb0fbd3d1e2f18f46a5d7012c975503f8c5240fa7fec2e71ff925064a080bb276f007c01093b5855e039422d53b38bae1ada9d8c1d70add4ebe0eb856d0d0e0daa4a0c0d101a60abc019845a8d9b25042ba89548a6f4c843668536a75b075c9ae53ab846e09ea9d4c30f069d4e9e12a85c2a74b19bc31153a38aa2148a9d0c2e105014e7e017801d04bd4e76199827ea73708dc13f539988b245529cbd1b70d5918163428604a72b19b491786aea7271a1c1a95391a0e201da85bc04f216d4e3e1d283e2a69f1274175862b0cbd1ade9a786b6a5e308cc978538d9f3e3eac30d8f56a46f0f2491b4e2d9c5a364234bc69b0d221a5c698538b9c5a356c71681811ac9206e207881aa7134e1462c863b18b94e16321863d18a54e0e35185a90bfd4de61e483c714e9488601c9220a6db1c0c0ad5365833e10bc9835363845e0b64135535d89aa15b29a2c0f1090e028a98fc5b500694c2e1d3846508814b7e1b5838aa4c7179c97f5039847e40e2910c0eb244201d28f9c107263d46162db844d0c5d197611b82828cb7196c072865ca0c30a8c1604f758b2e47dc32191f29e8f19f434190511e8b0b8413e4ef7882611ac0228483074a14cc987876b0ec214f41e84ed3a1520f7a6cdc109263d361e044808701a6360e01083fa9af31a3c2cb92df0d55204e29d853112450eb69bc86aa8647175c98541a5834a0c8c9b1806526da102c2078eaa834b0eb440981a5080a15742af813326b535de11793449ad71cfc17d481783ee03e484943d984b617421d6d36306460f640318d771b06204c1d681b31ad606942c78817036635ac0bb81171af246141928d858e0a1d648cb4d7980c60e446cd4739852e1ce4934471981da1c626bbc39b0759205e03380631b0a35da1ecd3630646103c20581a510260eb40d9817700ce205c7a281f701e6102c207811700b20e6c7b8906105120b3436986d7102a1db437e83d90fe1205e2058069265d204e20280df019a130440993850645204e19181a50266204c28388170a8a250a40bd1d10a7235e2409c813080a4c8c0318d6d0b1e36ca409c3ad06464d8c0d281171da6018c6d9848300ce018c6be805907320e3c6c38d9d059a03f41928203211e204c1ac88169da7018c0d281791ada0e741d64ecd8cfe3b1e3438356875b018c1d693631b1e0c8c6b4c4071b150eee102850b02b10eb6191840b081e4d92191c323077601a420283ac87770e741dd432783660c9c80a481b9f7610547e543bb80d235a477183bb07363b621ddc1a51ad20c8c03480651cf6045c099935d00ce3b3483086d30daa1be437080f50076016409f8f471df23bbc1e083bb01424e0c6f48ed321b63b1c9318093103611cc77b4f4780d2128420a932e9ad34d8c6b48323034a0614202806900ce01942c78f471d5e3dd408b90610da61bf43f8852f1f92045c0c2803b0da61b5437e86f90fe204fc28084e70aa94e1e36d874105f535a61cd936300d2163c7ca432380c601a46c6839d1ad210149918322a707024411986b89b6f03b40504d798a8a24c26acc6fb0e1d25ee2e5881d8d0613f20d2c40501be033426081a4864f4d6c2ae41a59af201a403181a51b1a362c2038d8e834b35e40348063270635ac0d283238b1e36aa0d2cd79064e06940d6840500d201942ae855f09ea14943509387270635ac2808d590a4e123c9b6858f00ce018c02c8d7b1b6e175c41a897b103a086c191538781be03743314d6b80d2018c6b3cd671ad6101c6b4538380ca35e419381a5035a101403490150aba13d49c14d85880e35ea6c1cd83080e36129b6c06500c635747c4c4071ac10c9e03183269d8b48bc3344d79a6c63b1420a8d79034a10140348f951cce3e247e5536b864a1fb27c4c1ad00d201940118019029e13d42ae86151e871a842924ec59af206940348f891cbe4d8c0348fb7090a03dc0d684050aba1404762858f265d3b1603480671e860194754838f03c23b129b3c5a90b953d263fe86ae9af335e4207840b080a01949b38f4902fe4c8c7554f49a6460e747784d79881e101406f80cd00d24dac20281a50816103c6bc81ad26d935e6202840b081e037c06684c11cc2102c20780df019a10140d293870a1613047e1882f1af201a403286a10a4a13d47a4538781be033403284c11d554e0e29286a506b5) (ReplayFast.packedGroup 6 0x1a14a5a53e7a89640bc04a80b5110a53d29c5ccad0a5e30ba716c3d91c592e7634686930d1e2e72716d50510f6512c04a80b5015e4c1c15293e723fa53d4a79802f06ca053c0b88391072e38b49e3938a9c5b512c04a80b5015e4f9ca7a82a529e60d941cb839106de21eca8291fd005e05c40a793070aaa38b4a84950b139215ec9ee857719b5542e51c857b143554265128575143d541e35487f70f4646bc51393dd14454f9e06f9421098211d2152d3e701ba0a94a7a502f8d061a1c27285d103a640baa82d50507b300cc01085ad07b1541643d85552896025405a80af29b6541423a84c101be039407194f529e64f9c01785af06ca0dac0ba85cb0ba20e440f2909f03795416a2594db016a0254a10846129ea53cc07280e3005e4f9c0ba836506d60e440f292eb0379540e2cf863b0c3d540627b94c109f953fe10681eaa9fb0b7c081c103060d536e1ac94daa9f70d9c1b4809929e553e604b809906d153de2a485310a8a27aaa7ad4f3006a074ca5a54f3862a0c5c01a54df81ca034c1835443a0521174a218524a897512c23d54d588f6041426054d385be0abaa26c3b9006921ee9d6887a91131a141ec4885862a16bc344487ba9a62d345a4887b29aa22145a58b37161e2224255843f0aea2cac269904509ee13f42a6814d097251347ce94b306b55356a79887b08f6025405a8885166e5134a6f85d115ba092c18594d50d5d53ce29385310a9213dc27f84d302922882a78c4ab094e31127a1c63d09563d0a762cec5209153be2538afea407167c3259203249d530e2a48545298641144f754d3a9a653b62bb8b34a9d318f433454d38d1a53a42bb8b3116662c2431e84ab0af62c8426994d309ed53ae0a4855309fd527e0a4949ea9d321ec23a84a10aee2cc4599868d0c7a537433454e786fa0c3c1ab93a906b205baa26c6830b5e16b4a2684fca9cb16bc2d49300a9c7070c7f954e18932196c95584c0a9bf0254a3a91fd03ca4f9c27e82a51fc553763f287f90d55536ea3a91fd06fa078c9f382df0741536691890c0a9af190c33454cd90f6520ca63cb13292b15dc58f5451895e3d0e76290c090f74eb4a10902910f610f4a668b4d16962cdca4a8add06161a4ca63845d08be038c019803100420ed4a2884fd0a4e0524356816d0fee1f3c2ba92bb16563d0c5a254c7966e531c2e8824b0d5653563fb8743063e15d4099935b165553369d6887b0aee2cd4a668b32a9a7149c76286aca99b18f421e90c10fee1ff43e786cb276a19a459784af25562beaa5bd01904b552568fe94b708ba525422f54c78d06531aa5bd47523fa4f9c06880e508c20ed41db84f7296e172ca65c42d098125060e1856690f7533443d8941076a24f4a65487b90f6532c0eb93af088e15b481e868706ce0e0490f494188be25049d754d1a906532aa67cd130aee34daa66d3ad299551f68fe837d28f92e8634686931741532e59894c98aee2d22a63c6850b5e0edca5a8461092a52daa62c16d0a49530e2988545187133562bb8cd4a98305242ae54bf9a1a41a468d54bd8d4616d434454bb84aa295aa5cc0b508f952de23e81e509f952d61b5836705d20abaa59c30f25b552c63428364a95f3fdc3544a41a22a2902a56c6a10d1152ae09984fca95303e46bb54a78fa21f242ed54a589aa528e02a84fca0d3192c9da9069249d4f9e9f382aea94348f496953d1a7a24ed2951d2d325461f023cac3c90f29527e11381f0983b0f241e38c1ca93b04ec27753e78b5e4f9aa4dd1b30f1211b29bdc30b26f552661e491dea92f0a54162549581ca00cc157549395ba2cac0aa89c8a923142c6e9548f852a47f2a46c25514b1522e00f90c2a9131f143fa54878b2e1a3c7fc548586161a74363548383ae15b43418687205e1742a40c6a306a551fe2b48688a8fb40e49d4547b8d420fcc28d54798d1e1aaa979c3b525e54ede5a68b43276b167c325861c92834ed49db894103ae07b40f78227029d51de24e80e6a8eb0c3c1be8366a8e7131427753b5805e00c49da547184aa2b42a37c2f5058151b61db85baa8d719f42e547af8f5e164aa34c25523ed519e24a845aa8cb095454c54638aa2146aa30c6a10bfd517e1d7849b08b551763438366a8b70ed4097901b08c1516624a84f709ae13542305457a6aa515624a84c0a83303440699418a8a71a8430454518136513e7f184f6a89b051401a544b88c2125423e54498a8a15244f654478062118266ac57b19a924260d28908a88b4dc42e9544381c605b2a20c22723f550fe0858084a87b00c4010814ea87702e4a1cc53b238a1abaa1bc02f1fd550d609d943386160c7aa18c4b701cd50860139420a85f137401a542d82762022a15c167274550a63e687e0a84f0d8c3445425843e039aa11c1cf03d9508606f8460a83f0edc23051c58fee1ffc3cb87b52389507608781ec875b167c34783aca8371e743e04247848e08e42e65419856a00cc23054178d1e4e5c95d54158c861b42a09c67909dd504608784c0a81f1274330540d8fee1abaa05c7cf28131f8c3345407895e19a2a02c599274d500e14285daa7ff4ffc665540187120d429ffc64319894ff631e864b18a94fee31e864b198d3096298854518494fe601a831727ef137c3444795899246bc3ca84eca1df03f487753f58b3244529f9d24b1b214fc6010825ea7df)))) (q (q (ReplayFast.packedGroup 6 0x54fcaa186810d0e026c2939305275e551c9eb844d29e6019428f8812aa8f4c1429382a30b5618d4318849d2a7e550c3408687200e146c61292ab2a8d55260e78368aa8f32ac8fe8639173a1aac3fe95458d96162c334554381360dac1b281cf03ae0dfc073802708b255061ca92b8aa7f02b418282c2a60b149c2d582a30c6218d424e93050d0e13da982c36b06ca075c1ca92b9058611640f29304aa5f54bc8f54eaba22a2a6a754c6a10c0135767558d5d081e3aa2a9ec599259d54ee3468693174554e60d2886caa6b0a54a9a553783ae15c2a9ac43d0c4554ce1dc94f2aa63166430e4aa1898e2a82a97d2012a1d54b631e9231209154ae1e4952aa8131eeca04552b878e3082a90c4c9099e32b2971d2e31fe526fe2bb8b3e838b548491c89bf038a54a659f95278aee2cb2a90c1c5137e53b659f857b16454dee29d8b14a63f14ec2988ca496571a1c49e4b298d421a2458cc5b3263d270e0eb8366937f2ca44df85310a9214ec5958b271386411458c4b2b965226fc29d85490a4e1664595868d222a4deca769045149153b68ad89baa6f715242a2853116222be4a7589bc96572ca44df85490a6254845959045139126fe4df8577169226fc2bb94ed165129062ba8b2a937f2ca4520923926f64114a938549137d549e52092391662290491c8b290b32544c7a4cf490b854dee520923916622ca452095210d1a48e49bd5525859e03f48314a41965229049d6952516621a349bd5525965229049d68d1519be16643489115156d4dee2cc911514992906a90911916525484588893d098a29042bd8b269483075ca3a868d0b324dec5204b118a6214ec58855238a9a4742a90cb29163e2d2429d94eda91a3fda594cb4d29da48e4594551f89ba16cca56551d898a24f2399c0fd0e65546e3ae86de9e931efc7a44ff79fee1aba39cc2cb0e714dee349937aaa331aa47fbcff72521545e1e483c7183d4a9695287e0aa2b02d40f8551384aa293294bc31f252e4e9aa88c599274e26c266dc5770af6336a67dcd190aea33ea88cc577223128562bb857b1429543e2cc861eaa1b4ac4336550b820e07c2a84c59f0d3a18eca83c2670bb554160c9819903d550c625a9430a9eb00cc272528983ae4a22a77c43f08d953868bf8402a9b70f24866941b0b8d4a8e1e492a2a9a712a423654d183d607b4a66c051029d2ca65a6857b165153262579394a96b151c617549b887a4aea25dc0e3097552560958170a0a710f4829548389ba0fac1dc546189ba1a229f7c63d29b14f9e21e8474a74b1be43b553978f9e3fa4901528f895653ba929c7b50fd548ce25584a7185946ce2ba8c7f284232ba81cd039165f0cdc1b241c5a90607122e7c60b0b9d14ae1e0852a9643535c91792dc90f716a4a4d487182764a3a0e2c1c527cd1b06a3082a585de09ea0e2c87b054a48cc0e28b1316621b0456c830b0d2614ec35687f51fd21fdc3e787970f0e1d0c438887516122cdc59786750996133459093ef063e0f2c8d9863d166546ce30f86b305aa1cd611886bd0e6a0a5a590c4c716422cdc09d813d09d226fc11385510b023bcc929871908e12cbe3f7859f11074aac59746c190f62c4c29d8b31061e47f459b829520721a3436084c50cea4844597864b272e187a360c68d0a761ab41be87f70fea1e5c277813b063626fc36383590b3e4ea43518b2e8b4f08e4a6941c5854a0714a4a45a58d6a1d7c1e941c58a7613249d294b5299215dc4418add06161a4c8d986ad0fee1e5c3f784ed09de16942d388870f4a0f2c09b86c1299a1c442bc81c4a99b13242bb8ff316914e9629d84c928ea47f40e182950aee2d24587843f1fe61e943d391b30fa64e92a63c359239d526e1f99460865b0c2c196549590f65252919d233054a526aa5fc78b0f35526e43d94c727ce14eca4d8ad915f62c2459b86930782129c35687f70ffe1e1c3cb87b508e24fbc2c980410276160438c549b8a7652d42bb8add16062d2434983c1094e10fca4d54b58aee2c3a919d23327cf53b45a65233854a48cca3a81c30a761abc3fb87fd0f461b2c9f38b49161e2cdca10c4c91fe54f9e2bb8b3116662c2493dc4ab29d148ce43d94c6a42316a490843f98a7a40ba1f7d2330d550a96152927b0ba240c405a805503dd0a960eb93b707de0a941fc85caa76f008405a944a87df0fbc15283f9276d4f1e2a28c30a787152450953b78ba2436412d938b862a0d9299dc53916d92e36185869306550fbe15283ef07f3025c2d785ad267653d21f7c37d06fe073c0eb8097054a1744125825b20b60094019944b015e0794073938b07de0fe4a2943ef854a18541f784b508ea0e5c5c693c329992e3621e837d06de075c0e182a529a253345c694bf0992159c3d387d3276d2e365ce86af0fee1d0c3d191af171a0c2c93e831f02a204ec9d19506971b2e445c6941517294e2ea70940f08e949ee34285af296940be4f9853914210a96a4182a49c5b025404d80cb01b249ea415c1a5105530969e38c25271522267ec858f1e092216a79836487b3043c82642a590f638b495583d9289640bc04a80b5054a22248fe86a727ce2214011814f06b6096c2e88685296a078c999882f0aea20ca444c3d92896025405a82a5205e4aac11394db0d4e4f9c442806300ca508423a9505072222241b25505837e06dc21681e50b96) (ReplayFast.packedGroup 6 0x24e603280630ab224d48fa892d8266089c0db492781e6087485880769207128421a48e988163f0a470d5650af615dc49c48db908a15ec41748d5932a21ce2bd8942906b20d4439915d121121ce41a86a1034a21cc8ae890290e720d433f886d034a243427b8873120922ee2a7833090db15341984835866220d44ca88e9107315dc91c895e906b1a2c29386ad034a1a8441a886d1176256441c8551120920e63fb8797125a21c441c48bba472238241ac1a5124e240c2a88835285a252c91c88d490db21b449a8577117648e4492486d8d16149c35687f51fd21fdc3e781a510da154443988f1108a22ce91c942d12cd21ce35080df01ba198c34585270d5a1ff436587cb0fee1f3c33e867f00b2505459082070aee12ac4988873247215ac459844f11b521ce4a988c9237e21ca436c6a101be0374331867d0d022434456886d2472480c8df857712a557b62a69338abd7142c79a55e98aa647a2af3c6850cfa0d4aaf2c30f2379578ea87824b052a0b0240ec81d0ba157868df82a3296124c6321868f2576167c30f94d729b2122c2ed823301fa1ce2409c501102614a44984f758bf655c234ac6951ee94f0602093c0a4130b44904437b83fe0deaaeec1792bb94efe05c847aa77703bc9df537581da4eea0c7c11f031d41ce16e9072a6af017c9ab508f80ba423a8c9c1f92325498602e9374a14f175c93090a704e1577e2eb90d1064557760fb959cabb7105401f8076a6371c9c36c8075000a09b28c4c17f2636103c81087f10026000c8c4525d811e4972aecc3050606039aaebc04d010557563dd85c6aba718e433455d1821e42e2ae7c53b0a8a30aaae6ce571b2205ec74f55cb858e0b1418182b4ab930adc1c68368a7d702b49f5466181c2038c33055c78c623ff430455c5ab460c1aae1c095013611eaae0c16906a555eeab9957aab7f33dcadec5751a2904c633f8681026102ee07f80baab7716b42e5471381de1c4a9efc0d727bd56e6342867d06a12e0e38686d496c32d845c155b789aa13647f555b58b5e095c2e64247848e0ad2ad9c2091fd556c60f881ed024248a2ad7c3131fd540be2bb902eab1749e4ac55461806a074ca7d522189ba0ee278dcd911e3648841438f3a98eb1a94a3046978d2e31d2ad6cf251b720a1c7a655ab87ba33f2ad4c4d709f94fde35093f6ab4f025c04c836aa86f50dc15655a5aae64b62993c1d5264d4b6626d92d8a3af475c96055a385be0b9431844bb819e12eaad0c20f02dd567e34285caab03083c093816ca34f08447f54e35805e469a715c53b2b01358e2d685d09aaf358c71a8d5702fe38aaacec11702b139fe29d89d49ac756746b181851cfd56760bc817b1ad9566e17482b4ab330ed422c559786a60d3c109816eab2b1a0c2e84b618a8a2d82a99c6870d0a54caac9cd911ec60a2479d559185da09f2ac7cf051b723df475d87ed1e995636285925ca1eb43d41a6558b806a562627195878ad615b422d81d520355616073958383a215b25b0cb610a762db2789c6a32ae61a225f3c57b17cd360601d80769adf36046b78f131e1556062a28ba8aaff0d4cabec12b0d1155ee35293f6aaf314ec57b5573862255caabbc3350d112c065808539163955d628a850f0d1155a65208b369b0355a46c04fdf9fbe1ac47d95573862600d2428c1a510a155c6177827caadf14ec2a489e89cd3017c734556d8ce213b2ab5c58f1dd552d62538592a05f15ec66e43f987f252d48174fa583aa15c27c1cfa50d623e0aab4c28b050a35d2ab3c4a7083d087e0e8821f03d555964b385751289558e49a8529128955866c98f652abf0a2479e41cd839a050410f81e8aabb1a9426f83130d11296e2bb8a5aaab73ba46c98ea11f0a3d949b58f3caaa73f8c01a814509f14f1eaa9853b278d556610f8214a09f1a948275557817211e2aaac167069948866c892211c214cee343834ea3af157c8eb855497074cec5c14b538a762d4aaa9cc630a72334aaa8c53f1755553e5138575144136067958f131b0155360e88570aa9705ac8ea5547824604943445425825e1a22112c2252849550e2bd88c28f4f129c3d35463815a07b2993c4e30ad931d63478cf096e712bca788c188f4f0f0429c8fc0899f133c2b3402785464ebc63a82a30b5618d4318849d2a7e550c340868723fa026c21e8b73200e116401391630b960da40e181cf01ce196418182c3013a078c0f283a109fa18541ad9463260a54842b387a70f164c9c2bb91b51a714c9e63e858519454c1666e857b1a3531d615185ab0c6a18c424e953f2a861a0404d80b927ae4ae422694f320124c9c30584c108f92dce98282a30b5618d4318849d2a7e550c340868723fa026c21e900708b2009c2e885cb0496458c1b481cf01ce0c0c16181e303ca0e841ad84fd054647f4a9f916306d2073c0738659173a0c0c16186a90fee1e8c04e861503862dcc2a88c750ace46bc2678577195d31d65ce86a90fee1e1caa38c8b0af631d25b9c2a323fa54fc8b18369039e039c32c8b9d06060b0c35487fd0e5a1fdc3c3809d0c2a12fc28d84352a9601ac5b99547a36a33ee66d8cfa96e72dcc54395471905458e1bf9162aa970a8ca9f91fd06d2070c0e780e70cb218545ce84350d5201ac3fb87fd0f461cb42b391af099e2dec5498ca72a8f099c1475305854616ac31a8631093a)) (q (ReplayFast.packedGroup 6 0x369a6d9c407081636ca1fcc3f90a8a55bab6cc28b1e495b5e288850d0d1139de7738d65030639dab01cb4d0a762c7a857c0f3215d5806b019600adab146434456d3aae6474ab68c6a50a3d39b6b688e6d08d2375ab68c46b08ca3752b67c2cf0ddd5b360bf815aad97127c7ba85fb0066100ab64c1f70a0e056ab63c02107f95abe04896aead8b424c93096c380260f7ab60cf1d1e7a0a1c6c956bf836a447ab5ec10b2bad5aee275840913d15ae620784071b515ade08496b5836a0222b59c4d32959572604b83592b92222ab58c4ab0b255abe16a908ead5b4a6412d4983a2c218ca302c6810c09253e4c18577129d459604c809722c95aae04d80990c6959563b99654ad5300cc0188318ad4f13842b554afa95e4b4ab52c227029247eab51d6a3053e2212b51c03503ba53eab50c44b08f55a7e18b9228ad3b16ac01882a3062e46fc8aa836b093a077422c569b8132026c8aa54278b5e095c2e8541f81724d549df9459092a4eb4a25941f2b52135cadd8149085a1854260855d021e044435081ed284e0b0ab4cc44908e95a5e1788630ad2b12748a15693a19e1f7ab48c117040a0562961c4712586171ab47c1d728e95a368818966897b11cc082849509795a2e15191fcad130b341365687802a09b2b42c6d300e952162cb9484ad07080cace568181ee576a9e7d3cf198159fe9e78c2694171524505554f82da00bc1414943808e250a50aca152a9d59f63518356acf73aa4a2983f30c2d59e62d88630aa0f1a74a8356779e7a3a841928f8487df167c31d83ee8fa70bd43e9567585da489ab39d547006959c68ef88d6acd71a2430490512cd559be30c843f08be3efab36c29f06d559ae176834104f555eeabd8034aa1b54342e35669889e4ec2996c4db2b313c46788932d1ae53c467888289050e3c5a788cf1105163cbab33c05b00ba01846af56658a1e489ab31c23723455986b17828b270d597e26985218d4a059c2905303874e110c98183d28177012c05d565d95d20954521565b8c7a187aa3fd47f06d535ae3928d6aaba3026417595d0acb3112c1dc533b8cfe4cea90dc237068e486a9d9c49127654d2e01f83a708d24d2cb2bc0eb00f159560fc80fb0de9594e17582b4aca3125c200564f9e3a3d941428f3cac9b45440108084ac931244b24564b9ba2371c6e98491045e59261d284092bbd5376a6e866cac8f095456d562f807a58ba99ad335031605fc74f564585124c6ab21c28104fa0cf482856418072027ab1fc11b02b158f632c82a70c6158ee93582acac7307dc0bf8926ac6f08fc2f4827cac6b49ac81d56338bc61a22b18c32502b558be1458074ac5b0b643db562b807201da4f5c50713d558a621e856aac4f0d1c19d83a09bcb02440478de4ac4b121c2488e1cac4705e46e656218ece1ba288fc10b223d587e02785cb04bd587611f82e704f5586e9d5804f01a241eaad0c1272b415866026814eac2f126c1d78402ac2b003c00a90669e8f3d1c93685d0ac27124c32a560580ba017c197514d865e581402e914cac23113c2b8560f823e05c2b06c2ef0501582e1098172ac13059c0df53e3898e14b49f184eeac0f1a0c2b6560586560cbc1018158ac07152429d89baac032c7429e89c6a81318f4a049290abff19a495885c0abfb081cafdc4852321161e2c380c8aa4b12141039524abf30e141d055f789b625323bcc7790d51578e22b856aa14b4f5485291f6a1670d6411383a0926318f4346859f21821d3c3fb87fd040e1f3c3e586cb0bb201844984235846a42cc14b54bf81fa121483147d38b321efc3e995e30b85502ea05861ca3cf11cc8f350338a521f6ca5f9032abeb159475f55f38bae3e62af8c7bb0f2e171caf7c31d09e1559624b851aaac70aa414d81c4a133082404b810f2131441607e91048ddf016c3775473a0a209fa5c1c03b023203cc0e58b8300ed5176985840329c200cc19e827ea78b0814282959ca3c3123c98751718906141c987514581320b9c073496789120ea41ef4953823207d40e5494b882e11a48b84945840a45124a1c3a5081213ac1e84939a77246643fd49238c564f12481c5ab0c612386099932a90e703d403c483f8db201da417c83f0af620bc46a883f10e6240c42281ad036623c499588e0920705dc4b3855890e7149c1d587f70f2e15ec4b38938907f23544178527107e04cc4a290490fee1e5c43988e0918716c48df487391864eb44a59473124520fe41788e1107e156426a894a907f089c0f581d7118520be032806312a621cc0de882f128620fc29995cc905f019403181bd120620bc2a495cc9207019403181bd0a62573446d4873920615ec43950b1a0d609ca439c873120642c482487f70f2e254c47091e112465174417813b09de13144a5545d80ca018c4af51f5a0420562858c87312a6019403185310a9220bc4afc227037121ce439890392a60194031895f0372085c4ca81a5121a251403480630a620eac3ff87b51205257e4a2806500c62114299839d1aad254e4a9895f12cf23c49d688e092bf254c4a281332ac624d48fa879d0ffe25141d5899492b3075ca2e49538af6254c099892311c2235429d868d0d5a1fdc4a5879728e5254e47084d50af6252a481c9030b2523f60d288fc929724f44614835906a254c4a2894b2a85254e2bd88f1129720d4470867f1279) (q (ReplayFast.packedGroup 6 0x374c2ea90e8aeff05fc6e18dcd02a248b402e977f2ebb03d4bae57818a160f92bbfc20d1b9e0b7435884930412370404781f301c2032437a87570eb6376c9b686530baa0a04938832106f637229b6c0e3019e0e646e586672996375a843c3212c3a372416b809101c209ec11b8dc5003e0a040f980cf1b9a421c83d80852dea06d42028dd31bb2124428396c501f64db46eb50879a76421c6ed84910bde374aa2ecd3b01c2517419093ab1b9a3714145839b1b9551766ed8d3b01e6373c07197771b8a0a2c6e58dcd22d6377416e977d1ba617bc938945d1b9214040488493212d45ae06785e922d649c4162577d83e60b74248850b2ef7498484b80912ef3003c6e483e70baa49c2bbbcddb1a7603cc07092fd24ce374c2ea85e91bba1244bbad18b1ba1439e8738dc0aee758740488dc8aee30c8413d576f8bde376abb6c50b1b7d5dae8fa850100665244bb4c49f08055d1e16b8ddd0596372c8fa9746adff5bfc6e45767859e0b746e58ddd0222126487b5765ac3a3722bb1c27b005e05c2bb0c10d22215d7e8f98dc308665c828f9d1f31bb55d761cc8dcaaeb717541738dc900ba5cd48548ddb0bde374cb73d6e707cd5d663588652aeaf080c02e832526621db48568725002209ca998c00b001a4cc298cc091046635dc98c8dc505121bc469d52f584e61c0c97a50ef8cce43babaac4931bb95d4e15f828b14895d4637987590642465aba7c1f703f25d366df83471b9d5d2e1a381752afb04a4abe5749890a375aba3c1111bae121407481091a7604346e197471b8e0344ba58dd32e9209f2ba5c10d1b86042469d81111bae03a42859188ae9303a40848d3b0222375c0868dc32e8e371c12082430066034c20196d72e415d1e0bf81f7050e181cba1d6251b995c6e0bb817f2db705b46df566185965982986c5010a165c6a883c205040207ec6df8dc11b86441caa78d3aa3eb17a46ed5005ae62375a393d71d1b950a5e28082db021647d4ba18dd3092e0a5c98685d5200a5b6c6ed429780c61c8c39390912042056c0ac83252432373c3788211243e371414b8dc8a61b4c343788dc4ae87140416d85d72e865d169bb8dd0ae871dbc3b8902120d60564aefc01104d947d620284251ba637441d2849126ee577c3b7801123e958c62808dbf03ee400c9b6c4311bb5400e6e8810b010a1bc48018dc51ba60a149bb8dcd1b961dbc1c690212c62373a801c04f1b8a0a146e590b51b7e37340848089035e370c0fb81772d6e376c117802124c6377416d97211bae0e348bc90031b9e1754280832526da09caba0c42b0bde482c1fe573f8036032c6ed808508625cf62c78dd6ae77018c08480e6ae6701acb99573581220b543b6506fa0de5cdcb9a973983323732b9bc1a11b9941be0cf906ea1ff0b341698dcb21fe3722837c197090a41bc6eb573582ce11fc0e0833f066a41bc6eb8ddb0906121c6e98ddd0bce5382837d06f02165cce1ac81c0a0df059c0b1806502ee0c846ec956f1a76070419d833f066a371c8378dd322fe4544b98c4231bb541be05f80c708fe104424484911baa377404d80e705d60b946e48dcb04660a24135906f00f55cbe1d79002ae5b0a1c6e6833b1b8d5cae03a9729807e3742b93c2032e4b373419d8dbeae47198c6ee57218b223762b1bc2c905960b341688dc91b8e58dc6ee5109850a08bc16680fd093a3754884971f8b1e370ab67c19f1bb14426049848300c249a48848771215241ac3b6826b040a08041908dbf220e3702884d1091bb5553e93480611b9603f4145803d00f21b4c3b4907d2a9e371c166822f2dde09ac6ee8321093a375492c8967040a08042808dbf240e3702aa7d2691b9603f4145803d00f21b6c3a086d30ed211fcb8385d52e3e377424e8dd50126259c280850b0a0636fc6ec819b2a9e56841a38dc11b9e07fcb67571f9b960a2c904571d871a3732b8dc1751b7d5bd6b7a801f2e330214b8bc42b1bb55bd600f803304860904b8a810702163764b7a8dd6ae2b10a4b6b83fb01a60212b85c3252ca947ceb85810723e602246ec84312e27162c6eb510992ce14048f98dd90a0e36fc1059108ae2303dc03c570f9b965c361cc8dccae1706bc6e65269880e37423ebd02b1b8e08dc07e87d721521eb424880612e0e175493892671b920bb49348dcf040636fc13f970986763732b83d6e70fd15c1698e8084a917522c0425703a7563712b80d4e11ba55bfeb0e96fd866e37329bfc09126fd5bee04880931b92375424a921ead0b09c4845907d00025a12b7cd09f1bb55bde14282891bb6371469d902b213e375a815cddb2dde34ec6e6902b201e3764b7ac5911b855bce6ec96f1836a3732b77c0fd05b60a2420793b285fb0b3402f82fca2f70004006917aaddb179c6ed47299b7e48b439456ebadce0f82b74d6dd1b995b9e1d28dd0adcb49c46e456e385163712b70cdcd2dbf06740d08d3b08223762b6ec1fb1b86449c0938dc103fe59561c78dceac4b0e346e750d18732370a39ecddb216a10146e8842b0862374cb1285d7074a434439e50b58212201eab780888e7b3744084809105b6017c2eb880709220e94190873d1b86373485a819d1b9e0224202843107c259546eb56db80424032ab7c19d1b994dde2eb83a509220f9a14bc231052d40ae0da902a8bbf17942ef4db3815a07c26d3cdb326ee) (ReplayFast.packedGroup 6 0xa24b87426981ee03ec83942658baa202c6e983791bae099469d91f31b8609a4214972084d347cc6e1880b1ba60de46eb80711b8e038c06783fd0802479401083b10a02375423b8083012648d40bb81651b7e4d5c6e782111b8215cc2b28c1884cb17544058dd306f2375c0388dc700be07cc07182650e520ff48f283a31baa37440499235007e1db43b183d31bb616f430b426580e2371c16c826904ca373cb3296f50bf11ca6bae8dd121d60de46eb80711b8e017c0f9803f2bb61ca436982670dfa1edc047800b1b82055c1078dbeaebb202c6e99723884e376ab5ac40722b1202e1bc8dd7101636fc105971eab1b1754b91480b8a16202a9dec4331bb5202e1bc8dd71016370c24180fb231234ec9de8dd9019e376c21996b51b99202e1bc8dd7090601c46e391f30412083469d8dc11b9e03dc285880aa77b0de46eb848300e2371c28393bd1b8647cc104820d1a7637046e780f710154ef6bc283799bb60de469d843124bd4e460bb8088a6c7123c9c88dd2a1cb0674044437980e2371c02f81f31bb60de46e7820d04260844b328dc31b7e370490c80f3011e4d8c8728dd3272237341c68dcb1ba20b34144803f20bd4e46249848b1bba4ef46ea50e586f2373c1088dc1011e08346e180f3042636fc90c966500e2371c0f980e1091e142c1dd8e692b1a40846e582d30db2372487297631b894d8e20284231ba2374c01f939107750de66ed80e3019e0de46df820b26c6370a9dec3af24c54d8e2c68651898210b46ec43799bb6038c0678379299643aa1bcc0711b8e0c940f980e3019e0de40ad85050a163764bae8dd286f301c46e3832505b207cc07180e10e0a40843ac906b26c60a1c1448dc51b9637349de8399056e370c6e4837901e6024411992f10ca217548048ddca6c701c46e3832503e60384303936320ca03d46e28dc91b965d8e15b93bcaebb108426056f5a0e201eab32c20d0426370c0bf8dbea4bf038c8b8c0cf09811ca687580711b8e017c0f9905f011e370410782110e5143a693582b4a1cf5ca403c47298e52373a841c0f901ea41ce6e191f31a7517e610682130422370c8738dbe80e341cc0388d3b2e12497a038d07301c201c40bb90e921d637746e6833b05025d8c2fc966480e35ca4839820b1b8603cc1098dcf00e2038403a86d30e62420c13d961d045a4e746e45083ae1241ce8398dbf019e47cc6e18ddb2efe420a8b5d6fd1b9d420e92f8321210637746df80cf01c245ac6e9977d0baa09f400f803322e202128b5c0e12dea421e2f7827ca0e7420c6ee8dbf1a7643a48439072a1075d74067801f210641ecb789786a107420c8438dbea10708dc11f824100e2370c104820d06da37341cc82bf148541ce6e1820d1b9e08246e080e122d609ecbae83211bba420c382875920e545ae6e1820d041201c4120823f06da088c4ce50879a7601c4079817f210e3774bae82371b8a00f403a86d30db61bf43a0976b22d6373abb5c1f304225dac90c8158a10f34ec0bf8493210e00f4bbb8dc4a10f05fc038908701e607ccbc58075001649babc5d0e900b601c40f980f3210e44bc82f8dc105ba08446e757898a0a37626c1c0e3019e10a46c18084af0f497c8f9971586b206ea92fc0e104f6033c00f907b1b9a06d46ec91f31eeb16346e14071819e03847ba8dbf24be01c4b8a827b003e55beab7907aae2b3dd4b92525f9eea36fc06780e102ee497c69d907b003e5c2413d56ff9bb2376c6cd8dcaa4bf3dd46df80e121d237746e6925f06764eaa7bac0e12e2a0c84b7f8d3b00e243a40bf80731bba370c92f8209046e499c90c8f750baa374c4a2850b091e5e0e383877307c95c5606780e104f6007c11b971502ee41ec69d90e924be3772b8ac0e104f609041218033003e033c03891f3010a370cbc19715084a3764bc2c5911bad5e0e070828123ea374c070827b003e033c03880852c3a372404881f31bba124416b8ddb080a47cc6e18433086237646eb850701f65b12b7fd6ff0baa47cc6e180cf1bb617a42f78ddd1ba65df4bbfc177030202242198dd8aefb033c6e8832123e6370cbbe8dd708625b24044577d89220e9407d84072efa0f846e7876f0422408490c8944ae5b013c12f85a92c3d5bfe06780e104fa0a0400f907b2d930d646e6545d892237728b8d1f31b8610ccba084311bb237446e98dd72d92408c8b8407181c234ec038926705023714b96945d1b7d01c66ed8d3b0baa17a42f78ddd1ba612440388dbf0416370c079977480e3376c2f48ddd0bde374c2488d3b00e2038413d82371b8a517669d8dcd0516372c1cc838d28ba370a038cdd30a1637742ea81f30642056c38387732f020f9c038800f0026423c16e82d72dfe373abaec0e12dd747d413e5687a046056a9b6d38f1ba145ae870916aa4bf3714145916b9bb645ac6e550e9a1d243ae6ec922d0316082c6e150e9a1d643a46e150eb9bb605dc070817f1b7e37348758dc706760a04bb1827b0bda143c82850eb81c605dc2498ddb02fe36fc9b68dd301e607cc02d82131b9e0b741078dc1011e1db439290a921d6497c280855d080a5baa92fd25f07ce01ccb43536d884e144c1fd855b076213f2875c5d50bae43ac6e950e98926376c02d820b041208346df8dc11b9e5dfc6e68dc726da5d7416e86b1011e07cc07186f510161d6c280850b0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x404b678ddd2ec2372c33384870be203a48b58dc7024e370404782fc8f5b5b3c6ee8493024e37040fa87370f5a374c01890290baa0ff46ed84232e7940a68b58dc700be049c6e0808f21fe00a401180110e6e039c07480c90e221eb46e990291baa17c40958129022a00c49bf8dc903961584230862d0d1214646ed85eb08051eb68148dd52d9e37742f880290046004439b80e701d245ac6e3805f024e3704047812b21fe045401885d709225c346e181f501921bcc8d690670e221eb43ec80150c320f9c32a858503955c3607491f3020249a49d98d3aadbb03243d58588a0535b3c6ee848d0052008c008873701ce03a48b58dc7024e370487f811500be023c81445f18e6e17c46e7916b1b8e04ac09480311bb65b746e9901f08562abab6ec5f11b9e45ac6e396cf2e1a3772b67c7371bb604ac09485df0cc52abe69d82890e4d1cde5578736a0530804064871125ed2abe2f88dcf22d6371c093812b04d21e046eb8ddd092e12546e985732e1a2abc69d80f501e6372c1c98dc2955f37041348dd7092a37542b284971bba47cc6e180f91b962abc8018602955f371c1348dd7092e374c2eb8aae8e6f17c46e787371b9a0ce4b6e473788fe17c46e7916b1b8e017c0938dc1011e43fc00e80c90de61db4388906b21521cdc6ee9029093612546e98dd70bae5b3c00a83232e1b5bdc39356cf88fe034c1f087e9080a103469d96cf010540a60938dc1011e43fc23f916b1b8e017c0648711022a5baa39bc1152e1917c60938dc1022a1cdc2f8871120525c3624e96eaa0531cdc095812920525b562ef8ddaa053198c39b47d98ada1182313d7690c4e5b522f8c7370f02049c6e081ff22d6371c02f808f025604a487f8031019212142478dd30be2401497f4781804600a400880e904d2039c24c8dd68e6f049c6e081ff06de45ac6e3812921fe04540118029005e00446ee873701d209a40738dd7092e12546e98dd50bae1ac42b290290fb21e04b0990a30c325c846e4502984d2375c24a8dd50aca1c440e547379bba049c6e081ff22d6371c02f808f21fe40a424980c90eda1eac85487370a025c34ba28dd2ae1b14040938dc10062008c01480110a263764850858b0ac215946eb8dd522f250c48034737824e370404790ff03fe45ac6e3805f09261bd43c186f30f5a00c439b85d71ba6376cb0b96b71baa375c2b2970c8e6f1ac487f96130c321cda814cddd22d6371c02f81270e6e124c30c85d51bba37040ff808f21fe1bcc3d686b10ca91cde0938dc103fe0dbc8b58dc700be04a401797211b9208cc9ce808f21fe045439b90910e221bb40e58491091a15846e990291ba95c861b382b4a2d75c248b5571f8bea17f4344570f805e09f28b5c02f04f543fe87f82c9005e45ac13d56eba5ee37528b5d0ff2dd6377416e916aadd743fc164802f2dd543fe0118dc721fe375c1668dcb05b2373c1c9971eae1b12046e850ff85b63774008849921fd496e1c68dca8c4f1274313925aadff0e3c6e156f5840e5b7419c8dcead935bd412082432dae5b22b7ac03307fe5b2c6ed56f39a765b968f9971ead97109cb64c58b1bb15ade2119150accb0444260564b864a5d0a97ac2db0a16175c97a5649890e12442468dd71ba6375404d87f2a24705fc0fb8003224547d610186d700ba09a4b9a8dc90da6002c3db82d91b8e47d4938563184060174134817f26ae1b4c36b87690dfa5b340ab85010016004c91a8ddd2d96374c24187e92e6a1754b72535784d217e2920c20300ba09a40008007000600f40ab8dc50e0e1c0493687730baa1fa46e985fb1bba48d624382dd0ed943ae24885d707c121ce1448872a16b592cb795003a3e6370c218811101120044031973f217237746e8909f1b8a43ac6e3822f200640046e95003a3e6370c0bb81fb246a42d46df850b200548d6b2483231bb21cac0cf87731b7e142c9bb50eb822210c404496c9291542e617290b8a0e70a14b7c8dc490170e9424884090baa0f843b986dd007e0de46e1880b1b8e5c34b7b8dca901700fc1d28491081217541f087730dba42a403085271016372c07a828b00ee371491690d50676373cb0e96dd2e6a3722405c409007e43441bcc0f3031601da14bd2711b8d099693083de81835dbc6e34071a3e6370c6df81f72c620a5a008d0731a76099420283791bae09a44058dd300e2371c0f980e3019e121400881772482020c6e2802107fa37442ea8413018235dcb7f4011a0e634ec1328405019e00444038dbe80230de46eb848520e634ec8f98dc304ca1014134880b1ba601c46e380e321d608446e782d9064a00442ea840123ca14046ea8093212d43ae8398d3b04ca10141bc8dd700e2371c87582cd1b963734b5b8dd908263742875cdc106f2375c24290731a76099420282691016374c07180cf24ba140428283fb1bb2373401081b5010541ce13283791bae10546e8426586f2375c24282649b07408436c85f8802301c46e3805f06f2375c13480c103e60b643b687251016374c192975704e614040088d83211e30660c08dd881830de46eb82691016374c0388dc701c6024c04780c11baa37041d7820f042236fc6e797570a0214141fd84291bb109961328dc306f25cf2394c76d0dae17e6aed8dd084cb0de46eb826904ca01c46e381f323e608241068d3b1b82373c04782d90dd6) (ReplayFast.packedGroup 6 0xdb417e455b82625c3a0ccc0c1091e374a098c02f02620bb40aed6fd04f504c603781c3026200bc6ed815d04d2420c6eb8dcb2186400c1898351033234ea0aec06f1b7e376c2f48ddd0bc605740608dd3092207f487f808f07e3045428590ac85fb01bc6df808f03fa43fc02e86f30eb244b20aec0c11ba63774248806f1b7e07f4047805d21fe0454018802f064217c46e5908304f6587437680e50e1a072c2b0863108c25baa060c15d00de36fc2fc8dc7064a373c6e680c103ee5bfa060c06f1b7e05742fc8dc71b9a0c946e7925b00de36fc0ae8dcd064a373c2ad8d3b01820fc42ea90ff022a00c4841828905fa127c1c78dc302fe4c6c81081590a020fec202917b0dd50bf687f80c107e217542ad8d3b051201bc6df815d064a373c3138ddb05fa0fc42f585e11bba05741908031003a008c014802f0022199c6eb96b727f20e2a17ed08305fa0c0400693610e7d189e17182e91b963724841828926fd17e6bb783f08ab75c5c0378031003a021404380d307f6409c26f96f10a3d03062ad80c11b9d156e1f8815d00de36fc1928dc70bf65d52060c0c11a7611fc01180290022156c07382f12ea9156e085974881830574190806f1b7e00bc2ad80c102fe124c6e68dc31bba48942fc455b87e205740378dbf1bb617bc6e38325051203163938dce8183156c05f80c508fe0fc42ea806f1b7e43fc08a803100f610141fd850102b2408498d80c08ab70fc42ad8dd7090e5bb46ee455b806211fc08a80c500de36fc36986fd02b214041fd84212f11100e6e7921f1b910fc601883f107fa4014134806f1b7e081424296f300620fc41fe8405080614040378dbf21fe04542ad815921264084000883e8ab70574190806f1b7e05fc6e68dc30ab617e6b858dc68ab700bc13f43f182ba0c840378dbf21fe045400e802f01ca034c23f849b092e0a0c6ea8dd71b8e08140498269064a373c6e683f1212605dc2ad8083071e34ec0bf8dc28ab71b0c6df43f1892e375c134806f1b7e017423f820521fe126c6ea80930f6e1b4c0ae80310a02055428283ff1bb210a41edcdd12bb634ea0aec06f1b7e43fc08a803102ba11fc24d84971baa375c102809304d242b428085051bb20f6cb9183fe87b705740378dbf08fe081424b8dd704d2045487f849b1baa024c85685051bb21404847817707e2156c26c84fc82bb00742fc86271bae0574a1f8d3a82bb0f6c6e580310bf20fec26f850107fa01bc6df8115040a0574810870502fe37341ce8dc28e0b420c2ea806f1b7e43fcb228dc72e3e17ec0968ddd1b82124c92e43db8c4e375c011802900220f6c08890b92ea9189e13480310bf20ff42ea83fb09be14040378dbf21fe04541028485215a023c9988dc11b8e04b4b8f45f980de1eb481086d92e2e34ec3828dc70c4e372cb988dd70e7a420c2fc4627805e00441ed82e10c4d1c16b8b8d3b0f5a408436c870520d6101487f8d7721a2372c05f83daa1a301bc6ed8427084648b42fc8dd69833306403c4d77851221cc60cc00504d51eb60378dbf040a01bc6df811502ae1b0e3618d3b0e7b5c8c91646c3a3e610a460c8dc287b701bc6df805d21fe045401886c305c20b8c16f8dc71b9e3724101809107b61db41348dd72e620fec1fe85010baa4bbc381c70325e11b0e0378dbf21fe0454018802300520044073973b01d2043469d8dc302fe07dc0ab908f2042023c00086d91b8201dc096812f22d5189eb248ddd0bf609f22f8c2e1005e5dc21edc7010e4a057489e92f086db0c8413f406fa1fe04540188127025204ac6e0808f0be21eb40378ddd05ca0bbc6e58dc72106017c1b683db1ba6189c6ea92f709161b0a1edc01d0be203440378ddd05de371c1728dcb1aee0bac6e4873d1b9a08cc87f826d21a234ec02f90830f5a049c6e0808f2ade1b5437683db2e5221caab7c5f100de377417882eb1b9e37241778dc7046642449ce50d1833a41ea6bbc2892ade34ea39ec5f100de37741778dc700be049c6e082eb1b9208cc1728dcb21061eb4072808f21fe045401887230e4a4244386876d0532072c24486192c650db60378ddd025604a4b6a406f8f5a17c40938dc1011e04ac09490ff1aee372c16f82e11b92371cb67806f0e7a34ec6e68ddb06da40746e9436d9b8e017c24886ed033303cc868406fad9e1c8c2f88d771b960b846e3805f024e370417182df1b9208cc094836d0f5a023c87f84930dda5c346e985d706461cf46e68d3b01e601bc6e1819913b95c362f88d771b960b846e3805f0f5a049c6e0808f21fe5b3c24986ed04d2375c07280312e620ff2b67c1271b8217c46bb8dcb05be37241708dc704661eb407290ff022a00c4848870d0532072c30c861b2c6715842308dd49aef35dc6e3802f025204ac6ed8dcd067609fc2f696329aef17c4068801d1aee0a24b7b8d3b2e32374a6bbd0830f5a17c407281271b82023c01884932d9e34ecb7c8dd31aee1754b8b83fc9aef5be46e9908301a235dc6e297170de15be684185d71aee371481596f91bad5b3e3d6805f024e370404790ff0eda42a4379906b00225b3c6e985d70646422c00a800506420f9c82f850102ee05cab67c7ad024e370404790ff0be203940958129006240a48b5c405203e376a814d7290ddd1eb60938737840237022f8c1271b820804014802300221cdc07387ad1b86)) (q (ReplayFast.packedGroup 6 0xa5e1689083052e49c4b7b8dc680e301c46e345ed8b56174214bc41127660a5a191c1a102de05b428785152aed06062f6810b1a7606046e58ddb093217e46e38289059a420c32885d50bce374c19181310d6d19462f6849901a2198a2fcc0d10bd2198a2f6c4991bb6004432a8ddb093219446ed8dcd0302372c2fc86c31a760b3402f85ed1b86420c24c80110a4e062c32e807b0db61d046e8803f0e0643846e7872701ce1c1404b81f51b811c9e03281b9103d1c1624c801101ce5bec060905e8e070bc48708dce8dd7126426046c3a01a5afc21880211bb243946e892631b7e374c29184090a0e29e22fcc499002217e46e3828920e634ea2f6c499002247cc0878d3b0bda0a2432acdc70bf30bbc2f492e08bdb1bac6ec810f210612642fc86c31b921b4c39886551b8e0bbc2f646eb821e1264a6546c3a3e634ec873865d882e374232ac06f20fa419419091272e1636fa2fcd1f31a76043c24c801101320bacae8911100d206946df8dd30caa3764916850700f6440c2fc4655885a4c8a2fcc9671baa4d3c2f8c5d526d917b600880670bd24514933865f1b92371430c920c8bc301bc00885010a0605bc0cd8dd88ab7016c7f0865d1b92371404882d5007a417a0aec2e102b90fc6398801105da156c6e4861b07e2374c2f792fd1b8a48346e5827d00565b243f98dd68ab712349388769002217542f785e30bda374c1d483e70a025d2c4028dbe87e312343ae83a90c36428c3bd876907e2175432a858507cd0fc630d82ed0e6209f41168298869307ec92c4323891e374c21193628507044485c41999b9606061cd8dcc818301bc015801b005a026c6ea8ddb0912374c2f38423260101be0608dd3091e01ba098c40b1ba101be01781811b8e0c8c17697710302371c19182ed00de36fc10280c11ba6142c0988dc1025e04b487f8115005e25143838773033242b40488093001e37246ea83e706c217549e482830c5a0d243444199805e0662191c1811b8e00bc6e7832307e2420c6e582e1033306642ea827c87e3373c2ad80c11ba604540378dbf0646251438387730e0206046e382050a1604c46e0812d00ba43fc01790ad2e6a003c6e483e705ce17541f882831bba474c35889468ab703046e9811500de36fc19189450e0e1dcc38081811b8e0814285805d21fe156c85697352ef1156e0988dc1025e420c6e582e12c8617540cc43238302371c2f88dcb21060c840378dbf040a03046e9850b005e09fcbad827a830306046e580c11ba60c8c6ee85d70ab603046e9806f1b7e045416f82e31b92373c19287031289156e0378dbf0ab6592c0cc455b8182374c1918ddd0bae06046e5806f1b7e142c87f97572e850c8e0c08dcb00de36fc10280c11ba6142c87f811505ca1e041f890ad06460c946e183931b9d0fc60988dc1006200bc04880931b920fc46ea43238302372c172878100de36fc10280c11ba6142c87f8115212642b42f09622830301bc6df82050182374c28590ff022a007484183231a7647cc6e185f91bba156c8498177030237649de80868ab700bc04880931b9237542ad86278c56594a2fcd08300de36fc10280c11ba6142c87f85d72dee0bf22adc1311b8203046e9806f1b7e04541b08dcf064a36144a24323a10601bc6df82050182374c28581311b8243fc018802f05120bf42eb8ddd064602440498dc91baa0bac1f8c49d0c560ad40ee8460864701bc6df90ff040a37340608dd30a16045484990ad02fe0c94b2a8dc285fb46b4b0a83e6826303046e9806f1b7e017487f808f03fa04c46e582fd21061754285848f0dea1dccb734131864637740988dc700de36fc0fe808f0182374c87f8115004600a400882e50f020fc4073973b021a044469d8dc31bae05fc2418dcd0bc2423a1f8c3231bba01bc6df81fd011e03046e9805d21fe11fc24e84990dea37546eb877307e10bf61918ddd00de36fc0fe808f0182374c02e90ff1b96420c2fc86f50ee60bf424e84991baa375c1f8c3a90a1649a41ef42fd9b9601bc6df81311b8e0fc41928dcf06420bf40e18031003a008c01480110ab601bc6df8011064637746e582fd0052008c073908303fa43fc047805d0bf21bb4386811525f618acb7545f980de36fc0988dc707e20c946e783211b960bf41918ddd038603046e98031003a008c014801108fe12240738dd525f618ac2adc38b29e64b7a1f8c0c11ba6123c6e5908300de36fc0fe808f0182374c87f83f085fb420c1918ddd0262371c0378dbf0182374c17882eb1b9e3724192848f05f90c8e0988dc700de36fc0fe808f0182374c87f85d709220c8c2fc8dcb21065be42ad8d3b064a189c6e745f9864603046e981311b8e01bc6df82df05c637246e78233064a4bd2191c0c11ba604c46e385d700de36fc19190830332592c6e543238182374c24881311b8e175c0378dbf03fa023c02e90ff0de61bd483587730ab617e46e596f72df20c8c69d8015000a0f9c0aa905e8bf301bc6df81311b8e592c2ad45e1864a58922adc0c11ba612440378dbf03fa43fc047805d0dea1dcc379906b0262371c2eb8115211e422c13996f7002a08bc6e583e11b8a1014039900b1a7506660608dd300de36fc08a802300520044074826901ce375c24a919d1ba904c601781310332420c7a28dca833304c40cc802f0ab60b9c1768dc91b9e) (q (ReplayFast.packedGroup 6 0x108cb5b91e50baa1c8498c8dd120fa00fc3698873082e376428987ac8ab75cc48f243f1890a124c14b8dd6864f0c84037801102ee054cb6d42e7833605ba134c5d7052d04c60388d3b026209a46eb81990182371c16680711a760a2484193b3052f06046ee426987ae06640608dc7059a01c469d828921060044b778269081e120c6ee82971b92026417580e700ca36fc102881500b61edc3b686ef228e1b4c392800500f6055413542978182371c0388d3b03320a24b778ddd07ae09a414b8dcf05e20b9c1028dbf22ea025c39b42e78182371c1198091090601c469d840f03320b34144908300b601bc00887b70eda451c36987250a0201ec135817702aa0b9a14bc0c11b8e08cc048848300e234ec2078199059a0a24841805b00de004414b87b70eda451c36987250a0201ec1358177064a0b9e0b78dbe852f120c0388d3b081e06640608dc7059a0a24841806f0022080c6df829704d61cac83e86d310e601ec003817702de14048be4297840636fc19096e88183066484180711a760fc416482ef05da37746e780c11bae121c33382e71ba6103c1938dc50fae0a5c2ea9758852f376c14b861485cf0a5c0608dd707e20b9c6e482ef1bba01c469d8ddb0bde37448f286111ba90a5e0608dd71bb65b2c6e98dd100e234ec0cc8dcd1bb6420c1f882c905de377420283271b8a03046eb848700b60f5c1d28435052e4e6c19d8dbf0ab642a428583de852f01c469d805b00de00442ea85e30fd20c8c854855b1b7d03061f882ef1bba0b240cc908300e234ec0608405064e37143298ddb1b9a108c2168dd31bb2374440582968ca710141738dc901220bb46e782ef1bba0b2484180711a76376c2118dd31ba2124401f82070ddd0eceb988dd2864f00f4145938700f103066ed83f105ce37241778ddd033203046e985ef220245e48f283b31baa18dc30d8327273631d49858dcc864f0bd40388d3b1b8a0afc1458a52818301c469d8dd10816194c1f882e703320bd4060939b2ea63712060c0711a763744205803f0ca60fc41778ddd09220b9c6e4809105da373c16481990182370c35f828b1b8a373419382968d7f420c0388d3b2e4e1bba329c3f105de377424882e71b9202441768dcf0592066484180711a7617542f18dd1007e0e94205919f0baa124484180711a76016c03780111b9a3744205880b07c2376485483230eda080c6df43f180ce066484180711a76016c00886531bae426c6ea80930d7e374c1f8848907520a2c0c08dc51b9a377493390d527560cec16885d51b9e36fc101876d215204c41f046bf8ca6375c0338011092e039c0168ddb0bde108c8bc43f18ca6375c0cc80711a7601bc00883f1080a10440c08dd91bba1afc36181fb040a370c6df819b02d91afe16883a90912024c84180711a76016c03780110eda42a435f88050e3a0f9a35fc2d12106024c0388d3b00b61bd43c191ab0e760c0616883010c7612e4231844287e3122404986531bae066484180711a76376c0c08ddd05a20fc435f86ef0baa00f49338dc487e301c469d806f00221b0c10382051b9e36fc1f8816d0da605dc03d465d8faa3732329cddb033201c469d865d1ba6120c38185d50bd237741688667100e20fc1458dc51b9a1f5c86a86530d62373a41fc0711a765ca439f480780e234ec36987692e0d1c0e32e8dd30332004413e870325c119762f7865c8fab5bd43d6c2051b7d1e06b0e905905891dee32a8dc28e7f103cb88473dae36370a308c61b0942123401f84151cda4c0c2de86108e6305dc0b64727a0a209f238ed725261901c60388dda8bf3021490596c686db0b443b6407180e25b946eb407180e2400c6e5407186da06046ee85f90862042c9c8808500424544ba0807086db58dc84181811bba10c42fc8dbf23e6370c0859391092607dc6e9900d0a16007c9308dd126ee0e946e383e70baa0db4bbd45f9adca375c218810b100d17862418407226d09a66e980d31b8e09a46e2871d1bba5bbc69d8ddb2ebe42d40444269859a0184134847f01a601bc008902b1bba12746ea8093075249a42f086f30f6e1db483586d32152376c1ef930d0a060c846ec8c19230634ea2f0c06f002207ec1028dc31b7e47cc2f08d3b12ce1dc43b9906b0dba01ec60c81770bf11c7616682f5093a3754934809304d211fc0728011221234ec01e954f0dde1c160fd8dc28e070bd4116806104d211fc11b823f1b8a372439c80e50022441c361c205040e5d3232ed6c9210d156e13482ed05ce0bbc6e78dc91bba080c0489234818337343618dcb05c20b54048865d2e9e03cc19080110676156c6df8dd70182425cb579219012e1fcca4840c182220b84008847f2c9243dc0608ddc8d870b54048865d2e9e03cc02d8dcd1bb60cecba88dbf0d865ca403b840526c51b0e36c871d215d1ade32e974f0642372c8418dcd067636fcb95912324dd19760bf97248cab37342adc32106760cdc6df96311b9d0cf636d874100de19546e7833d1b7e0cec3ea855b03f2370a19ec6d30caa373c36d87410dfa034c101855b06420cf4199815b0a02141cb80455b81d203442ad8485020243846e1465581a2499c6e280e9066e3f84328d6611b9117e6190816c852f12446ec82d12106104414b8dc9012217e46e396f7276517e66ec841121aa4e6c6e7833b1b7e48b428382032d89) (ReplayFast.packedGroup 6 0x2c0008dc7001a001c6df80c101d201c469d805b20be000c01e908f1b8a0c84119400d818202440478dc91b8208fc90283971b65000600580711a76001c6df8001000b37340bf96fe8003003406080e90302372c9c3800d018203a40388d3b00ea01ec000800480f703040038dbf03ee370c08080e900e20f6a002c1811b9600340038dbf018203a406980711a76016c3db876d20be39a43698725000a140403d826d080a0f742ea84011ba50606b8e800a801b002c0388aae8017001c6df80c101d201c469d805b1b9e080c0068dcb022204346eb8dc302fe002c6e383250301002e0068dcb0016373c0ccc0711a7603040038dbf021a370c0bf81111bae080c074805b2c3a3724b9a86d726ad003600580711a76003414582890332371411b8dc6801b030407480711a76016c0038dbf1b9e080c00687b70da6002c037c06f1ba108ce11b80c10263034413d406f80e234ec01f806e801b002c6e780071b7e03040688091000200346e481311b8a08e46e8819900de1b4c83e82332756371a119c32504d5066606080d100e234ec144827b1b8d01be06080e900e234ec0378011046601d4080873c8263002c0038dbf1b9e01c469d828b0262371c192884a82635dcc005cdcf0262371c6e881990016000419080071b7e080c06080e900e234ec1348dcb022204346eb8dc3082a05fc937807684d306640478dc1012637540488dc900160c840038dbf018201c469d82690202431c6e1426984d21da46ed823f01820344938908705e509a60388d3b082a0304069878f1bb649c46e685e90bc61a8c1998ddd0d1244142b484632b31066619080071b7e080c06080e901a201c469d805b0f6e1db436990a904d206646e58dd104660a2c6ed8dc525fa499c179cdd30baa1782134c0c101d201c469d805b1bae04040888dc32326372a0ccc0c100e234ec086877a82630c840038dbf1b9e080c06080e900e234ec02d81310c0e0a246e581111bae060639480c10222375c0038dbf01d201c469d800b1b06055a098c321000e36fc6e78203018203a40388d3b02fe370c080810d1b960a246e8803f0466105437786d3001a41f413540078182001c0868dc302225cf2003c131000e374c2898dd92e2604c40038dd30a263764060810f1ee9001e6e581991b8e0b340388d3b051204c428080070da61da483e818105e609a4136801507c50bce0988501000e1b4c3b481811b9606646e382cd00e234ec060828920fa01bc6eb811309060f7c00a826b0642449c6e64181800e1b4c6e581991b8e0b34098850100e234ec2078dd704d20602003c0711a76372c0cc8dc705120304074806f0022001c0b681772dc201ea003cdcb0332371c098850106420b340388d3b0512030424782f303f6370c08092690e7e35dc003917d0e550bce06080e900e234ec02d82fd04d2375c20782f2833301bc00881992e1205b2179d14700021cfa0ccc131018203440b381991ba6145c28c9226833304c40b381771b96030407480d100e234ec0cc86d32c5e5c0a0ccc13102ce05dc6e58501018203a406880711a761da46e696df03424eac6ec8dc5051658bc2f8833c8303123c3b480c101d201c469d805b07ca0f9c207800f02021c143db4131818204c46e9806f002205d40b7906f02ee034c06881811b8e06642eb958c8333030407480712eea34ea0c0c06f00225c240ba413180de00440b7973700de00440ba816f20de05dc19080c101d2034c0388d3b0262375c08081111b8607046e5833b06720cfc19a8dc71b9e538414482cd03f21754b424131830204c46e5418180e234ec037801102de05d4060810d2e6504c603884a100de00440b780c105ea5ce408940c18cba06046eb83f10262374c03481990182371c16680711a760a24841801105e6372404c8dd1007e105411986ef0db6024c3a08dd50936039c17592091bb90bce0c08dd707e206640608dc7059a01c469d82892106016c048876d0dae3744119c03f082a5c420c0c1810262374c24b806900e234ec0cc80c11b8e0a2484180110602156c90f8dc91ba200fc119877f0dae1c9403a832720c908ce1d981311ba6125c11985d507fa0e8c1798dd51bba004403483010ab6487c6e4861b07e2110c231914a853307dc6e1423385e637546ee81311ba6125c00880690602156c90f8dc90c3603046e3823303320b340388d3b05121c84391909105310c061798dd5012604c46e9849707e201a40cc80c11b8e0b340388d3b0512420c008830126fe18442014301833203046e382cd21060bcc6ea809300e234ec02d83f10dea1e0c6ee91ab0e7604c46e9849705120ecc2ea83fd07460c02308c3f1033203046e382cd00e234ec144908300b601bc008906721160014190832520be1cc46df455b840e373a1d9c13107650bce0988dd30ab603040cc86111b9e0fc46e382cd00e234ec14490830baa0bcc202917b040e40a2179c0c1002204c46e980692136066417a8ddd0c220bcc6e783af0136125c1f88dc7059a420c0379017204e1404bab8dbf0a2e49ac01a80371bb618446e781311ba6405c1f88199210603046e382cd0a025d5c6df86b1040e145c1d7849700e234ec144805b203e194c432905e8ca701bc008817702da0cd46e646118262374c1d7849707e201a40388d3b033203046e382892106004490f8dc91bb6)))) (q (q (ReplayFast.packedGroup 6 0x55cc35290812da543ce0759280891b123485650e79dea163c7e250e58c861bd2870cfe9249d43463428726a19314ec5dd50c78a7a333a861c2d905aa3ca285cc835267142d6340868721d142be349868d1715052e348868d19bd050e0a1814b00691976189865c901707d4405433d8a920cf2853c48f2f01428e0fb96cca12f112cb53509183ee42ba802c02f20091c4e0ff8712a11712249a94fb988423ee2843c1110dd5420e24196b4a0e70ae4a7e461b8d42186a837c109291500360d5800c85cf082c17350678b6a58f2832c0eb2c55417e01c9656a0b7153cb2f5059892a479a491c49d1245411e0be93c4a077140c8f0471d885e1c726f2c08d1bc9077e10781dea0570c4cabf502981f2464a806c2db214d401600e95888d2f1a3434b50038b5a53927f8c31129793f862b4945a815702ac9ed4fb9892e43e27dbcc331f2b15ec6244f7580aa411a775c1fd2c7d040e15e81029cef0d8406780d1234e50dc0908db29b4f084490f4da58842452a6d0c67f27250bce1798da7082210342048da485e70bcc6d08417082636aa6d0cfb708323682179c2f31f7139b69a88f949cd305340a28b189bbb10c49aa4ddb9b22376684f8fa09baf0bb41404dd5879214ecb384dd3898e47126e8c2f5094219b22d2c5970b4616926e7c42d26a9373621392629b971dcc2f04dc98432028a6e3c2770491371691886aa9b87190c3a74da3880e368a6e0d5b1058d36fe269851a9b5b14fc8794da38b2e1762179c2f31f9134ce6d18d2d0c9634ca6d1c63d0c8634aa6cacd311a7218ec69b4d859dd63a8c0bf8d949ad70a140778d6a9b0715ac22a95849af704a418c4d778c6a356e31782eb0cc534ee9528668995b16a4a564c19ad5245fa5c1c2ab04911c9e1a8835305da1c9a5b9cecb1d0a05fc6ba4aaf887e4b8c30e4a9786fa0c3c8e74a89847240ea53dc7e50f92541a508c749063d12b625680ef08dd282e24184b2940f01141e89621014127de2ca866f253e18c24a3c5312a310eae29883aa928b437c12e4873a0a20c62425d517185a0f0c637483f829a5132405c1851705201e26a894c900b17a4b0647edada24b040b4923a8faf36942338da28fab1f543eb8a888fd345fc1fd47d7952e1f541e08a7a8fab4de454b47ad8c7a543a3c7d007086a125422c477f891648aa3bdc1ed00a207aa39fc05500a607ba39ec125285d1cee2e5916d0b5a512a39bd17f07fd1cc65b994f1190d1cae5798ae70b0a2b92159c033055a0acc17591848e5316e40604721808a03b491181ca8e3b06acb5e4705809e021a381c2a305891bd625586688d871eec3a192d50b851afe7a88f27050e36f235bc58f1af51976a3a91fd06fa049c938835682c7058c18794008cab1aac864828e8ca70f242e045cf8b52173a328c255156d186e2d983f70bfd1846ab9971e8c0f19c427745f187e64c92201c5490805156e04d806705de51da28cc53b1415100e299853d19590fc674e8e5502f6363a1f1c57b19ad0f7627e855887b70cf45088529143d0ece18795ae86db57341b68e290312356a1b6c18302fa353a19ec53b140d0ce64fb853b14050a5e14b8a14864f19fc3438350864b55c43184301a76a167ca5342fd85a24432179cda7082a36b214cc5972bfd0a5e99a8e7684db153c8e842698c7619a2119c4570c5d06667a68181864a3aea0aec43d277d0406b3c82c10c724ada062c2a30c690306227863480f702d423d40718d0a19f41a7406f85e24932008c0f906d9003602691768017159488540078cb6198c24e8634800b025405a9460800711248ca4001800a0c840058dc7000e36fc00080c1000641646e297472ec9000e00283210016371c0038dbf00e234ec0068dc302fe000406380c101d2372c16580031b92374c7f085d52ee90016038800d000203040028dcb02260b4414b40058016371c00080071b7e03040378dcf000a3724ba38dc5046e0572002c06f1b9e002c6e38005000e36fc0388d3b001a370c0bf80c101d208fc0088dc1225e00dc01e8dc5056e096a037c0c10222375c0058dc7000a001c6df80711a7600346e1817f0002031c06180e905ba49046ee80750da647d49af40119b664812005cdcd00020b646e782cd24b5001600080051b8e0b3416c80c4800b00346e18001018e030406580711a7600440028dcf059e5d9c6e58dd70caa0662002c001018e0012001c001059e373c1658dc905a237741668dc72dfa3fc2000c0c10002000c00584850201000e03d8dcb00e234ec14480031b8d002e000807100f60304089848b1baa370c2478dd3000e36fc69d81811b8e002c36986fd20fa5cc480b91e50a021754aef87f08017002c0374181801603040689703000e36fc0388d3b02fe01ec6e580c101d219440058001091e374cbb78fe0800701ec6e5800100e234ec00196e280f700042478dd30182034c06880112c9237746ed85e72011002e00083210016371c24280071b7e03040388d3b1bae04040888dc30fda372a005c0c100e234ec0018dc5090a375c08081111b86372c14586b6800708dc06080d104fa376c97e85e928ba374a000c00b0002371c0018005adfa001c6df80c101d203440388d3b0502416c6e2828b1b96376c088810d0bde375c6e18dd32eda4622001c00b000e36fc0388d3b000a001c6df80030532003611480c08007) (q (ReplayFast.packedGroup 6 0x30c063815b036a3bfc711919b1cdd056e027815f010a4bac08580c31c1e013c0af808501a2499c38282370262479c88280e902160c84000800b0186031c0bb808d02b638cc78181170922055a0adc08d02be1c148828177046e013c0988321010a042c07492eb067612440ad433b83ee423c08b8e54818f01ac0d481ab1bb5030e005804f02be021406892670e0a08dc09885d502ee0c846fc80c302be4bac3828e19036a3822061c23702be013c0988705220a021407480d124ce1754000800b090605dc190808d07ce030c0d581b5018e38bc08b8157840a423a063c48303ee423c08b8e508187120c0bb83211de607dc84781171cc606a47c7400b82be1c1400581b5201644141d08063009e057c04280d124ce032c11b813123ce178c3518df68017002c027815f046e04c488287052e2a06a474f400b809e057c11b813120164414b134001809e057c382823702620c84805910525d6000400580c3018e486c0cf8fb1059e3dda061c0c305a238847e88efd233606ac73540c39eee3b646ff81ab1c95002e0af900b0002013c04280d124ce018c11b813123ce178c85b86a302164bac293800b1d82030c0ab82dd05a23da20abc58b1f99031e75982d11d21030e11b804f02be04c404280d124ce1a8c8828705243643541a08f450375002e065830f0d1239347a94001a16e030c027815f010a03449338705046e04c42ea81770642042c88292eb0676002c063815b00023c1c0d58e37022e3bd420181568003057c9758705220a013c042810b046e04c4190815b01a2499c2ea8001035206ac7d44001864200048cd87fb1c36100e6e587068003000473283e7a02217820adcfdb1e0638940d5919b1ce1031e06380c302ee0c84283815b0e0e1dcc1f2930f081a3f12005c33b009e057c04280d124ce1c1411b8131018617540bb83210216402c168800b0a0e3dcc20684091ee1002e168833b00c6013c0af808501a2499c38280cb046e04c48f383e70bc61a8c190810b201644149758de3068248247268e0708063d14760847706c2002a703c15f0e0a44149758dfd835607c26fcc40704c9378e16882dd1bfa3b5c7b6919b0356392219dc15f0e0a402c19d82dd05a2378c6fc921b033e3db26fcc04f02be0214068926700c6032c11b813123ce178c351900b1d2a3a3c6fbc3412cd639347f185549bc70cec168804f02be0214085900b220a149c73a82d105ba057c02780850216402c882921b1ed6164476b433b82be402c6f18e9706763d9a6f1c15f0e0a031c1678df91bc6486c19d8f869bc737dc027815f010a03449338705019608dc09891e70bc61a8c2ea810b220a4bac75c8de31d4e103486a8341037646247a283a31d6a39ec8c78eac9bf3067c0da8ea29bef3af490d8fb487cf013c0af808501a2499c382823702620c84805910525d659e41f38df71d123a2c19d819f1f5137de6fc82d705a23b446fb8f55233606ac7214df99c0e0b2c7ad8df91daa06ac8cd8e449c0f3dfc7038edf0356466c7274e8b82be402c7448e8a87cf013c0af808501a2499c2f1823702621a8c2ea870502ee042c06980cb2016018c1f38e891eb23a2e74582cb1d2d3d66027815f010a034493385e3046e04c435180cb0e0a018c1a281670d123d4e7f18c249d13057c80582dd05ae0b44744921b1ea50f9e06380c30642141c0ad87070ee60f9c1f283a307521034ab9920908c23f5c16b8f589ee747840ad4265840a142cb4390a6801f5b1400782649e8b026c34483b523113b6e7de846b1c410ece1d983651fd53b06317920a80173ddc7b98f791ef63b04232800a8f2b10fc3ca4eb18d2242ba749cfe309f9393663a957a8807380c76d919b1c990f6e20183da86f7349c2bb8d0482bf08dc7588e9306f65cb411b804f00c64e6c13e815f04be035c8e3961e86f73a4c758837b273608dcac883592b72587a1bdce93234d07fe0ff837b0ea61c340e44e939d623a4c11b959127363d148594e93809e41fa4a3c691128d39d67498e750b223a52905d3c905854826344920589c6138401a51f59f52199c7b151f38a762a6a8d3c2372e5941fe11b907e9d63013c83d80d124ce08dc75885f38bd217ccb0f4eb19d6217e48f94eb1ac36013c83d80d124ce08dc8d34e7b8dc642a41f08eb10b2239ea8d3d1a704bd47ce027907b01a2499c11b85f52c3d392e8cd8e4aa3cf08dc9c1825ea3c31244bc1433b833a0cecb0d51cf8b5643dc6bb46078f2e181a1f7c68f07dd4716062849d237d46de029825e99cb33942bd8d24a35b16e41508630a3570a8c16151a78c164e0a2fcc42b2e8217bc01985f901a209f28d0d083202346848a94ea9a0223aa28cfc5770aea30fa30ec4650c39467696e91b72a05464e8f286328f4f2c0c58787a7163d3a060fd82051d0145f68be8f010b162222098c13101094626031804d2ce545f62c68888a2f705040f451779f5657cc79e50ef890e43ba8b5c53d19a5451e22a856ea28b0384067830680eb00ec079818500e944f628094f70a6627ca6cacd331b2943f684590fd12cd44de1518902a25f53dc50f8547187944b605c944aa24f165c9675123889e4652888c7e90c114436aca84f6a2170a842dc8248a21312ac33651078a76410a882c1070de1440eab980350b724b6a880c59f2a0d43fe24e8458a1ef19648ca508181ae) (ReplayFast.packedGroup 6 0x44ba06dd2530de903360e9917a80d300649d7893d053e4812033d5b303e101960218231013e43149ce4063823e05ba02cd57d02dd00963eb8d3e80470e941e84019905e009406e885100b2008c00c886d029d016602c802501ba054a02cc02501ba2184428882f00b2207c2a480630a9a2164034806700ca4ccc1c9834d10923ffc3fb879701b5018e032806306da0e646ab405981be01642fc932280b3037c250802500ca018c011801900b20694066881f04320db4308814e8433207c01180190a4e17cc0a78859266604ec10b87ae834b00940a9c15306b5037e06f80251092054e42788350b99037e06f8331105d037e02c85f3004a033434986ab0fee1d0c190840500d2019c03280630046006440a885901ba207c0a7835b02760fc47298e291ca2391c6a78e3f2866120c0a9804901fa0b3437740dd8bf20162066c02510c101664288025804a242401295390d6e069401287fb111e206406f80cd120a130402c935511e901667ff87ff0f6a1ff43658549034a01a4032806300b21bd425596b109264e5410c80dd00220a2413390a91ac2429c6d5481387363c423fdc82f034a009435285cd11591ade3fd802500ca018c35b881b0a02204c2aa83ab11f21fdc263879709de04cc4af481b804a23f401281a500d2019441a852509b624042bb890c8ff700943fd882b117623f23fdc501105d1ade012882a8b9b019c032830f06fa0d5a012c025106a57b441745a59aca163c6c7438f87220d5a143c35b0741009601282870b4a20bc91c838f114e15dc44c45a5905e16940128227108a169414389950d2622cc49a45a5850e169441c88d48b4b20bc0128227050e16942a48fff0aee1fdc3cb806900ca48e449280db81b61314a4e45a591b615dc91c8832871f01a40338065105e173435291d5071e3b1a143c8f100d201942bb88c92a86136c06dc8350a4900960118019004a17e40a7835b2666036c422403d807a58e206ec06700c603740bf86b681bb019c032858f1d0d036e2bb8833265620a2012c5f90032008c0a781f1105e534441a80db00d2019401280dd057647f47f584db23a90376033806501ba0e6c1ca834c81bb01a403380650b4a0e4440d40258032008c0a7882f106a0374066806900ce0194012830704b60a1c3fd881b86ae1a1c8ea47fb86fa4ca2143c06700c61fec1438d4b050a3532143c287051638f23fdc06700c638e46a482891c751e9e2058ef88f23158422c4611a17220ba2fec68f0c7637122fdc0b9058d17e60348065274620ba2fad0711dd517ce2a6882e8b9b01a403380651b4247522d2c06700c635ba252c5a10b4912461458d7c880708a4a3143e78d0e48141a3c2ab06d50cee19d8db511d23f2a1a0c62f0c6a0bacb1d42e985d242d219dc81b2d7236ba13bc277174e12ac5da4277894e12bc5e342658c7e129433442418c3a19a2106c5af046e1732098c04d0109031e04b93d280fb4bac06382790262042418380850036013403e8157836207c203ec07d00c6055c1fd95d902ce088c0dd41578bf2125c113917c8263031c13c832125d601f42fd85f900c6055c1a38131020e445c0d8820d010a006c073847f092e3eac7b28e131cb23e9c750824105a2023408b82050a0a42b2098c0c704ee17d42fe8131018e055c975807d0bf2099215fc497098109961a383211c263964750919b1dd109061208e0f01fa37ea120c0ef01e23d820abd0b3018d04c6026918901960212063d2eb00fa17f42fd80010bf241bcb0e82bf018e0fec0ab82410742445c27f90010261090683785fb00024bacb0e82bf0bea0bb413d801f010a033c1c586310389055e0d8850d2cea0e82098cf911f463eac7b28e59242a3e9a063c0e501a65c1203ec5f50bf600042fc81a9035e06d497580c7003e01f484281310d0e0d64837961d04f603941fd91d109b6487431883650982055a0afd0172329056e24d932d202d04c6063801f036a06742fe971f066609ec072851f07f5031e03180850196034c1fd80c7005e137c3088130818f06a404280d30212033c06592eb035e0004031803504825c7c11f82bf07f617d42fd84db0c62031a0abc2bf08ee1e9c0ab888915de2c0431e95ce82af22247ee85911e11031e0f481c51fd50006027823702be02140689267000217e4b96400b9f8e3f3c2038fd88003013c11b815f010a034493385f3046e013c0af8131010a034493385d50e0a05dc085910525d6479c0008f590016031c0ab815b0b2239e20adc3e70b22377a0abc40d06420992063c5d502ee0c842c68e7d1de21024132400b809e057c042800102164414005858d1df1002e0af800125d6441400585911bd1002e000804f02be402c04280e9220a002c77e8ed91dde121c333841308d60114061c4b30f221b84050400b8b2200060af8705018600040d481ab1f2d0006061815f25d61c140008e1f036a382a000c0c70186002c000804f02be02143828237026205dc19080e9220a02340ad8e311dfa045c243815682b7031c061800b00ba013c0af92eb046e04c43828085000205dc19080e903ee056c7358e5f090e11ac8c6415b83ee023408b8939211e121c76d40c78186002c027815f010a1c1411b81310642042c88292eb1c3a3f2477c81ab2336399a061c00b009e057c975823702621c1404280d124ce479c190810b220a))) (q (ReplayFast.packedGroup 6 0x7c270fc03511aa31d270ec30f2405386e0e28aea941f14ec2a48a0e9c3307145774e0fac524ed2706c6ad0fee1e5c3a19413063d381e8f58ac10d650b86170827c9bff034407284be952714ec5494dfb828a13f26fcc5ab2ab90c9693883249bef23542e54de982d20d5a170c2e10581378e2988bcc995f14c465741bd837a44140dd497bab7625ec2e585af0285377e82095468873000421c4a098a7628226edd26b0581374626985249b97136cac14db1837606fc0a380849b4f136caa54da189aa1a226c1d12b08f935f641988d698530bd46144a938a622a4a1c4c2dd05a23db21c3c3870712039a618c687068a149227cc683120213e2415c30f105530a616091b70585307e29885491441307621e91c29837125c3f44b6b8a9214c450e482b90560d9a57bc30f06ce56841ab4af58aee48e468149f7a392051401a488da056565a1c2c38501cd207e1f9905a899f137447843e787ce16fc0e284cf07ce369c2df888d103d224682289b6911b15dc9d68afa903f55e44468577103e2bea446caf70be62bd2377c36f13ed18768fa8fa08c2348cc60a43e7899e35f43fe86cb0fee1f3c3dd87f51b4e1a342df888d07ce1bbc483889118b61664a508611183e12e418586c7098a13f4a808149029a051430e86a111e2213c1fb888f087a510c8d881d708a20a5453bc369080621b230ec60d0cb64ff430e8fdc91231a344488c550b2e1f52425cc5b0b321f5688a8a7e8ddf0f9c37785270faa052427f47d5a2b653da377c3e70b7e133c3ea85bf099e369c6be87fd07ce1bbc448861706b63e9c2ae84d31b0629f412a94ab25991bbe1f385bf099e369c6be87fd0d962234306884b05461bbc05c96a525724e841cf839b072a07b4ac096768ddf35f43fe86cb111a212c25c86ee90974e1432d8fab275a3684822835a8ddf35f4151953f0dde1f561138149208a4cac6d046ef81120d6c6c98f571f46024437784ab18351bbe07b87f51fd21ff43e587f70f76190c2cb91f726924f54242950700920dcc1b886ee87cf133c6be87f71b4e16fc1f38c2d0a7630b43e787bb23be212c9df80b9087a1f5462a889118b64a448d8824b292d1f56a4393d104961c0c62d43e7899e35f43fe87f70f76369c2df83e70faa22446c195ce8fab14ec53b946918510f9e2df84cf1b4e35f43fb87fd0d9622343dd87d511222dac1138c31183a18448fd8a7d02660f9a618ca77280a30aa60ec7bb23be4de4a028c1c96d7185c5b3c55f16330d6c7d34891a2be30c23eac7bb0d1a2dac17a8891270a2c6433484a126aa2d9ca3487d496d71a3433594dd0c8612845b348918546418495c824b290e22425b3d355112330a42f98c1a911b2dac446889116ce36be335874f0cd20b3c07e95fc9b5721b44424c318546230ca9f8c309b4f133c2df85770af6310491c8c3498b3230c618c6570cb221b4aa480e6899f16fc6288b6f1afa1fdc3dd8dab18b21e8c3498daf1862369c58192cd252204cc62e84fd0d0e13542678c489b5f36ac62c8da716064b347fc923f252204cc2ca83c918ba46fc6118659103536ae2cb93a71505133e46182a30b62473432b865922c25acc0e1843d099e30fa5b3c6390c8618f45b388c316d1369e12a8a828a4747b426d8523230d36862bb8fb68a47157cac0851d8a4614741fb91e4903302e40f645bf976e16fc5d78bb90aee2eb48ee813310324b322dfcbb715be2ebc5d48bb5169e2ee434c830b21821fdc3fa85bf175a38ac3e787fb174e02e49df92c5087a2ecc31e95308b7f1e8c26486c72be216fc1e486c30fae2e9a6c1c63d0d6d207e81a894d103e1a0c24c93588faf04cc3eb4d7d8d5643043498b6e9ac3195c32c80e69aaf0b0c80c91b69a9b45fc80f47cd8f721f34a874d4b89a623c26a4c4a12ba5350e0e788ac88cf35246a1846708ca38226a1cf8b08d63832012c0251b6211942358d429a93383c7ce84691f19019e03381ee98a713f427f84d30ab930be6e893549653384c01c80eb22612c666bc94af18a5265634186872221257e10894fe92b300e449343e786164b2a00cc01907cd250600c8e92818f006406349398032482249ac0192409249600c8e4c921b0064881490980323dd20a1c0190285241600c90809203006473448fd8032360a47cc0191b4d20fe00c883e8e7b006439e48f580322c62478c01916511fb600c87ec800b006400248e98032426a141c019050501be00c806e91b70064b5148d780323c4a46ac019238d232600c93f891770064a2748b380325742442c019110922b600c95d8914f0064ac5489980325182112c0190449223e00c953291130064ad2486d8032458a430c0192aa5216600c957290a30064a18484f803253ca424c01929f5211600c90fa907300648d4483580324692073c01901cd00d600c8034906700647f1482f8f9e1f1a308d29104961842415d5a106a120a606f91be903f113ca6a90349037006405c91fb26aa4efc84c81ee9033095453048158cea194a3fdd49911ad1f5e05c93bf03de10f44a047d38b62571a3d7c0b905891ade36587d30cd518469aa93bf0bf617e608894548bef00bca7a45f3a93250322e6c2a3296203121f8c01903ae4a2422b94fa87334ba427e436d92b254da198c6a10ab90866617952b189d069600c92052bc600d20a9c68901bf00642fb40dda27a) (q (ReplayFast.packedGroup 6 0x275a34fc69f17121a6c5cd469f8d3a1a7c67749bd8a9214c44de4d738a9214c44d14aab9e9a3c94ad68285227e3df20bfcec91d0605fc6b94a9395262aac2948a9c81b7036cb5845238d4238dc1f985229bd756ac6314c719f323e447458e70843331c410c4de19f5e00d2500d1cd03ca1c0a4f8ca0113e1351e6f58e031a8e37cc6f0936b1c2936ee7838f4f1b763af47bf936b1f693abe75783669f5f24d481542b381be0acc01a42339ae2026406f823300693eb61349053282d3d162cb85da9bc719a42508f449acf14ec6f147a79ace4cbc20a87a6942728142f98a129cd34f247344ea58b6218c47fe86009b3b05fc7524d99946e28ec31e8a3e9b2f02cc03340dd8a4e456c06e46298b7218a2208c4111b323672208cfad1b2e10447d74d99882e10246cc5077a8aa11ea314c0df0c5202646b8507187ea35da7d8d2a7126a15b26b2cd651f623b82837c1d709c2115c2b8504199f63f3c31d93d52b7d40be8f885c29f773eec9fd93fe9ee31a1c7b84fff8b6e0ace1598fe29f97034406986628c53196c06f862901ae3ffa0abc0bb02ad3f0eb3f8545279d3eee66893e9199910361548fe28017002c7e58fc3081a3eea7e5c41308123f2a815c45707710fa61d783e91aed32461dc83e907da35da638cc711922330280fcffd0c05406e31a8f0f0c5d32461e083c7192131c61e183c718e130862578c209f63102c7714e679cce0ee26cecd9d08163ec2808c5e90c61403629d8cd0a00b14ec6374637893618da7ffc5b71ae2406c3314fe3889a18d27edc1e708f5347e31d8d1e9faf45ac51f4dcba18e28ea6aecdcb1aba461a7eac39f03d93f466c98ee902fe3a827e7c3e31a1e15d46784fcd973a1ab27e4d02f260a15d467e4fc58d021a1c28f84270a493ef65ce86aa9e973f747a58fd5201a3f2a7dbc0df1ef13e7630b8f9c952b15dc54a4e61a2be39827d0ce2d01bd39b67e98e6d1b793e762af83f91f4d3e2e32d8ea31f553d6e30b8f5a9edb1a8447a86089ccf510c018845e9cc316c4267d3f7099e00d26aad3471cc2102c7334d519aa235526d4c5b12d6510667b68419082e104c6da44199b5210647e14f8988ea479419d4f878a8e15144d74d859d4636127b6cfc71fb210546dc4c2198be12ac61041999f660664ac749f193e212ac4f34eafab420d326afd017249226026aec45101cd103e2078d748a5f35747578f891abd037629780dc9d473db47514a01894e12bc5004f5b9b1e16fa297d4f70a5d060e79d81831d09216e42d8f5a9ef73e8c7c8846b1c25103e79a840f1e713de600386309e5b405c2f389809e2b0434ae24f0f85d60ab26b8c6310c66026c06f449189224cf46b882891e29124679684911e1d169e15b85a69eef125cb324e25a2fe406c3f442f185e238926a2d19f1f6d350695e92909a7f34fc6a284071a813db69c48f6c9d5f10542058eae9cdb103c7ee4d8f9f46364c20a8f909a7718f469d4d699cda35a49b48d8e8a5f151c2978a1e9eeb12e41794f739b263e8c2078f989ee31a141dc4f5b9eb63e3a7b6d3fd18c13da63068faa993f129c64f4d69a68635a27b3c0e52155197e172865e9eb736442058f969d474f8462e4e8d9d463a743338e8c94f729ec37a4c2d8a7615146164f5991aa216496d4f55829a477271dd5c31c753d4ea4486aa9e8b1f3c9f395309e37484c47a88d69e2717ec3d782df85be43a2784c1d5006913e627c94b289871514a5a84c31fcd3c0e2aa8f3a9dff19d42784815902a57c277ec4ab0dea5ac4336849305a207ec83b481d903a509c12c89408faf1f5c8214ef9a5d635d277ad457277d3bc62cc8e759cea4a42777c59f0c96541a76fc0390e311cd68dc953123620b5c39a4edb975214d45e64c658a62319276cc63d2551004635e80109daf0c749484ed5826613fa768c5a92d653b1e2af851a8d83182c3604ec180e6364275cce7903ae534275ac089260e4b5ca854eb38c1e3e9a756c81d0ba23a9e0a6814511a93a7e0399566985f30bc2fd4e978c7a54b49ee8e95aa4a19a2749cbf90ff62f12748c4af04d13a3e31d86f49d175af4744c40b1b253a1e10d90629cfb4cd478d4e75849639d26d1c63b1b4609a247ec0eb11f930c63408c3080d34a9c03445f38a7617ca73dc0eb2c8121ee305887a8be3182c2f84e7980624012174c35d05d120fe27a883e9ad70b346b54e6f8ac259ba180c64b0601252e16890ee91fb01144a542d589b623f211ac2d504692c067378b0091b753e446d4885a9f2221273ac7af2a6a4efa738cf911f32101c7d14e6f8a8a55e24cac67f132939ae1fb92209cd3594c3014e65816a015a731c3f70c11397e93c84db11e1393e0e28ae89c9b16cc1f684e12cb1392e4c391b912e1392615e91fe9c8b136c7224b7b8a7614c45bd4e4587e61a8488d947b0a4a1544ac04d1f8c7a347a360c3f32b6a16a436085f09c87015427f4ca98a7614c46544caf8a7632ba71ec421077138c63478e309c771a0c6fd88d487c715dc1f14cc98a76332271cc53b16f928262a48a089b7f1a841f9854d1b7d38de6e584db264e5312719c53b170917c635085f09c631a443498b869c5f039413d4c1d983a472a714c5751a0d09b60a1826c9c4b19841c541d9926a07642b84479817607c2170d27105c110e621c9324816302c423c4e2380a601540f84e21844a) (ReplayFast.packedGroup 6 0xcac0e2815506de2c8c9ad814d07e2549a05dc011017606e659f8255290e2d1205dc1570022131c8228149293e089c35381eb0176481c0dc85530c2616fca8086872b6e1cdc25d8dc6898f055c23cd0450292089c99591188503375cb604157973a00440ab923d26f6090e12182550a762922121c5c723ee332486087f70d8613ac58b4157973a1aa43fe86cb02ae29640c0ca5514a2190c78341578022090c9d0860f29be49940ab835b1f3a3e447d396c11f46156405d84290a02384c8d08f9882af004430793a10302055c1cd96c0848700445ce86a90ffa1b2c30784c705020d6cb27961d04fe58341218630850300443078177044e11e45558551050202ec6fe42819e220a0413f80e51bfe00cc8c04aab9efa3c947e38f052db201240fd8db90e3202ec713447980222e7435487fd0d96131c30783e7097211e455585551b8e143428894731e2206d4b274aab89723f64257830088f312e4113860f08f215546e384db23ca15aa23cc4b90c1e11e4005961d2c1a464a0c0cfa71e4a3d34ad6838d2c8e06740c08fb288f33e9cad68aab08f137a6b5492f29b8f0cec0da8e708a5b3b6c296955096eb17bc6184b4b82d21c9a535c5771909227e8f491dd02861572308c05906a10046a2285cf002218442f681c5288a00448ae94eb171217b45a5469789aa47740f0856c89231a0c75384fc802312441ca85ed1c0e0044248837d1b8d1246248801107362dd2248ce0705824a6416380b31c7217b49388295113e44ac0088de90d2e15641ed86a9092229aa6f4ce390ba21a943428de9216938e614f8d631131381e2f6889f2c022d2a44fce07072a0044703837d113e17b46e34a6b8fee29b43e78a6b2a0629ba703c01106b22dd4859489f802217b40e28e071ace227a703c3590d4a059c2e8868321a1371e6e382c09be74ea43528eae9b8f17442d7959a99af0d640a48227293e02ec0e04cb38a62151461f4b8f803a05340334b758ba2174c7a3807096c3077c0f54b558622371a5a9c4cf006a1a1c1fb85249697225c357489f8d2e1aa444bc7fd0d96131e0e284c71c31055e0d5815691270df4acd489182ce06ea3abc2212bf10046008861111210046008875716a600442f6875716b21abc3fe86cb26de2d523abc011215e2d2c3ab8b611c66173c8608e390ffa190caa24757802217b444890af16961abc3fb87fd0ffe1e5c3e786cb0f6a227c5ba93ef27ba18f417a82cf040e470433482c106ea03f424282950eae472c0648893087e225a5bacb8516f222a44528b9510e23bf244fc89d16fe227c5ba8ba1171e50b477e4b4b974615dc5c848918bda004430fc1c515a5004600885ed0c3e29bc34986ab0ffa1b2c44885cf1be5187e65980110c3e17b45a586930d561fd47f485d1288a173c34285af0b5a569c66b82f5058e0b04059829511320dbc7868e0707de2b12786cacb0aee2ac266bc6ab0ffa1b2c3368dc519ae4fbc31d8ac499af12ac5454cb380222d2c5678c678aee2aca5a5d0b70c3d22465368a7314c63b64530461f8bda07140088a42898f386c5768e8f15c1004600885ed098e18440e2861f22ba53ac5c4461f8a6215242a2889115f1131e2f68011098e18469438eac899b149c8f444cb91aa1742263c6930d521ff436581c51c322bb4570927b15e50c065998577169509361198d6123590046008853b0bda42e48568693049a004418085cf278e18441e5c57718cd0c0634986ab0ffa1b2c3fb87cf1f76371433482f51d260b04701829518d63fec659424d8bda42e40088693200a30b42e7853b199632dc663843f04ce0c048064011a15a17442d48595218e1a4c35487fd0f961fdc3e785ed0022187c7dd829528de3712008c6930d521fdc18585d10b2a1fbc2d48683217217b433e9473288a431c2648011190a380c6414011899a132c26384c90d260c2c35487f50e9658143ff87b50ffa1b2c3fb87970f0e1d0c66b83cb09d20c7c12696b122121bd48dd81fb0926004266bc4f3063a3c3478c8f2104ce0d6c2a88cd68c23423c8538610a1ab32ec93d8cb4a18f17b485c86930d521fdc18585d10b2a16a43f786930d521ff43e590c70992431466850c79a3234447778d0aa18b15dc65b50b9a15a42de94385ed1cf242bc2e890b58b5e235405995caa15b17b485a90b715c614ec85650b78bda3862856caed0d261aa457090ad0ff942d62f681c4a15f075cb0385d0a15b2bcc365927a8fb71ff436587f70f0e1f6a855d22f24f5429e254908ea137154c219835b1add426608482c6a11f537417a82c705824bacb0e93711e214216b4990f291931a844645081889e4d646bb8cc5893211d23edc7db0dea10f4662507f8bce401c4c04233815a02cc6b08232998b18e44c0461f9f76187c5bf8cc52a0e2a62597d271165d414e29f90cca05702b4a0e4fb590a211f27d7c24311aa035c13e4f7fa25640b41614f4f944a10fc5014633a3ca4bfc3194f2d8892039a783ca470dea29523e6c7cd25213af65328a690be6298a724c0531c9139fe2a48e7e9d2712ac6364a4b949615d45264e8b94ca37545314b57978e2fec2f98bd6905f10fc4174b5596ae2d447478b549d075874b3c4e378c163cb270ace9317a920be95d882f2a11380e94994892a1137ce5378a6d14d63a3c5314aa189922a82677c4c70a524a8a5c4c5490a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd49d6863f1a0e10fca7791b52d6207ec02290ec925305248228227265638a4674423380ae02ec11985231372215612a885518e6327429d8ff690ab09543fd85991e923fe465786931c660df418794c70a92284a3fdc5f3199908ce05d805700222af4649897312ea348c661853b0d5e1fdc3fe87ff0f2e1b2c3da8d250dea4424b588efd0c8218fc17c81fb10e24c84b6e40578176015c5838bcb017608cc02b8b070a46304453984ab04aa4b3409987fb05ea4e5429384fe8ff74a1c16082c7054202cc4a04523979617cc5ed42338176015c0088b0717fd02ee00890c10fee1eec3fd82330176148c5238815a1821ff436587f715b649ec53682550d8604cc8ee87378aee2fba291d0c10fee1eec537881515b6290205dcbfb178243043fe86cb017508ce3fd90c10ffa1b2c3fb878700ae08cc39b881510aa4a1c5318255290e1b0c2918bc290ab4a1c88486f505ea18e416391ad013a02cc8da8833087a18bc27e814501bd20565e390c10ffa1ddc3fb87870f76106c5378bb504aa24a2291c1330202477427e82a109b2365c419423380ae1fec86087fd0d961fdc00887370a462eec75e8b57116e095452494870d86089c5e1813302020a842bb8bbf03e2087c11981d503d5148e00890c10ffa1b2c3fb87870d1a06045eb8ebd0dea442488a863905ea165416385230c5d1cde02b87fb00222f0486087fd0d961fdc3c38bfb0dea442431c864305ea2fdc39b82c68ff743043fb87bb00ae004458387fb102a25b442a825525221b0c09991dd14d525b686087fd0d961fdc3e787bb0d1a25b42cc94a12a7a44541208a7f22ba15ec554496da1821ff436587770fee1e1c3dd896d08361bd432193ad0aee33646218dbf1a1121de43b94c30a9236fc518496da1821ff43bb87f70f0e1eec563841b04aa316c494c6c3026645748ee8cfa902b20542bb93ad1901205686087fd0d9625b42bb93ad1a011fee02b8b0721821fdc3dd881514122c141e6d0c10ffa1b2c3fb868d030228a486087f70f7606043fe86cb0d1a2a6450687fb125624a412a9115221215fc37a85c70d86166c2ce82d105f216041e68135038d282686087f70f76089c504885504aa1b0c099932b0aee2a1a504d0c10ffa1b2c3fb868d03022824514c59924f63aaa504d0c10fee06043fe86cb1532332c12a86c302664cac2bb90d4902b2c1c86087f70f2e1a340088815141228a44fe8c69285a5274a8e8c809453282486087ff0f6a1ff436587f70f2e25b46908a292d622aac10b8eb8902b00445838815191e32349f7857705ea0b1c64080b300d120560bb8011160e43043fe86cb102a32fc93d8cbc902b43043ff87b50ffa1b2c3fb8787102a25b693d8a4e902b348440a896c949f2bd4672496d9a4225b45274b07a0c21c0c9f580950166173443691c50d0a037c0e991cc949343043fb82551492274a582c85504aa4a4436189ff027631b256dd0c10fee1a340c08e8b27ea2f52543cc85280a2a1a555cd0110e232f2528c0c5238a1162527c53b1df9291e42a8a4184aa4a445e24855a1821fd47f487fd0d961a345468a8b10aa214c8f593ef0c7a3a520c0c7bb030127063498b8490ef14c42a48a1a902b46ec48c47fb993617cc66545cd854617341b495e1093a350a120c63d04811cde8ca8523813a10f48da44bb87823a7a23cc295183902ee93d8bf880af015c25d948d01761cdca438b4515e60c3cb4781c5166e36a452043f1879255b43fd4057897602ec34683f100ae291c88a8ae10b2a5a3ca59881480af015c521968f08f1015e86087f70f761a3412a91150d86171c2ca867502660f0c8ee84fd09a621dc291872b09fa134c33f929523ba43043fe872d0fee1e8c3c3837d23fa51d40e781c515ee070c155826324e22504147806b00ae02740548d610c5e10f42b391b5166521de57c858515f520565848575160d148e2a98cd68837449c20d43f1817643043fb84bb07e243043fb87bb04aa171c29183c915c25a3c40a452395c65a3c29144bb80222cfc05d8011138212ea263c643255112ee43b8879161643043ff87b50ffa1b2c3fb8797162a4dec25d887115d25a3c59640bb898e02ec52c8a43275a11e62bb8a4c817700442638a4f0176095456e8b0f0d261aac3fb86c32baa04cc1e184ff23ba2c0c2a69568817700442638a4f21821fdc05d82550d8604cc8ee88148177004405d84c7149e43043fb87fd0eee1e1c3dd85d508f2106c2df8dbf0af62b9220dc545094e0f0ca9e85770af611b4222841a88f3004405d84c708f20d6c5288dbf275a4462528c61709724a3c7d14a4f967e27065748577275a2cb24dcca9f0be62a42263c011098e29648608a4f07e21fda263c011098e2cfc39bcb0f0be62c7a263c0110176131c86087f70ffe1ed43468737042e089cb0089c1160a26e412a8a4982761b0a4e0cdd52d622c6a39bd0c10fee1a3439b8dd504aa2b843618133265620562bb8b088e6f43043fb825515c61b0c099932b0a4715dc58944c7898e43043fb8797162a270429b88711646148c59644c782ee43043ff87b50ffa1b2c9bd8879161621dc25dcefd16750fc63dd8a47149206061e4881482af0f242e340bb8176296486087fd0d96060205dc011037202ec0ab8b9d00220d6c1f882550c1e3c721f8d0c10fea1d2c4e08adb16720c2c5748267065e) (ReplayFast.packedGroup 6 0xd7c3fb90c12c050d7e0e287bb2522095419cc53b14c90c062cc86af1e920bbc31e948c85df1fdc3fe86cb1bc5090e085904c81774a4405d40cd802e16f419c80cd044e4a8409c8397102904e6113835b0452088412e96691e2a19bc291960d0c1e593c52c839714b629fcb3b40cd867216f412e8017019a1a0c2d888150ff60e44307837f02723c744338a58819b5aac00b833905de0c040668b010486148c06880af1f69090e5ce923d04850c061c081cf07e25414aac40cd802e0bbc0a383392cd216f412e86ef0a4602bc81e81f1019a204c31c830105ea21541d0836f1cee0d7c3a7883f14b200d412a8929100a3c7242ac2f502ee064c0d681a9022612dc30b8ebb1e0a3c94713820500861c62409d18510aa18c2377c01706720bbc0a388950dde005c19c82ef028e204c44ac0d1015e3f2c7bc80cd230a21561558034902716f430786af0fea005c1778147067259a4337960d10262154a6f900890ab16f412e88551e2206d47928f4d050a3df242ac5bd04ba296454a8a5b10aa154479288678aee544a42ac3e315425212409c5bd0c1e09741f3808510261fdc52c92c915290bbe19c80170b7a0d6cb008f9d07e20bbc3078523015e40f405581f103a6053a291cd610cdd0bbe1778fa687e345141c083a085df3ba42c78fa3096e2144217866f06fe568c1778a7f2ab50ce62de825d10d60ce411383f106b65804341867d0b620e7ca39860f2c9e148a19cc86b067221520a3c1472a29215642a886b002e087c9ac8657079a02bc9624855802e420410f48158b7216dc3428365000a18b423d47fb889e54da180c6af0ffa1b2c33583008ddf19bc6b086ef074221b4b4a8cc48ddf402414196988cdf18c431795631e59148e577886715a621a4579889515d50fc61148221002e087c2279359018235844598d770ade078c95f43cd889e4d641e68d611aed0ce600b821f0d06113cb08954d03aa0ce405a80de879b113c0e8856e8797416431a901b0c5e0a9c24c8d610cc50ce60f881ed02420ca69628fea843f2b9c2bb8af2802f015c12580170a4e087c19c8ff90652411475843398cde1aac3fb8ed50d850ca67fc868d139d087e00b8329043e0ce48648a0910aa2a4210fc0570496087c2cc8a4f15b628241e6432980ae092c00b85bd049a292419483392192089c9668133265629442ca85b1173a3fe2194c0570496005c2de824d1492087c2ca866f0d561fdc3fe86c303021b2c0998329044e24bc37a86390c620aec0f8432987b639fc91c8a50843f4f3451840178b7a015c126939f0496292435787f70f764a4436181331e92165410f91dd09fa134c1948017193a2a1c2c28c7a802f005c4b6881518110ca65288067057618d4318849d2b31087e02b824b0b7a292435787f71e9219bc2ca94870d8604cc3dd9291049a4e7c1e58329043e293c5048e14843f089c10f932b14a1087e2918577043d093601993f0843f49d41138bbf1786087c0f88db304990ca61e5817700ae092c35787f70f764a443cb85bd14920fc47a48595065224bc66543298ffa1b2c37a832915561ac449943cb80ae092c35787f70d861eec94887f51fd216f4524835b1f3a10143fd8f490b8e166c2ce86ef079627fa377c047026a04ec4898911206d0f2e50989d305461bbc1e547fb80ae092c35787f70f764a443ff87b50ffa1b2c3cb85bd14920fc47a48595160a0f343fd492f925e2ab2582d2a1155a5ac437a82170c7256c415d8630955b2f5c66891c505462ab457ad53f10d90ce62a48338912b1a342bf8643164250541038dc509620dc483143298fea1d2c3fb94991556017402f832911290f2e4e183cb21821fdc3cb8af513fe21c464249c39656270a57ad0c10fee2c1c151824b06d21b0c0eb8577027627ea556c2a306d2075c8624aab8ffe1ed43fe86cb0fee1e1c8dd8efc83b3076444c4a7fab0205b418b836694d71eec9488c0c949f1fec64e4a4984ba015a442ce330a8a14c45b7915d171507661558884816316c4523844f212e43dc8ca80c1054200d40ec8d6110a202c2399d0c10fee1eec94885990ffa1b2c3e78aef0c7a4fbca02965b04a21ccc3344a47816e4b124e7cff91e921a4c2a489ce94830a8c3774a319ff23d243498e3294530f1c8294a0da3ee43843dc49b9862a24a2278c3c909e1235e2d888d6928f00b46ae49298b722e0a0ecc01d03b12486822950090ef009ca0f45b58b6a2d52206c5b7081920fe2db8fe28eb7135c27b4721828a20fa21cc60b087119ce94a8e2089f3118c73741d981aa07620d2d2a703490a0607291ce846707d439041399bae183c09c90552c9d04e630782808177521c5a04057802202ec02b82331252005c5488921193a09542cc8947290e44547a4813918fe3264349852709f22de200bc01714e604e612a8c0d0b32251c7a48be90a9241144f24017802e21944318acb159e04e42988549155a41144d8413989561abc9ca87fd0ffe1b2c3da8efd0dea5ac4320863f03f63a1a00bc255002e16649488f491ff21f0c29386730e923b5418f401784aa521c69a898d131e12ac9668133137221dc51c86af1e924e5409a81390ffa166c2ce82f70d96005c37a875b2c2526e6822822719ee4cacade4929957a2ffc6498d2312ea25cc69284ab125228bc2a486af272a1fdc3fe87ff05ee0be43c386cb0f6a)) (q (ReplayFast.packedGroup 6 0x5040f540cd8892331205dd4471fd5005e09c82290442005c06680bb10aa1fdc3e793bf26aa570c21e849511d222b495c85fb052a0a74ab1824b23621a5c39b8a6a8273033400b80bb017247ec0a2826124ee21543fe86cb0fee4efc9aa849502724b142268035054246b495c863905ea4024843866b1b7e33ea09cd355277e12548fd8133017207b493b8139039e22b42fd824b0d8504e69aa93bf092a04e48ae966509824ae42fd80d120f104e69aa91fb277e516438e84f52d4a02e40f69581028a49dca8084051b9e108409c86a703720e6c95c85fb047239a20dccee91b263f447508e1303ee256209ccf132032242418c92f2817702ec06680170b7a06e40e2839729f204e434185b72392076209cc39729f204e20dcc86b002e02ec1148221019a16f4108935b09fa477434184d900ce02d44a081b9079611d422480e7054e35c42ad825d262d084600b80bb045203340f3821108f64b1423e84490982457439542118176079c00b80cd0372457423e847b092a50420dcc2110e662bca05dc017019a098493b85bd017645740dc83e704924574822935b0486051406f8813052e36a4427844d1cd50a5e14b8fcb0dd5092600b80cd037202ec8ae85bd07ce134c822826124ee4d6c27b814501be0acc1218249209a11f423a8af303ca112414b86a120ce49ac0738d710c721d3c1b782150a260d6c6b442978c1a3e22124d25f04920794194424983da40f41e542438486020a0dcc1c5037102ee00b80cd04c249dc05d8249038a20540ec84d7089a3244a80428787da0fa2130c14d2a29092612480cd23ba1caa124c01703723ffc0669277029a051401a824920ce037c0a4960f10aa1ff436580bb04c219fc26a8287042a079423e84a124be0a5c3e984231d490a1e93b95b703da40f441a83cb2d31098600b81b91ffe033493b814d028a00d4124906701be0524b0788550ffa1b2c05d950109ee201c130821503ca11f4250842d08420a1c14bc6390cd233ea143d01f0c6109867f588512d3220d2124c0170372033493b814d028a037c0a480bb0b7a092427a8af31712098407080e30cc6183c7ef4261802e03340dc8145029a49dc06f8249029202ecadb81ed207a0f2c23a844901ce568c14342498d4e0d04227872a84232c9c2bd8b48837321545768af3002e0bbc57740bb819a49dc00b836f0cc202ec0dc81c5100e0e042d88523207a39dc31886390e9e2b7460f830b292649f20dcc0bb019a49dc00b8f6720ba0c0448081b9079a1caa0dcc0cd06020bc47588661137a098405d80cd24ee005c0a2814d12022bb4a8c824b037219fc340950109ee08441c591f905da092401a8e4d07da180c84d8a4a84233ac433089bd0d522bb4066801724ee02eca8c824b037219fca8084f705e21fd47f482612c160dbc10881ed07220e5414b847315de3a348f59492852f11d4216938c837324040a6814505e20984b0581b905da0e2c10881ed26ba0d7427a835b22560a5a1aec8730d1106e6300860903724c5c41941b9aa02109c27b40bb819a49dc00b86a7017607141bf81b92a2a07ac85e81d31f6d06e60a2814d01be3de4155835d1066054a05dc6a70cc20dbc06692770b7a3d9c05d839122862bac0dc90bd2c6a07ac27a8eb3183e370c5b541b98c621a0c34291c91bf6054a05dc01706de198457580cd09ce118c2de8d791d6226f435487f70f7602ec3fa8fe915da2bbc2fe91eb037119860669277002e0524a75949f028e07ac4af80af0dde19840e281d31f42148a377c017019a05240f590bd028e53ac33081c503a60dfc7d08f788cc303340a4830183d6257c18045fd8092165c71887fd0d961f2c5768aef0c7617f41f78da304d2176416580fd00460bec3a08764860356dc27e40cd802e0c0411380cd0b7a198442a87f7073e16f42fd824b273e0934914912d23b61bba42ad0c10d5e1aac34988848ddf1eec94886c327da2f52330c227254208841ad8f9d07e20c0c45688510892555a1f8c0b925720a747da4301802e033405c81ed0dde198433e8683002e03348fd80b903da048404b85bd10aa0e8417a830307e2173478981cf03ae0c0443387fb90a24d522e6c24d12110fc62de8017019a47ec05c8855074207b404b85cd07e1198600b80cd017207b433086efa17a5502330c017019a02e40f680970b7a19840e781d706020d7c37783a105ea0c0c7da886686bf17348d54301817247ec180835f0f0350f4a254661802e033405c91fb03da048404b84630b7a0fc43fd817706be359c37783a106061e04330967b0c1e3ba47098f8503f203b489980a48cc31984141940f2aad219e61693c727de573a377c85523f50d7e0bb91fb01720d7c30b8ddd080a373c377885587364ae42fd823923451feead8814f003e572a1f8c017019a02e40f680970b7a0c042938d671cfe0fc41d0830506060b540ef81bf1b624e8c800935487e30fc48fd4301817247ec180817706be185c6ee840507e2373c377cd91100638421f8c39b257217ec15091a286bf05dc1af8fa71dd23e1470981ab03f21c6401c8d9286bf05dc0d481ad1e0a3ecc7138db903f23b7a180d1fb017207b409095b1029e5604b0c835b1f3a1ebc9f593bf26aa00dcb0e829d11d207cc180842d1cfa3b9a180cee91fa21c6470942ef8c7a0bba066c0cd1c32071457680170602) (q (ReplayFast.packedGroup 6 0xdf48fe82ab061e02a452b835900e25a2c6bb94df216502a68fe82a9061e569cb45947506fa1a8c2d8968f01520d64a63816305e20d440e990b3044e41cc18394df2e760444344949f03e213940ca90d3076a45fc23d85ed086a015c30840a9ad161a8c2d880a901565a3c8fe82ab061e569ca3a837d0d1217a412e80570cde20ac1ce9195025e073c03d8d61006a20cc057943d03e119be12e8057061e569c03d84ce8bd31a8c2d891fd05560c3cad3837d130245b42f482f115ee0e74267861d9c4623ec02b40a9ad1e02ac2d886a323fa0aac18795a72d1651d434480a903c2079423d86012b6217b44534601829a20ca054d475061e16c405591952d1e47f415595a7039e358411481f1015224947e440aba8ea0c3c2d886a30d1204bc8fe82ab2b4e4bcc01a82a92d1602ac18389232d1e073c33788e90c3a4b6c300839d1c46015c7e4461da00e248c27288ff04ba436cad8804f10f60e746b483f90abe18742ec48ff80ae4dbc453d601114e2cf458e8b0d29b62cd2453d4bb167902ae8fe89232d1e16c4351830f2b4e5a2c1be80d30d124bccacc81d9015608a413083f90abe388ca2293711fbe3c943ead48d167d189655d8a9d159a2b4445389ae8bb3318462f87d5176a18942ec8bb5038a095c12c8577188a2ed44838935127918960138afe8bb32ed462f801108c643043fe87cb0fee1f3c34685d10b2a16a42d58c551d46316c0e285d90aee15ec3d790fd052a189247dc5ed276d212e31c874e8fab0f9c4258c4d18c22bfc34686ab0fea3fa43ea8bb514825792425cc610d1a212c626464b86b2192a2ffc24b00ad057e61d8c3f0bfe30d40af8c37187a1854498916d1871192e1878b2f15ed17fe5d5815f187e30dc2cb85ff187229e412a85c30f721f147778b63061e192a2ffcc3d002e5a2c57c415f8bfe057c61d45ff987a17fc3f287f9218230fa2ffc5ff0c72305c9b38a79187a30ec59d85e90d460c842d488ff11f619ac33482f705f230fcafe8fec982f2be461d8b630bfe18e461e92930ffa1b2c33484a126aa1bd460b467b872e22622ffc5ff15f2230c5d545ff94f230ec61c85ff05f20bdc57c8c7f16c60c2c6468c350b320954a028c3f0f7e18f434c8bab0cf635042628563127a30ca646cbab288a09640348d4498ff23fc47d8321187e18f461e90c10e9e1ff410386cb2bf619a22ffcc39187630fc9f78c3c82bf30fc61e83e70c2e0c8486087fd0d9631fc31c86430c7a30dc61c85b10d46057c2ff4c7f91fe23ec6d74c6984b2095c01a4c6583d63f5a0b6c16f111205b2616c23b1af53086030809309121db260ec2cd050a4e025c7c22f1ad60a14b444b8b83e207b409096189713144c0b8455ba2ca156a5c1d27f0b990ac60e282b087730ee41fb950096472c8c66a8ce88f4b473434280c48b8316647f987a50f7a17025b5c3c325524ac42e34b57a2aa0a0492346b78c761ada5aac5ab255635dc06689808bbb165c2ee4b418a922d025a5c74910021aaa5a0c53b13412cee2f392489417101c5054b398eba1202595c6fd0ed2142c24796c307752c9eac08551240d17de2fb901896473354714440b9de63bec2058d6c964344aca858088962b382c69e840b1c112c4e02d80611b192c3e0a68e64961712643314b05886613da3b2c67f0ec92b6e27a84349593123c79a4aad9caa39442038e529543026c04c938d1315293e52785ca8b6b0a7c2da4a958cae240a143c60b2c2e0a1cbb48980950f13742924a7f8922172a535d42714b717b4ae54a57a4e256441b24a538d0616b45184a4fa2d206da525d5b5006a09642e94a318d4a21645a58034920b05a4439890504f9284e12c9444847f095c11f4a0d8d064f5c4194a09a5d611da439c6a510e50ec6b0b83ff076215aa4ffd6172ca211d24e7c6a90ffa1b2c7d6434189b60d024dec5ab1ef10d062d5834092db1354a5294b692bf16ac9ac4325846e0c924acc5b11ffa40424a2c5770e6124be30980852d8116de35185b69253183c78b4913813a07c2488cff52b6d229e52b8a7123fa5a2c14a8ac90b32596c45387d1156a1e6443848a7ad1e29c20aec15d2815225612a8a52911b095452a47cda0ee12e231bc5b11ac2039c31b86088c97192c50692010f9922168fb8643214a1a543dd82d90fc619a43358581297d08661fc855f0432180c25c8fc090e70c4cae0486b9aaa354222fd2f308bd219e05a92c490ab0a1c42a48618b620fdc42ac44d07711d96341868711191d6ead0935c8e6f47740a6814501be37822a0c541267d1cce22693be8ddf1d6c430814d09fd1bae254950c8d2f089c0a34611897215543084341889e0d02330cca30792334a308c219184a3f04301cc21193e317a300c30f06fa47f4a3a81c5039e074c87a92710d4636a42d886108bfb14ec63245b7a902047cacb455b861e3c6a291cd610c6101be6b88635093a01ba1f6c1672c1204c40dd43e9a5d61bc41e6c10b08f90f2e1f9942a85ab0b544a388a686bb02cc5c7423f8b6a0c4411f910a8653169c859414389aa425c7f8814309f90c06343892485e30df49d442ef928a17ea176d4b903b20ace2268474854f074c1b54297889a00d20d9c1b3035a47ea124cd93210a384a0d2d3270349090e04b8fd52531084622685b7290507ae29d93c2837312dc82641418c12109c300413983a6) (ReplayFast.packedGroup 6 0x2a479c80551ade3ccc82f90cf22a504a6094851305cd19be01f89268c5b202c75f4625872e3cc22bec501210512ce0548f3901a6162c79d80a31e6a3cf421384b3167610044ca901c8967109c288850d1a99028e06780d101a602a479c858f1d9620e46f785e9019e034406980a91e72163c76588391bde041c6ba803900b60434795848509ca03a43ef86e30dd242a436b879320be12cc17b80a30afa420c799461daabe417a308c4651e6517a62358f3287170e2c1d044e589ca3cca1c5c0cf01a2032c4278859071513960548f39082a35d408384e38b1e3b2a208cf391e6a101c799440b833e3a12054c0e9020a042c6f78d750072102c2088077256a02a479f81111e56042c6ba81051bde102c20890f32abe00e40748077080a179c30a44cb9e7611862c68eca8823043c76581fb01d2435c205c10b1aea04146f78039011a043c76581111e56033c0bb818b16e6061479d8e3f00c6047c28085130a1e145479a8ac903f6104420586d30ed245647994411821635d40878ecb03163cec5b980cf02ee061471f80630a264ad2205c05b0216044407480cb00f2557c6b7842d121217641d182f70d8902a62058f3b02223cac1688639021635d402d81051bde02340878ecb01d2033c24981fb25f21edc85486d70e2e3cf421680a9256a0874085810f01a6033c0bb8b730a26455a054cd751d9641940bb8b73030a38fc03185010a2602a479a440b9e66044479582d1021635d402d81051bde00e4046810f1d9603a420b83790da6124c0fd87b687130d8479442a59d9635d45b98185226a38fa106c20d054905762cc80b908fa12840ae4355889e2d5a182c0b9258907e649a8fa5006907560ea84e32c2106feb3481c482eb02cc16340bb90b20d52052c0b909ca17a423084cb04b2095c9df9355092a02941138229044222b407392b9053602ec0f7817500620ed49848dcf282105d627285e90996096412b8035264e44b205dc0bb2d423c22052c4cb08c24d549df849504ae09642f484e5017247ec40c81211fc231a4b5080a524524c2443b8dcf22e23faa052c0b9099617a48fd8819024231a4b50825904ae139423093bf1fc24d5484f84950b9202949558dcf037205d4456820f073606fa0bac3af23f6206495c88f9074242cc0c993a30d4e1a241b196a8814b5a949df83af10323f848fd812126aa125405c84630c2a0c1495c89230982497c07494191cee0d8c2ad83a1099e05d4b0e81b3184a599c6a38dbb011a02941c486df1a8a124c208840b03f21eda182c3050981132e2f484e50bf63ab41cf91fb103204843088697099518468fd881901721e04a1381d714b511862f484610ba517a604d93be88c356ec525846123f6048440c446188c20e7c95c4461ab76292c12c95b509ca17a407293bf264e11822f4c67b048d139627291fb103204842f6969b0e6631a2272c39f0452088495c829d277e23a49aa43818512353a1a8d1bd05461a147bc43239a620c8c602857713863432191cd2d180a2d0c1918b9b06de0dfc1c08d310d320d4468e84e51a5634cc8f588110d96184414a93d90bd2501c62b45e9887a25f42f486f5192d18466028577275e34322f4c8512aad139615189bc86a33014698837f16860d441518f790d0a0dac0eb85771a190d466968d3106462e6c34c836f1a5647ac40687bb06a10f962e2879d1dfd0d46a028ac286470c8c602433d8c1e3eaa191d68f1a1a15dc69842d98af62a8a142c6e526e9094e1d384690efe546c05041638122459a055c071038902a68ac83e51f26175c79940758452039a038c0710b5617448fe82ab015202ac03885ab00ea1a941878a572d160df41878219073a089c7574075861e295cad3837d0cba0bc4325839d1c3e4b6430e4071815647f4155830f0152295cb45947506fa0c84307825d00ae01c478e8f1f07360e744948ec901f2465c3ac871f00ea19741ab820f1e3e3b240fc8815043a0c8c2a48f2480eb19fc34586a5129a1aac3fb87bb1f9e47dc591407181565a2c12e8057015247f4155830f14ae0aa4ad3947506fa01c41a683571d9a0d641cd839d0cfa1a940e9860f00ea472405a833d0ab22e2c0cc4075806a204c58582b280e302acb45825d00ae47f4155830f2b4e51d409380750d4a56840388697052d01d6a3a80ab2d16097402b80a90c1e118c8fe82ab061e295c1be832105e20d641cd839d02c63d047978ecf232e1d543a986d70dc24eec6fa912b1e2235fc03a81e51c81058e19081631ede3bb41428c1d1ad641f470b86d32256367c03a81e51cb9058e19082d902c6081c1ba416384ba0c843aa87530e4a1b849c08c1d1e22094c76e912b1b6e3812055c16301550866711825a82c70df48fe82ab061e02a452b86a506ae05ac32e8163060e569c1cd839d043218b434492db124a0c8c28b8e2306a207c4a8a90590bd10d46b0c85ed0c1e3c443124219a3fa0aac18780a914ae058c183839d07360df4352835706a205ac32e82a92b4e139434492db124a0c8c31785171c4601ec58585e9171608622f4d12b043310d42f6821889cb0df48fe82ab061e02a452b86a506ae197428095a72d160c842d5881501be40fc307825d114e45748ad814d1642180c25c85131e223d2a1a8d1fd061e4b6426d862d0ad50c1e1be830f1be5058e187837d298e02aeb478fc880e3)))) (q (q (ReplayFast.packedGroup 6 0xac40528616830f01e40c58f3882fb01e479c8177223e0164765817d222e38fa0bec0791e7205dc0998f3b02fa3a1427f800903de049cac095a1060e019c1fc84db084a4b02004c0791e720164765817703ce38fc0c38463016a11cc79b8f33074e00246ba9307202610142128f3b1e6a12244a1875f0ed214cc1ef400980f23ce40c384731e6e118c02c8ecb03c63afc0f38e3f023208041cb839f1e623cac2458565059e03d4004418780f23ce425c80791e72016476581e71c7e061c6ba818903933cec0c5c42d1e79061e03c8f3902ee4c1c0a7c4311e7901e60a78f350906018403c84a100b23b2c0bb81e703c638fc75f8119030e35d420780f702f606247428f3b0416080479983a5072e3cc40c583df0a0205cc3b283dc8317023c3b590a90e1a1db491a81cb05923cfc2b28839093a3cda0c3d08900f1053e03c8177225601e402c8ecb029e079c71f414f9aea3ccc02c8ecb02ee05ec0c48e851e76082c289814f02d7109c79e414fab423afc0b98765082a405c0af8f370ae615947ca407980f23cca094ca0f1b95030e07880c280f305dc0518079080a10540448d7480f301e402c839f1d9501e603c8d751bde061c3b180791aea3cac6f781870dae417c1458d6f0c3a42a402d846b008a0234250814f01363cdc23b8129074e23dc0b583d11e6a14f42138f3a830f11ac37187de829f3cac6ba805b08d6011404680591d9605dc85486d720be18746b7828b025238fc02a814f02d63cd40c3818f0a2e144c984418780b63a140c18427040a252c79f8dcd16760e8c26e851107a616f42e6416b9c7e016476583a509060f8484183d30d3614042cb818f23de078474287c71d7e07f44a58f44829f38fc02d8031022a047c0908e8503063afc0fe894b1e7e373479a83a509060f8484183d30d3612948178f4482530164765818902f63cec742814f1e6a109c094851305ce00c4095901d07fd053e1d2908307a614042de939f05cd01e66f780791e7905061738e8480f305dc0518089086610ac79d8ef71e6901660bb80a300b235d403c8e8502f2444c71f40e388d6281a03cc0591aea05dc03c8e3f030e02a679d80a9085e12ca06ad12b1bdd02a6051808880f301646ba80a30101016610b817700d606140c58b731c7e3cec08f805900f2144c5c4816f0b6e038c2008421096501e602c806b042e062c79d81851c7e2dcc0bb81410152084c1b380e101aa07ec08f80f300d63ccc95a816b02e20c842ac8ebf1592085c0f684e704263cc40708f3503f603cc02d81ff0392053c01f821301e601ac11c82110daa01e46b782b92289084610b87610046118c92a83a083ff139c79a83a5007e3cc40fd80f300b601ac8ac81ff0ed61dcc0a787610dba08e41ea807904aa3c2a0b5c06b256a3ccc7988ebf15923cd408f805b0a02143c28a816b1bde01440ff815324d65c82054c14100d6085c0c58f3b15923cd402c81851c7e2dcc08f80f302ee028c152816f0d4a14042879575015237bc04a805111e22354a66854d1e664ad401f91590ee61b7403c85cd125d02a675f8ac91e6a07ec0798039023e05bc280808f00b6028c1568f3322b2094c3b590a901523cda0a0c06b042e062c79d8ac903f6061471f8b7301e605dc0f28def2b42140479a803902823cdc1568f3312ce11a49a04141811a5684280820f00b6028c1568f3322b21dac85480a98dc21db48a982c911d23ce202cc06b042e062c79d81fb030a38fc5b980f300b605dc05186870d021a140548def011a00e4122832106860c3c1888f311e660ab40a08f35159201641088ebf03be083cad0918711d214048d08f38842300e40fd80f304a6084479b405981c20b2402c876d0a0242a48ac42119e6200e402d8211055e072679490c303910abe04686271e7e027c16e86c88283047c289816f2b42035475f82531e6e0ebcb0b901712120504785862700ca3ca2156cf33007201ac20292b50a26405cad08f3704a63afa122c0a91bde01ac10b818b1e76061471f8b73023e03cc0bb960f1712140479a8ac9256a0846799816b807245643b586e1013d02a6035821703163cec0fd81851c7e2dcc08f80f300b605dc0548213041e3afc0b5960f17122b2479a8501011e3cc407180e100a20254342868703fe091401a83a3256a0f7c854876d059e0b747958f3f24aa0ae4157862b0422157c1dc866283ff3cd479486bb2e6a004c85492b507bd05ae1078ebf011e084c79880e100a202540fd8321061e0c4442c816b07463ec40a78f29218607245ee85651e6e0ebc79a8ac9256a1b120e4c08f0b06023c0e481ff0e22161a0a7c217055a0ae41d040a980a20254342868116e6047c0bb82a500b20d0c1878311017614042898f3103ca053c1d18f3515923afc390808f256a0f7c85497350eda3ca416e86271e7d028e0518ecb015212ce2c78f388147028c37180cf01a2034c41c8def01523ce4086d1531e65028e0868e3f019e034406988391bde041c6ba84b309ca1b5c832817b03123a1479d812901463cd2086c0cf01a2034c41c8def020e35d401c84b30d021a1c27280a91e72032c091867b021a08ec48483a304be16f4799846b22a658841e9410d819e034406988391bde041c6ba8039021a02a479c84e501d235bc82f86d50dc217a4050467b821a033c06880d3107237bc0838d7509ca) (q (ReplayFast.packedGroup 6 0x19679982ad075e126c03282331d7e08040068e3f023207fc6f78f3b0012450437b86fd0e16411c0e58e850ac211642398f390b220a92156cf3b1e6a003471f82331d7e0464004811f1e65019621e806484a7125412942a5a1763b2a142c42b1e79094e23984be84a30e7c795423383fe37bc79d81e308c107fe265843d00ca08cc009842503fd08ce7998f351e7608cc1228e85001a084471f42459e76003471f80090146082c0cb8083003a05bc79991d12d7508ce0a780128423411c811903a840b163479d41ff8146126c260412388463cf2086c421202e065437f86e1093610840518da50246504476540659e763cdc086806483eb003471f820b041e18b4765410d9e7635d40518495097e003471f803b0012118c2398def1e66105c08e40e3ad1a01da009cf39001a38fc00480a31e6645cc6ba801308263cec79e9183063a3c2a009cf391e66454c36f875d0dc642a400491731aea003471f8041034e3cec00984e901c607d479a8429021a405c0af8f370aea12020fad1530dc61d8c85486df08d6023403083a5210617841e986b50d360944186906c81c7003471f811702323a1475f819f262256842be8f348027454c37186fb01e201040718013027d069e8a986e30df603c427591410026038a061c483018504360ca86ff0dc20432061c46b080e030a0cac00d1c7e002428085132d223a12092cd750012028c7999173024a3ce20c7c0a3229657aa0c5c00d1c7e5774810828482b3118c0068e3f08e6048c7998def0dc61b8404680ed0e02062c75f815926225cbc74285012bb9062e0068e3f0012046411985751dd63a140cf911e8313577474241599e6a01840068e3f0012028c56481fb017e1bb4ace82c91d0a083c4744123801a38fc2318473277237ba08fd03b274a450205fc5010a1601e4ad08e848103045c1dd40798a06142c2058f3a807f10a40d88088804710a40cf9156801b0024051800d080a008c799803f00f2118c2398def008a04746ba842501023cd474280bf01422cac36f40bf801a008c004840500f2118c01f84731bde3ccc022811d1aea109479a871d1e76028c0408e850a0e02fc076930f1d961dbc0f09021023d047683280eb22dd01e6011817d007f008c00681c91e7a028c01f80811aea3cdc011800d080a00242118f35023a37bc2818078823b079c230403f9e6e008c0068e851e7a10b421184311e763cd46ba85071e6600fc0068405001223f46f781e703ca3b2c75f85f506f101663b486fd07be004c0ac40239e72138c79c8f330046445c6ba40238012079c8b98dee801b3ccc02c80230abe06ac6ba803f034e3b2c07981951d0a155428085270266002400680770da61b5437e876121461fc4009811d024616f49a683d508c613bc25c879d1e721ffc7f28602801b016479980a3001a4ad40c3c2bf1e71016602c81238c2e3cf202cc02300b23ccc79d8d75082e00fc612850100122c0440194271bde511404a8051057a436c39e8f2b1e5203d416580770da61b6c3b4874105f6558430a85d50d42048c9c7890907ee3cd2098c0ed0439048e09180230b524fdc6128f0280b3028c098402380463cec02c80658b163ce2011c0591e72139c0518f33030e154c03284630046444c6ba4023801a002401f96810daa1d84011816b1e69061e02c8f390012061c23194c10a9e27c20c3c0591e723ccc00684e70012061c2a781ab1aea00fcb4086d50ec2008c1e88f35074e405c79b418780b23ce4799800d09ce002405195d71aea00fcb4086d30daa1bf43b0802307a23cd400983a71e6e405c4fa85010a2616040ac8e84801b028c20384151e6a00346ba406580ca016479c80090aa615344fc84ab1439019679980591e72139c0048501298210140b58f35074a061c0c48d75007e0194b4041898aa6028c88941879e66154c20280a308d637bc0f380511d96079475f818720f635d20c3c1f5001219ba0c1d68108ca0e9c032d3370da9016602c84b9029201940c185530a9a470c0b8418380b205f6051812482e3002450a4125892a12fa08fceeb1d7d01e6b46906480b3052423180591d9601e479984f70cfe1a1c26981250eca05c4742811f02fa053c6ba417d880a3cec23184e7007e0de436986d50dfa1d841e880130a0a1fc208fcf3b00125af460d8f3510b627aa03cc4e701461c746ba8f3301e601e408f82bf2569047e0798079007e002403b86d30daa1bf43b0802307a23cd41d18013092e0fec28085130fe23a1203cc03f0012101421080771e6a1b543b0802280b301640c58065a2ba00248f48a1480b3504424a8fda801305dc02c8ecb00f23ce40be8d75030e3cec0c181891c7e063c83a86a500120fe42699565282100260bb80591d9601e479c80091bde05f46ba81870306082c79d81891c7e0194795818f023e078475f81ff1e621c4c79488b322ba3cfc9148f0b1ade0bf20ffc0591d9605f46ba81871e76062471f80a30306082c0f08ebf20ea00246f7803901d601e479c838311d23cdc1298f3280cb0164765817d1aea061c0c18f3b031238fc0c790750d4a047c10580091bde03ac03c8f3902ee028c1c98f31267655944228f2922ba01949148f0a830f01e479c80091bde05f46ba803901d6028c0c384c10972039423f8497092a12642318f351e6e02841d486df0eba110c79e86192566) (ReplayFast.packedGroup 6 0xa4000835b0d4a21640098356801b00c40148001009e0034352816910b20d5c1ac916d225640b4009c02f11260b0c71a400d801a05841ad400d89be147c017867d2c3d0026799800d1c7e012c79d84eb001200fc6ba80651e6e004c011803b080a060c0918f388097008c0b58012804700fc6ba801301463ccc0118415030d008e0258f33007e35d400980090146008c0ca90210db25a040c340239e66004c0328f370146008c231846522963ce2011c009001a38fc7998f3b09d600fc0328f37074e35d401d80231d960f443af87670eba1b743bf90651d7e078c6f7404b80963ce402c80a30981012e0328f371e6600fc6ba800900950166799803f1aea004c0328f370012125c79c804b882a5a040af86d30aea2ce201fc013050a003471f8f3300ca3cdc0258f3908ca00fc79d84eb082601645048c1480b300fc00684fe807f004c0118ecb014600fa025c0650026109424b80231d96028c8a5914908f5004e0118ecb1e6a012c009805900ee053c1224077832e447a02ccd75256a003471f805900ca3cdc79a80231d9600244b387730dba360407a8250802710440118ecb002637bc79c804b00f203dc03b407980ca3cdc02c8f3512ce1dcc36e80231d96004c6f7804b001a38fc0048d8100ef42ec6ba40598a02008c765804b0416089c0b995a10eca15b40b8404b9e6a3a14285804b001a38fc0328f371e6a008c76580590dfe1df4370908b0aca3afc0f18def0082029a02cce85001a38fc0118ecb00125a0c312404b801a38fc742811700ca3cdc79a8489001201dc79c8f3308d237bc02592b50395012e0068e3f022e019479b848900463b2c004804b03c6404c75f8f3b03fa1024283914100b21bda03bc0650c223cda011c4b303f6019479b800d1c7e00247998047015208140118405085e10846ba8f3501e601dc36b8c20804708140548f3300ca3cdc0068e3f01aa02f403c8def01da11a49dc86e30dbe1b842ba87010692038caee805b1e6a3a146ba8497032a083c011407981aa081405481fb00ca3cdc0068e3f021a3cd40508c2100f21c0405f92b480f302a40068e3f1e66011c0fd80651e6e00240508c2121521b5c03c40bd817a02a40328f371e660e9c0068e3f008e122c0fd8009021a3cd40508c2101c642a436b877d08820f0403cc07712ce01e46ba410d81460afa071c0a900ca3cdc24581fb0126018405086ec81ab02f410280651e6e3ccc1d3800d1c7e002475f856512a61c3c38a87010f061dfc2318469078237bc4058d7526ca3a140c78eea817b003471f8f33008e019479b800901aa3afc08c8565017a04fa06ac2050152019479b8f33074e003471f8047091607ec04980a30972130423184971e6a0184050876d0dda1c043b186e107a24ee495a8def017f4d9405f8188817b35644a940a98146035428080bd1aea038c03c964d1e6901e628180790151038e212842f1e6a140c79d40bd81aa02f40918f350a06072205ec06b01aa140403280bd256a3cf424b84010bce17ac79f91950fd20b7416b8f3105d23ca205ec06b023a035428082c9001a3ccc10b80a3017a3cd424b9151005a039c07181b72b52155a05ec009017a0b240328f370916462c2ea8b0b1e7e191c2ec40e380ca3cdc10795f503e9035605e800d1c7e3ccc02380651e6e00240868e8501aa35d408a811d023e3cd495a80e2823f0b2405184970a264544200802d22ea3cf479885e705ba3cfa08ecd751e66085c0068e3f00123cec0e084eb082e13fc4f44115801a38fc799804700ca3cdc2458009080a01dc369876922b23cd4210820481ab0354217820481ab0434742811d1e560b247998065001a38fc08f811502323afc04b820f01aa1fcc0ef8f35230e057c0b78409033e3cea08fc10d1d0a0474795811f1e520b5c8438f3e823f0434742811d1e560b24799800d1c7e002404c90871e7e0b7479882130fe63cd408f8f3b033e07fa08ec0a3059e0b2c1688f311e523cfc04c9128821b3ccc0068e3f2bba04346ba818b1bde4bac0068e3f022e019479b848b0012101421281cb1e69043681086d9017a003471f8f33008e0024051806b00ee4ad420282be81ab025c05182c901ce126479f82dd05ae0e2479840a181da03cc77c8dee80cb043406a8def01423b2c0068e3f00263ccc0238065001205f423181591aea4ad408e410d81aa37bc086801281ab03542398f390142138a06ac0a11d9605f425940a1814602846f7825300ca3ce406a81251e6a05ac80b412580123ccc0928d752d021b743c986d30ed21b5c07b805b01aa02846f780650bc2050474282e7024e082c00e8ebf011e08042418f330136028c3b682c901ce127479f81630c8e0b447948a0b1e56118c928414180ca03540a080091e6604946ba96810da61bf41dd4141801a38fc08a8117028104960508def00ca06c489540d59e66019400481250da65a046ba81b101a904962808f3300ca1da437e9083032a3cd206ac0d5014301940508233002502866ba80eb001a38fc79980470012028c009849501424ad408e8463097d02860098125001a38fc799804700ca3ee423180a123320652092c065002608cc0928405202e4ad2092c00d00ca38fc00982331aea3ccc0238009023a118c09242338362447a0ffcd9b1e790436086806483970eec28587070ee64562093c12705cd))) (q (ReplayFast.packedGroup 6 0x73c4d280ed0aea267c4d185f322ba2682109c9b1042626742bb93ad1349084e4d789a11682084c4cf80110496083c4d890490aee1ffc4d287b52d62085c3468e0d11c22672109c9b1135e2d04107823d0316084c95589a3046626a211ec57b095e15dc4d180a1134a57dc4d542338d1a15dc4d284db129a273c4d542138af626c2107c213159e08cc5668ab9041e04cc86087f70bfe1b0a119cacf041e04cc1198a5d047a092ca19874910024304566423d842600445664233846629ba109ca6f159e2b341098233ad1e319a109c0171572029452a420f841e084c55491dd0aea2aca118c29f23f9084e9ad820f959a2a6c8f9820f14ba1abc3fb87970f4629bcb479475015601c455981c3158e01e4a108a8c841f2b3454d8693041e2aa41188227135a04ec404821284632b3c537932b18cd084e559923914dd083e2bd8ace841b1a4c19640bbad3602ea07bd5a701ed082e402820c840b134c4304095812a090a100c5a91f5d07fe038947c83fb570c4bd41f586b22a5a0f1ce310d3d077ea7589208007195c00141db8d422d4a0e5c40518e1002e6e3800a8393151c25d41c1834a561a06ec0dd07f1068e2d88628832b10e42e740c3808a030a0c7c027030d062e5308a831502063c0c3818b14ea43043fe86cb148a009c53e927b0bb1063e540818b00ae092c00b8a830d1a29847fc80710b3229f20c5ca81148a062c0c38a83002e43043fb87bb0f9e2984778807114f9062e0528a448313061c5b785d916da1a3435587fd0d9606245af8b4f15aa009c93d8b688313029456a4187989e0624613818716ca3144346818b188250b44f68359175e2a5c6a2418b975e061cb478b648313061c5b28c510bb20624627868d0d561fdc3e78baf00e247f423c8c4a831331042bb8c50830f0c841f38c4e83070e1caf2417d8f2e1e8c03c417392124d6a0b8c44f22463524aab40bb817617b20b7c5ab0182436c962416ba60e0f3404441638aa222420aed26b05890566197874b0f71053e32194d88283095455a4125824a154c2a68a1f0aea28949d689e2824b05042a981250a9a28740ac84f5127a053a0acd1dd029f15d451141418aa62784092c5270282154c0928a3525ba15345108843029e05645558a0482b3201c2ba8a26824b053c09281410aa628bc09189e4829f15342a98527029e286c0ac8a192556285c7fb8255134505662a9854d029e286c29392dd0c76505c3fe843d0d9609a437a84a108ea27e20a7c5530282149c348814f02ba05642a985270d521ff43658669094205849aa8a0482c307144da41598aa605040a7815882bb1a4435487fd0d961bd40acca390c7628d20a7c5270d221aa43fb81410aa64aac51c8a2f0f7654420a0c68d0282053c0ac857b0a9a154c29389f914364aac4e78a1882b305042bd854d0aa605744fc414f8a4e05042a68553029e15ec4fc882d02b2286c0aec8071429056634686a90afe1fdc3e787bb252202843d6952d096208c42c08738829f15342a9857b142d05062a685530a4e1a3435487fd0ffe15ec36587b5106220b477e412b942e15ec51741258c1645b2091c071002d00ae015801b2d59047e19a835a823b3d3c51b411b9ee231a208ac0d701b21992086d05721b24e6207dd05708b103de436836481db0a6c3fd40eb8c7a0572071cd61118503565bc84ab174502fe2e595c3092102f607680ef1db902ee2d580c504ae0964b4e8457006902a614d837f06d1029ea3a91fd06fa07740ed829b014e425c46d40a7804202dc9eb8a4b1f6a16a430a40a3814a06fa050c63d1d8901e626487d680ef1a3c7a985da80cb43ac2eb90b10ee1008e0118ac080c702cc16140599b3e36747764015ab0252542b6401380c605bc09584fa801b005402c8009064200342028d9300ee004c70980791ead005602c85d300ca21cc0298df6802701dc0068d9300b217c42e98009064216f420290db1c2645b47c8803920be169c9a586d30daa3d947cf907d0ec20b34138826b002a0f4c231945f269e004a03bc07700b20034ab080650d4a174c050801f006608f411d95b5203202ecaba94df0a2e0b8c8ba81110875028603280590be2174c050825914a6172a050c0590be23e448b6807700120034ab085d304b6537c02a865f2a4639647d58fbb09d63e9c28980131c3501de02c86a52b3e0d4a032c05900120c840068501012e026404580950136384c6c98f571f3e3b0c07582d300ca01dc7508fab03fa046c2464079a276417a032c167001a01642f880650012026404d969b00ee004c550938d0a2620dc2a48fa680ef036406b80590be2198a032c09b2d36036404c885d12f2558432f938c80b34aac2e585d32736003493380d701c208dcab887e724e249b428095b914a605a40298e131b263e147b28f571f5639ec38986df1d861ea41d98561214100ee7c08dbd05163c9a006c5d300760034027800100564a0c94c961f2b921a14827804bab4e222a006c00d009e37da01fc68f112e1aaa01dc00d009e41ec0658df6802757cc7d5400d80260584018802f005209b42a88001001a45b42f885012c3e4dcc212865b02ee00fc7d58fa71f463a847c882db1f76121c2758e59034604847748ec301f64972011c6430c7a2afa009d12b248a4574ad8400d801a1544009816906b5004e0068551205a013c895916d0062) (q (ReplayFast.packedGroup 6 0x411401d958122ba134c10082c30c6a0b146b88303000e1474198901903b508069ad8145029a07848ae803b217a0a841d082e3056e12e42f682d8839752d4649418d9aae0b020b4cd950cb60d6c19e4153a1ba0b1a090c03301e716e4079411581320b5a079c2a105ad014601a884f2cd900f607980f91b1100ee352803b09a6406406e830c807741148ae84d309fa037401e81530d4a134c01d8115003e008402882c52b9652cc2dd81212e3e224c1ab412180761a946e8411580764a1c06e803d02a61a9426982cb25b604540b49051006a16ec09082790bc65c7c0c691d3262a0e6c160418d866e072c11e83971fa105a601d86a5007a0d5c96d83912bcd045601e92db007600cc2d981692bce1a9401e811482d300f496d85b300660b8201dc18d02d24a1c06e803d02a6134c27b814d0a26080416e8f1b277e00ec0e582e680770b2c25c833b0cb63a8c1cd803a85bb00f40a986a505ba02e422f42dd82d203740a986a509a60b1416382df2966156c14f946c840305340b480dd007a054c35284d31b42397c2b5935d28da07940ae418d81ba185a08ac2e1071d037601e92db01ba4a6c24840dda2ba1a9401e84d3195a1c9c0b492db0b5e16b40a98615142628c41009003251a253c08a9176807b00f434285d122ba063412582fb061e0c240a984d309fa037409982fd05ba180c18f87450d96303ca748c0a85fb0c3c1848c1305bb412c357418da2ba1a1401e85cb27ae063482d854f0c2a0fdc42c80cb06b20fb201ed15d05f60c4c35284d309fa2e0c02b82fd05f6134c27e83130d4a2e0c8228eb5031a054c16e83350972185c301833b1e023c8c6da803d1d6d0bf617d818d24ee0c4418984d309fa053401a86a51706054c1fb861300ae12e43018d950cb63f7217dc31306220c3c0a982fb05f90c36a51825e85f7570c17d8035075e4efa17ec18d06260c44187868502a6134cae182fb006a488440c844b05a50b7625c86171ee60b7417342fb89a602dc27e80552b950b766188604831b0b740c642e98c2e363a173c60d1f15079e1888313006a0fdc30d8b751ed906360c68859073e4a620c6c4d309fa0e741cf8311005a45741cb830f0d0a054c35284d303ce078416190e9279203941a6941126aa063426991ed08ba1c8428d418d89a644720a9c6a509a6054c188831326b604cc16e82e305ce026c01a83af08a6416c984915d0a4e0ba412582fb042e409487c85250612054419a8d69047a0634957870885f70ba416e815306220c4c173809b006a0ebc269845705a61a140f682bd05fa0bec6a942fd8d4a0d2c29242fb866a0e82174c4d305ba054c189831105ce026c01a83af22ba115c16984530d0a0b8c35285ed05d218c414e82fb066a149217dc2fb058e02b43ab80e685f70ae47ea42e98c5612e416082d980ae0b62173c2dd02a60c4418986850c6a026401a922107ea0fdc6ad42e3a77e0a5e04d829685bb05349ad42d98c060e6c30b8fa285af18c487f863485a70c4c187954b1fd50b2e98390990105054e9ad92db0b5616e46d486a509a60b2c0a9839b072a2e0c170834e82a7134c94c814d02a50b2e6d484d325b605a42d585b90d4a0b2c1ab966305c10b2e1c88726807700ec736818a857f0c7c571813b02c1065635283f303290ac60278434855f0f042a042ad8ca619d427842a580be58b2145c25507920c7c3a287470f7e0f92142c5b10bce401c317417589ba137c63481750069003e133830b0d3a165c12a93a70f721f0c3a587c50e5e1d24195832f0bb61774146828f2866080c16e864505f205ec007427185b22af2136c45b0ad5094e1368271263e32a41428011049617f46128253195e43043fb87fd0e861f3c365828b026650cc18f8b7b0cee4aac65583590482196c31e8f92851709b4138931f1952359c1298227184a4cac9558cab12620f8a142c0a5162109c61368ca90b3232bc3469115152509b629882530a8a53ac0af425384a6152450a4253899a0f6a032c2db00c9090e2f7939a82c305844eb857b13c905864f1816113a6209c1298243047a27842a28aaa8487278412987fd0d9605844e9824313b6279437a86390c8621ec4ee425393ca43044f1416193ca278c129816113bd094e4f285772bee2762121c9e313ca43043fb824313a606044ea89e313ca43043fe87770fee1e1c3dd841b22ba08f2121c9e313ca26d486087f70f9e1eec77889df0486201c2bb89d8848702e43dd89d50466095436192c72871058630c825321821ff4365826d0c7a49ec33484a102c2090c9aa89fc84db094c3468a2b0b324454119425384a609c413689e12d1e15dc511426d8c3243043fe86cb24f615ec2bb826c84e343043fa8fe90ffa1b2c3468823104a272c31e93ef0afe1acc33480fd059e16048c842538c3243043fe86cb064215dc129857b24f609b60b080a513f6274c91c89f884a7186486087fd0f9615dc4e28a23107602942bd823300ae39e450e8eef18d248e451996a92a3d09461e186ea848b1f142ee423d93e608f44f78245030e048c4e8424593a208f44f78027136d08f64f9823d030e27d4121c599279a0954119423d93e626dc05289e713ea430485585d88467084c4d3899d0466062c4d78f870246005c35789ab23fa1fdc14a87cf212a543a119c99d1336084c4d38821135e005ca3a968f23fa) (ReplayFast.packedGroup 6 0x3c42c68ee881e308940cb82e51d510396042804d1cb23e44044817725d6039476181e9023206c40cb8fa709fe3a848a086f70dfa3bac2808c2481cb02140268e591f22007c04492eb1c2603947cc80f11f4612547cf846901021b8c9dc82271dd102060bb90a90e0240ec7d3819f01023a82078c08b1f220e940308085009a39643788f1d006e02240bb92eb1c2611ac8a984070dc6062c0d387631f4e0f4c0cf8ea1049e045c35e40e5811611fc0728f911c26126c24f84971f3e3eac7d18f7b074e03c48a986df0ea21d742218619271a0ad41b08f85040e438c15283212c3a002207fc17725d606ac70992430e31033621a861481832f3c65882551972005c0388cb50b324f3465d40bda3ee099c0ac40a7938e02f421e93bf017a10f4053811d2762058205eca3b017a271c0538a37052a08cc0668a2d014a0302066d1b123c65012060c0a7146e0a5450180c1014e3662060c62128521bd205ec161147e15dc9d78a24814f05840538a2d004e271a053ca3f011628ec420883d138e05841518071160e54fc4e6824b01460c8c34a82671109028e1518c5881273bbc3e387cb0f9e2044901403d807a02f46f6409180be016c148408f80a652e4130810f085a1f3203dd15500f64362046c449019a18ba045c0ff01161aac07f868d0d2622a407f868f0f621a34348808b0d5e023c0488093061e07d4046884712ea150c7688936812703fc34688f2812303fc346807111e5023e07f88c500e2094a046c865131e09540b4408b8fee1f3c045808d01fe25c4725812311c5023647187f70f9e1e1c43f8093011a024405280271236261c2378623094e167c2ec92ab0f61022e04787f70146029c07f80170fea3fa43c3808b01260234060889b12de25d434988d10546068c1b7835f017246d448a41a38d664f5431c96790f61030605187f7014e1e1c049808d014a0b0401391b51231029e07f80170f9e1e1c049808d0122472c4ba91b5014a247a051c7f701461f3c04880932396221a051c87d01fe005c43c85ab0ba2028c43a8577110d028e3fb8787014646ec43740a38b56257c06082eb0146491a047c7f70f9e029c8dc87a3011e024c0d181cb00e25a3c4aa91af1256001c36641cb8fee029c3e791b90f0e024c04688dd0396001c47988c50b0a46d446588071169072e3d18787011e024c04688bd235e232c8da83051169068e07f887d024621a2053c7f70396068c3fb81cb050a0b0c038887d00e21e1c0458093011a46d42bb8919014e2552161c8690f0e0b0605291bb11690a164798071131d068e3d180ff0116023c049809107de068c3d888f3110e0c3c8fe837d053e48445068937235e4c4c4b441cb91a201c44b78975034703fc0498091279643020b4d29123c646e20aec2a315e903fe4cb80ff0aee258207fc8eb02ba26244cb81c52d1e228434c899103ae265c0478093011a024431e80ff27b224741b780b906da0da44918de682bb022c475906f03ae22041518b07239a3794029884e81ff024c04680910f0a46d2079c68309b2135426b812114a20d7401a40d987060e1206bc0990136035c06c8982812b048412f4007800e4d6a041c8ad02a5001e26984f7012a0514269800723924574079808310320f6477a40f38346031415191c5013629da041c095028a134c00391c922ba00ec041860301e62124028836f1316266445180ff132503ce8ae80830c0612e404a9045000e134c8e48145007603cc0ae865b0c2a36547ee415d805a1a8447a83f71ccd03ce20180a9128d020e0798007012a05741b3836f0105057629386af0fee1d0c09983090bfe0c7a079c095028a134c00391c902b9020e041852700761abc3fb8743012a001c054840302664574016894701e61abc3ff87b50fea1d2c3fe86cb0fee1d0c00b818712ea324c6918d25172e341c0e584a904ca4e541349433171a15e4a5440f3828a04cc26991c922ba3ab424885cb0496185418f83091a95020e01d8095000e02a48ae84b90a4e051426991c90da218e40ae802d01063ab424885cb0c2a4eac3508e62810700ec8ae9045000e134c8e48083002e03cc0c3415d909201441cb927681ff1a6469d40f386b60ba204ac0070806457482284d32392020c0a2803b1dea12e404a80f32d66057418c839b284e3d6a079c8f50b524a7204ad15d000e100c77a84b9208a134c8e48083028a00ec4458615012a23542df835b1b1d025601d888b22ba0a142df915d000e100c77a84b9012a411426991c90106051401d82850c2a0cec2888c191212015c0b44095800e100c8ae904509a6472404181450076068c04a8ef509720a142df80ff02ba185419d85130a22306496880f3006903fe8ae800708063bd482284d32392020c1cd80fe850b051426991c922ba00eca1385cb006a0c64a8f861482bb00ec26986a12d660c6411d8dda81ff001c8ae84b91ad2363c30a91ed0509020e812808301fe07b2003d35b03ca05140a680970076134c00386a111ea5acc160831904760572160c097029a1a848229581109e0fdc5434007a6b641148ae92d7058a0804003935b03c2411401d958122ba0b0c16042c584024d6c0f081e522ba00ec25c8279257242f41d042c3a2ba18541008d8e8583196c6c2823c84f304443e64201a08a00ec1ad4007a08a00ec1ad935b028a025c0a680df03ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c00c81c0831305d41228bb90246063c5814175831209140ba801704f61fdc3dd8c5d05d64a420c4c175048a06242cc868d222a062a0c4c2450d1a05d400b8bb315fa5a3c621858502be001c0fa8c2b285a08f20bac175176631742bd815f0aee48e46214175848a0c340c380a502ea17645dc90c10ffa1b2c13b94e882eb091418a81750fca1fe413d9293031105d6122830d030e17640528c230956242c487801104b219a48848ea305ea05d40af857500d201ca0bac5a9014a004412c8257000e05d446486a1278e0fdc3578ec702ee2aaa18ac245061a061c2ec80a50022096486087fd0d9653a40348944861b071456f408b8c7a022a182c1490ce50bf630a80be81171f44407952e801f0a8c583953f0496028c191800f011509165db82fd2472091217ecc470aee318a17dc15d0b624712175c25503150ba62d586150b950b9e18a834685cb41bc427893885c704ec11242e18172019a16fc1c515e10b768bd921728490b6686c82d6815f08a481e80af25c90b2e03e8f72858b0b14004424582be15ec63141e384f63ef20d8c5450a7232e2097c323025e338412281b1170e078c5a58b25127e3ab4125825728662834a5541b1825e33840d88322848b0c8c653853b025e338449d8b250362078c35687fd0ffe1b2c3da80a518f200441258e0d0276089467641b1964a09ec3fe86cb014a31e45f0807119da33ac93d8cf0825f0c8c00b827b0fee1eec552825525222f840388cea818704bc2d4830f22ca030c9eb8924817b03f4242813e80ef190c2cb832104f601dc0a794870e9e1ff460e87cb0d961c949be94d7090603f40d8400f86161a74133800f04aa51a483680bd0f72142412242c59c36099c56942c38b3e2aba160d28d113d09f626b912483ff00ac2d486a3061e1a2413e81ff22ca0ad60978a0c83ff00ac35181fe84fb1a8c01580c303ff09f40ff40c3814a030a097c2570b69030e35185a900560c3c8b293d72556004412b89391a8a1a8c2d493d700560c3c008825725561a2406194750e0a04bc71282a58aaa3dd2015d2ab005614b415280a515ca15ec57942a5854a2ef42bd8bca854b09ec3fb87430022092c01592ab0f2e0ad418f82a504f61fdc3cb87ff0f6a1ff436582c1179a15ec5ed42c182760b0c29582c08587230411242c19156089215ac27b0fee004401585a90d461e5c33c8309063613bc57188bf179a4f5c12b89390aea2f3a152cbd717ca14ac2ec402ba5560a9405285a90ba2095c13d87f70e86092c3fe86cb005628342d486a305221a22015c8af116e00ac47284a905ea19b2152c5a90ba21a8c4b6872a85231a1c18492ad09f909f6187835900e20df413e428b8e0a1742142c1c515e509f681c8af684f71abc860827b195e430413d86af04fa53ac60f427d84f6430465986ae84f709f413d803b0d5e43042a285491606207c4e4427d84f600ec355868f21822d1213dc27b0d5e1aac34790c1278e0f2c664427b8d5e4304632426397b6150c0b0408b81162212130c08b206d093e0458e96844b022c77e4211811612920f4c08b2299071e04581c68397022c40b41b18116495a0d3c08b2125068e0459028832f022c35c40c9811603220b4c08b0dd9056604587b68297022c3b6413f81161bca098c08b0d790476045908c8233022c831410f8d4607fa085cba703022ea2084c55d0076157a083cf911d123e6207fd3df04f903c61e48255051619dc33c85c5283613c2072c44d16a9021e09d8e0c80e7346c59b80871a0e02945fa80871a0e03946458cbb00e631240138d150a761abc3fe86cb01e2337c68c84ab0dea09a431c887b1a1d03c63fb879712ca4c845558d1881cb021c683807318924aac8ae8d0f19be0eac3fe86cb014a322c5fa80271a323a3c68a40878ca2005c04387f70d5e1aac0a5853b007632ea043c7bb252234540388bf480e7021c55b8d1b0d5e1fdc3dd80731a0e09549488bf502463452039cab71a36021c357840512ca039419080f1166e029468c8c8b09722aac261817700e6085c382835b0b4903c668d8011014a2cda072c0e51a1e2e5468d808717ea01c48fe8d15052a467468c40e5972a039455b8a2700e61a8c68d80870d5e1ff439680f104960a4c1478bf504c60c3c90882f512d62cdc1be825702ea2bda078c405288903965ca86a31a360d640728011014a07fc5fa40e597ea030e03891fd06fa0ca2044c01111f638ec2e84087810e346c29f85351976411466f4087944e152c68d40859efa0a247a64081875e0edc304407d80fa042c0838fa30102021403e81071dd204247b280d301a24bac70980870e0a4b5c6c3801f00423c7472c850107fa4f042ea86e3171e1c0400495dd04f63a841a285172e3d021603e81071dd204247b2810b1f4603a49758e131f3201842418085010e00dc7c88f7b1ce2030c11e818b05ee3722042c07d02163e8c08380819dd202042c88fa6810301f40838ee9033e3a840fb80fe80fb4bac7098089010a05dc0268f911cb201f47cc80810e3603947d3819f03623a040988ee881cb08442c68ea1032e3ba203ec08b010a013472c8f910de23c7401b8021003602240bb92eb1c2603941fe83fb00fa1404004805f045e03c47d3819f03623a847408ee9022e57748a786ff0dc21be49dc83bd027d03c678e8e130baa00245c78f650a4e) (ReplayFast.packedGroup 6 0x1ec82b81731ad2216c92f84c1282241640688305011e4b9c2ae884f1a9505ceae18e37204e134c0b941719c6e357a095c00b0182092c05281c5050a2b4c86085770fee003c3a191dd026650ca08dd0c113821aaa060d445001500e62c2800e801700e400b800b167e01040df8ae8808315dc00740399492002e00c80170072015c005835b28921c14020800704e21574760812a808300642af84b927e5002e00b800b208a05248ee8b22801700e41138057003212e430b80410832363c0058555035a1444286901904be014c0f84039803202e408d8177044e47ec2a280c10c2e00e41cd83910366064c95c961d033100e66c98e131dd200e40fd87188237005ca2486171632157c003855c817b5ac40c381fb0231010602081b50179010606080bb02ee4bac30b807d033a06bc02040c1835202f630b807c8177151400c40419ce63c1475d8e27008207dc38c4091acd202ea039c20b1d0501b61b7884a80870dd43ac80bc801f010c036800f00e6048c5f840738086003c036801704f61fdc3dd807300ae092c9488d1080e701cc021800f00da005c13d87f70f9e1eec7788d1080e72ccc021c043149a003c036807301222ac40918a668087003c036801700e61a3406080190236010c0488bef04aa4b348fe923f02660a6c1e1881b1909024600b827b0fee1eec94880eb0bfd010e007806d0b7a185c08d801900e61a340918043049648fc1e18bbf26aa3bd492f80ae8087048c00b827b0ffa1b2c396868d00ae17ec23180b905ea0e6c1cf8e1325ce19aca6e80911e3a010c0f986492689046e08d80168183003c03680170182046e08d827b0fee1eeca8992911661046e007806d02462b9a060c11b119a046c007806d002e09ec3fb87bb0b7a01cc3468255259a50149d3923f0cea16742cd8bef118e05c4060818128762efa0b8c04702661014a7584fd02c203cc23181708237003c036801704f61fdc3e785bd00e601c48b291fd28ea0a5414d81cf0f5a1fec64281810182001c66c406d80da06c400781cb0bda046c82b80730d1a2b9c59986ab0ffa1b2c12294d711050916b4d84a109562c24a5c904d0437091410d41cb836201b408d800f00e600645738b3300e22b640bc824b0bd905e634686ab0fea15fc3ff87b50e961ff436587f70e8612bc2a29433280e53742c986490d6215ec106811702f2072a036c1b100da046e007807304a243043fe86cb023602941358c85126253a464192ab0e6109ae007807304a243043fe86cb023649ec66c82510236003c03990c10ffa1b2c93d84ab29ae34244a887ff0f6a0294008824b0d1a001c9558cb52b9e09861718e0c84a3046c00780a500e6009c86087f70ffa1e1c3658a67118e2efc37a84ab22121f6c2bf86390c92190c17c898117da4aac21e801908de0f1404f85810dc205a208dc11b004e2fc208dc00f00e6083c68880a5190e2fc486087f70f9e1ff43e587f51fd20944685811b042e130c0c542519dde38745c8411b801e0294008807317e2321c4ad825904ae16a4128874f06de336c44c80072556133c1fb8031196e006425c811b0782117424e90e684a316a400780a5002201cc5f890c10ffe1ed46888c8712b6255c12c82570c72193432782512556006439884b90a8a52d47c186b10b020e6c7b580f9023909461bf837d2756336ca2983f7119106c65968beb001e01cc3468d030d561ff436581b11a0249eca748c81039312849aa41b1801e01cc4a482a32a7e028c67f81b11852053a0d8c033003e003c039812303b233fc1b78dc31a0505d6a19813b0a762aaa0a0c68d218215fc3ff87b50a8a12bca2894dd0b26036e324858101f20462036c1c515cd003e0368d05028205d4644806d1a0a003c1e18b3517e6345c254825116d64b0c17a809d2356344c31e8072801f01cc0ba8c8900da341406d8b9317e6003c6898d1709565022007c073166a01b4682895d12c6003c68b40db97e6036c0388d1281b705d46448d17095601b4682940900e501b659a8bf3004e345c68980730c7a05d464484ab156a53a43f187e50f0e1dd42bd8cdd000e32e41308323255600640d883c10392036c20f84710b0201b438c426180e62cd45f980271a2e05d464484ab1a2653a43f08fe90fca1f243f187cf156a542470e8b92821b16ac8aa82d708a6008408685ec82eb345c0ba8d05014a2cd20bac26102ea2fcc59a80b926aa09e48d5426182ea2fcc1308963166a02e49aa91ab0506073c7ea426197e605d412281b912c62cd443695e0848b12d4b4c417597e601cc0ba8d12847b0884a11421b90da07620e0d69b1bf216ac26983991219063e8d6829683174aac00c4189a556501c00c418781fa086c2c9417581d60712094c1290a32190c6324171827604d4130415b81725a82096c0110136401c80b83af02b617ac2f78cad203205c401a812d23d905c618480110496007412c831904f655543fb8743057d057e099881a80f341ac13540198032057c12281890d1a05d42ec8079030e029401380570d56092c12281890d1a22ac7158ba9174e042e706813b155501e60af818902ea17641228017024601dc13d8e2b0ffa1b2c3fb87a30f2e057c00c817502162ea45d8807902e22eb20afc019000e057c2bd81888033062400c857715f500660ba824515be048c0c3969b2cd2075c83780110e7e)) (q (ReplayFast.packedGroup 6 0x5401e81b92b8613f4ad4868309b201344a080590172086c0e24059ab8607c4a2581d9055601ba026c4fd0d0e56a40dc94b9016a545425a944b03de031c15480f6807b570c00a8145029a00f43778601006a013405c81c5089a0acc06f8e3c809b570c00a803d0dde05340a2847d08f610b414b873b038a013411e87fa809b558c12f87ae807b05340dc95c3006600f410d944a807b02e40f282e70389006e9488d36802b00540419354802b06fc00a92ab100e004c16f801715d1005640391e9002a10b423e91dd03ca4d7200ac0bf23d2049400995e906b6457400a91dd080a3e4475084d50d4e045c32d8ddf28e63e647d59177170600241d2812f1e3a08bc0aa8064802704148ae801323d202ac065800e8027004c08280ab043d004e02694eb223e0414009825d251a477426a803d1fe2393400d403d809a004c25b84b5251a0364a75880723ba041c2168421024a447c082825d064245743ad865b2cce05149ae81e103ca07447e8805902fe21443ea82c92386112c1cd8035007a3a042bf86b1045a09d409f86bf00f23d42083c04d29d6447c082801304ba2c3a009c04d020e004ca5280531c8610b439d4107a21a10b42e94013809a12dca7584b52b860364955810522ba096c71a90d9046e37dc8fe842d09ee47a4766801301c226f47e4827b04a61ff43658cfb1f9e3eb45764105ab86041c08284f701721bbc0a9839b12223f52083d5c3009a51d48fe829b039e2142082c04d0a4e0294250915d0172020c1ae8fc919f64e5417a82ee810702e4ae184b523ba056c7aa935d028a07440418034809b4d54026928d23ba13540828e4d1fe227da082c107009a40d426a91dd0236358c082411b809a183ca75915d022e360c21b4117ac2e470a083c04d23ba40d426a9057020b11f423a81e5088e1f62026c04d01fb003c074c5770509032e2ba857717d101368ae80710e55006e58789011af900061ac912b0002015c00d93db20f5006e1ac912b0002015c02684ff085e11f2000c3590036013c00080cb06fa47f486c823922ba097c5068af7160a51aa065c04f019610cc074825d04b616bc2e540e986b244e4068902d009e44ac86f916d048e3dfa065d00f06b244e4067912b23d24b9a05dc6830601006e00d80cb20f501ae06080bb220a01ec05d86af0ffa1ddc06080010012402c030801900d603a40cf81911f4e3d8c7738f8f1cae0b3407e840725d618547cb8e110bce11ac8fa93b905fe1b9a074c0bb00fa01ec05d86af0ffe1ed43fe86cb0fee1d0c06080010012017c03081770496002c07481bd02660524a19818481d3030405d86f101d2185403d80610d5e1ff43bb806b09421f2c3fb80010012402c02781770496002c00c81ab0aaa1404083811b0282101c2418ee11d323d7408b81f7020905067af8ee31d360b3408b81f70946069a08dc5c92dae0fdc1c541078e862ab40a4831f07ae14340a0406b80d6006420e83d70236067c0d581071cb2427c556411b9bb23e9a083c13300020024805817703761554280811b1dca3d840838e9c82370004004909f1d423ba47b28107891e07ec08b80f9020b0b340d340bb817600640608fa710b63644925849700c205dc7bb84b90982118c068810525fa3844ac99084817701840bb807b0182092c00580190176046c3fb87fd0fea1ffc3a186cb0e961ed40c08b13030a0c2ca198107026605440cd820d06de0e8417a94c9217e2c6a0c2cb8115ae08940528b7083030f5c03d80bb02361ff43e587f70e860184060824b00161554289850d020e050633b8309061632b45c08b8526fa2df2083c92d063d02ee060824b00161abc3fb8149017600642e58d8f020e16b42d491788177002c06085c900f615540308019026604f40a082270175050609981770032085c0db85132aea35a461684b903f638b438c8b1500a612f444740bb836e144c6b2406180f602ec5b38141018201ec030801906b602ec382855f2496216c7bb82432b250506060807b06b602ec382855f1b21018600c80610a9608ca030c07b0182092c00580190302083c052819313761abc3fb874303321ffc3da87fd0eee12bc2c98185083a01840a08b1e833350cc56b419383261a343498adc8327021c4e489b30d5e1fd43a581988303083c12586af0fee1d0c0c081930d1a08cc0438a8483272de463994351409060612586af0fee1d0c3fe86cb0f2e1e1c0c982130302297ca1a8a9e83034aa431c868d1db2131c0c08a65226e2a620c9c6af0fea1d2c3fe86cb0fee1e5c3c381930d1a3b64263818115ae1a340ccc30b2c0a05020c0c4a9078236b42958181088a1de20c9c6af0fee1e5c58f82af1391061e31e940683030f04a694171827605263038e0c811f08e416b407b8182002c03d808f0b5605c40a495a923ba0b5c86d949e82e301ec005808f097216acb4d80c1003245b4629854506b605340a292d71ad24fcc0b885130a1a5b5c288823b06320b9448481db200e41c20b9c0f30257001ca80408f80f60064047800704a612e40958eb506b615749f9412b8016023c113814924ee2072069c0d309aa09b2047ce19003201ec30f86930d561ff436581c5050a2b8476c8aec80f7002cae180a5018204ac17e816f20ae0fa403d835b0722411434b81d90e5501ee00580c10256570c248808d017e029400c8e3502de) (q (ReplayFast.packedGroup 6 0x49eca7491eb27de214c2c084b1059e0462045c06f014a01f6022807d0aee06fc007407d808201bc008804500ef075c019406f802e2af402280170aee003c2bd92391545011600b8a69008a01bc19c820f0d5e1ff43ff86cb0f6a21345318a730dea4424b58857f01b501be022806f29d645741198d730d5e1ff43ff86cb0f6a21345318015041d01be022801900f6151413d87fd0ffe1b2c3da884d14c6083c00a822480db0fdc8eb4045814a290a01ed5f7001d00ce39f9030802f005c1258044802f01dc00b827b007a01b426a800f09a6046c019806f0fee1eec94891fd0aea2f8a03bc11b007a01b400b80450132134c26c84d509ae08e415d80350c0207bc0338e2309fe0d84093839d064d01be26a84d70d060454079406d802e00cc01e805704f61fdc12584fd02661b0a01ec017007a09ec3fb87970f7601b4156831d02ad01b60198057006609ec3fb87bb00da092c9488bc5193a01262bb804880db00f4019812304f61fdc3dd85f3178e2f2c022824b0b8e0f3c2e1859b0b3a19d434688b10f2e16f486484ef010e04dc0b0819706b2089c3918e2300de443c00440458066015a01ec03d006631bc5dd8c7300ee31ac346827b0ff2046c187808b18da579403688c2807b09ec3fb87cf008a048c01e8ccb0b325a3c007948f251500f6022803d00935a3c007403d808a048c187827b0fee1f3c3d187bb00fa00f44998ccd0b324b4c21f928b00920efc14a873506d61344a71403d84f61ff436587f7007a519203ec045024609ec3fb87bb252215dc666404584f61ff43658bd702361bd488482d105ea18e4255807d0eee1fdc3c387bb11722f6c346841b24f62f548ca843d236a11b4256809d008a027c1df82c7213a1b8c12593a70e4a1b0c2ce806f0262195409a880280fb2f4c5eb807717b500ce08d8033028a005c03e8033002e09ec3fb811b0bf64ae4125829b02be1b0a03ec07d057247f203ec47b0bf211f2019c07d028a006400b827b0fee046c019810117c6001c0a18bd5078e5752080c01704f61fdc3e7859902361eec73a4033802e09ec3fb8797028a00649f2803300fa1eec08081331dae47745ea4101802e09ec3fb807d0f9e1eec08d86c31de2050a019c11b002e09ec3fb807d020202e401995a9289500ce05c81330d86092cae580332895040600b827b0fee1e5c0a28019001e28a403e87cf0f76046c7788bd480fb048c2de811b00fa005c13d87f7049604049cf86c302660b82080c141258a02dc12f407d8236051400c801704f61ff436585bd0c2e17ec1cd807d0a8a04247d3407d85ea0064231817706b23c7403e82550492083c15c866d107e04042508633059505160a2811b2882046c00b827b0fee1ff436581330d86092c12a8c2f041d0516009801704f61fdc08d80b9028a0c3c0a681330d86092c50085fb02a20e7c40c415183ae1e020a6c013254202e48fd81ef073e03b60e780ed2571051608d8013002e09ec3fb92a101721f3c3dd81611de205143618133027647ec0f78bd504120e7c1f84145802e09ec3fb87cf0236004c3dd81450d1a3bc40b092a1049609543d7814314ca50b4007886702b60a840ea8034828b005c13d87f70236058400992a10f9e1e5c3dd8bdb04c604ec8218ef1001e3034433815b089e05040fc414384aa29b20a0c2a10e51047629d817c8237005c13d87f51fd21fdc3e787bb0642046c08e859925225234346863d0f5a47aca988207046a10f436384c50ac6041a08ec017023a2d240388af2823b047409fc1c515d9047608d801704f61fdc3dd811d0b8616542de8a490ffa1b2c2bb800f26b2352481a411d912a005c2de80712cb901be13d87f70f7647dc3fe86cb0e5a0c84137827305ee01bc335411b802e09ec3fb87bb111a4a445a3807115dd041e2b5800e820b09ec7e6408f8026390c45d80330b72023a07cc3c10031037e1bd80df17f903de995800e81bf349c2bd923919cd032e0eb82a306d254fc8a3886c819302e4007823d03ae02a4201881901ce0e5c223836c818f140400580c7172e25cc649869301961aa43fb87fd0ffe1e5c3d186cb0f6a1bd488496b11a3e18fc32081fb01f236fc0b480c919861c343d5858920864484a1040cb8a76457466140c79e862f042bb80bfa472003a021c27b0fea3fa43fe86cb06422ffc467863d0d1a53a49f786b30b020b3c021408389ce020c01d80bf1a4e324c13d84ab0ffa1b2c591866928ea135468f81dd00ae528c2ad40bf817a4eb41bd40bd8af6094c63b84ab0141020e01c830f0106330c05a800f198209ec2bd91fd0fee329414a87cf25b21654b2d40b58aee330a041c013003200ec8b28083001e47a42ae83590286347c32d8f688107020c2ba8ce8810712bc2bd8ce704a6028201cc039197e00ec67240398072020c1878ccf04f6030c3fb87f5198e4e5c668408381ba5a3c67d40399a42332c06e8cf306fa34d4989803880f3459418782b52421006e66980a51a4e006c2948cfd03ea2e942cc830b044e47ec568813304aa4a5a00dc01b0266510200dccd300361f043ce904309de5474007401ba8e2186400d406f85a20b6c146406585e610d400c405986e603d408e404d8cce500a01ec7cf0f76166412092d2802b1bd4884849305a202f2009d15d007a005400980a50e55004e00a915d00263f2400b8b22807b) (ReplayFast.packedGroup 6 0xdc407a81c68123003400e8043038a078c0528011049600540188079173a0c6c3fb804d0fde04dc09e813b0b2a078c3fb8797008614ec27685cb0c2a101404589170421022e3fe86cb0dea2aac321898c80f31fdc3a18b991a5232544bb81748063078c3fb8b9d006214ec0b88e0d02660c6c02683ad1a5e28cc2bb822701ed013626284c9127a003a018c1e30ffa1b2c01680310af615dc05f812e806314ec0f187ff0f6a1ff436587f712fe32640b88224805b24c470180d504d100760e281e30ffa1b2c3e5800d008600547dd801d014a00b437a8ccb2202331a016cc6b220231b200ecb8516fa2dfc4988b80801b010c00a800d06b20074016803104f61fdc57180790496004414287fd0d961f2c18e8577009a4f8c572800f0b524aac05e92d880f309ec3fb817102c100c6016827b0ffa1b2c3fb80a50022092c0b0802f82e22f5c5ed8bbb24f62f52016c27b0fee1e8c0e2968f061e47f4a3a95a7014a01e4007829f0386074c00882591c3e022c014c27b0fea3fa43fe86cb0fee1f3c2c2812f1c3a33cc8728c7a803b00341ac80430a4e094c1fc81eb0d4a065409496010e9e02941b780111cfe53e412c8257061e197470f400d808600a4293854504a6006495580d3003a003495384db005e02940088c691cfe0fac290400d808600a42a280192556034c00693b700220964017400d808600a42a280192556034c01882530a4e003401684dd0fd900c62d785d104ae00be29d8ae2801b00a412980430a8a0064955801d01a6003407f802f02ce39fa017c6a51f8a0d4a00ec02f003a00c4482402981224c9c06380d3012200c400e8029005e09ec3ff87b50fea3fa43fe86cb0086003c06380fd014a028406d82f50aee020c37a96b1042e0e847f7836f14624102048c043002a024400780c701a6030c074865b001e09ec3ff87b50ffa1b2c3fb8797014a00440508099220e04cc06c80db05ea4a643ab8c691fd60e8c04f80832d62085ca6840db84f61ff436591090cd6020c3218bc281b30964113927511aa2d8452740d38086071418791fd04620df452b8307014a42cc15b8010818f010c95580c300f20712061c019001e09ec3fb8797008615dc5ed82851b5a02945e540a18aee3042048c043002a4a9cb4780910b5207fc95592d9003202f425c80a1178e2f5c13b83c11f1902f61888043014a4bb4acf944500fa0864a0894b8814307fc13d87ff0f6a1ff43658011095e501c2c98639042e388c0f34091ad1e024409980a11c320a1470d893115d90286b4792a704f61fdc3e780a50022095c12c8c69126a02846048c111c1e300a050c3a32d1e09ec32d87ff0f6a1ff4365809f01065ac4884821705ea15ac6d983a108a2036204fc57f013e190c31e8c00813f1a34a038fab1f5237142bd8019084e10cc17c82f70b022c4c7cd8ed3029502665eb8bdb1f7619a437a8e9312622f0a048c65b2d1e09ec3fe86cb0f961fdc02680a500220244113809917ae3eecab5866881330044125827b02921fda048c24b0cb648a472d81491f7501363cb8ae309de19d433882851c32386c0a786430cd20134706408b8aea46cc67b40899b5a062a041c27b0fee1f3c64e8ca11932540ca478bca80fb172430a928520ae22240ff407980f2030a037c01300f500ae01580430092004c03d806f0d4a25b4011406f802601ec26a84f703fe157430a81fc8093004c03d942701ba07fc1d882c1089609f2015c043002200ac12b928d09aa43043fb87cf00924574955881d09ee045c2488721087a24f4037857b025d01be9da857b17c5012602180110056095c946807b01ba07fc30a95bb113d011626a95008057010c008905726ba074403b928d1cf21244a5284d503be13f40b681e102c2011402480d320f600ac305803f807e386a015c04322ba10dc7e8811700560d6a024d4670ad5011603d8f592a01010e03780450092005c5fc8045002e010c5fd4045802e393c0378041002e01140378bf9002e15ec91c8ce2808b005c037807d001e01145fd923919c9011686087fd0d9653a40e4804480fb15dc037c0171a46349403e806f001e020c0058b9725261fdc044811d0026330a044c017018e2c8a041c017001e3494691827b0fee1e8c5ff94750106070c6619421023a324a03ec017167d01be00b806f2d1e2ffa037c01700162e5c59f929300de02e40098cc317fe374c0eb91ed19d101be00b8d25172e4a4c69189731926031c1298ce917fe2aac29b81d726ba330a022c017018e02f2011c089251a3ab200ac02314b20054022802700dd00560118acb002a01f403d827b0ffa1b2c022806f00f2006410780231d222b1200ac06f041e008c04588630a761abc05287fd0ffe2a4436587b5002a2aaa03ec02300fa2b2a045c023153d01f6037820f00464aac009915d04a61abc3fe86cb00fa12ac1348ac480fb2a44011c06f008a01f404580410122430410787fd0d96008c37a8099013e53a42c5824f10a6004c42b409f9532004c54540998af601f4022806f00820244107808b0032151425780a115322a9c01d807a804701f4022806f00820244107808b004618f454c92ab00f201ea045c06f00fa011404580910081022e037808b0022092c29d90490ffe1ed43fe86cb0d1a083c04c885f04c22a2a04cc68d0a7641243fa8fe9041e15fc04587fd0d96)))) (q (q (ReplayFast.packedGroup 6 0x235c05b8a4700460fcc169873f1faa17ea016c01f06260c3c343827b0fee1a8c006801700ae092c5c184fd1782233c5fd8bd10a7605c4555401f801a005c016801f29d900be34491c5018a00bcacc402d8002007c2d886a3001a008c016802f818a0a8ca3f402d803e003400b802b0af62f7a015c00d0053005c5ff4023802e2c8a00fc001003e008c00185b12d564b6400796b32aba09ec3fb8797001a005c01480cf030602e40338133220e02d2014c001003e008c01480030b625aac96c955d01ce00ac1518feb20564132015c001005216c4b558003241e039a014c5b12d560344070829d0a45008e00085b125b2003c0068017137d007e00f8021801a292200fc0010b624b64b598c7522be048449280010b6229440068017001e09ec3fb80b300ae092c02a81f10aee089c6328bdb02e228ba006c00122da0004b4d800d03fe4aac13d87f70e861a8c2d88023002212e4125802b04b2014c027801f294a136c96c8309061e2d5c01085e7120658d40968359057d00862d892d9061e00643518d6900ca369c3e990150052358200fc023002200ac02782590042007c000800d03fe4aac35185b120fe0b5c01694b31e1e1f4a016c4b900ca00646b483590abd00ae01180110002003495585b1005a00ac03e82d8805b0044b4d81ff255637e406e825718d202ec0364023800200340ff8df90b62008c9eb802d0bce08fc6fc969b006a0a5c910402d831e2602011c02d000200340ff802325561a8c2d8802f021e256401c904f2aaa059c34396351aa6179c481403980321514145855f27e500be0168001001a07fc95580230d4616c4017828b0abe01c41a080390bda16c4351868912b22d5c03285e70a2e4874544967c80731a8c01192ab0abe1a1c08f851e805b00042f68001001a4aac00184c102de497c016402f86b20032016c00100e202ba015d0572889008e10281c0801b00349b3401d9be20a24700400d8002003402692ab00f6029425c801d21b6018411380190a8a008c83f802d0d4200aa016c00d014a000483f804d255601ec25c801d21b60184113802704b2095c2d8802d1cc20c640e682dc805b0184113801900f61514015c2a500d606a40f8402384b2095c0d2401d814a009c12c82572d36240c8aa8a952a7e19642f385e51bd2116416a86f10aaa0192006c001009a4aac00c807b0a8a1abc3fb87a300c20034001816f001e089c34b90d904b60fa448191550476419c2f385e5087a177c2fb84c50ace070c0f6883520b2059410a83911ad10036000804d255601ec03080732d36003400e890322aa19642f385e5004638d400c8e23043208ec80c8e5f0ad20a9497581ec80530e6c0894023844608ac31b401da5560184113804d04721f7486d81f0801b0004026824b255601ec00c85450972415c00a86af0ffa1cb403081770b6241fc16b823921b643643ee804f054a35a4032886b0a0240540d087a70a5e07dcace87010e36424410e829301de34fa000c00d008600042d485d1003a07fc06e86a312da03f2000c01d04f61fdc3e7800d0086008c0008029005600b402480dd010e045c13e8c07181a526c608402d801a00a401582848053003c00e8043001a00042ba802900260bf2014c02901ba00fa014c12f17ca2fa44988be28003010c0068023003a139c00b91fd28ea0df48b281c501a65a3cab1823921b6169c0e98201039e283401c8c6904b20294325839d067e003c09595bb1176000421684272cce044c073847f0052094c13d87ff0f6a1fd47f487fd0d960c8404186f52d6244240d19040803b0034021807b00260044125801d005a457435381e30fee1d0c148804b284e12445068688805b010c006807b0026004400e939b002a0714a75835b05890076021800d255601ea006c0150086003400e802d005e017486087fd0d9601e403440879cf24a9c6344069802a010c006801d005a017402682570b524f5c05285770af6003c03492a71cf22f9418c84ce80bb00bc026824b00ba3044a9d900d19a21aac05280871c1a1fdc6508a3d02661e5c113932b0112003a02ed2ab00324f1c03084af29923f9c0bb82f905ee1ff43fa87ff0d961d2c3da82650b2607ec10e871f0e2e1d640ac837700ba083445240798c7a0622026c5cf018100be03c8ba10d561ffc3da87fd0d961fdc0268c0911b202940088bc5049600bc112407984a61b04ae7404d97421aac3ff87b50fea1d2c3fe86cb0fee1e5c955801901820184125817700f2383418d804d095e501ca64859305a2124c17c81fb043a1c5c0ac960511390136052804d21e2326a03cc0c1049600646658ccd02f22dfa016c13f050a43043fe86cb005a00640c38e18805b010c955801d803a01e4575802d014a010a03cc02d003a00340218015014a078c3fe87cb00f22bb2016c01d001a010c016801480f32bcc7778ad2805b078c3fb87ff0f6a1ff436580110496026429d817100f200b4469803080f32d6446f8078805b1ff4365802d01162f1203cc1e30ffe1ed43fe86cb0f9600c403c8c09044a2f1203cc02d1dde3042018cc03044a2f0a00ec1c500860294008824b03c61fdc00e80310a760522018c00d003a010c0e281e3014a00441258015006201e43fa874b0ffa1cb43fb8b9d063604f409b804d0fde16842d18091173e261469a82670f4215fc146828f06e6) (q (ReplayFast.packedGroup 6 0x29404480238aee00b4018882f00450236255802c807300e4019c02b0af600ca01cc43f007215dc01090330049022e2bb8020810310fc27c8fbf00f6127404040898aee00aa03cc06d006e0014007809b0d060ed4044403780da01e2005c0370016024c015408998d2174201cc5750071021e12a8000810b000c03b40838aee01fe2ba802480fb13242e040198a72006203dc56108b9003e2b6800e80f315bc00740778ae2003a039c455001d01c622b800e80df1144007406d83ae003a035c4e1001d01a626d800e80cf025c0764061a2be0bea02fd15f01c50176a7c835e80b74aac02640598c1a3f4a02bc317054d01162ba8045001d000600080de8037000400d405580022f9a029c001014d013e0008c0e809b0004191404b80021982024c00115e1011e0008dea8087000430140418002365201fc0012a4100ee00089988073000467c403780022dda019c00118f900c60008ad0805f00045a6402d800234e2015c001194500a60008c12804b000467e402380022e92010c00119a5007e0008bc8803b00045ad401780022f6200ac00111d9004600088e6801b0004538400b80022a3a004c001299e00040048d37247215ec67a40098002302a002d327001d000e26a800e80030004006969b0016029400180150022095c2d593d7000a29fc45d84270e6e0102002c00100160034b4d80a502e5000e00a800303c61ff43658009000a002c00680a517762f4c8728bd6802b0024005800517b6001c5f4800d001602940088257000216ac9eb857500290026006800b014a00441258005001209ec3fb801d0a76005c0b88bcb11de2aaa00ec0051822005e005800d014a004412b80010b564f5c2bb8015834a003a004c009000a002c0068003173a0294008824b002a078c36787fd0e5a300c60888df16b215fc1338b8d003e0a3c16780588013000c5ce80150d56003400580a50022092c00e865500b600042d5832500120d6c0bb80210ffa1cb414682f701ea1fd43a586cb0fee1d0c00280170a762e341859433065e2aac09b8203179615fc2bd81a680431ffc3da87fd0d96002c00680a5000a000c29d8030803b000c5ce80150d561ff4365800b001a0294008824b000a017c00e8bc30a76042a00ec267002f2d748728b50801b000c0f187fd0d9600140008017001a00742bd8577007a2f7a00ec00500510036002801717fe001400180170019002e002801715d2000400585ed000a0d5410f400b800a2bbc0028af30006078c3fe86cb000a2bac00286430dea2b82002c001001600142f680272d3616ac010800f003a149c047802301ca02340dc886d03b21a5cb0040238042003c00e85270002002c00285ed004e16ac001810d0552415c86c916d009e1e3c4c08d771616127c0664021800200142f6802700ed00760018001000a009cb4d81050fee1e5c00e90430ac21d0c011800b0bda092c2d58325002a0084019819900de457404794eb14fe043414386a7085a10cc1ad83630d122b6c00483811c8d0076000801d00e200aa00ec0030002001401381050fee1e5c011800b0bda16ac19284050c32005400b802d219a10f4023915513020a046bb90db21b22c2c23f804f260600942348465003900ae099800300020014013800b0bda16ac19284050c32005400b8039087a45544c082811aee436c86c8b0b093e11fc01b804f056200bc0158b27073a0024233803b2606049474c817b1b1500be000800b000a04cc01c843d16aa00ba01cc02b0072000400280272d3617b400185ab064a00540e19057072e0e7405581d900122e7435687f70f4600ec8e484c50acd00ee58b857704ce2e1201cc001000a009cb4d800b0bda16ac82b802f03e2545404681b921b636aa017c561000200142f68027021a0aac10c402d8006078c3fb87a3235e070c015c005000217b401380328047000400285ed004e5a6c8a294df0b56568c0738111020611f403b800301f635da002c00b00060084011860f005600b493994df20120974000801500ae26e4009918507360e541cf80052d8207640a38b8a805b000c010802b0c1e008c0058001002a097452480d72c9e3c441ad8391073a01fc09c81d905da2054409840d161500aeb0e827f1bae4e2a011c0010546000c00a860f01ae032c0f187fd0e5a2c1c01192b900c60252011c24b0546186417a8303057a0a341498351071a2ca47ab402180e20002005c001004201c4005402180060ba4000400d801a2fda00fc267219651e2006cbfb21ca2f02001c00d00060082006c017001a007c0018ae8803f007cb348000803f003400b95290007003400b80010006007c01196691645008e000800300ae00348af85b1049a032c528401f8002000c15185b1018a471400686a1003e00bc9968317031a015c5c1824d1c924764528401f8002000c151915f01724ae41ca835e8007003400b8bff00020034001800b0046007c2bb800f089e3912011c00d002e0004001800b003e457c0588b22803f003400f801717fe15ec00b8bde803f000400f8057001a000c00585b10d42136c34483f3185a149200fc00f0aee00aa001c01f061e003400b8ae9000200b4001801f0d0e003400b8023007200ec4a68b228073005c7e18617062200e434b825f26aa59942fd4039802a04240b58fa71b720ccc1cd8084804716c4b55868710aa) (ReplayFast.packedGroup 5 0xa402a800f000600840148017004e001400080f1003e03ac00d8008800b000c00a8021014a007c0118013009a190c01286f50aee1f8c00280690f9e31a40838071087a4aec0044013a556006407c857709e6004c3cf83091421009e0078003004200a41258087014a007c011802526de0132012c6430dea15dc3f180690f0e041c21e846f013a29aa011c4ab003d0086005804e803715dc01e401380d232b2003c007001f0124005c00b000615dc017400b80da002c04d80368017000c0e2800f001601cc01b400faac60dac1b486852d2d002e00181c500160b9c007877b000a00d2007c22100e9002e035807100ed000e005806d000602e47ea92990191000e005803700360dbc005806d0152100ca3a80130012000c21e809b28be503c834886d009a01bc00780050cfe1a0c028931d0c11006e005806d06ce1a1c0074013801601b415187a506d2026c039815c801715dc001c0270046006c01580130076002c0008403014600240168025001e000c6778020805b01a40074027803600ac046800b0002009c0048083000e008402584c929de1e243de87992bde48da013c02300260a8c03083688047006c009800b039e01b401182a30b62017c8e28635015a1e441268702804701b40e1801b0056002c00080090046009c003802529d60112013c02b0042012c03e40238106001c0108c650f29006e01d80b900620324011802703e2006c003807e8037002405c801b02a1009e01d802304520e7c0338ef4804702e411e80a908064d5442887cc8027002c013806d004600ac05c8031103207bc020865b044e0e5c1cf801306ce5a7c2fd4023804e01b4026800b0002118c016808d006600240208023053210f4042804a804f009c004803380160004018802b009a00ec016808d00661f8c3dd91f704962c1a019c2a300ae19a4884863905ea018c4144031854602e495c839500b9009e026800b00021864013802b005a010432d86b70f36004c010801b10e2014a009c04d0026001c4ff804700b1009e005843f00471864000804d0b2e00b404680412815002e03c800b000e020a005c031004e029434095a700720024955804d008200cc3528023001500ce02680090d4e00fca3a81c3058600ca01cc67d0d020024a1385d10b96096430a84cf0072022407c808a8063509c052805b097200c40268027008647f4a3a837d061e45940e9936f04b2169c70f8e252166155475a80648087029402d8031009a009c02184b900120224045843f01f23efc0408e2f00f5016e02d80318baa00c48fe9475061e4594118865d24e2073c17894e707360e741ac8e1f01663702018c0270012))) (q (ReplayFast.packedGroup 2 0x3c00180050266005c09d8053044e47ec011801f027a04dc008802900120c6c006801d0d32140401080132556013432182670dea29ec3f285a10b461d340f4401380a6089c010801901f207c404e84710f161e343d987eb044900361ac8163097203e47c64009801e000c0064005801e000c006800f0006) (q (ReplayFast.packedGroup 1 0x40038004800300040078003000b01540144001801200140998021001e000c00b813b00a6089c8fd801f0046003400080870792244c961400d8042) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37093 : (runProg 6 (evenMask 217) (s37093,get4 s37093 0) p37093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h78 h84 h90 h96 h98 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have good : Claims4 f s37093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u47 (R u7 Z720 7) 47),(R Z4856 u120 120),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1816,(R Z5577 u29 29),Z1816,Z1816⟩,⟨Z2661,Z6987,Z2661,Z2661⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4247 u22 22) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5136 u84 84) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z5726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7200 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4482,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u32 32),(R (R Z5256 u22 22) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨Z3425,(R Z7481 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z553,(R Z4707 u127 127),Z553,Z553⟩,⟨(R u96 Z1582 96),(R Z5470 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z6829 u28 28),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3666,(R Z7732 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3980 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4875 u127 127),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1849,(R Z5661 u124 124),Z1849,Z1849⟩,⟨(R (R Z2743 u54 54) u61 61),Z7021,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4363 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1056,(R Z5157 u84 84),Z1056,Z1056⟩,⟨Z2030,(R (R Z5751 u120 120) u127 127),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4552 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5277 u22 22),Z1341,Z1341⟩,⟨Z2239,(R Z5857 u120 120),Z2239,Z2239⟩,⟨Z3498,(R Z7542 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z582,(R Z4758 u84 84),Z582,Z582⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5505 u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2521 57),(R Z6856 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,(R Z7759 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5058 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨Z2829,(R Z7105 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),(R Z4385 u29 29),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5184 u84 84) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5777 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3323,Z7349,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z467 78),Z4607,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1378,(R Z5303 u22 22),Z1378,Z1378⟩,⟨Z2257,Z6724,Z2257,Z2257⟩,⟨Z3550,(R Z7603 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z598,(R Z4778 u22 22),Z598,Z598⟩,⟨Z1723,(R Z5536 u29 29),Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R Z7808 u98 98),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4182 u84 84) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5103 u29 29) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5706 u120 120) u127 127),Z1923,Z1923⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7147 u98 98),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4410 u29 29) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5224 u22 22) u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R (R Z7445 u28 28) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z523,(R Z4643 u124 124),Z523,Z523⟩,⟨Z1487,Z5444,Z1487,Z1487⟩,⟨Z2295,Z6759,Z2295,Z2295⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4823 u29 29) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1788,(R Z5554 u29 29),Z1788,Z1788⟩,⟨Z2642,Z6913,Z2642,Z2642⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1820,(R (R Z5581 u29 29) u120 120),Z1820,Z1820⟩,⟨Z2665,(R (R Z6993 u28 28) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4252 u22 22) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z976,(R Z5142 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5730 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7227,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4506 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5260 u22 22),Z1235,Z1235⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨Z3433,(R Z7488 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z561,(R Z4715 u124 124),Z561,Z561⟩,⟨Z1591,(R Z5479 u124 124),Z1591,Z1591⟩,⟨(R u47 Z2427 47),(R Z6837 u52 52),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3674,(R (R Z7741 u28 28) u98 98),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4890,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨Z2758,(R Z7043 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z284 78),(R Z4367 u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1064,(R (R Z5162 u84 84) u120 120),Z1064,Z1064⟩,⟨Z2042,Z5757,Z2042,Z2042⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7265 u98 98),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4573,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R (R Z5283 u22 22) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 Z2243 48),(R Z5863 u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z586,(R Z4763 u84 84),Z586,Z586⟩,⟨(R u1 Z1672 1),(R Z5522 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R (R Z6861 u52 52) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3750,(R Z7765 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R (R Z5063 u22 22) u84 84),Z859,Z859⟩,⟨Z1900,(R Z5686 u127 127),Z1900,Z1900⟩,⟨Z2834,Z7119,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),(R Z4390 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5188 u84 84) u124 124),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5782 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,(R Z7409 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z479 78),Z4628,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1385,(R (R Z5309 u22 22) u127 127),Z1385,Z1385⟩,⟨(R u48 Z2261 48),Z6734,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3570,Z7614,Z3570,Z3570⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4783 u22 22) u127 127),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1729,(R (R Z5540 u29 29) u124 124),Z1729,Z1729⟩,⟨Z2590,Z6889,Z2590,Z2590⟩,⟨Z3787,Z7823,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4199 u22 22) u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R (R Z5109 u29 29) u84 84),Z935,Z935⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7154,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4414 u29 29) u124 124),Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5229 u22 22) u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5806 u127 127),Z2145,Z2145⟩,⟨Z3380,(R (R Z7451 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z535,(R Z4647 u127 127),Z535,Z535⟩,⟨(R (R Z1497 u94 94) u125 125),Z5450,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨Z3642,Z7698,Z3642,Z3642⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4839,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1792,(R (R Z5558 u29 29) u127 127),Z1792,Z1792⟩,⟨Z2646,Z6939,Z2646,Z2646⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z4866 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R (R (R Z5585 u29 29) u120 120) u127 127),Z1827,Z1827⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6997 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4323,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5147 u84 84) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5741 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7241,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4513,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5268 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,(R Z5832 u120 120),Z2223,Z2223⟩,⟨Z3446,(R Z7499 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z574,(R (R Z4723 u120 120) u124 124),Z574,Z574⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5485 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u48 Z2472 48),(R Z6844 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3690,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4894,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,(R Z5671 u127 127),Z1863,Z1863⟩,⟨(R (R Z2767 u118 118) u125 125),Z7075,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R Z4377 u29 29),Z289,Z289⟩,⟨Z1073,(R Z5168 u84 84),Z1073,Z1073⟩,⟨(R u48 Z2050 48),Z5762,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u47 Z3231 47),Z7274,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z436,(R Z4582 u124 124),Z436,Z436⟩,⟨(R Z1366 u28 28),(R Z5288 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2248 48),(R (R Z5868 u124 124) u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z590,(R (R Z4767 u84 84) u127 127),Z590,Z590⟩,⟨(R u65 Z1700 65),(R Z5527 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3760,Z7778,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4142 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z873 26),(R (R Z5068 u22 22) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1908,(R Z5697 u127 127),Z1908,Z1908⟩,⟨Z2842,(R (R Z7129 u28 28) u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4399 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R (R Z5787 u120 120) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,Z7423,Z3341,Z3341⟩⟩,⟨⟨Z493,Z4633,Z493,Z493⟩,⟨Z1390,(R Z5420 u29 29),Z1390,Z1390⟩,⟨Z2277,(R Z6740 u98 98),Z2277,Z2277⟩,⟨Z3606,(R Z7632 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u78 Z629 78),(R Z4814 u29 29),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1734,(R Z5545 u29 29),Z1734,Z1734⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6893 u98 98),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3805,Z7829,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z160,(R Z4221 u22 22),Z160,Z160⟩,⟨Z942,(R (R (R Z5113 u29 29) u84 84) u124 124),Z942,Z942⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5715 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7166,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4418 u29 29) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5233 u22 22) u29 29) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5810 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,(R Z7463 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z543,(R Z4683 u120 120),Z543,Z543⟩,⟨Z1571,Z5454,Z1571,Z1571⟩,⟨(R (R Z2346 u110 110) u125 125),Z6802,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3649,(R Z7707 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4846 u120 120),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1797,(R (R Z5563 u29 29) u120 120),Z1797,Z1797⟩,⟨Z2651,Z6966,Z2651,Z2651⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z765 48),Z4871,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1836,Z5655,Z1836,Z1836⟩,⟨Z2719,(R Z7012 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4338,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5153 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2013 71),(R Z5746 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R Z7249 u28 28) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4539,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R Z5273 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2235,(R (R Z5836 u120 120) u127 127),Z2235,Z2235⟩,⟨Z3470,(R (R Z7523 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨Z578,(R (R Z4732 u124 124) u127 127),Z578,Z578⟩,⟨(R u96 Z1649 96),Z5499,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R (R Z7752 u28 28) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z4900 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u98 98),Z5676,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2825,Z7082,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z293 78),(R Z4381 u29 29),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1105,(R (R Z5180 u84 84) u120 120),Z1105,Z1105⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5766 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3319,Z7286,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z454 26),Z4590,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1373,(R Z5298 u22 22),Z1373,Z1373⟩,⟨(R u48 Z2253 48),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z594,(R Z4773 u22 22),Z594,Z594⟩,⟨(R Z1706 u98 98),(R (R Z5531 u29 29) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2551 121),(R Z6879 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3775,(R Z7799 u98 98),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),Z88,Z88⟩,⟨Z909,(R (R (R Z5072 u22 22) u84 84) u127 127),Z909,Z909⟩,⟨Z1919,(R Z5701 u127 127),Z1919,Z1919⟩,⟨Z2864,(R (R Z7135 u28 28) u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),(R Z4405 u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5214 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5792,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4638 u120 120),Z515,Z515⟩,⟨(R u96 Z1426 96),(R (R Z5428 u29 29) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6749,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3611,Z7673,Z3611,Z3611⟩⟩,⟨⟨Z638,(R Z4818 u29 29),Z638,Z638⟩,⟨Z1770,(R (R Z5549 u29 29) u124 124),Z1770,Z1770⟩,⟨(R Z2634 u52 52),Z6897,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3822,(R Z7844 u52 52),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z164,(R Z4231 u22 22),Z164,Z164⟩,⟨Z961,(R Z5129 u84 84),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),Z5720,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7194 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1201,(R Z5249 u22 22),Z1201,Z1201⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5814 u120 120) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3413,Z7469,Z3413,Z3413⟩⟩,⟨⟨Z547,Z4696,Z547,Z547⟩,⟨(R Z1578 u32 32),(R Z5463 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6811,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3658,Z7719,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z713 7),Z4850,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1808,(R Z5573 u29 29),Z1808,Z1808⟩,⟨Z2657,Z6981,Z2657,Z2657⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z4857 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,(R (R Z5578 u29 29) u120 120),Z1817,Z1817⟩,⟨Z2662,Z6988,Z2662,Z2662⟩⟩,⟨⟨Z189,(R (R Z4249 u22 22) u127 127),Z189,Z189⟩,⟨Z969,(R (R Z5137 u84 84) u127 127),Z969,Z969⟩,⟨(R u7 Z1984 7),Z5727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7213 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1210 96),(R (R Z5257 u22 22) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2194 47),(R Z5825 u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3427,Z7482,Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z4708 u127 127),Z555,Z555⟩,⟨(R u96 Z1584 96),(R Z5471 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u47 Z2412 47),(R Z6831 u98 98),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3670,(R Z7736 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z790 96),(R Z4880 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1850,(R Z5662 u127 127),Z1850,Z1850⟩,⟨(R (R Z2744 u54 54) u61 61),Z7027,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4364 u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1058,(R Z5159 u84 84),Z1058,Z1058⟩,⟨(R u48 Z2035 48),(R (R Z5752 u124 124) u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3059 121),(R Z7256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5279 u22 22),Z1355,Z1355⟩,⟨(R Z2240 u111 111),(R Z5859 u127 127),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3500,(R Z7559 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z583,(R Z4759 u84 84),Z583,Z583⟩,⟨Z1659,(R (R Z5507 u120 120) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2522 57),(R Z6857 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,(R (R Z7761 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4045 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨Z2830,Z7107,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R Z4386 u29 29),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5185 u84 84) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5778 u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3324,(R (R Z7360 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨Z470,(R Z4614 u124 124),Z470,Z470⟩,⟨Z1379,(R (R Z5305 u22 22) u124 124),Z1379,Z1379⟩,⟨Z2258,Z6725,Z2258,Z2258⟩,⟨Z3564,(R Z7605 u98 98),Z3564,Z3564⟩⟩,⟨⟨Z599,(R Z4780 u22 22),Z599,Z599⟩,⟨Z1724,(R Z5537 u29 29),Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6886,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R (R Z7810 u52 52) u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4185 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R Z5104 u29 29) u84 84),Z917,Z917⟩,⟨Z1924,(R (R Z5707 u124 124) u127 127),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7148 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4411 u29 29) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5225 u22 22) u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7446 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z525,(R Z4644 u124 124),Z525,Z525⟩,⟨Z1490,Z5445,Z1490,Z1490⟩,⟨(R u47 Z2306 47),Z6760,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3635,(R Z7693 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4824 u29 29) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1789,(R Z5555 u29 29),Z1789,Z1789⟩,⟨Z2643,Z6916,Z2643,Z2643⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z4863,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,(R (R Z5582 u29 29) u124 124),Z1822,Z1822⟩,⟨Z2695,(R Z6994 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z194,(R Z4316 u29 29),Z194,Z194⟩,⟨Z982,(R Z5144 u84 84),Z982,Z982⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5731 u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3018,Z7237,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R Z4509 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5262 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u47 Z2207 47),(R Z5829 u120 120),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z564,(R Z4716 u124 124),Z564,Z564⟩,⟨(R Z1605 u127 127),(R Z5480 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z6840 u28 28) u98 98),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3675,(R (R Z7742 u28 28) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z801 96),(R Z4891 u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1854,Z5668,Z1854,Z1854⟩,⟨Z2761,Z7049,Z2761,Z2761⟩⟩,⟨⟨Z286,(R Z4373 u29 29),Z286,Z286⟩,⟨Z1067,(R (R Z5163 u84 84) u124 124),Z1067,Z1067⟩,⟨(R u48 Z2044 48),(R Z5758 u120 120),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7267 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4575,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R Z5284 u22 22) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z5864 u124 124),Z2244,Z2244⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z587,(R Z4764 u84 84),Z587,Z587⟩,⟨(R u1 Z1674 1),(R Z5523 u29 29),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z6864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,(R (R Z7768 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4131 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R Z5064 u22 22) u84 84),Z864,Z864⟩,⟨Z1902,Z5694,Z1902,Z1902⟩,⟨Z2836,Z7121,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4391 u29 29),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5189 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z5783 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3335,(R Z7413 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z481,Z4630,Z481,Z481⟩,⟨Z1386,(R (R (R Z5311 u22 22) u120 120) u127 127),Z1386,Z1386⟩,⟨Z2262,Z6735,Z2262,Z2262⟩,⟨Z3572,(R Z7625 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z625 u29 29),(R Z4810 u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1730,(R (R Z5541 u29 29) u127 127),Z1730,Z1730⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6890,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3789,(R Z7825 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4200 u22 22) u29 29),Z141,Z141⟩,⟨Z938,(R (R Z5110 u29 29) u84 84),Z938,Z938⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7157,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4415 u29 29) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5230 u22 22) u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5807,Z2151,Z2151⟩,⟨Z3382,(R Z7452 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z538,(R Z4648 u127 127),Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5451 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6788,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3644,Z7700,Z3644,Z3644⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4840,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1793,(R Z5560 u29 29),Z1793,Z1793⟩,⟨Z2647,Z6942,Z2647,Z2647⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3895,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4867 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R (R (R Z5586 u29 29) u124 124) u127 127),Z1829,Z1829⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z6999 u28 28) u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4325,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5148 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5742 u127 127),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u57 Z3022 57),Z7243,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z386,Z4515,Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5269 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z5833 u124 124),Z2224,Z2224⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z575,(R (R Z4724 u120 120) u124 124),Z575,Z575⟩,⟨(R u96 Z1640 96),(R Z5486 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z6846 u28 28) u52 52),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3696,(R (R Z7747 u28 28) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4895 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1864,Z5672,Z1864,Z1864⟩,⟨(R (R Z2769 u118 118) u125 125),Z7077,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4378 u29 29),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1074,(R (R Z5169 u84 84) u120 120),Z1074,Z1074⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨(R (R Z3233 u61 61) u64 64),Z7277,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4585 u127 127),Z440,Z440⟩,⟨Z1369,(R (R Z5289 u22 22) u120 120),Z1369,Z1369⟩,⟨(R u48 Z2249 48),(R (R Z5869 u120 120) u124 124),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3519,(R (R Z7589 u28 28) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z591,(R Z4769 u22 22),Z591,Z591⟩,⟨(R u65 Z1701 65),(R Z5528 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3761,(R Z7792 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4145 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z878 26),(R (R Z5069 u22 22) u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1909,Z5698,Z1909,Z1909⟩,⟨Z2850,(R Z7130 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z322 71),(R Z4401 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5208 u22 22) u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z7427,Z3351,Z3351⟩⟩,⟨⟨Z499,Z4634,Z499,Z499⟩,⟨Z1391,(R Z5421 u29 29),Z1391,Z1391⟩,⟨Z2283,Z6741,Z2283,Z2283⟩,⟨Z3608,Z7634,Z3608,Z3608⟩⟩,⟨⟨(R u78 Z631 78),(R Z4815 u29 29),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1735,(R Z5546 u29 29),Z1735,Z1735⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6894,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3806,(R Z7832 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z161,(R Z4222 u22 22),Z161,Z161⟩,⟨Z943,(R (R (R Z5114 u29 29) u84 84) u127 127),Z943,Z943⟩,⟨Z1954,(R Z5716 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R Z7168 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4419 u29 29) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R (R (R Z5234 u22 22) u29 29) u127 127),Z1177,Z1177⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5811 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,(R Z7464 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z544,(R Z4689 u127 127),Z544,Z544⟩,⟨Z1572,Z5456,Z1572,Z1572⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6804 u52 52),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3651,(R Z7708 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z4847 u124 124),Z705,Z705⟩,⟨Z1799,(R (R Z5564 u29 29) u124 124),Z1799,Z1799⟩,⟨Z2652,Z6967,Z2652,Z2652⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z776 48),Z4872,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1839 u52 52),Z5658,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2735,(R Z7015 u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4347,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R Z5154 u84 84) u120 120),Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z5747 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4543 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5274 u22 22) u120 120),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2236 u111 111),(R (R Z5837 u124 124) u127 127),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z579,(R (R Z4751 u22 22) u84 84),Z579,Z579⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5501 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 Z2515 57),Z6851,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3712,(R Z7753 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4040 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z4901 u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1869,(R Z5677 u120 120),Z1869,Z1869⟩,⟨Z2826,Z7084,Z2826,Z2826⟩⟩,⟨⟨Z296,(R Z4382 u29 29),Z296,Z296⟩,⟨Z1108,(R (R Z5181 u84 84) u124 124),Z1108,Z1108⟩,⟨(R Z2078 u112 112),(R Z5767 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3320,(R Z7288 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u26 Z456 26),Z4601,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1375,(R (R Z5300 u22 22) u120 120),Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z6713,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3545,(R Z7593 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z595,(R Z4774 u22 22),Z595,Z595⟩,⟨Z1714,(R Z5532 u29 29),Z1714,Z1714⟩,⟨Z2556,Z6880,Z2556,Z2556⟩,⟨Z3776,(R (R Z7801 u52 52) u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5094 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1920,(R Z5702 u120 120),Z1920,Z1920⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7136 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4406 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5216 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R Z5793 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩,⟨⟨Z518,(R Z4640 u120 120),Z518,Z518⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5429 u29 29) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R Z2292 u124 124),(R Z6754 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3613,Z7684,Z3613,Z3613⟩⟩,⟨⟨Z641,(R Z4820 u29 29),Z641,Z641⟩,⟨Z1771,(R (R Z5550 u29 29) u127 127),Z1771,Z1771⟩,⟨(R Z2635 u52 52),(R Z6899 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,Z7845,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z166,(R Z4238 u22 22),Z166,Z166⟩,⟨(R Z964 u84 84),(R Z5132 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5721,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7195,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4477,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5250 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z5815 u120 120) u127 127),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3415,Z7470,Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4702 u124 124),Z548,Z548⟩,⟨(R Z1579 u29 29),Z5464,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6813,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3661,Z7723,Z3661,Z3661⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4851,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1813,(R (R Z5574 u29 29) u120 120),Z1813,Z1813⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u47 (R u7 Z723 7) 47),(R Z4858 u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1818,(R (R Z5579 u29 29) u124 124),Z1818,Z1818⟩,⟨Z2663,(R Z6990 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4250 u22 22) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z971,(R Z5138 u84 84),Z971,Z971⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5728,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4502 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1222 96),(R Z5258 u22 22),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2196 47),(R Z5826 u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3428,(R Z7484 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z557,(R Z4709 u120 120),Z557,Z557⟩,⟨(R u96 Z1585 96),(R Z5472 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u47 Z2413 47),Z6834,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3671,(R (R Z7739 u28 28) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z795 78),(R Z4881 u124 124),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1851,Z5663,Z1851,Z1851⟩,⟨(R Z2745 u61 61),Z7030,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4365 u127 127),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1060,(R Z5160 u84 84),Z1060,Z1060⟩,⟨Z2036,Z5755,Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R Z7263 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4558,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5280 u22 22),Z1358,Z1358⟩,⟨(R Z2241 u111 111),(R (R Z5861 u120 120) u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3501,(R Z7562 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z584,(R Z4760 u84 84),Z584,Z584⟩,⟨(R u1 Z1663 1),(R (R Z5508 u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),(R Z6858 u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3737,(R Z7762 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z5061 u22 22) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5684 u120 120),Z1897,Z1897⟩,⟨Z2831,Z7117,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z315 7),(R Z4387 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5186 u84 84) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨Z3326,(R Z7370 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z473 78),(R Z4618 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1381,(R (R Z5306 u22 22) u127 127),Z1381,Z1381⟩,⟨(R u48 Z2259 48),Z6726,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3568,(R Z7607 u98 98),Z3568,Z3568⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4781 u22 22) u120 120),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1725,(R Z5538 u29 29),Z1725,Z1725⟩,⟨(R (R Z2585 u54 54) u58 58),Z6887,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,(R Z7811 u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4187 u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R (R Z5105 u29 29) u84 84),Z924,Z924⟩,⟨Z1925,Z5708,Z1925,Z1925⟩,⟨(R Z2877 u127 127),(R Z7151 u98 98),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4412 u29 29) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5226 u22 22) u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,(R Z5804 u120 120),Z2131,Z2131⟩,⟨Z3376,(R Z7448 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z526,(R Z4645 u127 127),Z526,Z526⟩,⟨(R (R Z1495 u94 94) u125 125),Z5448,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u47 Z2310 47),(R Z6783 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3639,(R (R Z7695 u28 28) u52 52),Z3639,Z3639⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4825 u29 29) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1790,(R (R Z5556 u29 29) u120 120),Z1790,Z1790⟩,⟨Z2644,Z6920,Z2644,Z2644⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),Z4864,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,(R (R Z5583 u29 29) u127 127),Z1823,Z1823⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6995 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4321,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5145 u84 84) u120 120),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z7238 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4510 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5266 u22 22) u124 124),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2217,(R Z5830 u124 124),Z2217,Z2217⟩,⟨Z3443,(R Z7493 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R Z4717 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1637 96),Z5483,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z6841 u28 28),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3677,(R (R Z7743 u28 28) u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4013,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4892 u124 124),Z811,Z811⟩,⟨Z1861,(R Z5669 u120 120),Z1861,Z1861⟩,⟨Z2764,(R Z7072 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z287 78),(R Z4374 u29 29),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1070,(R (R Z5164 u84 84) u127 127),Z1070,Z1070⟩,⟨(R u48 Z2045 48),(R Z5759 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7271 u98 98),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4578 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5286 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R (R Z5866 u120 120) u124 124),Z2245,Z2245⟩,⟨Z3512,Z7584,Z3512,Z3512⟩⟩,⟨⟨Z588,(R (R Z4765 u84 84) u120 120),Z588,Z588⟩,⟨(R u1 Z1675 1),(R Z5524 u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z6865,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7769 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4133 u29 29) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z866 26),(R (R Z5065 u22 22) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1903,(R Z5695 u120 120),Z1903,Z1903⟩,⟨Z2839,Z7124,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z5785 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,Z7416,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z484 78),Z4631,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1388,(R (R (R Z5312 u22 22) u124 124) u127 127),Z1388,Z1388⟩,⟨Z2270,Z6737,Z2270,Z2270⟩,⟨Z3575,(R Z7628 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z626 78),(R Z4811 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1731,(R Z5542 u29 29),Z1731,Z1731⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6891 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3801,Z7826,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z157,(R Z4206 u22 22),Z157,Z157⟩,⟨Z940,(R (R Z5111 u29 29) u84 84),Z940,Z940⟩,⟨(R (R Z1945 u46 46) u54 54),Z5713,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7158,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4416 u29 29) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5231 u22 22) u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5808 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,(R Z7459 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z540,Z4677,Z540,Z540⟩,⟨(R Z1499 u125 125),(R Z5452 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6789,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3645,Z7701,Z3645,Z3645⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4843,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1794,(R Z5561 u29 29),Z1794,Z1794⟩,⟨Z2648,(R Z6944 u52 52),Z2648,Z2648⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3903 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z754 u111 111),Z4868,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7005,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4329,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5149 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5743,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z7244,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4531,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5271 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z5834 u127 127),Z2225,Z2225⟩,⟨Z3449,Z7518,Z3449,Z3449⟩⟩,⟨⟨Z576,(R (R Z4730 u124 124) u127 127),Z576,Z576⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5487 u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2507,(R Z6847 u28 28),Z2507,Z2507⟩,⟨Z3707,(R Z7749 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R Z4897 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1866 u98 98),Z5674,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7078,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4379 u29 29),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1075,(R (R Z5170 u84 84) u124 124),Z1075,Z1075⟩,⟨Z2057,Z5764,Z2057,Z2057⟩,⟨Z3317,Z7282,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z443 26),(R Z4586 u127 127),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1370,(R (R Z5290 u22 22) u124 124),Z1370,Z1370⟩,⟨Z2250,(R (R Z5870 u120 120) u127 127),Z2250,Z2250⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z592,(R (R Z4770 u22 22) u29 29),Z592,Z592⟩,⟨(R u65 Z1703 65),(R (R Z5529 u29 29) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z6876 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z7793,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z879 26),(R (R (R Z5070 u22 22) u84 84) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1911,(R Z5699 u120 120),Z1911,Z1911⟩,⟨Z2851,(R Z7132 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z324 71),(R Z4402 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5210 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7433,Z3352,Z3352⟩⟩,⟨⟨Z503,Z4635,Z503,Z503⟩,⟨Z1392,(R Z5426 u29 29),Z1392,Z1392⟩,⟨(R (R Z2289 u112 112) u124 124),Z6743,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩,⟨⟨(R u78 Z632 78),(R Z4816 u29 29),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1736,(R Z5547 u29 29),Z1736,Z1736⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,⟨Z3818,(R Z7835 u52 52),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z162,(R Z4223 u22 22),Z162,Z162⟩,⟨Z954,(R Z5127 u84 84),Z954,Z954⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5717,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7191,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4470,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5247 u22 22),Z1182,Z1182⟩,⟨Z2166,(R Z5812 u124 124),Z2166,Z2166⟩,⟨Z3390,(R Z7467 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z545,(R Z4691 u127 127),Z545,Z545⟩,⟨(R (R Z1574 u29 29) u32 32),Z5460,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z6808 u28 28),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3654,Z7713,Z3654,Z3654⟩⟩,⟨⟨(R u7 Z707 7),(R Z4848 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1802,(R (R Z5565 u29 29) u127 127),Z1802,Z1802⟩,⟨Z2655,(R Z6969 u52 52),Z2655,Z2655⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4873 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1843 u52 52),Z5659,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7017,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4353,Z247,Z247⟩,⟨Z1053,(R (R Z5155 u84 84) u124 124),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5749 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4547 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5275 u22 22) u124 124),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2237 u111 111),(R Z5855 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3472,(R (R Z7529 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z580,(R (R Z4754 u29 29) u84 84),Z580,Z580⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5502 u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 Z2516 57),Z6852,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3713,(R Z7754 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4041 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z4902 u120 120) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5678 u124 124),Z1871,Z1871⟩,⟨Z2827,Z7096,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z305 7),(R Z4383 u29 29),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5182 u84 84) u127 127),Z1114,Z1114⟩,⟨(R Z2079 u120 120),Z5775,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z460 26),Z4603,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1376,(R (R Z5301 u22 22) u124 124),Z1376,Z1376⟩,⟨(R u48 Z2255 48),(R Z6721 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3546,(R (R Z7595 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z596,(R Z4775 u22 22),Z596,Z596⟩,⟨Z1717,(R Z5533 u29 29),Z1717,Z1717⟩,⟨Z2560,(R Z6883 u52 52),Z2560,Z2560⟩,⟨Z3778,(R Z7802 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5099 u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1921,(R Z5704 u127 127),Z1921,Z1921⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7143 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4407 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5221 u22 22) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z5794 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,(R Z7442 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4641 u124 124),Z519,Z519⟩,⟨Z1484,(R (R Z5430 u29 29) u127 127),Z1484,Z1484⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6756 u98 98),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3620,(R (R Z7689 u28 28) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z644,(R Z4821 u29 29),Z644,Z644⟩,⟨Z1773,(R Z5551 u29 29),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z6900,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3824,(R Z7848 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z178,(R Z4239 u22 22),Z178,Z178⟩,⟨(R Z966 u84 84),(R Z5134 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5723 u124 124),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7197,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4478,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u22 22),(R Z5254 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z5816 u124 124) u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3422,Z7473,Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z4704 u124 124),Z550,Z550⟩,⟨(R u96 Z1580 96),Z5468,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6814,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3663,(R Z7728 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),Z4853,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,(R (R Z5575 u29 29) u124 124),Z1814,Z1814⟩,⟨Z2659,Z6983,Z2659,Z2659⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u47 (R u7 Z725 7) 47),Z4859,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1819,(R (R Z5580 u29 29) u127 127),Z1819,Z1819⟩,⟨Z2664,Z6991,Z2664,Z2664⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4251 u22 22) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z973,(R Z5140 u84 84),Z973,Z973⟩,⟨(R u7 Z1987 7),(R Z5729 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7222,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4504 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5259 u22 22),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2198,(R Z5827 u127 127),Z2198,Z2198⟩,⟨Z3430,Z7485,Z3430,Z3430⟩⟩,⟨⟨Z559,(R Z4711 u120 120),Z559,Z559⟩,⟨Z1590,Z5476,Z1590,Z1590⟩,⟨(R u47 Z2418 47),Z6835,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3672,(R Z7740 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3993 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4882 u127 127),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1852,Z5666,Z1852,Z1852⟩,⟨Z2757,(R Z7032 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4366 u127 127),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1062,(R Z5161 u84 84),Z1062,Z1062⟩,⟨(R u48 Z2041 48),Z5756,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7264,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5281 u22 22),Z1361,Z1361⟩,⟨Z2242,(R (R Z5862 u124 124) u127 127),Z2242,Z2242⟩,⟨Z3503,(R Z7566 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z585,(R Z4762 u84 84),Z585,Z585⟩,⟨(R u1 Z1666 1),(R Z5521 u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),(R Z6859 u98 98),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3738,(R (R Z7764 u28 28) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4047 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R (R Z5062 u22 22) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5685 u124 124),Z1899,Z1899⟩,⟨Z2832,(R Z7118 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),(R Z4389 u29 29),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5187 u84 84) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z5780 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,Z7404,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z477 78),(R Z4619 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1384,(R (R Z5307 u22 22) u120 120),Z1384,Z1384⟩,⟨(R u48 Z2260 48),Z6727,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3569,Z7613,Z3569,Z3569⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4782 u22 22) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1726,(R (R Z5539 u29 29) u120 120),Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6888,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3786,(R (R Z7813 u52 52) u98 98),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4197 u22 22) u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R (R Z5107 u29 29) u84 84),Z926,Z926⟩,⟨Z1928,Z5709,Z1928,Z1928⟩,⟨Z2888,Z7153,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4413 u29 29) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5227 u22 22) u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z5805 u124 124),Z2136,Z2136⟩,⟨Z3378,(R Z7449 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z529,(R Z4646 u127 127),Z529,Z529⟩,⟨(R (R Z1496 u94 94) u125 125),Z5449,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6785 u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3641,(R Z7696 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u78 Z689 78),Z4838,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1791,(R (R Z5557 u29 29) u124 124),Z1791,Z1791⟩,⟨Z2645,Z6931,Z2645,Z2645⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z4865 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R (R (R Z5584 u29 29) u120 120) u124 124),Z1825,Z1825⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6996 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5146 u84 84) u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5740 u120 120),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u57 Z3020 57),Z7239,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4512 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R (R Z5267 u22 22) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z5831 u127 127),Z2219,Z2219⟩,⟨Z3445,Z7497,Z3445,Z3445⟩⟩,⟨⟨Z573,(R Z4719 u127 127),Z573,Z573⟩,⟨(R u96 Z1638 96),Z5484,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z6843 u28 28),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3689,(R (R Z7744 u28 28) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4893 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1862,(R Z5670 u124 124),Z1862,Z1862⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7074 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4376 u29 29),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1072,(R Z5167 u84 84),Z1072,Z1072⟩,⟨(R u48 Z2047 48),(R Z5760 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7273,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4580 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5287 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2247 48),(R (R Z5867 u120 120) u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3515,(R Z7586 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z589,(R (R Z4766 u84 84) u124 124),Z589,Z589⟩,⟨(R u65 Z1698 65),(R Z5526 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6867 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,(R Z7772 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4134 u29 29) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z868,(R (R Z5067 u22 22) u84 84),Z868,Z868⟩,⟨Z1905,(R Z5696 u124 124),Z1905,Z1905⟩,⟨Z2840,Z7127,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),(R Z4397 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R (R Z5786 u120 120) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,(R Z7421 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z490 u90 90),Z4632,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1389,(R Z5419 u29 29),Z1389,Z1389⟩,⟨Z2272,(R Z6738 u28 28),Z2272,Z2272⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩,⟨⟨(R u78 Z628 78),(R Z4812 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1732,(R Z5543 u29 29),Z1732,Z1732⟩,⟨(R (R Z2610 u98 98) u122 122),Z6892,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3803,(R Z7828 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z158,(R Z4211 u22 22),Z158,Z158⟩,⟨Z941,(R (R (R Z5112 u29 29) u84 84) u120 120),Z941,Z941⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5714 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7163,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4417 u29 29) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5232 u22 22) u29 29) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5809 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,(R Z7461 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z541,Z4679,Z541,Z541⟩,⟨Z1553,(R Z5453 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6796 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3647,(R Z7703 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4845,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1796,(R Z5562 u29 29),Z1796,Z1796⟩,⟨Z2649,(R Z6961 u28 28),Z2649,Z2649⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4870,Z758,Z758⟩,⟨Z1833,Z5654,Z1833,Z1833⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7007 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4337,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5151 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u71 Z2010 71),(R Z5745 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z7247,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4537,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5272 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R (R Z5835 u120 120) u124 124),Z2230,Z2230⟩,⟨Z3469,(R Z7520 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z577,(R (R Z4731 u124 124) u127 127),Z577,Z577⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5498 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2509 57),(R Z6848 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,(R Z7750 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,Z4036,Z35,Z35⟩,⟨(R u65 Z840 65),(R Z4899 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u98 98),Z5675,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2771 u125 125),Z7081,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z292,(R Z4380 u29 29),Z292,Z292⟩,⟨Z1103,(R (R Z5171 u84 84) u127 127),Z1103,Z1103⟩,⟨Z2069,(R Z5765 u120 120),Z2069,Z2069⟩,⟨Z3318,(R Z7285 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z450 26),(R Z4587 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1372,(R (R Z5291 u22 22) u127 127),Z1372,Z1372⟩,⟨Z2252,(R (R Z5871 u124 124) u127 127),Z2252,Z2252⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z593,(R Z4772 u22 22),Z593,Z593⟩,⟨(R u65 Z1704 65),(R (R Z5530 u29 29) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6877,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3763,(R Z7798 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4149 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z897,(R (R (R Z5071 u22 22) u84 84) u124 124),Z897,Z897⟩,⟨Z1914,(R Z5700 u124 124),Z1914,Z1914⟩,⟨Z2863,(R Z7133 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),(R Z4403 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5212 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5791,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7435,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4637 u120 120),Z514,Z514⟩,⟨Z1393,(R Z5427 u29 29),Z1393,Z1393⟩,⟨(R Z2290 u112 112),Z6744,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3610,(R (R Z7650 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z635 78),(R Z4817 u29 29),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1765,(R (R Z5548 u29 29) u120 120),Z1765,Z1765⟩,⟨Z2632,Z6896,Z2632,Z2632⟩,⟨Z3821,Z7836,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,(R Z4229 u22 22),Z163,Z163⟩,⟨Z958,(R Z5128 u84 84),Z958,Z958⟩,⟨(R (R Z1973 u98 98) u118 118),Z5719,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7192 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4472,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,(R Z5248 u22 22),Z1189,Z1189⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z5813 u127 127),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3412,Z7468,Z3412,Z3412⟩⟩,⟨⟨Z546,Z4693,Z546,Z546⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5462 u124 124),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z6810 u98 98),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3656,Z7714,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,(R Z5572 u29 29),Z1805,Z1805⟩,⟨Z2656,Z6971,Z2656,Z2656⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z785 78),(R Z4874 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1844 u52 52),(R Z5660 u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7018,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4355,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1054,(R (R Z5156 u84 84) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R (R Z5750 u120 120) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R Z7253 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4551 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5276 u22 22) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2238 u111 111),(R Z5856 u127 127),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3473,(R Z7537 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z581,(R Z4757 u84 84),Z581,Z581⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5503 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 Z2518 57),(R Z6854 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,(R (R Z7757 u28 28) u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z4903 u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z5679 u127 127),Z1879,Z1879⟩,⟨Z2828,(R Z7097 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),(R Z4384 u29 29),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z5183 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5776 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u14 14),Z4604,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1377,(R (R Z5302 u22 22) u127 127),Z1377,Z1377⟩,⟨Z2256,(R Z6723 u98 98),Z2256,Z2256⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z597,(R Z4776 u22 22),Z597,Z597⟩,⟨Z1718,(R Z5534 u29 29),Z1718,Z1718⟩,⟨Z2570,Z6884,Z2570,Z2570⟩,⟨Z3780,(R Z7803 u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4173 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5101 u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1922,(R (R Z5705 u120 120) u124 124),Z1922,Z1922⟩,⟨(R Z2874 u120 120),(R Z7145 u98 98),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4409 u29 29) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5223 u22 22) u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5795 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z7443,Z3372,Z3372⟩⟩,⟨⟨Z522,(R Z4642 u124 124),Z522,Z522⟩,⟨Z1485,Z5443,Z1485,Z1485⟩,⟨(R (R Z2294 u112 112) u124 124),Z6757,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z651,(R Z4822 u29 29),Z651,Z651⟩,⟨Z1787,(R Z5553 u29 29),Z1787,Z1787⟩,⟨Z2640,Z6902,Z2640,Z2640⟩,⟨Z3825,(R Z7851 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4243 u22 22) u120 120),Z182,Z182⟩,⟨(R Z967 u84 84),(R (R Z5135 u84 84) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5724 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7198,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4479,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5255 u22 22) u120 120),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5823,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3424,Z7479,Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4705 u127 127),Z551,Z551⟩,⟨(R u96 Z1581 96),Z5469,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6816 u52 52),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3665,Z7729,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z719 7),Z4855,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1815,(R (R Z5576 u29 29) u127 127),Z1815,Z1815⟩,⟨Z2660,Z6985,Z2660,Z2660⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37093 ok37093)
